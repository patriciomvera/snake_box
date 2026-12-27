import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s37908 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 8707709969688055742500) (lf 57349)) (node (lf 6509830173) (lf 107214866595898) (lf 6509830173) (lf 6509830173)) (node (lf 97926681115941660810297348) (lf 9297996778346138517550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 1098987173548294214) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 40134926082057) (lf 3408207) (lf 8707746001783609655338) (lf 40134926082057)) (node (lf 31338833158153) (lf 83567715909656) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920488879339945998) (lf 1564767) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332403) (lf 765686706665242632) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 3441021) (lf 891816085010481208) (lf 5570453523)) (node (lf 1071961176664260774) (lf 9150422815860589019164) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951430) (lf 1062954525352886292) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140754200461544) (lf 91268860657676) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 6107144219) (lf 981891932425502760) (lf 9003002007648207601732) (lf 6107144219)) (node (lf 33539064487979) (lf 819750793317302316) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 1004406082942500914) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 882786895388868628) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597575) (lf 3457327) (lf 127554355527716) (lf 1597575)) (node (lf 10773096719422698307588) (lf 13087014984) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 47834057990151) (lf 8043744282121173909550) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 14765514844) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 3473755) (lf 127550328602672) (lf 5033271307)) (node (lf 127554691563656) (lf 783709904489005080) (lf 127554691563656) (lf 127554691563656)) (node (lf 118211795902611) (lf 891817738707189768) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724918087124272316500) (lf 846751500763332616) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981046450943836164) (lf 89620398571544) (lf 14093533240) (lf 10182981046450943836164)) (node (lf 12550824083) (lf 8043744272225569259548) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 1004423674189283364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 909804095509233676) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537051025429) (lf 13086867500) (lf 9003002010946742485066) (lf 33537051025429)) (node (lf 9224227824150620029098) (lf 981884780365135916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 107764957872184) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 8117414150532183326740) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3326265) (lf 1044926379994841126) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 963886881576763476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477237857281671176) (lf 1116994970222952506) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 68726792429645) (lf 630578717843881992) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 42333143932933) (lf 3342691) (lf 13288128560) (lf 42333143932933)) (node (lf 1053944579064422562) (lf 1134990677303197720) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 46734814781461) (lf 860285394758287372) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513108) (lf 8707754990291166740488) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3691192343) (lf 1135014318682636312) (lf 9002893916859104002108) (lf 3691192343)) (node (lf 134153036513444) (lf 6715398561528040243240) (lf 134153036513444) (lf 134153036513444)) (node (lf 53332555767837) (lf 1004410480452206634) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852565098911132447113276) (lf 7453331359479384997900) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506572181645) (lf 138551552344108) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107357) (lf 119852807815212) (lf 12685107357) (lf 12685107357)) (node (lf 6778560549) (lf 882810542942093372) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 9003001981259928535060) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 1062942977795948586) (lf 2617434119)) (node (lf 8486322021408760414342) (lf 6420169582758764707864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458688581) (lf 116554675683404) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943791) (lf 9002677715489687502856) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433743) (lf 3277173) (lf 11945836594) (lf 1433743)) (node (lf 59926672416805) (lf 963856087935975452) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330671253) (lf 1098983321835044876) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 81373255860236) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 107212853477404) (lf 8560280145480326545468) (lf 31337759285257)) (node (lf 1107989974220161190) (lf 8043618178033072422952) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1135028616763703452) (lf 122608163455024) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056887) (lf 115458116829196) (lf 1056887) (lf 1056887))) (node (node (lf 1319063) (lf 1135002774548742190) (lf 1319063) (lf 1319063)) (node (lf 1441222253261226016) (lf 1117009263874179116) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7449927719) (lf 1004413780731969604) (lf 7449927719) (lf 7449927719)) (node (lf 3522841) (lf 882795691481890852) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 90119) (lf 3162407) (lf 8117450188125295378468) (lf 90119)) (node (lf 10805813401) (lf 981886984287633466) (lf 10805813401) (lf 10805813401)) (node (lf 116561454579844) (lf 981880382318772270) (lf 116561454579844) (lf 116561454579844)) (node (lf 108807751456828358694338600) (lf 1004423676739420234) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79791760605869319544422404) (lf 3162451) (lf 129753781469226) (lf 79791760605869319544422404)) (node (lf 57728186064937) (lf 963853888912719896) (lf 57728186064937) (lf 57728186064937)) (node (lf 63227757764691) (lf 1004384089891045384) (lf 63227757764691) (lf 63227757764691)) (node (lf 16443662547) (lf 7453250292487068925960) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 3383707) (lf 891820483057057848) (lf 14161191059)) (node (lf 3288719401) (lf 85768350007324) (lf 3288719401) (lf 3288719401)) (node (lf 9076798001593970114710) (lf 105014366765092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 7231889365801174908940) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 1135014319756378152) (lf 120959567364166) (lf 10537361555)) (node (lf 67623924949035) (lf 954858784151683116) (lf 67623924949035) (lf 67623924949035)) (node (lf 942115) (lf 909832140035276850) (lf 942115) (lf 942115)) (node (lf 2105473) (lf 1098959680723877908) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3326257) (lf 6936741474914936373286) (lf 1597587)) (node (lf 10773348923200854310916) (lf 116561319460940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 1135002771931267118) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846266603) (lf 15839256684) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 3375457) (lf 891816085010481200) (lf 9597722763)) (node (lf 58827026571307) (lf 819738699897421848) (lf 58827026571307) (lf 58827026571307)) (node (lf 133605361377491) (lf 12818907144) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114419) (lf 1044909887320424456) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295408787) (lf 878301993096364056) (lf 15570108472) (lf 14295408787)) (node (lf 8929061901273685835922) (lf 783718697226567720) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817045) (lf 1004410480183771174) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 1062926485121531916) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569877) (lf 117660831105068) (lf 129756465823826) (lf 51131384569877)) (node (lf 1548349) (lf 102259413696556) (lf 1548349) (lf 1548349)) (node (lf 1597603) (lf 122609103093816) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 8117450179329202356244) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3178813) (lf 108862791794726) (lf 13221568645)) (node (lf 100617059377319) (lf 1135023667417153620) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435877294091) (lf 5235114056) (lf 43435877294091) (lf 43435877294091)) (node (lf 13429788191944845393964) (lf 7453115184498247565320) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 9887797121271134789642) (lf 3260777) (lf 990902974870536240) (lf 9887797121271134789642)) (node (lf 26941055131685) (lf 756690502258327580) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327672045589) (lf 1004410478438940684) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 127552476479496) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893331) (lf 783715955829489692) (lf 7748542341442337062972) (lf 10268893331)) (node (lf 134153036398740) (lf 783718699374067752) (lf 134153036398740) (lf 134153036398740)) (node (lf 68725718556749) (lf 1004418177033715754) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067180221) (lf 7453367388276404027404) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117288054694580748428) (lf 107214061240366) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138551150198940) (lf 5235114028) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638241445) (lf 1004413780195098684) (lf 15638241445) (lf 15638241445)) (node (lf 3260685) (lf 8560036937906308562980) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 909820588183715882) (lf 10134560903)) (node (lf 31338833174565) (lf 9150287705672744402968) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688525) (lf 119853210615884) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958121) (lf 738665109437841416) (lf 1958121) (lf 1958121))) (node (node (lf 1171597) (lf 3375481) (lf 7453376416366379712562) (lf 1171597)) (node (lf 33538124849165) (lf 1134992876326191132) (lf 33538124849165) (lf 33538124849165)) (node (lf 990909030104334484) (lf 860285395295158292) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528306077753) (lf 738667307924226060) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428900450345582600) (lf 92369915838504) (lf 8707755023276515573828) (lf 10330428900450345582600)) (node (lf 3825655849) (lf 92365419773992) (lf 3825655849) (lf 3825655849)) (node (lf 778331) (lf 122609103093808) (lf 778331) (lf 778331)) (node (lf 14093889000144529899614) (lf 134149814779916) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1269911) (lf 107214598160438) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 1135024762163740716) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1004423676336767044) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 990882084149395492) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 108862657576996) (lf 1106053)) (node (lf 319523) (lf 1116999922454822970) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 954858784151928878) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 1099000918181838922) (lf 15638257833) (lf 15638257833))) (node (node (lf 92919001325703) (lf 3342675) (lf 909824986230177840) (lf 92919001325703)) (node (lf 128104447402149) (lf 1134990677302935576) (lf 128104447402149) (lf 128104447402149)) (node (lf 63227623530515) (lf 122604673695752) (lf 63227623530515) (lf 63227623530515)) (node (lf 16846315731) (lf 8707628889501600137224) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 3506559) (lf 990899676335603768) (lf 14161240211)) (node (lf 32439284424723) (lf 963856087936237596) (lf 32439284424723) (lf 32439284424723)) (node (lf 104575551798932480008470554) (lf 1004410480049553444) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 8117333081340843999244) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 107214597963820) (lf 115462277578826) (lf 12550627475)) (node (lf 138001394393267) (lf 1116988373152940076) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 990896933328093234) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 945837291111645204) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 891803990382477350) (lf 1409359877)) (node (lf 1368103) (lf 136352529055820) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 1116992771199664182) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 1062972122370768988) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3490145) (lf 1062952873400696880) (lf 11476787339)) (node (lf 90067113590792198824411146) (lf 9297978751853001097240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8929188018558074372242) (lf 1062954524547579912) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028069) (lf 7453331357280361742344) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268876933) (lf 107212584878104) (lf 1062977062656868408) (lf 10268876933)) (node (lf 12013838485) (lf 92364077367336) (lf 12013838485) (lf 12013838485)) (node (lf 51133398294605) (lf 105014769352746) (lf 51133398294605) (lf 51133398294605)) (node (lf 70926889558125) (lf 891789696731381772) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736280084) (lf 10939531308) (lf 127558113624156) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 963872580610506796) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852597349) (lf 778296) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 8117477200926966628372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 93462246850602) (lf 11074183301)) (node (lf 127005875314855) (lf 1135024766928781398) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291179273090748661770) (lf 136347495530568) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980484325) (lf 6051198663690790535176) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537246853) (lf 3195245) (lf 14093533232) (lf 10537246853)) (node (lf 33538124898341) (lf 9297915703657241051164) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308438262509764628) (lf 945860934504169484) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986667575) (lf 6051198665889813790732) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 878304192388087836) (lf 8707773033276978577468) (lf 12282159251)) (node (lf 65424633258023) (lf 9150368779262130241576) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766869) (lf 1044940128319766570) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527037) (lf 9002893890470824935436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414157133615890572) (lf 954870335063883822) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094107697) (lf 6443073580) (lf 4094107697) (lf 4094107697)) (node (lf 16443547845) (lf 14966816828) (lf 16443547845) (lf 16443547845)) (node (lf 3195157) (lf 7231889378995314442276) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 7231970447087142141994) (lf 13355835527)) (node (lf 26940786663433) (lf 6715371531134182948888) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 138546787385420) (lf 59928551661581) (lf 59928551661581)) (node (lf 2105577) (lf 90169080578056) (lf 2105577) (lf 2105577))) (node (node (lf 1319053) (lf 3506553) (lf 8707773027779420438578) (lf 1319053)) (node (lf 1433647) (lf 9150368772665060474908) (lf 1433647) (lf 1433647)) (node (lf 1098999269653250196) (lf 1004410478975811604) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13872528070710125199416) (lf 7305649320498383061004) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 720660063086346376) (lf 878297596123529256) (lf 8707773037675025088580) (lf 720660063086346376)) (node (lf 66524279136297) (lf 981877083783921704) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 1826864) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 90169885884436) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 107214598307894) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 138546787385388) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1099000917779185732) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 7453286336677250744356) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 8117477209723059650596) (lf 1597573)) (node (lf 1368227) (lf 13086867528) (lf 1368227) (lf 1368227)) (node (lf 56630687899719) (lf 95663954706478) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016041) (lf 1044950575089516626) (lf 16712016041) (lf 16712016041))) (node (node (lf 11342651529) (lf 3424599) (lf 108856349229104) (lf 11342651529)) (node (lf 127554691580068) (lf 783709903281045528) (lf 127554691580068) (lf 127554691580068)) (node (lf 102158438020455122562727954) (lf 860290892048072712) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 1044909887320358920) (lf 2007157) (lf 2007157))) (node (node (lf 46730922074131) (lf 13087014947) (lf 13288128568) (lf 46730922074131)) (node (lf 11289920815357025861650) (lf 1134992876326453276) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439179) (lf 1004418176631062564) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 76969572433932) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 13086818348) (lf 120959835799626) (lf 14698373275)) (node (lf 138001260109995) (lf 100060658843692) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 1062972119552196658) (lf 1990887) (lf 1990887)) (node (lf 2105597) (lf 1098959680723943444) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 97867675353126) (lf 2483134469)) (node (lf 30239724199943) (lf 119859854393422) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259986953) (lf 9298276005921082507318) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 1099008064269221996) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 990899676335603760) (lf 7453250302387237781643)) (node (lf 102816082649227) (lf 954846689524023320) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 860277698176778252) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114389) (lf 107761266884616) (lf 16712114389) (lf 16712114389))) (node (node (lf 7822122132367603810436) (lf 963877532842246168) (lf 107764756545596) (lf 7822122132367603810436)) (node (lf 16443220133) (lf 981877083783659560) (lf 16443220133) (lf 16443220133)) (node (lf 51133398229021) (lf 105014769418282) (lf 51133398229021) (lf 51133398229021)) (node (lf 68726792364093) (lf 1062926485121597452) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86322065875085) (lf 136350381572140) (lf 134155988795496) (lf 86322065875085)) (node (lf 8389107757) (lf 5100863532) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 127556167467064) (lf 7315693637) (lf 7315693637)) (node (lf 3457287) (lf 120956211920916) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 909820588183650346) (lf 1006706695)) (node (lf 127005875298439) (lf 136352529055840) (lf 127005875298439) (lf 127005875298439)) (node (lf 128657491845314) (lf 1117012562409111624) (lf 128657491845314) (lf 128657491845314)) (node (lf 7449731119) (lf 7305577260705321746440) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 3285391) (lf 16375513136) (lf 5301723143)) (node (lf 59927477723179) (lf 85766739165212) (lf 59927477723179) (lf 59927477723179)) (node (lf 134704470319301) (lf 1004423672578670604) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130743) (lf 666609714423037964) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 107212853329948) (lf 120958896275516) (lf 14429905047)) (node (lf 100617327796375) (lf 9150404808059149271080) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553297944788) (lf 12818251824) (lf 138553297944788) (lf 138553297944788)) (node (lf 9445872513900345131196) (lf 111060070252556) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221207) (lf 95668451147822) (lf 221207) (lf 221207)) (node (lf 1441184869865881632) (lf 136347495546924) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1892455) (lf 1098983325056270396) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 8707628904894762926116) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 8560136020396645777450) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 9297915701458217795608) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285601153036) (lf 1117009263874277460) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679251) (lf 747672308155727880) (lf 7852679251) (lf 7852679251))) (node (node (lf 1812111379) (lf 3244411) (lf 120958225186866) (lf 1812111379)) (node (lf 11142328842871013425166) (lf 9150404801462079504412) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12618104422856248672278) (lf 12819005460) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315284712) (lf 8560027917512914272268) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 87971199090824) (lf 107213658619944) (lf 127556503011396) (lf 87971199090824)) (node (lf 8120639513) (lf 954855485617061928) (lf 8120639513) (lf 8120639513)) (node (lf 843877) (lf 129757338239024) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 93468420816916) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 102265520717882) (lf 1826959) (lf 1826959)) (node (lf 55531042086981) (lf 9150404811357684154414) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 990900782491205702) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 11006312484) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 7305793448880598712356) (lf 90117)) (node (lf 270361) (lf 954865386523361338) (lf 270361) (lf 270361)) (node (lf 97926681115943859833552900) (lf 95662612480046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757368004680) (lf 1004418179181199434) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9740061028098481635332) (lf 3440975) (lf 108863060230186) (lf 9740061028098481635332)) (node (lf 57728185999397) (lf 83567984345112) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920488879339913230) (lf 860264503768612872) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7718199347) (lf 765686707202113544) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 3506557) (lf 12616958008) (lf 10134659219)) (node (lf 1071961176664260750) (lf 85767007830044) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999917328870719638) (lf 105014366699556) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 765688905688498188) (lf 2056315) (lf 2056315))) (node (node (lf 6107127827) (lf 107213658783784) (lf 9003074065242245660740) (lf 6107127827)) (node (lf 33539064487963) (lf 837765192095219756) (lf 33539064487963) (lf 33539064487963)) (node (lf 942183) (lf 882810542271004722) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 909808493555744788) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1204363) (lf 3506479) (lf 129753378816036) (lf 1204363)) (node (lf 10773348923201055662114) (lf 136352529055816) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 56630687883271) (lf 981880382721572910) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960523) (lf 14967079004) (lf 7449960523) (lf 7449960523))) (node (node (lf 2885804043) (lf 3490139) (lf 129749620293680) (lf 2885804043)) (node (lf 1400875) (lf 9150368770466037219352) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 909832137216704520) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936101522781798484) (lf 882780298319167496) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86321931657363) (lf 107212584615960) (lf 990907372917112888) (lf 86321931657363)) (node (lf 16308986035) (lf 963856088607408156) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029609626) (lf 1044940127917113380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 9395634188) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143888187405) (lf 116559171977260) (lf 9003074068540780544074) (lf 18143888187405)) (node (lf 9224227824150620029082) (lf 100062001020972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 122608700391480) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 8707709960891962720276) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 103365233573926) (lf 9463472261)) (node (lf 88859811120685952419553314) (lf 981901280086278228) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663051) (lf 1135009369000869946) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 630578718380752904) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217805837) (lf 3178857) (lf 1062958370958917680) (lf 42334217805837)) (node (lf 1053937981793255562) (lf 9150539907251877609496) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327135158293) (lf 105012756152332) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 111059801817096) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 878294296783290396) (lf 7453376421863937851452) (lf 5838675991)) (node (lf 134153036513428) (lf 6862972514117985091624) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725987057741) (lf 891817740988891178) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792886373586534460) (lf 103363488743436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730837) (lf 878301994572759086) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980091067) (lf 6443040812) (lf 16980091067) (lf 16980091067)) (node (lf 15906709733) (lf 1004410481660166204) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 747687701855387684) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 6936777505910978658346) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 6715317487938654404632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 1117009263874179148) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 6125057697579801018376) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 3309941) (lf 7231970451485188653106) (lf 11745222795)) (node (lf 33538393350157) (lf 981870486713892892) (lf 33538393350157) (lf 33538393350157)) (node (lf 134705007206549) (lf 860277698713649172) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577650871) (lf 8707529812508821061644) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330320810210796666888) (lf 1116999920441557020) (lf 8707854098070271393852) (lf 10330320810210796666888)) (node (lf 1107989974220161174) (lf 92364077596712) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138553297895580) (lf 107764957872176) (lf 138553297895580) (lf 138553297895580)) (node (lf 1007735) (lf 120955675049996) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 1135014320159031342) (lf 1319055) (lf 1319055)) (node (lf 1597507) (lf 1135023662652096556) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 1004418178778546244) (lf 7986798631) (lf 7986798631)) (node (lf 3244315) (lf 891802890870849572) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155655) (lf 3211559) (lf 8560172045895129923620) (lf 155655)) (node (lf 1319069) (lf 981891933633462330) (lf 1319069) (lf 1319069)) (node (lf 125357547602052) (lf 95663954657326) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196222757367775272) (lf 1062960575552520266) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9740205152083657170948) (lf 3227987) (lf 8707908131370195288106) (lf 9740205152083657170948)) (node (lf 57727649128457) (lf 981868287690637336) (lf 57727649128457) (lf 57727649128457)) (node (lf 47834460741651) (lf 860277697908342792) (lf 47834460741651) (lf 47834460741651)) (node (lf 16443662515) (lf 93467615510536) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 3408255) (lf 909834881834975288) (lf 12013723795)) (node (lf 3288703017) (lf 1134992876326420508) (lf 3288703017) (lf 3288703017)) (node (lf 1794139) (lf 860290893927120932) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 7305676342096147333132) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 95668450738220) (lf 127556637229126) (lf 10537361547)) (node (lf 11585104750433446281242) (lf 963865983540641836) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 106994141370981130044981282) (lf 1004418177570586674) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 97866467393556) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 93469628776486) (lf 7158066364012550996100)) (node (lf 11342749829) (lf 117660831105100) (lf 11342749829) (lf 11342749829)) (node (lf 126458200121538) (lf 9298276001523035996206) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906726091) (lf 15839518828) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 3408225) (lf 909830483788398640) (lf 10403029131)) (node (lf 32438613270539) (lf 819738700165857304) (lf 32438613270539) (lf 32438613270539)) (node (lf 133605361344659) (lf 14966390792) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664576213) (lf 1062924286098341896) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86321931657349) (lf 878304192119652376) (lf 15838576696) (lf 86321931657349)) (node (lf 12685041829) (lf 819747494782402600) (lf 12685041829) (lf 12685041829)) (node (lf 53332555817037) (lf 12819152934) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732084845) (lf 7453286323483111211020) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569869) (lf 119857706909740) (lf 134154512400466) (lf 51131384569869)) (node (lf 4094124077) (lf 102259682132012) (lf 4094124077) (lf 4094124077)) (node (lf 8929278100447367282850) (lf 115461539381304) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 108861583835156) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3277117) (lf 115459861659686) (lf 10000375941)) (node (lf 96218610196615) (lf 981902379597906006) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979623499) (lf 116553870311496) (lf 58829979623499) (lf 58829979623499)) (node (lf 110016824868412175078228012) (lf 76974940848136) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81000834017453136196747268) (lf 3309929) (lf 1044946171204288560) (lf 81000834017453136196747268)) (node (lf 33538393350187) (lf 6420223628153316507676) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135043605) (lf 891817738975625228) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896983) (lf 129751499767816) (lf 7986896983) (lf 7986896983))) (node (node (lf 10268893319) (lf 878297595318222876) (lf 111063291478076) (lf 10268893319)) (node (lf 1499191) (lf 7822203205952626606120) (lf 1499191) (lf 1499191)) (node (lf 51132995575837) (lf 12819185706) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224653533) (lf 107761535320076) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615939732) (lf 95668450983982) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 116553870311468) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 945860937725395004) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 765702099828031524) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 11408965674) (lf 11208302727)) (node (lf 22542605918217) (lf 9297861658262689251352) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 1117012562409111628) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248919785) (lf 7231862342004387381256) (lf 17248919785) (lf 17248919785))) (node (node (lf 1171593) (lf 3408249) (lf 108863597101106) (lf 1171593)) (node (lf 59927477723173) (lf 6862972507520915324956) (lf 59927477723173) (lf 59927477723173)) (node (lf 1098999269653364884) (lf 105013293023252) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872528070710259515448) (lf 738667308461096972) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 84122774184073) (lf 92363473387560) (lf 7748542345840383574084) (lf 84122774184073)) (node (lf 3825655833) (lf 1116985074618269736) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 115461539381296) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 8707854071681992327180) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 954870335600754742) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 119853210615852) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1044942878508122180) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 1044925280483147812) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 8560181053094384680996) (lf 1138821)) (node (lf 352291) (lf 1135014320964337722) (lf 352291) (lf 352291)) (node (lf 47834058006599) (lf 981880382318805038) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016101) (lf 14094426194) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268778629) (lf 3424597) (lf 11945787440) (lf 10268778629)) (node (lf 128104447402121) (lf 6715398552731947221016) (lf 128104447402121) (lf 128104447402121)) (node (lf 63228026216531) (lf 860285394489851912) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 74770549178376) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 3539327) (lf 1044942872669356088) (lf 14161436819)) (node (lf 11289668611578869858322) (lf 981870486714155036) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104576584825608357357961242) (lf 891817740586237988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114248065300118170422165562) (lf 8560054939110678544396) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 14698111123) (lf 102265520603180) (lf 8117513259410799607882) (lf 14698111123)) (node (lf 103916399583387) (lf 1135002771930857516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876163) (lf 1004423675128807474) (lf 1876163) (lf 1876163)) (node (lf 1056889) (lf 9932570644) (lf 1056889) (lf 1056889)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 11140464678) (lf 2483101701)) (node (lf 30239724216359) (lf 138551552344140) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 981884780365316150) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 1099000919389798492) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476885643) (lf 3514795) (lf 1098981670956531760) (lf 11476885643)) (node (lf 90068884532267570048622626) (lf 83567984574488) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8929206032956583854226) (lf 1098983321566609416) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028053) (lf 103363220307976) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295441557) (lf 107212584894488) (lf 1099008059235991608) (lf 14295441557)) (node (lf 16443138213) (lf 92364211585064) (lf 16443138213) (lf 16443138213)) (node (lf 68725718605909) (lf 122606955397162) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 909804095509299212) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280076) (lf 6442999852) (lf 129757136912476) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 102261024309292) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258181) (lf 1826872) (lf 7047258181) (lf 7047258181)) (node (lf 3416479) (lf 8707773011286746021908) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 846770192460939306) (lf 13221666949)) (node (lf 127004935774343) (lf 119859854442586) (lf 127004935774343) (lf 127004935774343)) (node (lf 99740291233316286277107722) (lf 138546787221576) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554371817700) (lf 6272559592575707807752) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 85771370446980) (lf 3244397) (lf 14764703792) (lf 85771370446980)) (node (lf 24741897609229) (lf 783712100156801052) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330785989) (lf 12818939916) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130803) (lf 6272559594774731063308) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 107212853280796) (lf 9002920938456868274236) (lf 14429642899)) (node (lf 11437512781245968695334) (lf 9297942731852075089960) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 121510733455517) (lf 1098983323848310826) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664395965) (lf 108861046964236) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270363) (lf 963877534318641198) (lf 270363) (lf 270363)) (node (lf 8657543217) (lf 136347495530540) (lf 8657543217) (lf 8657543217)) (node (lf 16443547813) (lf 1004423675799896124) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 7305676355290286866468) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 7305757423382114566186) (lf 11208417415)) (node (lf 57727649128487) (lf 756688305114120216) (lf 57727649128487) (lf 57727649128487)) (node (lf 59929625468941) (lf 1135043453861691468) (lf 59929625468941) (lf 59929625468941)) (node (lf 140753462198504) (lf 8117306057544056471560) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1319049) (lf 3539321) (lf 9002920932959310135346) (lf 1319049)) (node (lf 26941189349415) (lf 9297942725255005323292) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 891817739512496148) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 7453223273088327909388) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87971199107220) (lf 878301994170105896) (lf 9002920942854914785348) (lf 87971199107220)) (node (lf 66524279136281) (lf 92365419806760) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585337444088922204) (lf 120959097602096) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105535) (lf 8117306064141126238228) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 1116999922186387510) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 1135043453861691436) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 945864786217418822) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 97867541135396) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 8707773020082839044132) (lf 1138823)) (node (lf 1400995) (lf 116561319460936) (lf 1400995) (lf 1400995)) (node (lf 47833655336967) (lf 1116988373153202222) (lf 47833655336967) (lf 47833655336967)) (node (lf 1117020816129425576) (lf 1062972121699680338) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 756688309476966532) (lf 3490135) (lf 115454224302128) (lf 756688309476966532)) (node (lf 1044928033423917192) (lf 7822203197156533583896) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102158438020456222074355730) (lf 1004406080123928584) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867123) (lf 1062924286098276360) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 46731190542357) (lf 878287699444989976) (lf 1062958370958917688) (lf 46731190542357)) (node (lf 12550856883) (lf 954848889352650780) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 12819136548) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 846753699786522636) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 10939367468) (lf 127556905664586) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 100060793061420) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 1099000916571226162) (lf 1892547) (lf 1892547)) (node (lf 2105593) (lf 7231970434992514236436) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 846767993437749286) (lf 4630618117)) (node (lf 56628540203047) (lf 13087014990) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 102259682246714) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 5460866824533992112136) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3228003) (lf 1044942872669356080) (lf 1155085)) (node (lf 129205167055019) (lf 981868287690899480) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045651) (lf 1004392886252634124) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664461525) (lf 8707745983091911983112) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 981891931351760920) (lf 8117450201319434911804) (lf 1237015)) (node (lf 16443220117) (lf 92365419544616) (lf 16443220117) (lf 16443220117)) (node (lf 68725718605853) (lf 860290894329774122) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 1098955282677432332) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103914386186381) (lf 136347495456812) (lf 134156257230956) (lf 103914386186381)) (node (lf 8389107741) (lf 5235081260) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 129755190755384) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 127553281785876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 11408900138) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 138551552344160) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119860392116362) (lf 138546787385416) (lf 119860392116362) (lf 119860392116362)) (node (lf 1958123) (lf 7453151213295266594824) (lf 1958123) (lf 1958123))) (node (node (lf 5301985295) (lf 3482023) (lf 1062970465587003440) (lf 5301985295)) (node (lf 59926403964941) (lf 85767007600668) (lf 59926403964941) (lf 59926403964941)) (node (lf 117112149942421) (lf 1044940126306500620) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 6936642381429482881036) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026202252887867526) (lf 954870333855924252) (lf 127555966140476) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 9297978760649094119464) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510666338460) (lf 14965735472) (lf 121510666338460) (lf 121510666338460)) (node (lf 9445872513900345000124) (lf 8117477196528920117260) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 221199) (lf 107214061436974) (lf 221199) (lf 221199)) (node (lf 1441222253529727024) (lf 138546787237932) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 7449944167) (lf 1099000917242314812) (lf 7449944167) (lf 7449944167)) (node (lf 3408153) (lf 9002776810074652622884) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3391821) (lf 8707709972986590625834) (lf 1122313)) (node (lf 31339370061861) (lf 783709901133545496) (lf 31339370061861) (lf 31339370061861)) (node (lf 12249124504285601103884) (lf 1117012562409160794) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7852679219) (lf 747672308692598792) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 3375485) (lf 127555295051826) (lf 3422724115)) (node (lf 11142328842320922066958) (lf 9297978754052024352796) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12618104422856248573974) (lf 14966489108) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754200477940) (lf 8707601870102859120652) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1269787) (lf 107213658636328) (lf 129755526299716) (lf 1269787)) (node (lf 66524279021593) (lf 1116985074618466344) (lf 66524279021593) (lf 66524279021593)) (node (lf 876645) (lf 134153237332016) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 8117333085738890510356) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 107214866546746) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 46734412128261) (lf 7822257252446690033710) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908841) (lf 1004423676470984774) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 1044925280483213348) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 7453367401470543560740) (lf 155653)) (node (lf 6509830169) (lf 954870335869190202) (lf 6509830169) (lf 6509830169)) (node (lf 125908377182341) (lf 95662746697774) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196222757368004648) (lf 13557555274) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9740205143286557491204) (lf 3457359) (lf 8707755008982864412714) (lf 9740205143286557491204)) (node (lf 57727112224777) (lf 83568118562840) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 860268901815189512) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 6936741458422261956616) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 3539325) (lf 1044938474622779448) (lf 10403094675)) (node (lf 1071961176664227982) (lf 954848888547246108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 122606552743972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615731) (lf 765688906225369100) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107389979) (lf 1116999921246863400) (lf 111063962566726) (lf 6107389979)) (node (lf 67624059232307) (lf 95662343831596) (lf 67624059232307) (lf 67624059232307)) (node (lf 942187) (lf 1004410480989077554) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 9932505108) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335435) (lf 3211569) (lf 134151425392676) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 138551552344136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 9150566940944269787182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 15570821224) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033385995) (lf 3539291) (lf 134148203675696) (lf 5033385995)) (node (lf 32438747504683) (lf 9297942723055982067736) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410819158163) (lf 945860934235734024) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936103172250566740) (lf 9127264264) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268876947) (lf 783715955561054232) (lf 1098993765584617528) (lf 10268876947)) (node (lf 102816619585683) (lf 981870487116922908) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 1098983323445657636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 990868890009862156) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 116561319460908) (lf 120960372670546) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 1116992771199516716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 108864469516344) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 7453367392674450538516) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 8707709970787567370278) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 116561319559252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 9150539925943575281722) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788191944845590572) (lf 6936606350433440595976) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652997285959254020) (lf 3211625) (lf 945866977925742640) (lf 9887652997285959254020)) (node (lf 1053944578863022218) (lf 1116976278525444120) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045637) (lf 860290892316508172) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 115457848393736) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838659591) (lf 89620667007004) (lf 108864268189756) (lf 5838659591)) (node (lf 134152365310100) (lf 783718698971414568) (lf 134152365310100) (lf 134152365310100)) (node (lf 53332555702301) (lf 1004413778987139114) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067245805) (lf 8560136003903971360780) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121508719730829) (lf 837765199141748782) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 136347495497772) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 891817742196850748) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 6936723459416915230756) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79187223900077411688054791) (lf 3293509) (lf 846770192461004842) (lf 79187223900077411688054791)) (node (lf 1384489) (lf 702645109854011416) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 1135023662652096588) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960233) (lf 6272631650169745866760) (lf 16040960233) (lf 16040960233))) (node (node (lf 11745222791) (lf 3342709) (lf 103366038880306) (lf 11745222791)) (node (lf 59927477755949) (lf 85768349777948) (lf 59927477755949) (lf 59927477755949)) (node (lf 134704470204565) (lf 860280997248581652) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150697582724241866934) (lf 9002677717688710758412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598996) (lf 1135014318951071772) (lf 8707908141265799938108) (lf 10330428900450345598996)) (node (lf 1107989974220062870) (lf 92364211814440) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 122608700391472) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 127552744914956) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 107214598111286) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 117654187327532) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 13154902084) (lf 6912794663) (lf 6912794663)) (node (lf 3277083) (lf 909817289648767012) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 8707745998485074772004) (lf 155659)) (node (lf 1319065) (lf 102265520914490) (lf 1319065) (lf 1319065)) (node (lf 1026937276495052932) (lf 1116988373153153070) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196222757233557544) (lf 1062972121162809418) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10268778631) (lf 3277139) (lf 97860293378096) (lf 10268778631)) (node (lf 57728185999369) (lf 83569326522392) (lf 57728185999369) (lf 57728185999369)) (node (lf 63228026200147) (lf 860280996443275272) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880275) (lf 8117333079141820743688) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 3441023) (lf 945863679390810168) (lf 14161207443)) (node (lf 1369121227842879528) (lf 85767142080540) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 51133398278219) (lf 1004406082002976804) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332443) (lf 7453250294686092181516) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550643867) (lf 107214061027372) (lf 129755660517446) (lf 12550643867)) (node (lf 11585104750433446215706) (lf 981880382318559276) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1892581) (lf 12819251250) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 846758097833099284) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1089541) (lf 3195187) (lf 91263223595046) (lf 1089541)) (node (lf 15369314469) (lf 119859854393420) (lf 15369314469) (lf 15369314469)) (node (lf 117661100425350) (lf 7822257256844736544822) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906726059) (lf 16376127604) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3440993) (lf 12616958000) (lf 11476770955)) (node (lf 58827831877675) (lf 8043600154838469885976) (lf 58827831877675) (lf 58827831877675)) (node (lf 8929206034056162730178) (lf 990896930509520904) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980549875) (lf 7231970428395444469768) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537345173) (lf 107212584845336) (lf 16375513144) (lf 10537345173)) (node (lf 12685041813) (lf 837761893560320040) (lf 12685041813) (lf 12685041813)) (node (lf 68725987057755) (lf 14966636582) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084797) (lf 846753699786588172) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85835946946058649289785356) (lf 119859854393388) (lf 8707854110164899299410) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 102259816349740) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 122609640030264) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 7748542319452104507412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3309885) (lf 127554489745446) (lf 11074117765)) (node (lf 127005338443943) (lf 117660831187030) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033081278475) (lf 119852807848008) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788191944442740780) (lf 8117197971152999383048) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 9887797121271134789636) (lf 3342697) (lf 1062960569982206000) (lf 9887797121271134789636)) (node (lf 26941055131661) (lf 756690504137375772) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544200348022960848916) (lf 909832137485139980) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986896951) (lf 134149546344456) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282175639) (lf 878301993364799516) (lf 8117477222917199183932) (lf 12282175639)) (node (lf 31339772796967) (lf 7895990182247599030312) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 14966669354) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653501) (lf 8117450174931155845132) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414157133615939724) (lf 95668451000366) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564855) (lf 117653516156972) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 1004418178241675324) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 765702100364902436) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3424585) (lf 990885382684344362) (lf 13355786375)) (node (lf 57727112241189) (lf 756688303235072024) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625468997) (lf 1135026961187029068) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941737) (lf 7305649318299359805448) (lf 1941737) (lf 1941737))) (node (node (lf 10805682313) (lf 3424633) (lf 111062620389426) (lf 10805682313)) (node (lf 59926403915789) (lf 783712102170083356) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098995421161226388) (lf 860290892853379092) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872496543863466164280) (lf 6936714439023520940044) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88520954912905) (lf 107213658357800) (lf 111063828348996) (lf 88520954912905)) (node (lf 8120639543) (lf 1134999473396187176) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 122609640030256) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 8707908114877520871436) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 963877534855512118) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 1117012562409111596) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1062972120760156228) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 1062939679261065252) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 8707755005684329529380) (lf 1204357)) (node (lf 417827) (lf 10939367496) (lf 417827) (lf 417827)) (node (lf 56630151028807) (lf 95663954690094) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638241449) (lf 14966997074) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342520453) (lf 3359063) (lf 103358120001584) (lf 11342520453)) (node (lf 128104447385737) (lf 783709902878392344) (lf 128104447385737) (lf 128104447385737)) (node (lf 50033618214931) (lf 1004400582565707784) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 846751500763267080) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 107212584542232) (lf 1062957271447273528) (lf 7748434236364146507923)) (node (lf 11289920815357227327522) (lf 85768350040092) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 104576584825608357357895706) (lf 1004413778584485924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 8707628891700623392780) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 107214866432044) (lf 8707809069770579001418) (lf 12550627467)) (node (lf 138001394393259) (lf 837769590141796396) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876131) (lf 1044940128856637490) (lf 1876131) (lf 1876131)) (node (lf 1056865) (lf 990873288056438804) (lf 1056865) (lf 1056865)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 1062940778772693030) (lf 4630585349)) (node (lf 30239321546759) (lf 116561319460942) (lf 30239321546759) (lf 30239321546759)) (node (lf 57729259987013) (lf 100062001201206) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 1062977068226936936) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624369291) (lf 3539297) (lf 909834881834975280) (lf 13624369291)) (node (lf 90068884478223274941366282) (lf 954846689523990552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206034056095482002) (lf 1099000913752653832) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 8560136001704948105224) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312389) (lf 954870333587488792) (lf 7305793462074738245692) (lf 10537312389)) (node (lf 16443138197) (lf 954855485616783400) (lf 16443138197) (lf 16443138197)) (node (lf 51133398294557) (lf 860285396771553322) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366077) (lf 9395699724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663780156267462668) (lf 13087014956) (lf 134155183489116) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 1116994970222805036) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 120959097602104) (lf 7047258149) (lf 7047258149)) (node (lf 3383707) (lf 9002920916466635718676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 882798990016774186) (lf 13221798021)) (node (lf 100617059360903) (lf 1117012567442522202) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 1135023662652096584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 6567707497755597504520) (lf 1957999) (lf 1957999))) (node (node (lf 5301723147) (lf 3309933) (lf 15570108464) (lf 5301723147)) (node (lf 59926403964965) (lf 819740897712635932) (lf 59926403964965) (lf 59926403964965)) (node (lf 134705007206611) (lf 14966423564) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130791) (lf 666609713886167052) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 89620667269148) (lf 115461338054716) (lf 12282159239)) (node (lf 11437512781245968695318) (lf 819747495990444072) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 139103053766813) (lf 1099000916034355242) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104127525053) (lf 8707754992490189996044) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 270359) (lf 981880387217866798) (lf 270359) (lf 270359)) (node (lf 3825606689) (lf 138546787221548) (lf 3825606689) (lf 3825606689)) (node (lf 15369543845) (lf 1044940129527726140) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 93469494558756) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 7453331375972059414570) (lf 13355901063)) (node (lf 31338833174537) (lf 756688305382555672) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285601153092) (lf 981901273442500692) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1990771) (lf 8560027915313891016712) (lf 1990771) (lf 1990771))) (node (node (lf 87970460827784) (lf 3187075) (lf 115460666966066) (lf 87970460827784)) (node (lf 25841409253391) (lf 6863008536317934354460) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248672326) (lf 909832138022010900) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303956283625) (lf 90169349013516) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84122707067016) (lf 92369916067880) (lf 115461874925636) (lf 84122707067016)) (node (lf 3825541145) (lf 1116985074618302504) (lf 3825541145) (lf 3825541145)) (node (lf 12987084341976450695200) (lf 127556167467056) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 91269397528596) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 1135007172595253302) (lf 1826967) (lf 1826967)) (node (lf 1613893) (lf 819750794793762862) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 13289119814) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 891802890870915108) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 115459727441956) (lf 1204359)) (node (lf 1466531) (lf 117660831105096) (lf 1466531) (lf 1466531)) (node (lf 56629748359175) (lf 954858784957300782) (lf 56629748359175) (lf 56629748359175)) (node (lf 1925227) (lf 1098993770618060882) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3359067) (lf 458800) (lf 1138699)) (node (lf 1044928033423917192) (lf 7895990173451506008088) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 120410953392339) (lf 882810539452432392) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867109) (lf 7453286321284087955464) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182728842672787832836) (lf 878294296514854936) (lf 13556596792) (lf 10182728842672787832836)) (node (lf 12282388627) (lf 9150539909450900865052) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675210) (lf 14966620196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 882782497342357516) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 13086851116) (lf 129755928952906) (lf 1286173)) (node (lf 138001260044443) (lf 954863182198259756) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892515) (lf 105015977410616) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 7453331363877431509012) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 882796790993584166) (lf 2483200005)) (node (lf 56628003266567) (lf 136352529055822) (lf 56628003266567) (lf 56628003266567)) (node (lf 1477220814650114056) (lf 1135009369000837178) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 68726792478797) (lf 6051162634893771505672) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 24740957888523) (lf 3260771) (lf 1062957271447273520) (lf 24740957888523)) (node (lf 129205167022219) (lf 83569326784536) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132995624981) (lf 860280996711710732) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549861) (lf 7453376393276635529224) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910035) (lf 107212585041944) (lf 8560172059089269456956) (lf 1677910035)) (node (lf 16443023509) (lf 1116985074618040360) (lf 16443023509) (lf 16443023509)) (node (lf 53332555767885) (lf 1004406082405629994) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852675792889672658288700) (lf 7231970430594467725324) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230797) (lf 136352529055788) (lf 9003074078436385194076) (lf 121506572230797)) (node (lf 68723570745373) (lf 116553870278700) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 134153237332024) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 129752305074196) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 990885382684278826) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 1135043458626453624) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128656485138570) (lf 6443089996) (lf 128656485138570) (lf 128656485138570)) (node (lf 1958119) (lf 81372987424776) (lf 1958119) (lf 1958119))) (node (node (lf 1171595) (lf 3178869) (lf 1098999263142838320) (lf 1171595)) (node (lf 33538393350181) (lf 85767141818396) (lf 33538393350181) (lf 33538393350181)) (node (lf 134704470319253) (lf 1062954524816015372) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 7305577262904345001996) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 963877533110681628) (lf 129754989428796) (lf 1253401)) (node (lf 135801968320663) (lf 837761894499958824) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135028616763703452) (lf 105015977410608) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513899808129212) (lf 8707773006888699510796) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960966120767406094) (lf 1116988376039227438) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1441222253529727008) (lf 963886874261880876) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7047274567) (lf 891820491177246788) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 90163711967268) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852209159) (lf 3457357) (lf 9002857878166480322602) (lf 40133852209159)) (node (lf 26940786647049) (lf 819738698689380376) (lf 26940786647049) (lf 26940786647049)) (node (lf 43435743043599) (lf 9298276025712291807322) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896979) (lf 91268592222216) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570207763) (lf 3391869) (lf 134152364916786) (lf 5570207763)) (node (lf 96218744414351) (lf 837755297430192156) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 990896931314827284) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905708437736) (lf 9002749775282748817420) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1946378259) (lf 954870334661230632) (lf 134153572876356) (lf 1946378259)) (node (lf 11511308765289750265880) (lf 1134999473396383784) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 942181) (lf 134155384815664) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 81367618945044) (lf 2023663) (lf 2023663))) (node (node (lf 2214830105) (lf 102265520750650) (lf 2214830105) (lf 2214830105)) (node (lf 97926681115943860034904130) (lf 837765194645454894) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 66527500755017) (lf 1044943978019749958) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178789) (lf 1062939679261130788) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 107763145932836) (lf 286725)) (node (lf 794657) (lf 963877535123947578) (lf 794657) (lf 794657)) (node (lf 125358554259650) (lf 954858784151896110) (lf 125358554259650) (lf 125358554259650)) (node (lf 13282128667113555558440) (lf 14966931530) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9740205152082650513412) (lf 3490127) (lf 127554758180906) (lf 9740205152082650513412)) (node (lf 31339370061833) (lf 954846689523761176) (lf 31339370061833) (lf 31339370061833)) (node (lf 50033618231379) (lf 666607518017028104) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 7231889363602151653384) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 3359103) (lf 1062952873400696888) (lf 12013707411)) (node (lf 3288719405) (lf 981870486714122268) (lf 3288719405) (lf 3288719405)) (node (lf 1108007568553853078) (lf 1004400584444756004) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615723) (lf 6936741460621285212172) (lf 8389615723) (lf 8389615723))) (node (node (lf 85232590957988797898440714) (lf 1134999476013858856) (lf 115462009143366) (lf 85232590957988797898440714)) (node (lf 32439015923739) (lf 95662612267052) (lf 32439015923739) (lf 32439015923739)) (node (lf 942147) (lf 891817741525762098) (lf 942147) (lf 942147)) (node (lf 9445859000902036996286) (lf 990873288056373268) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3244337) (lf 8707908128071660404772) (lf 1597579)) (node (lf 10773348921001831055364) (lf 13086867532) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217821732469624815622) (lf 1116988373153349678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 15571083368) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3318163) (lf 882808885621522480) (lf 5033517067)) (node (lf 25841543503883) (lf 6863008534118911098904) (lf 25841543503883) (lf 25841543503883)) (node (lf 133604958691475) (lf 1004418174752014344) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028083) (lf 990866690986672136) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312403) (lf 878297595049787416) (lf 14764703800) (lf 10537312403)) (node (lf 133603213631667) (lf 9298140883638609985564) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810525) (lf 1099000915631702052) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 1044912086343614476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237020685) (lf 117658683621420) (lf 127557442535506) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 1135007169977434156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 111063492804664) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 107762072190996) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 107763280150566) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 1117009268907638868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829174317131) (lf 9298276008120105762874) (lf 58829174317131) (lf 58829174317131)) (node (lf 13429720636300764741676) (lf 7305541231908302716936) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9887797121270128132100) (lf 3228009) (lf 13556596784) (lf 9887797121270128132100)) (node (lf 8633913991695749628042) (lf 9298275989428408090648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 882810539720867852) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 120955406614536) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 107212853051420) (lf 8707755018878469062716) (lf 5838921751)) (node (lf 1098981675118133396) (lf 783718699239850024) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 68725987057693) (lf 945860936517435434) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 8707709956493916209164) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6936696433977169445004) (lf 878304193596047406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091037) (lf 138546787188780) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 1004411581171810364) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 91270471270436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 882798990016839722) (lf 9597689991)) (node (lf 26940786663461) (lf 702645111196188696) (lf 26940786663461) (lf 26940786663461)) (node (lf 59929625469003) (lf 117654187327564) (lf 59929625469003) (lf 59929625469003)) (node (lf 1958125) (lf 738665108900970504) (lf 1958125) (lf 1958125))) (node (node (lf 9597722761) (lf 3252619) (lf 107764085456946) (lf 9597722761)) (node (lf 59926672416781) (lf 1116978477548273692) (lf 59926672416781) (lf 59926672416781)) (node (lf 1098999269653364932) (lf 105013292957716) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 6272631652368769122316) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345598984) (lf 92361929850915) (lf 108864805060676) (lf 10330428900450345598984)) (node (lf 9076653868811560468630) (lf 981877083783888936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 108864469516336) (lf 794719) (lf 794719)) (node (lf 974959) (lf 129751768203276) (lf 974959) (lf 974959))) (node (node (lf 1826977) (lf 107214598144054) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 1117010363385823276) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 14966882372) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 11006246948) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 7453376408669798318116) (lf 77978150488493595035746308)) (node (lf 303139) (lf 107214866743354) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 1135002771931070510) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712016103) (lf 1098989372571549770) (lf 16712016103) (lf 16712016103))) (node (node (lf 11342520455) (lf 3293523) (lf 846774590507466800) (lf 11342520455)) (node (lf 92919941079177) (lf 1116976278525018136) (lf 92919941079177) (lf 92919941079177)) (node (lf 50033483997203) (lf 105012487651336) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880243) (lf 8560054936911655288840) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 3473791) (lf 13153894456) (lf 12013756563)) (node (lf 1466419) (lf 954848888547278876) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 882810541331480612) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255266907) (lf 93467883945996) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698127515) (lf 100066497314860) (lf 134153707094086) (lf 14698127515)) (node (lf 103916399648939) (lf 95663954444332) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 14966734898) (lf 1925349) (lf 1925349)) (node (lf 1056893) (lf 882786895388934164) (lf 1056893) (lf 1056893)))) (node (node (node (lf 872488965) (lf 3227955) (lf 846767993437683750) (lf 872488965)) (node (lf 1026913085091496068) (lf 13087014988) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 126457193447558) (lf 9297996782744185028662) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943819) (lf 16376389748) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3473761) (lf 1044938474622779440) (lf 13624254603)) (node (lf 32438747488267) (lf 9150404799263056248856) (lf 32438747488267) (lf 32438747488267)) (node (lf 8043744303020015894674) (lf 1044940126038065160) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662549) (lf 7305757404690416893960) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525703317) (lf 89620398833688) (lf 1098999263142838328) (lf 117108525703317)) (node (lf 16443220147) (lf 92363808931880) (lf 16443220147) (lf 16443220147)) (node (lf 53332555816989) (lf 1004423674323501094) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019261) (lf 882782497342423052) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127537679366701088780) (lf 6442811427) (lf 9003002015344788996178) (lf 85837127537679366701088780)) (node (lf 8389107771) (lf 954865381221548076) (lf 8389107771) (lf 8389107771)) (node (lf 7315726437) (lf 1564728) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 111060607123476) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 134151559610406) (lf 13221601413)) (node (lf 100616656707719) (lf 1117010368419266646) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829979607051) (lf 6443073608) (lf 58829979607051) (lf 58829979607051)) (node (lf 16980484331) (lf 8707493781512778776584) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246859) (lf 3178861) (lf 1098989367538040880) (lf 10537246859)) (node (lf 59926672416811) (lf 756690504405811228) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544308438262509879316) (lf 1004413776973873164) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986798679) (lf 8707908112678497615880) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429659287) (lf 837759151358033948) (lf 8560199080687033729084) (lf 14429659287)) (node (lf 30239992635415) (lf 783718700582027304) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718491165) (lf 1004423674591936554) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104664527069) (lf 8707745985290935238668) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414155484147122316) (lf 107214061289518) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 119852807847980) (lf 1564847) (lf 1564847)) (node (lf 15906676901) (lf 12819333180) (lf 15906676901) (lf 15906676901)) (node (lf 3178773) (lf 6936741473815424745508) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 1062942977796014122) (lf 11208351879)) (node (lf 31339370061863) (lf 6420223625954293252120) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132458639373) (lf 136347495694412) (lf 51132458639373) (lf 51132458639373)) (node (lf 2105581) (lf 7453223270889304653832) (lf 2105581) (lf 2105581))) (node (node (lf 1155209) (lf 3449251) (lf 8117477217419641045042) (lf 1155209)) (node (lf 59927477723149) (lf 783712103512260636) (lf 59927477723149) (lf 59927477723149)) (node (lf 9003002017000365523092) (lf 882810540257738772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259417144) (lf 7231862344203410636812) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 720660063086346376) (lf 783718705078321192) (lf 8117477227315245695044) (lf 720660063086346376)) (node (lf 31339772715033) (lf 92364211847208) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827035) (lf 1564720) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 9003074034455920082956) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 981891933365026870) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 136347495694380) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1098986074036666436) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 1098968476816900132) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 111061680865316) (lf 1335429)) (node (lf 1351843) (lf 13086851144) (lf 1351843) (lf 1351843)) (node (lf 43435608825863) (lf 1116988373153185838) (lf 43435608825863) (lf 43435608825863)) (node (lf 136904835899561) (lf 1004423677276291154) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 92919001325701) (lf 3408215) (lf 107756703383600) (lf 92919001325701)) (node (lf 92919873962120) (lf 783709903146827800) (lf 92919873962120) (lf 92919873962120)) (node (lf 102158438002440724053245970) (lf 105012487716872) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 9127198728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 107214597963811) (lf 1098986069003108408) (lf 1220629)) (node (lf 11289920813158002606098) (lf 1116978477548535836) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825607806998102042) (lf 945860936114782244) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599019) (lf 9002776796880513089548) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 10939334700) (lf 9002956974950468698186) (lf 14698111115)) (node (lf 102816351084699) (lf 100060390408236) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 1062954527366152242) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 1062930883168108564) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 6936777503711955402790) (lf 1409392645)) (node (lf 56628540153895) (lf 117660831105102) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 1116992771199696950) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 1099005865245966440) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3162467) (lf 13153894448) (lf 13624500363)) (node (lf 90068884532266470469812234) (lf 83569326751768) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1744981) (lf 860268902083624972) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 8707709954294892953608) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295474325) (lf 963859940656201752) (lf 7453367414664683094076) (lf 14295474325)) (node (lf 12684927125) (lf 963862685005742120) (lf 12684927125) (lf 12684927125)) (node (lf 68725718605901) (lf 1004400584847409194) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329235005) (lf 1044912086343680012) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736230924) (lf 136347495268387) (lf 129757942218856) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 1135009369000722476) (lf 4094009373) (lf 4094009373)) (node (lf 7852630117) (lf 122610311200824) (lf 7852630117) (lf 7852630117)) (node (lf 3408135) (lf 115458653700116) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1105927) (lf 3506497) (lf 891806189405732906) (lf 1105927)) (node (lf 127005875364007) (lf 1135026965952036954) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768011) (lf 119853210615880) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449927727) (lf 666607515399782408) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154239495) (lf 3342701) (lf 15838576688) (lf 3154239495)) (node (lf 33538124898317) (lf 837755296490553372) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510330785941) (lf 990896930777956364) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130775) (lf 6567707499954620760076) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 107212853313564) (lf 8560235109484052758588) (lf 14429642887)) (node (lf 11437512781245968597014) (lf 819747497601056808) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 139103053717661) (lf 105015306240048) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131228) (lf 7748542315054057996300) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270351) (lf 981891932828155950) (lf 270351) (lf 270351)) (node (lf 8657510449) (lf 6443089964) (lf 8657510449) (lf 8657510449)) (node (lf 9003074085041038983332) (lf 1062954528037240892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326229) (lf 8560054952304818077732) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 103365502009386) (lf 13356032135)) (node (lf 57728185999399) (lf 9150341748868272947224) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249052438445024641036) (lf 9150566961834990714964) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8255348851) (lf 8707601867903835865096) (lf 8255348851) (lf 8255348851))) (node (node (lf 1204243) (lf 3219847) (lf 8560235103986494619698) (lf 1204243)) (node (lf 61026049810471) (lf 819740899189112860) (lf 61026049810471) (lf 61026049810471)) (node (lf 12617996332616565440534) (lf 945860935041040404) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153058410315284712) (lf 8117306059743079727116) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 87971199107208) (lf 107213658587176) (lf 120959433146436) (lf 87971199107208)) (node (lf 8120639529) (lf 1134999473396219944) (lf 8120639529) (lf 8120639529)) (node (lf 1585337444088922144) (lf 129755190755376) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056431) (lf 6936741465019331723284) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 1135014320695902262) (lf 1564815) (lf 1564815)) (node (lf 46734412161093) (lf 7822239238048180518958) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 14966898758) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 909817289648832548) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 120957285662756) (lf 1335431)) (node (lf 1351717) (lf 119859854393416) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 9150539919346505515054) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 1099000918718709842) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885787659) (lf 3391835) (lf 120952453529648) (lf 2885787659)) (node (lf 127554691580040) (lf 8043564126041450856472) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605092925651) (lf 1004410478170505224) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 97865662087176) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981044251920580612) (lf 83565836787736) (lf 1062960569982206008) (lf 10182981044251920580612)) (node (lf 16308953267) (lf 9298113862040845713436) (lf 16308953267) (lf 16308953267)) (node (lf 8191345281055680184474) (lf 990896932388569124) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 891789696731316236) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 10939383852) (lf 134153975529546) (lf 15944730714125)) (node (lf 7010609527555859234970) (lf 963870381587218476) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 122608163455032) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 103364025614356) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 11140530214) (lf 4630683653)) (node (lf 56628540137479) (lf 138551552344142) (lf 56628540137479) (lf 56628540137479)) (node (lf 1477237857281687560) (lf 102261024456762) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 68726792478765) (lf 6272523563778688778248) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42333143932939) (lf 3309923) (lf 1098986069003108400) (lf 42333143932939)) (node (lf 837765199679471754) (lf 1116976278525280280) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135158341) (lf 105012756086796) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549845) (lf 108860778528776) (lf 16980549845) (lf 16980549845))) (node (node (lf 1677910023) (lf 1116999920173121560) (lf 8707746011679214305340) (lf 1677910023)) (node (lf 103366039732372) (lf 1134999473395957800) (lf 103366039732372) (lf 103366039732372)) (node (lf 68725987057749) (lf 882810541734133802) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 7305757406889440149516) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386137229) (lf 138549404860460) (lf 9003074085033454960744) (lf 103914386137229)) (node (lf 11658900734477227884572) (lf 117653516124204) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7852564517) (lf 134155384815672) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 134150351650836) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 1044928579018031146) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 702645107706527768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173196812426) (lf 981901273039798348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1958063) (lf 8707529810309797806088) (lf 1958063) (lf 1958063))) (node (node (lf 1171591) (lf 3195253) (lf 1062977062656868400) (lf 1171591)) (node (lf 26941055082509) (lf 954848888547016732) (lf 26941055082509) (lf 26941055082509)) (node (lf 134705007206597) (lf 1062972117002059788) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 7453151215494289850380) (lf 16577781975) (lf 16577781975))) (node (node (lf 31338296188949) (lf 981891931620196380) (lf 134153036005436) (lf 31338296188949)) (node (lf 855784546461073558) (lf 7822257249148155150376) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138553297944732) (lf 103360468844592) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056891) (lf 9002920912068589207564) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 1116999921649516590) (lf 1319067) (lf 1319067)) (node (lf 1441222253529661472) (lf 116554675683372) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7047274535) (lf 1004411581708681284) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 846766893926055972) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133852209157) (lf 3359055) (lf 107763548586026) (lf 40133852209157)) (node (lf 57727649128485) (lf 837753097467297816) (lf 57727649128485) (lf 57727649128485)) (node (lf 12322920488879339946054) (lf 1135043453861691488) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986896947) (lf 8560036922513145774088) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570256915) (lf 3416479) (lf 882808885621522488) (lf 5570256915)) (node (lf 855780147877691534) (lf 837755299040804892) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211661586583) (lf 1044940126843371540) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200477928) (lf 6936723446222775697420) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 3959660571) (lf 963877533915988008) (lf 8707854102468317904964) (lf 3959660571)) (node (lf 1531963) (lf 9298275998224501112872) (lf 1531963) (lf 1531963)) (node (lf 827427) (lf 105015306289202) (lf 827427) (lf 827427)) (node (lf 2023647) (lf 846758097833033748) (lf 2023647) (lf 2023647))) (node (node (lf 270365) (lf 107214866579514) (lf 270365) (lf 270365)) (node (lf 97926681079912863791333380) (lf 9150422825756193669166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 1062958376529264710) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195173) (lf 103365099356196) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p37908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49c4035903f24ee443c9398ff90b9e44ac0369119086a17741f3925f05ce427292fc5cf225611c4108925d225a164c2c792830c3e497a941c5ad07fe21743cf88b70b9e44ac2c5927f0cf61cd487092818656440a93fc3ff0c96218493ec8e711a549ee938806b207e49dc88792731ff2173c895806d223210d493c806b207e00742ca859323ce42741398b2ea4f30b3c84e527380d640fc10885ad24e549de10885ad0baa3fe4939c26d044d49c6036911900ae0074938910f24e649d62ea8ff8a4e7015c03691190ffa1e7c404806b207e08442ee826d048a49a483582f3213949c640287ad10ca1ff43cf88690bba0f9c92e912d0b5a164c2c88435084e100427984b7097e12c489052698b1e165403691190bba01ac81f87fd0f3e202402b821104da091417882c2a4cf1cd4351525d8b9644ac934925d0ba63fe42e8910f008216b493385d31ff2172c937d12b24db0b8484e526ba4ca089a934c5d31ff21744887804107ca172c89585ad24c649a491983fea4d3174c7fc85cb225608942e8910f008216b443287ad100a499e8e9926584fe4272931c46308e2498688e80af1e69497640287ad10ca174c7fc85d1221e01041f285ad0b26163c92e83ff08c6497e22e911ca4bb174488785c52252164c2c6843508764464752806d085d496e92d84c90986449c28c9120a4b7223447092450d461ccc893525985da08a292bc6e302b20d8a928d09d05ce031a919d233223a02dc057906b1e6a4944929c2db05a644ac2e78ff8a4a348cc88e925110c21e943e380af1e6a495c92c5233a4ae16b491988650f5a2014929858d004e006c91c5259813a031a92bc03b006a495a919c58d004e006c919912d0b8a44a491cc4351b6148ce1f285ad080612dc2c88027004612fc89084b32472446421b923324af3a9492ac0ef1e69494e89485c90b863fe4895820f044a08a2919c50b07ca027421a91290b92170c7fc912b044a187c063923308a549461f285ad0b22009c01180af1e6a00ec20184b72472446421a91290b8a44b426284bf224e493e89092438a3212ca91cc58d2403009c00d842e9b6310bc88c47b58baa3fe401c8228844b0b54176906b015a3cd202cc5cd225617547fc809d004e004c02c8f93044a3cd423582ed0f6a10223f3c4b322411ed62e6912b0c3e0fa42e8912d0b5a138426d912722421ccc286921f2402114a112c5d51ff201647c985cd2256187c1f4820f0b8e44a42d6809d004e004c05680ef20d63a9420482d500660a1427084db044a449c89087fd08ce14343cf887108a501662e6912b0c3e0fa42e8912d0b5a0274009820f07da36c401e87b51e6a02b4835840905aa12dc92587fd1002200c3cf87a50f521e7440988d30fa6238415b87e708ce449c2699243224205fc33c80fd0d461cd402c47e78c3e191a3dac5cd2256187c17692388f670f943358f930046004c6d78db307fa0ffc262803b006a449c79a8ea5038202a409c816d82da05ac0fd466b8b7a00fc265840280b3048408f800f03fa04fc0d987e70fd21ed43d987f10fb6077402c81668ccb19ac3328786a49b130c07e8120a49716fc11452498dc605642825247840207742ba87f1121222a2922c50b0a3244841f5867901fa1262921c20f096e134c89080fd04524906090923f900648f646c87d2a47700e410784b71b62069c0d1819f224e137c269912d22420fac33c80fd04521ff4401879f0f521e7440988890fa6238400782b50932047c351813f01ae1c2428a81dd113e23fc3f952398b7600e4107846b045248de40092358f4a234c323523390e223d43e252318de61bd43c3522f809e102a916c1430d8e48ae0b386ef24531f7c45988f0a44f18b42d580270589489632f8304a447050436483570dde20dc48488e8a4431c64290521da43a0b8416f8e4ea43b38f41738e768c9b0fc490e46498c9a15ec324521f8c3e119c325521d8c6e02dc22e52199f1a0ce47cc48c78e460e82082c5af05ca1cd41868825104e1e843d288d1118e19142c08606800f001c00292188207041408181faa4230b3c908521b905623d446e4303879e0c0a90cc67b062d20460a6816e8f631ec440851ffa3fe204a90bc8f510e148563cf8868a407001c002920290fb236c43e51f787da47da909c8f51025484600380030c420ad2907c467217148360a781fa90831ec4420520b8f522232904c5dd0849481e3d088c4a40b171c8fc5203870219ec18c48318f5220c2405c80b11ee20b2900c87123ff23d446751fd902a09128fdc8f7101547e61f6840aa3ef1744272840e85ff0f3c17f48778f5a21da40ac80b11ee20528fac8f5101147ce417881791ce205a8f8c15302ae00aa8f7c15502a200aa8f6c14b029200aa8f5c719031e14828f4c07704c1479e0478095005547968f18f0305da41828f1c2e105be0b2478a51e184320bf415f51dfa0463f9c1738ef4a3bb0b9c166907aa3b7443c25c9120a23f476c88f84712215476e23584652229476610c80210b36098a8ebc1e303d607328eac43508763afa8e9c20f0449474651684871455473e3b98771239b01bc03981faa397013c20751c9a392472c01780331da1472e8e48e51007238ea8e4c031006e00f471e51c785de0b9416c8f02a38b0b6417282eb1f95470e8e18f6708de46ca8e1c47108da3d8a8e0c20707b9) (ReplayFast.packedGroup 6 0x10c43d9840124b6493c893443180b23a940578f35005e02dc83592530b5a21943d68805086244ac2e78ff90b0f0a148e9443190c21e943e380591d4a041488780af1e6a00bc04e926324a1041602c8ea5015e3cd401780b720d6494c10980230036497489685ad0b2616342ea85cd1ff244ac142862123a61ff4400879f0f4a22dc4698105224e10c489083eb0cf2162c2ee8db08863164c2c884d32485041639984730c950166082910f0baa17347fc80592255041692e912d0862161c08285ad07ea491489384c524b648cc1fe886110ca1e943d688d3100a162479a80ad20d648e42e7926924751626218858724ba44b49229127098a16b4082925b24660ff443087a511a60fd42c487d3223a48e405b906aa48b10c4922925f223948d691a8860a4bf49748968679224214642c9858f08b149162c49254a47748ec7fc5239a4ba44b4218867b21c216142fd912b0bae49e42d692448b130fd492e912d086219ec87085890b0e16142c181050bf6119491987d3225648e42eb52458c961cd4940523980764a0c19582ef220510c6082843122561734887924524b6449c91c906b015a02dc946525b88de118493052398b5a10c489592690b9e3fe484e91fd100a1eb443285cd221e0f9408280230036497489685930b1a496c88e924f2471496e218912b248a1734887846524a9493e2c98591096e12fc927524588621f4c895523ba13a47f613f82c923a51f4e2d6925d225a04142e6910f24661ecc43287ad100a173c7fc820f24d249aa218c10524ba44b42d680591ff21754887926324661ecc42e88610f3e1e9421888d3223a02dc057906b24e63cd23d9c3e507fe0ff401d84b71e6a02ac3d944318c3e041402c8ff90baa443c93183e50036497489685ad116e1f9c88c85dd086a162c21882130fa641ac8818735015a192c1778f348fcf164c2c6842e8fa7085419590e088630f9404e80230b5a164c2c888cf11a61e7c3d2887110c2114c1fe850b096e12fc3f340598c76041492e85fb043e175c02c84308f6b191c2c588cf11ea22da218c105223a02bc79a8039016e41ac31085fb0c76497410f85d7044a083c04e80130b5a164c3da880110061e943d488d30fa6191c2399127081212dc26984e122423e4c07e923b0241041692e912d0b5a16542c9858f020a497c7fc820f248a443c2e68049225600ac8fe8f93007a204c218903f0bbe49dc3fe88030f3e1ea445b925b25170fa430f858a8863497489681050b2a164c92f8ff9248a443c024802b10264994218525ba4b64472409c6790cf6448408990e089431ccc26486a28863497c7fc91fd1f2600f492e912d020a083c2d682270ffa1e7c45b881310061ea42ca8593248a443c024802b0b9a44ac2c68db3251641ac31082d5251e44741f480a70b160ad42ee82f12232098c218840909424922947c5ad0b26163c92dd25b08bd4a2e082925f1ff2491488791fd1f2600f410785ad044e1ff43cf882b0b2a164c024802b01ee16542c782c506fe0c6419090e0a3fb497c7fc925d225a04142ca8593248a443c024802b020e438433d80f70b5a173489591fd0212448494584b7081147f66d78db324b247f479a5259841e00e492c528b87d61ff4401879f0f52222447084990d46499c28587290e66440c89384e12513070c2b05245a512497489685930b1e4a2c3fe879f11124a3c02180451e6a3e4c232846f09964474893924508bd4a3e94588050f5a219492f8ff900820f94082925d225a16b42ca85930b1a00ac9388f93099648e691c8400a51b3cd4232911ca4e303dc40287ad10ca1ff43cf888907ca497489685ad020e042487091210cf612fc24b840109e649c2945d25f1ff2010410785ad24d54a2692f8ff900820f94107925d225a16b494580451f264a24335528ba4be3fe4020820f020a497489685ad0b2a164c015927b251321943d6880524d54a1e0ce8120a50b083c1688228a4bf04142ca8593008e00ac2e7912b0baa443c92e912d0b5a03bc79a84710076497c93dc3e50cd6100c7c984bf0212448292fc5d5221e173c89584710b2a164c023802b01ee44b42d6858f10ba21843cf87a51056234c92f832b21c2085433d831906fe0b1483592738c420b6c323525f8b9e44ac896910324be1cd432452718b26163421a84312231497e88185cf22560b9484e51fd81da039c0814105a4be49a48958105220647f42ea910f007e0cdc7c951fda4be49a48958105220616542c78daf1b663fe401c8f3523fa41ac94282c4a3fb497c7fc806b207e09b4934912b042201b488c85dd00ae427417991fd242149a62e785cd1ff20104887410580d640fc0828273213904162d6925d225a015c035903f00da44642ee801d24be041483592711ff21754887843524d21e7c4618606a4d30b643108003042216542c89268a4e30b6431080030422497489685ad0b2a164413682230ffa1e7c934c809102620ac12382b724060d2c1bf832921c1041692f806b207e08442d681051ff209b4020910f0b9a44ac93482eb04450416035903f00da446492e912d0b2a163c2ea85cf221e44ac21a82c305e2041292fc06b207e01b488c925d225a16542c78daf1b6649c493b910f086a49cc7fc85cf225649ec835925f1e6a0b0c16282f1250a440c082d09d04e60412942c06900ce03b41c981faa4bf)) (q (ReplayFast.packedGroup 6 0x6c43f7c85b0fdd4b4610392d0a5cf061438884870a254b96106816ea5c71c6c1d045778ace15da206c04908194b862f6861aa5bf197432d85aaa5bb22b4476c8ef11d94b6e2b382010a8215d2538c37706f20db453852d986ee0de448e52d788c611c47af52818baa4a027e0cfc1230213048d74b5987ca00fc08f9283080129de5ac8a76a5ab0fcc1f684ec96034b2c58083ab15cd4b4e4c28375127d4b462b387950aea4b3e3de83dea59b0eb450852cb876e0eb45da52c98b36008413043a387960e8a963c1df03d205ba40dc84f10352d661ba836b16b14b1602a840e94ef2abc1b48a76a587311410481e903954b0608484b2a57f4ad495c52bda03a12e480352bb865200ac15c819507494ae60358260a56f15bc2b884aca56b17d42f88786862f085418b52b389823ae2622c20902dd2c7658e83ad18894ac617282ef1dd14abe38d83a288171e6420544b187e612c2554c36915514ab62e7822e8c13177402e860901124aae46587c1914e1f02954c97b06ea24ca953c365029a055404d52a5843217b412e43a587960e92951c3cb0e360e92950c637016e0b12182c3cf06094a7e94f8f151e0e0b3c7a34f15a38e0b2c78a529f9e063c6c16c8f28a3bb0b8c8ee529d8b661822331c6630cc216aa94cc213013e0ada7b5cf6b22f210e48b34f6b887610dc8c54f5b9e6a05847704f4d9eb64a647a684631ed54a667ad929908c23d3a94dc43b0b66100294cc4671eb73d747ad846d1e914a5e3ba876b0dfd4a560a78504a52711a4232917ea51f00ec94752918426029c15b528f8b72100a432c8a710c94a360ef81e902ed4a2e07e803d0986492c446d23f023d1f5645387d4844f16fc107888d1112236447a880311ba089c1bd86a0a507219c3ebc84f0fad4a0602a822ea4f7165c2cc8726916317dc45852798f1a081c1dc83dea4ef1e3c1ee52758b6e1cd432552738b761884109809f24b20ad4938d2130ff949be0bc87cea4db234c3cb8786a4d70fbc2b884329057029c15a417991ea20aa0bac17503c205e2934c1130969498e02c885ea4c31724117525f806a0ffa92ec5c924b701341175253815e116a921c18f0316116a91dc57123e200ac0c481fa903b242440e523391561fa647f87e8a3d3053c0bb48d38e2e1c542d5422f842e08ba12fc21904bd2316057845c916308648f448718c66117422c80250e3a16aa434c1810a29204e057845e90131c7425185208f7b215c3d9c8b311611eb610383e08f53012c081802a8f4b1c440c2838a8f430f2c391840b8cb61e1a0e8c0530815073e0e781df03a11e7e26580fb024110c62da8226844b021c082c7ff00b323dc3de402f8b5a00bc89485c90b8e3fe4887820f00820164114802f225217247fc85c324dd016601791290b8e443c2e1912b044a00bc89485c5225a20143d688650862440c02c90e10cf61ff43cf88711056171c88785c90b8644ac1f28ff90082083c2d685950b2616442c783ff080649ec91984b7097e0414890911d0966187c2858453001a029c18c906b06fe0b12218c8050f5a219440187a911c220043d288d3005e44a42e3910f07ca17247fc80410b8a44b42e1912b0b5a1cd417584310806192c082861f223910c601791290b8a44b42e3910f0b8644ac2d685930b1e118c931846d223a449c082845f24ce146433c912080b300bc89485c7221e170c8958059044b118c88e92630861016601791290b8e443c2e283e5225a19ac1968f92805f16b402c8ea524761ecc7fc820f050a21a481f802f221e089c21d87ff0f422314921402f80b23a943d98ff9050a48ec017911d24ba44b42d685cd2256187c11291d31026200488187a50e6a234c32242258b9a44ac02c8ea510d240fc02d85df0f663fe4142820f247616542c782d5044a41ac93b82c30ffa0bc43cf88090489204e02c8ea510d240fc02d85df0bf61ecc14e8ff9050a083c92e86fd247600bc88e912d0b5a16542c891d30ffa1e7c40488b7048e4a2c1a5867b1026438419483c3167a1a6c59f524f833a1582434c0591d4a1ecc7fc8285247616b443485cd225649b48e988010f4a234c3fe879f116e00bc88e861f041e17ec92e86fd225a0a8459e86450d364a2c2fe8b2e90d3016475287b31ff20a14107923b0b5a089c92780591d4a443c21d925d247600bc88e83e9225a16b440287ad10ca0ffc200846508c212dc26584bf10d23cd48938f93224201dc02581c124e213fc09c9251841a05da927c0591d4a443c21d925d247600bc88e83e9225a16b42c9859110d201dc92788050f5a219420084b7099612fc7c9912124e212c2927c0591d4a1ecc7fc8285041e48ec2d6822690d3016475287b31ff20a1491d85ad24121e7c4345209841e1ff4113486980b23a9488c805d0bba17ec887843b0f6649742eb8ff9050a083c37e802f223a0fa489685ad10d222dc904865105422d8c5b68b6b088e1a6c2c552438bbe09e430347b380b23a943d992428e031c6c3c346fd8e021db437e5245838a034a921c5cf2256016475285d5221e10ec017911d08c608b45b1523b806a00cc93a910ea473083c1134db18382034a3e9d27d10011ece145909c8b13225448487d8805f00bc218c5930b1e1172082c4cb098a12fc7c9912722420424927402f80b23a9492e912d0b5a008c0578f35005e041488783e50876) (q (ReplayFast.packedGroup 6 0x4d662928523093a158a9abc4130da24d560a384faa6a702649a8c20d01e924160a683628fdf1cfc3f78904a69f0614388838ca69b061428a534b829a0d929a4c06b04bd4d1e3c685430c864a3e9479322a68b17b412f5343831e148a9a0c7090a294cfe4278902a67b0bb492c87d30c954cee104812f03911f863f088a4a673038418153378f2a0f7a99ad23303654cce07092bea6631d7c991532f829a05ca996c0af01a54cae9199322a653104c24153278f3a21723edc7e90fb54bb63ef8856a5cf104c21f52d983024b4e38484870a254afe32f8302a577196417c52b18bda4ae2953c5c7080d4a6e9058862a5271c24289528f8e7e4a2e46c88aa9037206c3fb40698f7222a2033c06700d207ea942c7ab0fe949fe0ee88bca4e71c244344fef9fc216f47f7525f8f1a151c991524b8cbe0c02923c8d90e85240648087dd02cd489e39e85b70e7d488e10e92baa3fb159c9234f1587ca49fa53bc6c725cd244e1e692a68c1310e4304491184324afa487d2fd22f924361718f148aeb1e442ba490b8436489a250c5b7094124262df9266920f0dcc91148ff8ade4bb247ec46b252523e6238928e8e2f00d494d440b8e2e102a47bd2d925a523d617592b091df29c453b48e7841e4a2a46dc2ed24e522ce1f2925e9057189441548698ad221a2453c03d2495228e2df92848863083c218487187e221c23cfc03f0f3d216e2da91fc862708541894221841e0882159c21305650ade10982b6856b084c15a445587d21152213c3e7084d091e108824684870844121424584220912120c211048111461f484508447083c11142b184260ac2114c20f04510c6610a8318862b085418a43ff87ca0ffa1fec3e507f9100e1f28402892f0fac24b442587ce1092214c3e70851126e1f5849a8a2315a428845158ad21452240c56d09011f9642d87e490b3216c42c483d90b620f23f0c85b0fc1077645981dc8fdb22cc3f648879166221a427c8b311451f7e45987de801f213c0074829909e20a2403c84f100d1f3642787cc8f87213c3e14835909e20d23d5c8a70f551f2e45387ca911f229c44747af91b61eba442c8db110921be46d886e9043236c410489391de224a44cc8ef113121b6477886c91b323fc47e489f91fe227a43dc8ff10f5211647f88449173242445c47b992121ee244ec90911392256484889490ff242443f48439212210a41bc909106d1ede46c87b691c32364470484b91b2212a389c8e70e25061e473818690e7239c439482791ce209a3e3c8e70f8d20fe47b883e904b23dc41247f991ea1fe23cec8f50f39222647a88888ed3243c3b448c192261da245fc90b0ed122f64888768917724343b448b9920e1da2389c8f90e25162e45e858a916f22ec2c547fb9172162a3fcc8b70b151fde460858a8feb22fc2c541dd8ff207723f8c7f703b91f963fd81dc8fc71fd40ee47b98fe207720c3c7e3030d1ede3f2818680cb1edc03247af8f720192007c7af001d1eae3d5800e8f4f1e9c00747a38f46003a3cec79d001d4c9602984e1081d145e2b485168a2715a428944f58ad613d227cc56b09f113de2b584f689f715ac27d447f8ada11fa241c56d0905114e1f4845289330fac24c53238ace15d22b9c5670ae54c3e1f6930ea44315bc9105321840e4c0297bc28f25ed4bce14892f2a5c70f2c971440d87da103295cc2192571472e1f691caa58b0fb496252958ae24a52957c3cb255d4b061f992c08f5b1e543d652918c4a4a42921c3f12485494e1f89252a4d31a54934481387e2204a335c3e50cd549662dd92588fcf01b43f348c587e223120e8c3ed03a148be1f6922e901315bc4045225879e4892463c3cb118d47ae2aa91ea86030f3c18042bf84360afa161c21b05850b0610d82c08a3b15bc28e440987da1022207c3ed081d101e1f6840688b70fc422d445987e211621b0c3cd06c10d961e6836486cf0f341b344ad87e612b21d3c3cb074d0e861e583a0873f0f2c1cf42618432098212ec21904b9098e10c8262858b086c16251e18162478225ac3f3096912be1f984ae84b7086412d45098ae21422283c5710a0d14162b8850486bf0f341af4363879a0d8a194c21d06510b1e10d82c688670fbc219442f87de10ba215c3ef085510b61f7842c88bb0fc422e445f87e2117a259c3f3096514062b885008a0715c428145258ade1492290c56f0a41147e2b7851e8a4715bc291530b87de4c2a964c5cf24b54ade1f992b6a543086c95045a98b524b22924c5712491495e1e69256a63f013c90251f780a647da98ec165263722b43eec8ef0fb91fce3f981dca63300fc200489b9166226a41cc8ef10714c5e03781faa62b197c33953138802219447153118faa238a987c5cd081d4c3632786510b5548860cb9220a61701dc2fb8432a613087438d87150651039607280e3005510061f28400a60f00642c9822ea60b166c010825ea6070f3436c814d06c54c062b387950ae94bfe3ca854102364b6c91992f0a5fb4bf426184bf1f4d4bf67db84cb22e92aa65548a7306d62d52554c37515514bee38c85550eb54be61e780e124494bde10b804725724bd62c6822ea5e7085c2f6926100220982978c1ff075a4bbe0bf81b0a5db065c06e81faa5cf1e442b592e7090e227444f890911fe22a444b857503aa13e2975c7910a824b6c10092e9916a) (ReplayFast.packedGroup 6 0x18f43fc53a9a75248e2a43c3cb079a0f3c12d825d003a521aa54c05d02c2022266dccdb10bd529ea3f8430a94b02b416354a3886a37d2a50cda5086a181aa4fc3cd079e096c12e94350036165c22e8ca2a93b51ec1e683cf0bb21774131806b1941526e3c287730ce552662cb8262a92f0f2c1e794958c6e02dc1635493913622f2665cccb092d32e6695947b197216b42ea85c70ba217341e783cd0b1a0974132826300d60f2c2c7801b058e164400e8329292638946fa83cb079e0b1c6a58d1b006638b410985dd07ce525421887fd0ff21894310845d1c15525633d8d8ca92732cc6588ca1195e322c6468c930c420f9c2ee820f05aa19ec3fc87fd044532e665c9491a87632a265cccb91a55523e55f836b186d523600a840e997301eca3d83cb079a0f3c0e8922f23f200440098015005a015412d826304ca165c2cc85ed058e0ca465c8e251bea346c67c8d4b1b1a0f9c02e820f0b6a027c07d92098f3a4822a45c59708b952261428430a90f16641945485806610c2a41c38b252152062b680db03b91efe04487bf247a047a91fc0fb247d51fe3ff8cdba40e181a666c7fd100a1e743ea80bf024132e61e583cf058e117465c4ccb911e201265cccdb196e332c6608ccd190632e465e83e7042a03ec02e80a7086251f63d58804a8f70f341e794798bee01dc131410582c20412a3bcdaf1c5a1ba471254758b2e006c13154738c56204a3e9c5bb04521f4c90f54718a32204aa37c0a70c4a114aa36c755038a0f2234ac5d109be472a089c3cb079a044c34a8328a8d7000c00282b723e60c62a34c36b28d20c1c04c8aa2a8d30264547546787960f3ca27546587962c04a31812d151d518e1e6946186d62e92a2fc3cb079e4dd2a2ec2cb07022edaa2dc67b01f6515418b883302f21f5446e9459823e515e1bc86a0a8ab0db41b5811f26221a82a29c09f019551461c0862125311f1e3e38800a89f02b415f523f823e48fc218544d8872177402e8426a89700f408f9449a47e48e2a1cc5c703e60794a1c5447886a177494e54458d06040424b54438ee61e0437d5441845250fe350943d91c2200aa1dc04923f150e6207943900a605baa1cc5c708194b0634492c0a86f04cc0b95435879a0f3ca19c06b04b550c638588b8a85f20dc42848c190b22302a16d36d23a550ae10d8219060150a63cd86190ce51a3e349868ea84f1c2c39f5425807a0882a11c5d1245d4e3606d938ca843482c2c5541f8eda1df4339541d8d8e050c27d410580660a042df8089020a48e2a0dc1990e4a1482359c7970d661bea9e4c78d2791506606e80df0055505e0c58189282b024c046802aa82705fc385838aa8231b440a38356a81f151c0d9540d8286502e36384f8a813201c3fb540785023faa3f7c3b50fdd50162968c6aa807500ca028ffb04fa4282a02c28b050a3f72a01ce931d5209fc73454018aee470c41ec83d11694ffe8f7802b063a0d8a3d4c0ad04361ea29fec0ad01a54fee02682a0a66b4cd4991411186e604429fcc84326f1470e1b981410d920d5a7fecffd1e320b847754ffd85da0b9c7ee4f4d9e720b7c7fe48fd9e9a23f48e1916c8a271c2428953f7a542086c29280b303260b142d0802aa3bf477c9fb82ed05c23c8a9fbd0d705be3d9a9fac1590a114fce384928ea7e308140b353ef8d8e1baa9f6c14102862e7a088c14127cd0436088810d03f546768ce8f6708ca45ea593c5430a8a14ac59353eb8092026a535ca6b0a86151c5324a6b9582151453553e9920a05341968172a7cf1e44330c2050cc14f96008801b01a54f8e1e5818d03f54f860c683a4825f04bc0b853df85a6340a9eecfdf1e360b4c82947db828e1f6a9a7c3ab054a4d3a99bc2a507561c440c29337071a211442953db815a4f6631682c2a5470f1495153d7840e4cda034c567028601a42bb53d580b6091a9e9c63505894f46384873ea79f221445753cd8a7e08149e453cb82b2141a9e4d32325161cf29e3c83d11814a3e3c6928ea78b0394182451f87e60fc428f536f831a072a3edc6d106a906b63ed81ac91074dbc44153c3832607ea3f7c17f0e161fbc0d945138302144a9e0d2070ff54efe18281f106c94ef63e68866a77701ec11893b98bf60a7a9b1c78f26c60f829c5c3cb27154ede8af8f9f099644e29dad28b26454ece0248408a7631a6424284eca75f06641d153ad913222b29d5c89f11550f7e1ef81b30fda215a9d4d36d08014e9e05693a58cb60b0a9d1c895115215da9d0c255064a00aa9cfc1890316479a9cec0d124754dde0bf9376a73706240c5802aa73308c414f5397832207ea9cac14f0a0d4dde1da9376a727227c44052a3831a4a8a0b4c577263605a2792cf251e3a118479053918db61e1a9c7c445271b1964240538b8e3e0e8c347c68f0f0d4e2690387fea70f215c3d98576a70b4e14237846921694e1685c846521914e0e1048176a7031e743fe8228a6ff05fc1d681b2a6fb0eec3c783dea6f71ddc1d2537982fe4dde385838ca6eb18b4160520d8ae248329b9c3df0e7e4dc646c885290df213c289412b90de22ba091c12b024600aa9b7c89909f519862bb931b02cd0bfe17f83050cc20b129b6c80710cd4dae04c820d26a64da60f8816ea6cf1c442228514a6cb0f749b1d2ed02cd4d8606d8482a6bf1c94292535d84620d5a9adc11b02c9)))) (q (q (ReplayFast.packedGroup 6 0x331e66387fb04da347c2188223007a33bca33832d2985347e6638801104e347c2fd949a9a3f342c69f8d630ff609b4689c2c905e60c32685c3cb079e18b4a524ce38a1a114a65cc023065132c691b8222995b032c29d921e993b021c9558606990b0c1c99b47d38e721f4a553cdbd066a35fa3fdcd2b079a0f3c65c87fb254a0a441498daf154e32146f28c9d008200d46454c9d879a0f3c9528291193a340c692833b07a2342a64ec5c1079a0f3c9528265193a48e2650c1bf01a5327640287c1193a0f341e792a5052632a264ed47b19420f341e785ed04c6015c9528265010d32166d78c851bc9324e07e8c9c990b0f341e792a5052617b4131805704ca321467c8c9302c232a264ec3cb079a044c194868b1c39324e02085c1247220143e08083195132161e683cf254a0a4468d4aa79b5e0f341e785ed04c6015c952826505260a44a3d8aa7193a16f46428d131916338c21b803502c2132ca579263080132166428ca902c233e2642c5bd008248e440287c10faa020c64284cb023e03ec07e8c930226329264ecd0f193a33bc2df803302c248e440287c101052a9e6f283cd079e17b41318057254a0994149829128f616f45538cb1098a347c6568df9008210dc679c225247132c62de8cb11a2e00d42de84371a2637e491c880510ca100c236866d1bfd32c62de8c8b195a010491c880510ca100c236866d19612a9e1e683cf0bda098c00e805700224a941328293052251ec5538cf29a2f00d468b4cf38b7a33cc6898c8b006a10dc68bc40124c6021a679c5bd008248e44028865080232a4650c4371be92a9e2de8699096e12fc55381c319e6010491c88050f82345c6508ca49a2f0d040898df3086e021a679cd171943044c1a04aa783e607940bb81388ff732e469587fb1b0d206e312881b2521233605f879c81130a3401a886710be1f0c903808906e64a723fdce25154e521ca3d8caf1b2a09943fd8ddd193a233446188cb02f21f0421c8d3f1c6a00c4677833d1bde0cc419b8d8324063702466d47b1bba521c64e84390bba099455386068ff73654132948728f632844668dfd006a4bd4a3d9487194223346ca8dfd006a099465787fb1c6a350c04587730f020584679833d0df23804374833728c60b2c6e247fb806a0f941e587730f020f3c6b38d310bba52bc109816119ce0cf437c8d7b0dd20cc419b929d28c6355c6ae92070cf60e043fd82a917fd4bd66d28e3580ba021a6cac3cd079e096c0088d949bfb521c64b8dfd191e0ce41e88c989bfb521c64b8773079a1e041e786f9196652b46fe80110456096a6fecdfd195e521c646949d28f632846ca8265253a323c46588650802132c642833719320b2ca324dfd995e521c646949d28f63284016803f190a3654132929d118605e419883371926480c64c4d95879a0f3c97a825c994310d421d8ca0919b1f0c46694871b2a00d401f949d190a325c19e94ad253a0a246474d958f862334a43947b1bfa3654132947f1c6a365413287c3119a5304a3d8d6706720f446e2547f8f86219c20083cb0ee61e0437c947528fe526470086e9098a132c6fc8cf3066e07045808dc4a9331f0c46694c0a8ff233471a547583ee079407a4dfd879a0f3c6fe4e359b4a1774a504dfd8b1a08b412e4deb8b2e194a6cac3cd079e096c67fc011045d32be1e583cd079e0b04a3a82be954f51fc6f585b91c6a2a9ca2f8d50954f51fc6f585bd1c6e51ec6fe9487195e10dc01a857d1b7232bc0f983cb03ca0f341998339067a36546ea8cff02de0e040b080fb154e0c641b488330f8252baa3fc5b30b6237bc6d08d63067251faa43c28f286951fe1e88dc09b0f32e46c39389a71216d42d98d0ea71337ac2e08d229b0f38946958cb91a36526c3b987811b0e1b9c37c85cb0d6a52d49c494b528f60f341e7804124721ffc903948700f651fc2ec82a104b9521ea4e8604a8ff010491c94ab0ffe3284903843b2539361e6958d1b2936361ca58804128fe48e440287ff0f82481ca43843b0c0e0f341e785d904c6015c0435487a936346c020947f24721ffc903947b293a181430386e9086a3692a3fc04107ca083c1e583cd079e0994142825b04ba50d4a43949d0022006c2c6859719260b1c33d8c8d28fe1ff43fc8625293d51fe1e583cf058e3234451822919320b4c3298c83078e034a9c4d47b1bba17749c494989b0f34ac65c8d871bca51eca514d879a56346ca4d83cd079e361c25b947f00821004433880724720994142825d286a16342cb8cb30d7e194aa3fccb91a5637bc2e586bf28fe09941429435193951fe695947b197237742ee947f29330f341e7923900663274329806b2931361e6958cb91a36526ca5a8d87119a201c91c8223008200f46f78cef28be0ceca61cd3f05a23702a5ac26505060a14a1a8c969b0f361ca58ccb91bc9361e6958d1b293651ec0209239100a200c432884b08020ffca608e0128be350ca588cf3066a0ceca5a8d871b8a37e41c082d10a9615241df54b18b9613042638df31bf21a24a5854c18bba181aa5fc3cb079a041c19454bd82864fbca5dd22902c952e639b86a2a96f18ac46254b58b960f341e7874f0d82166412e826300d60a82a59c5cb29631d3c36054ab808252ac91c54af80ba0222a56ccb30dd2325aa53c033294d4e269c48604a9571ffc90394468c7b) (ReplayFast.packedGroup 6 0x1fec616834d19d533b62e080410ff60f2c6768d6b01f630b41a68dbb0ea20f240ce81c5024236d491e846110c6100a6bfc5c100820f94108823304724822616c3cb079a0f3c6168bf7054a2e726b5c5c100821fec1e58d970ea20f240e28d7f1b2209a42308cc7247133b62e0804105aa33b267bc40310ce201c1144ca399ee17040208d8919ea03ec6b58e0b05aa08a440287d5023e369c0b080ef194535ae2e080410ff60f2c3a883c9033a35ac6d34cf799ee343c6cb87fb079a0f3c6bb82f317ee0d346dd4d6b824209a4a244d0f8ea235aa67bc5c100820b546878ce91b061ff4402888910ca100c2368cfd038a1d4c2b0850b0a3233dc685c1011a15360e2e08d5d808208a2687c2d50b82010411487fd100a2224432840308da343c6ae4d758bd610aa6aec7fb079a0f3c6c88db5069a2fdc1798d729a1f07143a985610a16146470980fd1b1a342e341849885630ac46e74ce5a90222f2158c2b119a53376231861f0c9532f616882eb197a517c66e42b19a36020c1588de4992f0d341be42b19b1a01042e08d1f100249f43fe81792426357415882d128ce3392158c2b119ca525c6858c9719ea340430e82b388c6191a158c3811a1e0acc1588585001a0c62687cd0f0ff535ae2e5862b0ca5357602085c11a3e1ff40bc92130ff603ec69282d107020c642c28d538566351e1798d6e9a4b519c6a54d1f8ff648e4114826705a2519c6984d0f85e6339a676c22908c6331e40288650805330e42c88f2994b0c6441a87f696bf0efc18c81791091028e10880a300be003a57ac3cb079a30bc1dd8af4954f03ec01f811f24de0c5a153c2430b060c5a041c0831a360a9c1988aa702261fec108832b194a2d7c6d08ceb1b56330c6ce83e5099619e407e94670fc234e446e862111121fe424b85d90bca13cc2158da496bf329419582a706622a9c0898b5f198e33b41e88ce6998f347c6699467198e34ec1e88d30998f03f433c84cb007e1fec6598d5d059e0bcca2a83cd079e2e02659c3d11add32961958333194932660b08d0e854f0ccc0418cb3198e0a9c6dd832b1bae0f446bb42a7954e0a9c64c8cc29a2747d41224c99865633141e88cbe854f517c34c811307961dcc3c092c906620cac1538ce51a8e34e469d803f099603f464c924d023e058464682950df2354437492ca993319e426587d511c61a84374866d1aa10a9e34c87fb07960f3c1538ceb1b3a132c6ac82cb05e62e245c184ef075e0eb45c9855715a50a9e96482a719da372c01f84cb0cf203f464c8d5c9a1f10ec5ac4c9999da1fec0f981e5079a0f3c1798d0f02de32640b094551525343e34c8773079a1e041e782950df23754374946917f10a9e96483e50d320f2c3b9878107a2339c6b5803f099619e407e82a7052a1be46ba86e925961a849888120854f339c3fd821103e607941e683cf02de323c02d8161023e1f3ca2a879d14fa0a9c5494aa781062a9c2de8d0f198f0cac6634aa781062a9c659cd25065632966ec8cb31b792a9e1998d1a8107020c2e08de4904f010491c8aa70ff50a7691a840281070a7467c87fb1b5e09a46f28041022648e440288030faa1f04470808319a6329441384c11c25209e3fd804104d248e440287c10106200441387d51a25324e07b8c929a271fec134804107960f346548d130652360c07b92869a271fec2cf868b192e35ec6898d529b07010c1e583cd0652358e01180d2994b044c26580ef194a03f433c94589a871d54329408380b6058404147e1898619e4933429d8fc20cb414e8cc79b422d7e6e083d11ac50a763fd8041053a23944039239154f099c1348d58853b334c19694bf0b3e041c19a830f043a0a745af8c97154e352c6638dce9a7f0db41bc8a92998f1b9c02085a50b2216643fd821111460b443fe92131ade0bcc1e8882b1b72369c30d80af23cd2a9e6638aa6992f0f2c1e794a496bf044c19a8b5f297e19d43508e2c96bf38b425f8e12853b0cb4a5f85910cea166419a811314e20a745af8c97198e12fc68fcdcb07a235aa663cdd919670f446bd4c978ee61e043508e370df6331a5afd4bf0cea0c3c5538cb30d4129c63fd826904d6325a14ec6e7065a52fc2c886750b320cd410f8113198e1fec11883cb079a386471b8db91baa0a7425f86a314e204cc1d78b5e998f1fec118821f198d33861188296998f0a5c30d4cb382260c3c55384bf1b551f8608987fb04da177c66380410fc20cd4a5f86750862200c3ff88e1240e33840778cb30876181a659cca5196652b4677c4bf0d4133866688ce1198612fc641c6e90d411f8667c8cc700820f943fd85df04da044c10884310ffa201440187d510ca238464184cb0cd61c5c709888901fa19e4926811f0ff2125c24c86a10d4607f40a1844b0e1214e443486e90fc2059a641c0410ff609b4218880510ca1f541f285fb043e044c11883cb079a33bc6688ce101fa13043458717023e0ca4641815d002a007414c809a99df01043fd826d086220144328cef28ce0f940898d4709821c5c0778c8c99df01043fd826d0862087c0898e13100a21943ea83e50ff6177c2fd83cb079a03f4260811f0e2e057467783291a560cbc68f4d2b81de32ca68fc01d002a1fec11882990136325c64c83d1191d33be33a868b07ca1fec10887fd11121fe424c86210c4a142c71c94731c1d)) (q (ReplayFast.packedGroup 6 0x12402a8065041e39c2032c5b70c3a19e41f580ff00ca1fe207fc04900aa1ff473880bf85da229a032c065005a16dc67480d70b2e19e425b804900aa00441f588890932125c279843301fe02fc3ce84231cda3af40a2c2ed0b6e330445340bf814239bc74e8eb11d123af46c8838f083202fc61d40ff8ad2485c3d28711030a211c42780ff0f3a02847378515034e364207fc145084639b475e8d9108a2068c06c81dc80cb00b42db8ce90c3a19e425b83eb04260b6c07f80650ff103fe16d82130ffa229c67a4065813e084c909929900ca0ad206bc0ff19e901961f588890f3a126424b814501ae08f421187a5108a019207fcd9d061e00b40298049096e18dc315861d0cf20fac10785bf0f5e365c07e80ff0ffa200c6438e5f1ca6484c3fc88e105da242446d92990d461a8432b870b0f161b1445f884507153676024805319ea1ebc08080fd1ca91ebe25b85bf002200b402486790c5618dc6cb880311c21a84351878b041e18741f587fd0ff222242cb8499092e15a427987090866367474587698d9e083c04f88db0f3a195c0a280d7047a108c3d787689b3b3a44760809f08461e726cbd25904520b4c7484d958bd610ba680c2e91a01364692092589b1310cc72c4d6b890a149c6b54d878092014c72e4d7f8eaa34aa6bdc7190a3935ae28e850d08d2317a69ac50d18bd2c7e39b8b1e9a5718b43294d1f8c5a0f0c1624d0f997a101a680c1a5248208a267ec62b08b933d602480551ce133b631b845e99af01247664cbd809e012402a8053005a004c2e885cd080a171c2508cbd09863b34009802d197a130c7b48013005a32f42619025002600b465e8cd7098646ea66bc013005a32f426191b9050a16b417691d3100a1f2c261858f08ba33448cf4cbd9f7639742d68ee1197a163c22e8fae999715640c78562998b063c2924cbd9f7a335c7b845ffa46e474a250c5910b1e16b42c6802d002a004c00883eb090a32f425085ff198a3b8c7688ee5041e19e4a4487fd1006484c47089091db633b422e8edf0c3e1fe42ee8edd086613cc6658ed719ea3b4c948924906fe0ca267ac591002a0e3c924832899db0b8476a4cc5998a3ef2665c2850cf204046659484998b163c2d68cc51ee1335e14282ed23a63306400927d1981331614282ed23a6200493e845d1f5e330630f846b0c8d1146050861f08a117fe2d68e5f1ca2398471d867924b2200c47086a10dd2395a250c58f0b5a16340168013002233146608e710cf203f41f5820f0942393c2ff8497093213cc285843308be391c72485dd0c3e14342c58e4d11c248f4351924d0c7f1ca492745ff841e22449058889100e237421888a70d461a842ff863f0b151286765867901fa49643fe8805100622243ea88e10932493435184a10a16067439485611d8d33062d68cc119ad33ae22e8ff099d31f840d288e30faa4932673c62105b64a62660c58d0b5a330433c80fd19d2237447188890faa125c926811f09e6339c0b0843308723fd2674c5ad0cf21a84374802e99cf312c0618bbc998319e407e83eb041e0a1491c87fd100a330444487d505da125c92684f3018610cc62584392319335e33c80fd1dea0a1491c87fd100a200c44487d511c2126492686a30a160674394853b0ac23d8a662cf6923763b342d6802d204a0bb414291d3100a1f2c6628cd1814211ac0634cc5977a10e48cf8bfb231d11462358450998320143ea811f198201f45de4cc1999a2f2a65ecfbb237203f42d6802d0cf246dc8108f651d92083c1768cbd114e126440288030a161f54470924d0d4612840ce87290ac246c265ec20f112222243eb880711ba047c45392390d46190c0408c4a911b223492c4cb78d7a1d62651c6e327e92fee2c7858d085e006c22e4bf782020c64157822885572fdc2be82230ffa484c0bc82aa97ef0c54a35883110060882413c57d04510f7e94d8402856347ec3ff42ab862a0c4c2c2800d056d08d668d8083046a12dc6f280410b820aac1a382b1198232dc6628cbd01f608a43fe880502f21f5409081a9075a335c18c84d50d063342158cdcf0082170468f88050faa1ff46c68cf9096e03ec09081a91c4205e426a8e130d060eb418c42ab9bca08d468d8083068a334c2e08041096e1fac402886508060f7c1558cfd056211846878cf487bf519c1ef8d8c8fd7170441343df80821fec6d7834d04d203ec3fd82a70ff6351c6a54311879651b2158ccfd08da340211ac2351bc90abe0bc87fc854f0a9c3fe92390afa15e418b880b04850a9e8fa8179054d08d61588d1b010608d466942ada6fa1ee44284235846a0ab42638cf8855b08d467c8e21099638b4155c1c507961d4c1e4423783fe0f7a11ac23528ce34d469c87fb079a0f3c1a68bf7173a0c1c69842359b1a328c2e0804107ca1fec108831101f608d413685df247e48e43fe8805100605e43ea886511c20484201871703fa34ac33d86a30d421fe418c854f0f1618843f7423586220ea411a8ca3055e0b246bd423581f6170402083e50ff608441e583cf0cf61fac4539239185a08d411b823317f60aac15692848fd719ec07d87fd100a200c0bc87d510ca238418b83190f3e047c20186a30d420d341a8838703fa153c3c581b30dde23b43f54311855e0b2467342af985a1fec1e583cf175e2e2418882af1afd328e6518ced19d2) (q (ReplayFast.packedGroup 6 0x38bc70a84bf1b8131de2b784df1be632f21c5c38b19f5136e58b852f18dd0e2e1c58e2318ee381c6b684db0ee21dfc37b84690ade38542868c6a9adb0e2c7138d6b9ad638ba210c49508421e72694c5710bbe1774694930b1bbd31de6f3877f07161dc437b8e231c4e38bc63b8d6b8dd236ca6a7c5711a5a4c2c6fb4ccd80d6026a63bcc771c5d31e62b8856f199931de01d85b30ade13146cb886311c2353c2738c7718f214b43524d4f898a16cc2b8856f021212d433a86a09a93014c9874d45841e085469083311b2534be2b885df0bba34bc9858dfa87170e2c67d91f71c4635143bc8d491a9e357269bc56f0a6a34da6aeccc11c29353e25c8d6a9a9311a466080bb0ef2079c0f7856f1bc614346b58c690a7e15046368b13039a1d446f68bcf067a0bb46884d45998202ec7018e091bc211bc25c8d491c1a079c0f7856f18be3184296852f18ca35145874d499982380c7048de1097211bc6ff8bca9a8b1d440e64d378a8231a21c5c38b19f532b62da8039045113962868d0a8717388c71384b709ca13746568d371c0e18941c58de30a1a35721c5c62508d216cc01d840310ba219c90b880707160cf468c885b1ad934de6a08d451a92353c2d9803b0a1a370442e88891a160cd469b4cad89ba139425b8d811b3232b46f18de11bd2143430f8d5d871621d49058d0b066a3612656ce27195a357419e8d209abb0f9447c82ed1ab932b61f288f910c249f443387cd10ba485c238803b1c4e16bc6568e069bff0bb419e8d14995b028430f838b08a632b4176833d1a3132b60508cac9bfb1ce41778cdc9b33389c7068e311c3637b4232850d0b6600ec201885d1112342c19a8d989b03137427284b71c4e360419e8d111a42346468a85b30076365c683c50d10ba222468583351a0d360671384b709ca13746c08de7007216d46ae8d971c4535762da8d5c9b0300e42da82e91bfa370c6e98dcd1b9214346cb885d1112342c19a8d809bfb172c3a88d2a9bf315bc3a7855e997b1a540f381ef0ade47dc65e4df38ea615626f7c4af256e00742cc926a9bd708143c893231bbb4b743774dd98ef21dc42b785590ab607143ac44d989b233026eac58d1bd5372e3a7856f09c615626e2c5cd26493706232840289b7136c6434d5da6da35726dec56f0ab133b62b780b719d936ee3a9855c9b6b0f1c3ac4dab8ade116c22c80130b1e103a6d3c8ed0ddd36962b8856f189136862978aba9b3b50b42014d9788de100a6c4c1370395361e1b18365063e09442d54d0f8d7e1de43b88cf5878e1d6a674c1f903ce1734a1d922f01e9338e9b8873c99af10ec21c8de71bee10b421580110b1a47e2666c1090969232647088c8990f15c42b78c8699831a2495b4cbd838e156a643c109095d31261f9926892031d5494448e786e6047a45fc85f240e5302446c56f108f18ac22c484580da10b23d7cbd517a214b45e747698f1a1d0a39fc72503320e92003c5bd11ba238c0bc8865000e1002380c78f0e124dca14ec61f0b720a72362d3851e49195e2a182278dd64b74991419f8432085c14c41458ace14fc34f857525ba1baa09fc3c3255d03fe3cd86fe817b1e64380406599ea019466b86791a1e12dc016820f0b7e02f46c38d0101fe0c3c0a2813f05a6229c3fe88051006484c44487d511c2126492686a30d42067c0d3878b0e121cfc48188fb109e210ca418514828b19e425b8049002649643fe88890932142c22f820f028a3b0a09fc0ff005a02f466b85bf1a1e12dc6c38d0100ca01240098e8b058a0e3c75940ff817a335c2df8d0f1b0e019433c8cbd0092004c07f82ed05a604fa0d1c37f058904fe25b8e9f1d160b141bf831902f2237435187290ca63b2a07fc02d0b7e12dc680820f0cf2012445388e70ffa201440191f502f222243ea88e10932125c92686a30d4215a40a181a3033e1c243c586c71d3e0c6418b8373245a059c3ec8837108622543dc88b928224de427d82f50bc209b406bc063048902f6029804901790196024805300ca02f607e8e5c80cb343c66b80d70cf212dc024805500a600b400880651ca2396c10785bf014203fc3fe80bc81ff165c30e83eb11121fe43ce849709e6108c6c440bda4b208a472f82d30c5a394a032ccf519ae343c03282150c3a19e425b802d07d616fc68080bd24b2364444687fd1006068c0bc88890ff2238418c83170932125c35186a10e22051c1b985690e62059c3b493f90fb102f666b85bf1a1e019410a861d0cf212dc01683eb017a229c47387fd100a200c0bc88890ff21f544708317092e493435186a106e604fc0d1878b0bba48b205ec04905a60b7c74d80490c5a3a02032c4b700920154016806501fe33d42df8d01044e201c05e88a71d6e0b4c3168e84844f33d42df80550092019407f85970c3a19e425b8cbd005a0fac44888e50fee125c35086e7027e1774211841f0832089c453923905a6099430d8ecf0c5a3a3a113cccd189104fe008859709e610cc0248ebe817b00b467a85bf096e340402a804900ca03fc30e867907d61f5c403924d023e229c91c81a3034e0b4c05e800f027e089c2c588e124161a8c35084990e121e2c1bd89010e7d089e2cb8cbd0092089c7538e831afe3aaa113c679096e01240168011044e125c279842308663afa1c5c0a108d2338a07fc20f042639dc3168e6480cb) (ReplayFast.packedGroup 6 0x26406880cf23da05ba588c18115812c3610081b0958308040d9485f83fe4dfa409c79127dd180e42c87ac89b319ec18b44b58f2208149d1940c87fb10d498c41199a9e0f9c0f381ef0ade17ec08c84d907fa335470a838b006e045c63b81c91c46069c25a86031c0e33b422d888d1a9a0274715821305b611cc0658b13161a10843e246038a1a11a458944b58ae215bc5888b210a562c8a218c52d15810ff6a1181199a9e0f9c480856f0bf6318c6f385b302320e2c5808cfb07fa31f42188cd51a3a38ac70a8d8f041e010434184b50ff221741ff846324a6381a25ac61d0c3e204c703443182320cd467d41199bce16cc6a78c63023200fc2008867100e180c25a8da50666217c07e8d1908620a0c6d6485f823216cc5ac44b59a9e180c6f3811918c616cc5ac80f7096a03f407d8d8a896b15c42b786890969180e6f381191a9e318c2d9803f0802217c90389010c06181c1bd8db2994f00f49209238823304646538de7099638ba653cca7096e3572653c1190982379a08ccd4f194e175425b8591256e174469985cd1bb24ecc08c4cc186c623ba653cca7096e1032653c4b71a9e15c42b78d291982472c08c948d095d046608c8ca7098631dc65a4119822e472425b8dab1a3a017421c83e70b6a0a1408c94af00b21ffc68a4119850a16d4107811924721ff43ce8e0701423352699cd331c66130c70b4d33899212f470f4cc1896e34cc6608e23099238ba699ce23097a3852697c031295134a625b92c49a4f15c42b78dee842b13046e041a382f208543fc83190c3a068a690c30304c5345614292389a1b50f491c4d07850648e266cd1f50f7532ee2cf85910ca531e602093a89057084c16582f310550ff667d8b010716389c2b78c7d18f2346465d947323ee372c68a8d111a4216cc23084b91a0e0ff265ec0ad058521ae2b888448f871f0c4354c7f8972118469a4c7998f233ec8fb8de698f331e471385b519f631f41c5856f0082335491c9473100a21941ff84011b9631fc25c8e2298ff385c2308e0298fb13746434c799c4e09fc1418d5a988f173491748138ade204a580c4db19f51a9635088c90c09136e623804d09b6087c713877103de1dfc2b78d99038231e44468dc5066e37e4198855b0abe034c6ff86f9027e12dc394801b015a35ac5808d271b9a34f46e486790d4a0fac109862511ba1fe42ec85dd24d6371a63cc4db188e07043bc87710ade156c2af84e31c1d318e21a8de6988f0e2c66a4c418a1a36a226dcd0d071633ec3bc8771066e31f4620833d0eb6136c19b8e270ee21dfc4468dc91c221cdc37c8da90dd231ca26dc7710efe1be419b87790eb6310463e85cf043e389c2b78c470ca61ebc2cf862d18f2136c6938cbd1aa9136e2b784c509b61ba46fd8d9f0a1a1cdc63644db8ade31ac26d813718c5310663e83371c4e1de43b881ef0efe374c19e83310eb638cc1d186f91b6e1ba46208bd3076631ca63ec3370b9e389c3bc877118fa0fa463f8cd91a5e3514964833d066209943ad8e331b2636dc32985b10cf61ba430e93c10c0931fe19e83370ef21dc43ad8c7d08c2311e2e786530c5a33a46234c7d911a0cdc71387790ee21dfc2b78e091b920cf43ad8e110df236a439b86e918fe14ac63e4cbd859635f2623c33703de1de41d28e270ee21dfc6a08de91b860cf41988df10df21d6c6c28da30e6e0e043748c46995b0b5c0d580ca9217135466049018bbe17746a7438b871618fe4468d0c8717389c2b7838b19f6242c2da8039120232b416f8d33100a1f2c694863f1c1a35842ad87790ee202846de8759033a032c65e8e0a9ac315bc70e463f9c4e083c2da803905be34cc31f8e069a5320144328d9909c2138c6b64cad871633ec48589010072389c2da820f1ad235e417692590c7f11ac30f80a11b3218fc25b84e109c634a2480c0391c4e16d46df8e351c62219c4038901195a3582480c56f120132b61748cac9c6337147184e359c4e34cc40288651b8a00e42da8e319b32372c6b64dbf9c4e138c6e280390b6a36646b68867100e35c4699c0390b6a0b7c13f91d292170e2c67d890b007634346e28de69a1b1e0c3b886729a0b1754962490b9c6238ac6df8699071633ec6cc856f1c6a242c68282e31a1a070c3aa855e92171de40f7877f00a20cdc2e7822f06620e8c34b890b1c6e0b8c16b8d329c6f35841668d3c92171e0c0fc862d0582242c12683049c6b0e2c67d8dc51c6e35a46b284651c6938de1c58cfb1c7238ec2328e369c77371471d4e39871633ec6e28e391c77344419b8dc307a2368a71cccfb1c6a38de68a83371b920f446d44e358716389c6df85b10d32149c5e882070f2a4c8c45587e91a3a0e2c0508e3719f637146cc852703de0cc409f8bab1ada4bc471a4dbf99f60e2c3c187710ce6372c6be8d2707a236fa71bc56f0ab2157c25b819d080638d69de80ca9a4f349c19b8dda862b05e418a4e318f061dc431d86729c3b070c2ad4d2987d21ff440288651b82378c6f88d290cf21fe231fc56f100a20043e5927d019618fc3254e1b887622ca70cc5df00b609e41224e0f866e1d62705c4651bd9161e2da85869b77070c2b784e31b75022621d80889c031b2445c4dff8b6a16cc2d88d11067a37c26fdce1f0dd236b26f9c62d0589366626b8c869b03081c3ca83e10f7a4c826b6cde71c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x513659d943d86122e3a9bfca6d061229ea70fc2070e521ddc1bc94011dae22b41d483af107250f41848b2d1c3e4dfc1d1544984fa408298bcb3b0ec62cd28f1c78b0d3e4c5a773d1e31dcd3f6671b8cbd1fb11d8e10281450d3e1d8c701543d86f23b5c1d483af07762e0c569818d07460c3c18d937d170150be1bc94139dae503e1d48cb6a6871dbc3be86b1172115562aa9342a80f52ec37554018f2215da974d2e926014fe618d9256a7eb05641b353f38c2648ca358c6b10ded48ce35b8e828ed34ed43b44fdb828e13e27e6c1410fba23b40b3828b01993c1603d829a9dfb3f6c1668efc958348cc56047c380ba51343e180869dd73f3477582c91e093f3616f82cd1f99220e4418482a79b14c4222916ea7970b741718ef4a78f050c9d093c38b12059a9e0c54707763a9a9dec5570eb54ea61b680cca7470fdc222916c82a7054c25953a1828613ea9c7c31b027d4e160f48366a6ff0c3c18d8b2b26fb05041aa5379861e0d529b9c3ad15914dc63c8936689f7104c36384faa6db21446e95367840a50020d6c1fd035a05927b5cad5075a2e523d1cf6b0f45400e21d843920053a2602e8e8929814d96081815aa66f0e5c0fd53198d920dcc37753178a921d0a988c7950cc1043e08781faa48f491c429522b8826463288fc6c9028248aa799d11f1e723cbc2318f328b0f00cc2c3843900ba0892914c16724521baa97ac15906c93c2e71f8f0b08723c4a96cc0412471344e68987fca59745ec21a918c8f8f01043e34e878066010474340d78bca035a412c8250ffe474a6e4c6b118f91f1ea168dc8819300e406487c723a5074e76581b7a2f610dc8c641b5836a074c0db52c58e1222ea65bc7770ede32da960c17f25d506c60ec81b0a56f150c59852ab8a8e376491981b6a53b01dc6bc529b95660de462852998322479a944c7931dc544ce2e491de9e773cec1739132a50f08b4150526f80e60982935cf6b1d1549a61e080d29df744c4755843b22293b9e7738efaa4cf190c707500da01a0b9c777526381de477a80ac2e72029497e3c88e60a49f121c25a524d997a477a924c4391de1490603b825e8117498c045523f9ce209c47e34edba0460b3c7ea4e779cee3b6c1678fd708723f4a77dcfd9059a3bea73bce77059e3992773c2e7059e3b9a78ac79304063c5291ac2031b4d47569e785768f473b248ea8eb8830f061c3d14ebba3aa3aea6d3c3dd1b4e215290fc76f0efa1bfa904c14d24a1480e009801b013547ae3c586c9028249fa8e4d02104e63f1a8e0c791237708142bb51839b562f928b4c88711e144ee0a08660902b00447fa4245902a0912813c2f31651403e03b842e9feb02ac0dd80d29db7409c76d8e769f770cbc1b14f6fa006118c8074f479ce2401c21b90109e4b0de45e24f15a38650bc1ee4ee586da29f230bc76f0efa1adc30b86f89dbb2ccc76e8b2e825704ac2bb4ee384064d9276fc39305893b762098b369db710e480a4ed784063a3a76ac2071cc13b4e0e284f09da34c742bb4ecf882613ea760c2071d1d3af60f880f49d6310e421d91689d4f4c843de8dd29d1f1e549c38dd29d134aac0434e838ede1df437b4e619bba15da72fcba7019b1b2437740c9819a000c0644e59806a396272dc06d1b29396604392631165395e59f83af165939567a084631e79394e2328f469c3b1b2441b8e1c9ca3077c0f580f49c9b460c8d184651edd39261d293e1032a034a723c0350876016c70c8cd9010d38ee10581c69c3f2cfc1d78b2d031a387a71cc06d085d336e38593c687ff336c1ff4e379c6e0b941718efa9c6f3bb417390009c6b0384719c20b01e938c607d84d89c3f2cfc1dd8ac89c3b23a43754e1b83462172658c5bb19612fde3418bf69b2300e46c84c998b66326240dc3e9103505a6102816880d308140344e17843a4e82708c5b91e29320e2d88c829bfb16e46fe4cad813e32b210ac03f0429340601c8d00828b1e2c0a2429d88c60a72707c52d27e5382e2d994aa9c130804a074e038f1a4f32488d435122124e6100893899ef170467b4b118a5e2c426e0c03b1b810ff62d983fc817b0f2c05e40bf841e02fa6cbc03b1b2d33762dc8cdc9bff0b64a284dfb81b64e3a6fcc18526cd37be29a92d88aeb159c2ba4dc98b8237226dcc2db1b7135a60aa8d688b0f00cc2c34d378a9634da6f4c3b528253766100925e91f30f9447c471787ca1c5a453c20f114d374e3ca91c09aab011c6aa44db822e136a26ec4dd258137362b791ea9b9301041ff4dc7860e0c244b44dc58b66386a6dfc5c1098e33da6ded40304f60a2473a4db9813e188415a4db785fe0afa683c5b30082341a6d5c6e32795179e2f385e90f0d325e1348c969b53171ca1d449d8aa612721aac6c906a9368e05680a90605367e99193cf0905127624e8d93831e1482097c209025d362e3be87770d2e4b7a6bec075085935e62f7842e82af1e143be857102ae141c6b6c07103f535a612783649ac30a1c14694069abb082c06f81fa9aab0a549304d458ff609b41348db89a7b4ad4130814b262d24e62979322926f24dc49c85aa958b081c1018ac49a6734cc2368463229934ce89d8467226d34a62a08fb89a331974131451b816a146c22f4cf7808233da68ac0ad058931f63b787770ead31de3cb86f69647083447f94150ade4f0a590c20926d6) (ReplayFast.packedGroup 6 0x1a5a9ddc75917d14ed6251851ca727012c09c537f826605d29b3c55517d94d0e3bb876f1d821bac1d486990e5a1d645d353318ede1df435486f88a030fcc1f78500a63b0de4a3052e9a6ce04449dd80cca56f248449185aaa50f26e44de85aaa497267c4d085aaa39326c44da85aaa027268c4d285aa8da306f406944f9863e0d8a021c0430135051e36881470eee1df444c883909f1402e18f8904864f0c9c1d14fd9840a046c98e92da9d1f050c25a93ef09863b42730d013086e402a6e4c6c7112a23a43774dbd9b562cda5ddc21b0432492a3edd1c904fe2eea27cc4f90fb6121418786969777099c82646f1893e4a52376c6f10ec21bb25a8c51d032e11725a1cdbd050e500a5a0c30728f51c161848b8882a719a4382815316862eec5a04b4382a62eec382865f28992d0632f8b4e8e0b2d0432f8705168609949f994649687054c747865f0e0a0c1c5a093f316a11c165a0865f0e0a099495b470582a63a3c0a98b411686081c3ca865f0caa1df45998f2501b63f646cf85270e0a2cfc3288dc89687197c3b7877d17222ca430980990df2174c1504ac18f1a2b025a0ce610616054c747865f1cc2054c10383070f221ddc3b7877d276a15dc45587e916822d4c32886bd196e1d5c1e183c70a4e2d0c56580c310bd2d063c882070aee22ac46c83b928da150c321836d284e2d045a1831b120939863c881530cbe16343be928704ca0834a28860106120ddc1038e610d921b1c5c08b8b029a4bd49a4825f02de004400d806f025a034c07a528782a63a3c0a982070f22197c32a877d16522ccc2bb88a910fe4d847ecc411272a3b72747c615177702649434b11875e1c2c34f873c9037206c17d4ac18a8615ca440cb3316621aee6fd8b388c2f14f42a08ada899f2a5c5308a9f099b080430b429b95824c020a9c6670cbe054c2678b1114dd054e267829b0cbe1ddc3b78a9114f62a1432881530d762a3454187570a4e15442ab8a8b14be37ec2228201110221fc44f88a9266221a20a9c4cf05362a44540865f14f62a1406d856d0b221ddc32a877d150e4dfc30a8a83151a0fdc29e8795040e15dc6cf8bbb115a22a42088413151e224c43f8a890a0236ac283938d02a6121453e813b08861554266836d0f72297c0d08e8e8d6308042a092e88c2f1ac498044cf8cbe185c3288fd9099e2c462c7822d24991ac645580c30fd22c42267c6170ca23f6430a865f2686194430a84cf17ae2eeca178bd8899f18543b7877d0d62194430a84cf2726518c5f75393840619543ca8577115221fc9b0841108262eeca0794691dae2f9c1b58dab17492eee3b7877d0d61054e28381530a01133e10187770ede2f0c5dc8bbb0f2a133c5de86bb0eae149c2a8932328fe2f02267c79504061ddc3b7853d0aee22b445488ab112621fc3f48dfb271a2f04221855515b24bfc08d8ba90332149424284cf099a1a642328759075206d29a1cb8f285e4d0a7eccfd9060e3f6432f93930c26185c32887770ede17143ac83a90eae149c7928379282551fe9e78dfaa727185c3b7877d0d624e4aa09c3091d4e2cea9c9c65f28c63c927ecc65f0c2e3f64328858f2726172492653938c2e1dbc3be86b10cbe185c7ec8651276a2d3c3bb876f28ca4e4c35d8759075251a29c9d465168a2d3c2c7947b249a0fdc2ea917b05ca51a27ecc6510cbe2ca41ba9413171d185e14d865f16a6199c9c983070cbe2d4c30b8c2916a6163c615946907520b9416e82cb045a3f629c9cb930c2e397e5e38bdb0caa2fc410187950aee22a443f936108262fa420888ad11da2fcc9c98379087236ac72f539397e22fcc0888dab174d2d4e9c9830706162d4a9c9cb9306122cfa926d24d15893b6e6fc93931bf52b165628eda9107036c0a38882a48f1e2c1dc8203248e5162a3dc30b169551b61dc8ec0969f0c1c1858b4ea8b30ee41bc9276a76b0c2c5a352338b961bda550d3b5284d11061838aa0853711041839459246619a433384410cbe163c2c6829b15295166919861708820c1ca2c92330cd2199c220865f0b1e163414d8c0aa8b311041838441246619a4333865f0b1e1634a358c0d053708b414d9458a8d70ee4a34c3791dad48ce220865f246629be185830714dd48ce334923328d1220e20986d1110551a6220865f28c65196185830716a1518e1bc802e968b0c2c1838b44a8b3477c65e80ef1cef39dc562c2c905c24222220c4410cbe19a4a2c86170b2a164c2c687850caa1df45c88bd917de2f4c5e28ac50f1e036c2a185771b3e22a4209822d10fe2f9c6fd8bed05320a84035809501e6098c9ff815911fd516632f8441256f4fcc792500f997a0b0c05880f49e4b2cf41848b909c3f514459741579c7210ac217801100e2055c7fa80f4923f1e3433047af8e521ebc29b854317d51c1695b8b3a8baf037416144419c3e185432f858f0b5a1ddc32a8f25088200bc116829904621e2c1e8837907aa29ec5428a83151a247c06d85770a86367c45493c9082a207443f870b0e0a0bec40d84808537403c71c829a88831ddc2c7865f1e4a199c70f86150f161a6401786e906f20f545468577045a22b42eb82a110da0fd403d8440a8ab0eec5724f258dce2a045e18f251dae0ea41d783bb17522b640c6820b27c20e8c65e82c301620c6c07a8b9700f60442a28c3091709387e32f937f1c3e)) (q (ReplayFast.packedGroup 6 0x2fb20d0cbef0a8e0eec3ca820517c24c8c9e0811b115a22ac98e87dd0fd22c340da84f903b202ec0f081f102c601ec07a41478cbe054c0a381a10475162622281850e221e94340851684772e3c11d8ae517ae036c2b689b1136a4b7c10187930eee1dbc32a877d17a20f1ca4f86ad25f61d6c5d98beb0a4e06146fc8711114a213c45e87e50d9204ec27c8ba284772f5c06d89b1136a4b7c10183790f261ddc3b786ad047616245d181410ec61d6c1d483c307ba2ecc42b817f29011d8e5e88bd70ada26d44d885270aa22fac0c084450fe61f8c44f88390a220d54340c485061e362a2c4c9b1136a4b7c3568bd117ae1df418f84f927e6362c0f48be5090a128c09f940d17d62ecc44b8539113e37e211dc9b1136a4b7c3568bd70ada2f7c08d823b174605040b287d9106e1ee41aa817b02fe0c3c09f8bb2847726c44da92df0efa0c7c27c8d8b24ae04ec2428be502ca1624a0641a1828e1ddc3b781a1078e08ec35f93bc8477051c0d083c70f22081432f815306f208ec34086990d5a52a436486eb11e21ecca00468186f206743c882050ace1ca43bb876f0caa1d6c97d85271d4e4c8c45688a90fba20e443f876302821b240b2835511721a0407d838516bd08ee0a9865f293e197432d877d29060e0c356901325be0fcc4ce823b132a373429e8a7713590e0e3338db484770fcc1f78ca31351068610281470cbe054c11d931d070606844608ad50282518ca008cdb15c1230633a86bf096e1e4410287290cbe1ddc3b7946907520eb43ad85270aa24c8c45688a90fba20e4476887f0ec6050436480cd02ca0d5437585b101f60c6490d86a28ec72e045cd8b991bf62e820d0c65d0cb6492ca5481410ec64b7c4c581a112891d8e4c681a1128d0e0e3c882050ace1ddc3b787630d5a51a41d4875b0a4e4c8c2ad88ad116a20e43d788c115ae2b545698add02820d5406d83830fc923061d68b95293a2eba3d7c323275d1d8e32e865b202652a40a08fd9128e251496f423b8cbe054c3bb876f0efa520c11d86bf28d20ea4383c6670eb108ee3c882050eee1dbc3be9469075252bc11d86ad063e1d6c34b8527090a4c8c2ad88ad09522264a068bdd17624bfc570423b8cba196c80992df128e4bfc4ca417d8cba196c80992df25b6251a0a3c65f02a619543be8147136226d45f8879306f2080c96f8bd70ada05f4a4f8bb3075e0f7442894310d921b1c5d18be502b213e20bec56d0cea080c1bc879317e22e3c4d789b30caa2b941dd83dd10aa215c428883911da20743b18ba302821b2478a8355290250c445c823b02fa1c1c652869d0dd51d8e06d87770caa1df418f84f906c204ec0f4823129020bec0bf82a3074e2eca0a3c3790ec6197c46081471cae197c105813715c61e442b3865526da1ebc4c892c513294db63c88567131e264c962c6c9075e4db23d7c65f041604dc571815325be1ebc1d78b9502820814a3194011762336e9bc88ac95c70634a4447af8eee4b7c75387af0a4e364a0a3c8c10ec6197c0a98147174e2ba45c98bdb0282068606d81a0828f1e442b3865527822b544a3894502821b2496f8147061e0c8c1aa8cdb15ad051e4a2894725be1abc32a93f31b162b842518147258a2b8a460c76302a6230409b865b0cba528c4e09469063e1abca2e54a38efa520c3bb94850f22159c32a94b507e60fbc4ca8ca3075e528c4d454b58eee04dc0a9877d25be0c7c357869709461ebca2ec3a906851ebe3d78ea69cbf0d8c1b0815504bd23063b1865f02a61df432d865d11822ba45c98bdb1382036c27c813b034123060a987770efa4f044a3894525be0c7c35793f30d2e2b8424284b48ec7197c0a9865511824c74a2e949f0ec6395e72f8b928ec708143b18e57028a1b24a43c3af17291d8e3c88567290e1d8c3648baf26db50c49b6549f831a0f04a50545d8f220814a4f9317a96205143648e1fa7822b52460c3790cbe196c3bb94bb290a0b0432e81530caa1df470f8d6911824c5c4e0831f20d651748705317840a395c0a286c71af20ebc6d58bb09caf0ebc5d748c18f22159ca5a831f24ae41ac8708e57176e2fa46e983891181395e3c885670ec62ebca518bdc9c3f08145a993171cae1c1434f853f1c3d4c5e98b87630e0952ee1bc865f02a63b041d494af29762ba45db92ff17c552eea58853f0ac6449aa5ad0130ec6270270fc575115a23b437686011c3d52c69e08adea95f196c3bb831b295b52841d094ab832a0b0a9dac8a910fe37ec9c68a8b08864a162a893b4883f107c942549fa93e2ba2a54c991131e4b7a4e0c9bf138216aa974c20528024b7497454a38e16374c460c6c711814de641c937927e506863c882050ace50047608ed1115206843dc52e98f224ba2a50c65b0eee0e8c1d2821d06460b0c01392dea93f2e9c5f1949d82823f62a4cc20d0f0a1ddc3c1876f256a098c037814b26a607ec0b780bb02f6045c0d7548d8d6a1beaa44c77707824f849d381c6a90f2e8c5ce8763174d52160c683c106360e8aa41c219043a0d820d8c1b102c936d63bb876f1b6951ee47d873ca8db0cac3ac5463840e1e541b6857727de22b2a30c323074551463c5869f0dd5394e8a88e53227d50be00c802701a5364e2518d92a827063409f4dc99b924e82a07d12b221e11c479a53ef91da051c34c93eea7e71ddc3be849f0d5e) (q (ReplayFast.packedGroup 6 0xfcc1f8851d13ad202632d8777182620242518b50931b117428e48c193964b7a289d2df1b164fcc24284a3281a144c61048a58a8e4cac70448818c620b0232ac2050a82195408d92db1fb20b8c45581d90fd206ba0d8c3b70236152c0d84535876e046c29a81b09077190c91547e38fc60b94165906e8fc7419416791068f5f0b3c7e747a5a3ba4a7a396cffd1e991bc619582a08cab3f640ec86548d2f154c6c9465582364baa30bc37325d112a6a0086c71bb90d561aa883b106e1ecc3ef88e90aea059426486ea828f051c2548619243d13e64cc89970b5512a632f865d02a6196c34b81470ede1df435486690df105f620987a50aed051e32f814702fa13e42548f2489f305f40a3865f02a6185c37886690132083432a877d09f21cb45c78ba317ae2f944418bc28e5b19543c887af040e1f8c3338577115221fc396836d17362e0406d93288e5b1b1c3c886550ace081c2bb88a9117222b447688990eee1dbc76086eb26860ea434c872d26ae1d645ed47e39332265c5cb946325bd1ebe3c885670eee1dbc32a8b9f040e1b241b685770cce3b0445688a9075223b445c86eb0d321cb49dd47a5a79e4d82378c65d0efa1bc40a785010a0e4b7c383c01f085d185e32e81470cbe1df4a2687a50c2e1c1c049934912251e9632e865b02fa051c32f81530efa1bc434b46178cbe185c32e865b02a61a5ca3187a48e0f051c0a6817d041a04cc0b74617966e0c245c544f9829a24140b78331054112a604c937e870b0264904423b8e9e194a0bec17d17de2f8432f8f2502a6196c32e9287137a26e40a3823b0e0e2b9a11dc795040e02643be854125b622ac3f4900b0c2d05f60a384f90cbe054c0be89b1136a5134106809904761c1c572423b8efa196c32e91c920162e8c1b686c90f262f5c2b68b8f0eee19540ff86ab17e21ab43408bb3075a05fc1ee885510ae214447693ef290222e49d48be502761c442fd816f17d60a8419884a882fb051c27c865f02fa0db41e88385025a08ec4c8898f16421e921c2c2070f22197c3be838520162b543d2854125b6026445587e90c2f5264334829e893f04940b743858cba196c32f81530efa52a434b820d01320534a41890502de4b7c18d8117128e4b044ca417d828e13e40be812d04760e142d285a71642054c32f949f040e1e442b387770ede19543d286c9028a2d4c1e386ad25f61d6c2938573115221fc45c849f0612220224fcb830e222e321c2c147025a197432d865f02a61a5c04c8174847704b4104865d0cb6197c0a9877d029a402c0b780990d2d05f60a9865f040e1e442b387850eee1e0c3b786550efa08ec98b849f02fa1ab434087e306121ebc04c88a515aa2b5c364861726423a9c45688a9075220e445c8759070a19949cc8352914b026410387850eee1e0c3b7877d0a824b6c75388ab07521fa43ac94990cca0a7a3d7cac90f5e2cb23f1cad317061ebe2a083ad1d4d1e965c08309165505f632e865b0cbe054c34b809902fa1c1610c8217052d05f6a54879102fa4b7c45691d911da1c1234bc6970b56371c4c54697931a0c244b6449f8cba196c4e08ae90a823a9c1d483ad093e2eda11dc1530efa0534a41900b06c605f496f831b116a251c11d8859075a374a254c4a90d2d13e632f815317be13e432e865b202626944d1877d20162e741b687070cba196c8098adf29622f8c3408baf075a3b023b1c27d1cf91c1e0968b208e0b4ee49d446ab83fe0eec93b8cc328a11a061e1849e836307f40d883dc89f31c1459a449f8cb61ddc19194ac893b046c10183bb0a9a49dc0d8c85510ae1f743f681b08477264c4ca92de834305043649406828f197c0a987770ede19540a38a7b1242248c5478a8d25be081c54281a10476297c35587910ace2a445408577115221fc9b0841108262a2424f849d19462a2c53e87091c0108ee54282070f22248449192df0eee08ec5488a830a8a4ed4991423b840e1e44490892325be1df42a393c126460db445686af14fa226418f84f927e61a020d0ca85151a081c5478a7b0eee2a1c0d0823b15222a0c29e8575115221fc9c68dfb08861554545423b840e1e4429f857511562364588949f14fd06865438a8501b62a343c8892112464b7c3be8a5f25b61504456889903422a44356823b1d4e0db453e831f09f2495c340cd8b02762a24242940a84771ab452f87770ede0ea41d6875b14fe1ebc2ad41a18f224b6c45588d9115220742a087770caa1df49e08b1106da29fc1918a7d06c20d8c11881e905f60a8c1d341478cbe054c3bb876f028e26e44de8bef1e4a4b7c0d08ae704761a04355c5570d5633d2340c20b137226f496f877d17e6527c09b86af176a0ebc76b931d1ad213e418f81f106c20d14115828f27fe033c07a423b83422b9c5ec8bef0f2a08145c8877717c208ec2bb8bd3115221fc9c68dfb08864d9a11dcbd90f2a08144dc89bd25be1df45f9853f264622b444c949f176a1c2c1d78e031d4e1a6498e84f9063e04ec0ac8d8b17ce121427b8413178906865c88bd901b62fbc3ca8205137226f496f877703422fcc11d8bd30a8a4c8c454887f271a37ec221928517d908ee4dc89bd25be2fbc3bb876f17c24bfc5da86ad07861c1a0d0cbef0f2a08142b389b9137a4b7c3be854703424c8c9e088b5263a13e418f86af0276362c3f284a30302) (ReplayFast.packedGroup 6 0xa84116822b23f226ca60ec619183926ce74b90b7218210dc4d94e59a17a430c21b8e9a9caf430485b843521a9041674b90c121b23f9c84e8f8500ba04124d9d0d71d2e430486c90b7218e01742db89b29ad3369c6b446558caa0a82704c4632535380e7f5905f05aa437a700d05505aa3f826eecfe305aa415a6d3d1c520c20b447f64d93a0a60b6c8584d8b85ae471c8304d87a7ca39426b4d05321620b547ef46558eee1dbc32a4d298a5e317a57ecafd076e0eb45d44afd95b20eac57e4cf58f2605fc11b4cdb842e08ac0154cc38eee1dbc1e1873f0eb21d7435f855a994b4c747728a8e98fb0f0c1d24af994c62be2615c3ad076e2eaa257c10d095d298e1bc8a629853005c01280d295e3081c1018ab695c72bc45714b0d830214bc58647c78b821f1a555c36d06f22aaa578c37915e1309e03f8166984b434c85b90c718fe4342611d3870f59308684e8c1fa1aa1ba486c4c1d8ede1df460e411b823634a260dc20715ff1e542bb87bd27ad2b9660d8aff07562b9260ec6b50df1306e1db83ad17653066a418d8698274b8ca5592ae9823457c374915a94cf081c10181ff14cd2be657c836b14d11e163c28328953f064c54f4ae395c624fa600c1e903e202e48f64bff8d3e14fc9e44bfd8f1e0ebc6fc933f284d2fb6031824697c71ab41a34be1a45e27725efc2070aed2f7646c873a89531e442544bb18d921fb254cc14d15312ebe0968348931b0c6c4c683a2971b1b241b68aa48fdb1e4c76a41b58fda06d25c5c3bb06452d7e39c83be96a33c041798f0e96231f2c06342fb81b60bea531c36d14c50a6e0bf829a95e30db44944aefa23244a421a910e95c70dac4f94aa18a8e2a823c2c7850f06042c0874ae1a2623cdc2389112887f065494c412b825610fa56fc041007a3e9a56ec79307b92b4e35f875a953f2a7c2924aa58f26369a54fc523094a158a54ec0df00f12a6e3c99234844b00cc1128220953301cc68c4a8780ba016c8244a6b9ad24ffa530d1771d8e10dc8c449dda2b644e421d8eb2938f17bc21549c183c23af24dac0df02aa01e24d9c4631cb11b4681d82f320c91a062dc8e588c5f18bc22e40a9815602a40fd407180e210ba0d8c0ab0da1025e04b81b102a61a041178047041a054c117925b00a224969b480f4907702cc0fd480989821c5a24fd1ed093e00aa32ac75706721d72251c32b074d1106170907a812f11040d84091841204b496181cb012e02440c4818b0056085c10e833e88830e1404c820d0cba197c33482a1053e08ac131801b029605bc22080df26a511063c2878301d207ec18fc1b901a506c632f81b1063e29bc0a3431f828e197c0d889b30cb6054c22089b50cce19a418f8407249a195440482c110a6527c2514655860e2a5c1fb8a9a894729ac2b191b305ca128a18fc667028e06c432f8441063e195441d86bf1b69195618f818f0aa6147c32a483b860e081c5528a97153e0ee493344cf8a862b049d58df8863f199c0a381b10cbe11043bb876f063e1afc63e87590a4e15441d48307099d0c7e33381470362197c22089b3136a270432e831f08560c1c5528a9710762a7218fc153138e24944938aa514c24b7c9e093f306da0c7c54949c7860e051a4e0c307153126d61838a9493670c1c55149af863604fc4c6c1e906c5217e1f983ed09cd214e32d82c105860f0c05994a0901341fc167917a8fdf0f0c16046af8096034c01181388d2f0b3c7d141b1828e0c1c0d84655826e054c32a81cf245e1a0410b92df0d5e13c2340c6670d0119563338153026e196c32a822b067247e427846818cb6195632f924d028d162691784ee894745648d88339224e1ba48da43838f16150c991432386f2151475341b18cbe051c0a983230362309c60b838315e2128c1d586968947080c60d87950aee22a444e884313be277496f876f293e0f1c3568bff25f6162461243838f2a080c4ef89dd25be1514061932311561fa442f868117fd06c6191865f028e054c0d883830caa0eac251949f17f9128e25187ee8cab30541bc82030f26054c1ee885710a2213c4218aef13b2276c96f85a70b4a30643b7868117fa0f1c35692fb0b12308a1c1c1470362054ca3483ab07061fbca4f89c7138a4b7a1c1c4a30d5a0e0a251c68115d506c60a3815303fa1e4c1bc83b707ba215c3f68655036227644ed92df0cb61ddc60a80c30946217c3408bfc8947305429385391846128c910898c83630de43c98c150362307232ac79306f207f40a383b707ba215c3d981530eee195475389390a4e151440447ef9292252c96f449d8d321bb2191c65f028e054c24e8c2b06462bc460b8c270772080c9a3870b0d2f527c5ff432398560ee4101878f182e190c061854f0fde2ffc61389df13ba4b7c70792ab184a046c1918c1f09461abc6c5449d8cbe051c0a9849d0d2e2bcc61483791dae0eaca4f8c008d2f054c24e865f028e1e2c4d782030772516442988d913661ddc60a8aef13b2276c32192df0d2e308c29b93d09367051c1dc865f182a307432191e2935f51ac0a3451385c611e224ec65f135e07f40a3815313b230a44ed879328b24b7c42a88571132213c24e8c1d182a190c061854f0fde491c5fe86990646144a24ec379093926be0a38379076e3b5a4d1c13b06cd2646297818123f923061f9941b14ad202660888091182)))) (q (q (ReplayFast.packedGroup 6 0x1b6c2d552c180964b0296dc2d51b054b162ea91f8a5871b5c94a52c1837e4cb218bc683062d4aee25c8cf6a557023492852719186530218ac5df00b6217404491f527a90be606d82f8855709a41a6822105561ff42c28314a44b0f3436c8786a39b03849128e6d80ee39b278bc6130c1e16aa77ecefd05be0b2478b5003a39a098a73ac5a10b26194a730cf4b1ea610d47b247db8fb6400c7304e6d8bee10ba735d27104511f6e73a8e6b086a39b2136c7db04d94a661ca93d2a483197c912924106014a162cb858f0c35491e2df944081c7006c071826124491a46326924708b91a36348868d0f0d499e26284cb1ee549362e691f8a49733f4326924781c60c0a920c0e30589403e2e6900f23f148d62f682608d0f1a1c34287869b671c24299873a9b5f036c95d4d5b9b6636bc0fd46659ab63564332522b8daa1b4c2d552218f364c3436986a70df11bde36b86f68f5b0de43d651fd841638ec3aa81c8a3cb072405d82348a0f1b5c28351e387824f828eec5970b3e12cc00e842ea1bb3a5c86a843b216d271e21589c7217317cc3c348238f4625d2072d42b00560394035830485f319649c6882305f11c1e2ce87069f0f265c4cc802a89f313e485c90dd09963e1a7e0c5330d3e3f02029c053081118ce3198458a38f1ddc8c4c76b0ce544963c98c23840e308a443c6130c1e234a411c88710454436308861511a5432e2e084c101fa512a85fc20f04d6016ca3e82208b5f01742d7828b0bba42ee21c8c9ca133332c71d8562a11342ec793846521951f862db87e0990b081c6424a778a5229da63ec71b18f941ee1b9937ca01719649b04b038dba402a2aac7190aa922ce37192f48edf17dc92046bd887222fa210c3e70841195e3c5865682af428484b8435213104163348667020a055c83d820d0ede22cc94080eb28764ecc09986bc9167199c83d820d0ede041404688b3012e055c6bc8b031cae2d523b7c7770ede1df4482814d27d205cc19a8758a0f722cc08281570efa41ec024809b00d6244c477802f287541ee0ab907b1166025c33390d7213a42dc7918471157d41ee077810496ab2d541bb8369186117c62f8865f26911e1619f875106891af62c886bd06920d141e18784a0df1d543a78348a0cb419414182771f8d41968108269209939ee8238269200d2c0e4598b02957f39ec1bb8abea0c345dc7b1846523312afe1ba8abea083011c956503b973a08cc5c4401f802e007c04d4fc980da35e2136cfe721aa09b48194fc38b9a50ea1ecc16725da0f627d1c06b1f453e267608c6098eb14e42a28c749f030edc5874eef9dde0b441748f0889f313e47c484c51f0113e626484c7217d04160ab877d09f2199c3348c1d13824944082836511de2c0e04b909c820b1df460e865f0cba086494e9013260a32dc72f8b031f920cb404b8ed7020923464688fc296c306040bf8b60a02717c412e500f802633f25aacb6b06da2d527fece93214209e48164ffb9b022f0a7f7c5b508723fae02e86549fb3083407a80e1201d3f46536837916793f263bb876f066651b2468c8d11faa0b6c77a4fc3a1123d9c16990229f3327049284b7b9c8610ec7974b5796ae0db45bd4f91a142425c21d8e929ddf3f4416b8eee9d533d0c7ff82d320ed391e1798e469cff47b4972422584fa089273dca7506f22dd273ccf8f1f3212fc7c84e69850239e2731cfc31cf639d473182771cd139ee73d828304d239fa73dce7b1d513f0e7e1828d04ea0a047e44fc39fb23f0c13c8ffa9fb30a1413590409f4717c412f4e7b84da39ea7a6cfef0b7e170485f4e4784f2391a792cf25099613048924f25a22e130c88649b384d626ca772d05b05aa435a76ad0b721b2132c7c24e999d320a0c7334d63802a358a763c6790d4513e633484f896930c1c5a44db59d3633d673382d51d0133ce16a8cf699873a5c819826b1fcd1ab686090b7086e3a5a27cc66702ae13e432f814702a64e9c67a8b4524b639da27cc66702ae33d476b8cc30cbe4e9c32e865b0d7a1ab492d84f91ad20f1ca178c291605330e3b787770cce1d5c0ab80bb19ea197c76b8db5274e330c3ac83a90cba4f9412f85271d8e3b546794cf599ea35e41e393e49daf430474b843921a93b5674b90d504f240ca763c77d18ed3af682f90af05a23faa708cea51ff209ac81f4cf587de35e400f8cb696071af45814cf396d62b3467a8b5c996f1ddc3b78759196e2c0e35692de8a6b312c6268c5116062ee455987930a69307635a8c769367016c32a48d185aa4792459c76f0efa5232429cf7102c23fe232ac03319e5022e4598035011518be77784371de1103619f87530689055e334862f0cce19740ab8e390cbe307404b865b04ca195435e86ad0d7e10344298e5721ae416c79182db09f1195639487770ede1d641e1888121ae416c86a8f23218216bc31082db0bba1914468920718421812317c0ef02af197c60e80970cba196c3338157138219a432a862f0d7a1ab435f875310a6101c8568e9721ae42dc86a91c7087613e2317c2650eee1dbc3be87590de20a7c1508363253a3464116822b003647e431789b282af197c60e80970cb6199c39488c5274e19a432a815728461d4c8568e9721ae431c82d90b721aa0b6430f8463006a10ec708415781e219a432d88c5183a025c32e866704ca1ddc3b7875902ae) (q (ReplayFast.packedGroup 6 0xb5411a82291006212c084819d037e07046e78e2107022d7a084c05f1a960b542dc80410452200493e806101760fd410f82350096028c716810919ba4cb4702410985aa0cec6e783810e722fdc9488e211c26381428c84dc80c3017c6a58cd300c2346c16d84710c4216e491b925880c3334c01d847100be352c0518e2d00c20ce46e781a5067a33e2030c2db0ff6514c3e292131a8e36e202fc0a31c5a16e41e581e503da0f3ca4a8e0508c6017c6e7815f00c2519c6698109038d057e01d946719a5018602f8dcf079e0f2ca4a8e0508c6028c71685b900c2519c669810982120cf468d410981420bbc30f9259267a1ff440292170f96114c065850b076a13745fb8e1280c3017c6e783cf079652547028cf901f6519c231861f19a60bbc05081a501961f143e487cd242e48f446b8453024233746fe850b096e1ca42b08e2080bf0f3c1e594951c0a118c0518e2d0b720f943fd8211079a519c669803b0142042467c80fb00be07f43a98e21034e131c5768af71b8208e4993405f814638b41e783cb292a38143fd946719a6042467c823d08c632040f981f703ca07b40ce8d5b069a09c402f82ed0672346a02fc34d01f6028401d84630c3e16e41f2821101961f143e487cd02f2485c3fc879d247a235c189845308a21c3433f806100be047466e81850cb2057c3c7927e847b0f3c1e59495021233e407d946719a6381423187fb0bca37d415a823f047a09c215ac3cf0796525470280a10076118c30f85b907ca1fec108800f10ce21e4201821508a612dc709850b23ba0b02138c3cd079e2fd20fec3cb07910426051833b1c59028e1e583cf0212346c02080a31a965254a338e0519a6118c050925905da2c4440240a38212346c02080a3097e384c0898d8d0b721fec31082d504521ff4909817903fa13640068d47056907f63fd81f303ee07940f68183869a356a084c0a3097e384c0898d8d099633e42628e210d3218ec3fd81f30ef607dc3b981e503da0cdc3ac8dcf0212334ca3381c11a960e046ad834d15e9042605184cb19f212fc70983371b9e1cd40898d8d0b7211c417781091c0a525c6a5864b23fe37fa084c0a3099633e419b8dcf05de00ec23887350142337458888d4814716e41f283cb079e028c6a594951c0a187c231946719a600ec47c80a110ba219c43192170fae23842298451021233e4444861f0ff6084464081831b1a044c709867901fa125c763850f08421fe4350811f0d8e507439885e12925060e0bc82110cf603ec3fc879d047e1362084c8070ff6084464092591a360cc46c6867b0ff217942ef85e30bc237d47128e5b1952016c007810103061a84351878b0e561ccc43788bc814716e43fd81f30f02028c08485051c261f842388cd301de32a46b7805b04e2345c72384371c4a35d46fa40a38c4216e464087fb19f207f423888f919e6028c68d93d51b1907f667c86210b720fd41f28c810ff6334c11a8083009a363433d80fb014619ac231846d09ae381470981fd0f9e1e7c0ce932c83fb08440bc88890ff20c5c18c8d0b288a17942f18389269a225c9aa40a381f619ec01f83e504222174433886302f21fe43eb80a311c2136418c85e10f3e047c35086a302fe0e240fe91ea89af118c2368e051c4202bc28c845a82130424430847108c611b46698e051c42146426b94710b3e12ca430ccf31a3616e443087fa8fc333cc68d85b90ff61f84430c861080635bc17992112426233c552486190c249f4552c6211ade0b3c93a83371b9d1f866798d1b27aa3634080867b0c4216e41f287fb042233e401f866b10ba219c43181790ff21f5c47083170bbe178c3cf811f0fc21a841a681fd15494f5631085b907ea0f943fd82110662044c0418cf91c2600ec04f88f901fa19e442e879d24261fe411e8db8a72312fc2628e130a323882450c5990b22186a442c571272114563478328846f030c11b41d7888a1c440c28df90a2a22840eb888509014f4626f85d1081d4f3e1e393bd8416072a9ddc05d04e233662f2808719b24f523f2c1410fc9322e3fd8c8b04e2340a9dcc1e907454eae3c781810a7608da907c52b088a145699193ab0a2940b6231920e9e4b1c7ca304e938876345a41dc2bf016220ea135c26904d63a4a734ce69205939e635a86fc92633c9473c492f926224bc01553b582020c5a9a1c30926854d969b281fa9887168c2ca86529757310c5ea83af1755310e1dc83ab18854ebe1e082bea37f16e42d985bd237d46e62d985bd23714e1e887912109823e4a8c7d18f22cd4df66d5876f11654de630c80fe821f0f340a8810f26db1b641b1431d863a0d7a9b3d39b038d4d8696f8672a6bf08e43ce4241854e1ff400591f5048146a67de917b098246a29a3c65911054bb635a92eca6870da4119902c8c97188432552c580aa4b12122c2f3048934362df8d0d1d8d3286056804b19414cfe3c18771249a19ca3b4c78d0ed1463e8c784bf230d4cd633c8498848b027c99a857b0af2091415a5335a3a6344c3fe858124260ad2689cd1323a54cae2a382012791225e44f8896a653080499a4193832e064a98ec20b03994c5e19983a2955b0de41b68aac8d570db435552ff8b2a169c36052f58ba2101a0c9c19300554bb63cb86faa5d71c64292472183324d7a38ec71d0e4216aa974c5bf09761cdc76346db8bd2) (ReplayFast.packedGroup 6 0x28c00a84088147057c051810900f6341408b863b01764a9c20392f50812128487a40a3822611ac23980a2830711cc87c415f822611ac23980a321ea130c97a90fc814743b405190f8822716442034109a7663a7a051c5190965027e1248304813b1b649a5408382fe0ed40d94061850a161a02fc46108ce45ea02ac7fb03e607dc0f281ed00aa36340898e1300be38840308dcf013a33e419883351a36356c716826925d216fc47288070106088a04ec0611b9e017c71080551b1a044c709877b0ee607940f68117035212f40e5809d1a360ccc716875b09d62c7a04ec0551b1a044c709805f1c4212f40308dcf035203f43fd81f303ee07940f6803d024248f44018d5b04d2020ca12406183da01546c681130ef6017c2908e2103ca1dcc70987fb03e607dc3c0832b065e0cb468d8e2d19f2356c37d85bf007a12ec07e82691a1a512c653853b0a8e0de463d405f80aa36340898e130ff607cc0fb81e503da017c7168679013a373c195832d1a3633e46ad85bf007a130c07e82692472512c40188e128ad017e02a8d8d00be37941e583cd0d160ca400a93d080ab017c6f2809f1a36175402a93250ff607940f681f303ee027c68d80551ab60d343c08773067a1bec71680611b9e017c6f283ed0ef60f2c1e68e210eb61cdc61c8c2f06f20ddc1d68ab116b6024457d405580c2373c3fd82110ef60f2c3b981e503da0f341e78cf901f6015471081cb035204246a5949528be519c7028e290eba334c1f480a105de1ce401b80a315f62bcc9af87c482131fec1e583cf02bd015667c80fb00be379404f8d1b0baa01846e787fb00aa519c34a91cb1a9638b425b84d3070219ec7098319106620bc44788171a1604242858e2928e638144158d6e80ab018418780550685057e6b7838105e62baa02accf900c2373c66981a503ca07b40e3805f1bca027c68d80550ff607cc0fb83cd09be356c987834d1c520bbc56a40a3814206ac23480ca813f01846e7805f1bca0f2c1e78083013e352ca2f94950582519c15f8e291c0a187466980130b7611ac01c933d0fa61cd471093d11c59027e0308dcf01061fec1e583cf0702351c5c1408385d60b440d38e2880c3017c6f287fb03e607dc0f281ed00c2346c04f833b1ab60d340418e2901460bb416a8d2519a5020e0308d1b0ff607940f681f303ee027c6ad834d0676017c6f280a328be020c6a540a38f021dcc37d83cd174a3294a3b81332871027e02f8de502be38a404f83e9201e381204fc0a319a6018468d815f1c52517c6a582d3013e017c6f285cd19f203ec01e87fb217e52420afc0a319a6018468d83cb079e0bb40c18d4b057e004c0af418380c2346c0518cd30ff6351c46d40a380be379402780610146057e187805f1bca07cc0fb81e503da0f346ad8173068a32942e886b9081d028ea338d4b00c2346c041c2c91add018602f8de503e607dc3b981e503da0f343c08339066e356c0b986fb194a018466994671a96020c6238e2881070b3c6b740618306352ca2f8e2905ce35ba02fc1f303ee1dcc0f281ed079a1e0402f8e2900c2517c6a580830146057c19c8d5b02e61bec6528183859a35ba0afc15f1b1a028c67c80830176017c714945f1a960f2c0f281ed1b9e071c16b81a507022b5a0afc0a319f2020c05d806107ea07cc1e581f70ee607940f683cd0f020ccc089832b1c5a13b497e8d5b02e61bec6e781c7163a069453140a380c20cdc05140838106028e6e7809d83e607dc0f281ed1966356a041c3f501063634030805f1c52334ca2f8d4b0ff607cc0fb81e503da0ce419b83111c5a33e42788d5b09960d3461640619a36017c714809d0082028c0308d8d067633e407d945f1a961fec0f981f703ca07b46b7826705e6060c153409d8146346c0308d8d0082170402f8e2907960f3c6e7823905d2057c11488050f96027417482290ffa05e4909809f07020adc5fb92910b0a384c70283190d12135428c80f7096508e668d80611b1a373c02f8e2900821fec0f981f703ca07b41e78cd327b6352c1c082d10556356a0afce211a36028c02085c10ef607b4174846f04524aec6df88051c2633e43e584dd195a148ca4b8d4a8147346c716815f0145069ea2f8d4a813b352ca4a862d058e381404e8465018d057e0308d8d1c5a01042e0805f1c521fec0f981f703ca07b4a2f8d4b05a608a43fe81791ab60d3413484d91ade002c12240a39a3601042e0805f1c520fd466982350146373c18892c11c4238143f584c508c2331a051c05f1c520f3c9ed8d4b00c2363433d80410b820b4445183810ffa200c5fb921311c2384c9488e050c5651cca38939129723882030c1131c2601847168679097e0fd4041804100be38a4051832d1b9e0ba4923866d28ed028e03083f50106017c71481f303ee1dcc0f281ed079a1e04a2f8d4b1ab605cc37d82d3194901860898e1307ea020c2e08699066a33e464984c1065e34046e7405f87ea028c716805f1b1a0ccc0898083066a346c709847119f20bb42608cf680bf028c716805f1a96018440c883102be069c68d41fd85e638620d3c3391b9e0e043fd81f303ee07940f6833d19f2356c07d834d0625057e03092130ffa017c96d8d4a80c3017c6a580a31c5a018468d81090672373a084c6210ff60b641c08d5280c3018405d805f1a9616e41fa821f0082))) (q (ReplayFast.packedGroup 6 0x4354819861b04c21e6c36c86fb06ea0ccc482892c917b48fc3b1c2670ec5228e2e091d2912f3da4232919e90df0fc41f9846109724642280c6c30d8e1404515486b87da0fc41f9916d097e4642431c465218d21863ba876b0df520be2f28bec90570fb41f98819a5fa45f47df84c12355205e4fb8ca314a11fae2958eda8fc3009c2d082c325451f4e1f883f325d51f2634c92d48d2b19fc34a89648ee70b149994765822e4b523a5c93b0e4224aa3a3c3f107e627ec3908a1e8e6f06742af473593e2328c52647318f2215ca395c3ed07e646c48d384b922f11c361f683f3026e13a234ac69514b51a8e4a68ca312b91a562978a568d170fc41f98d7a8cff19fc29d854714a519fe4b0852d12bd19ae335854d0a8e2912335c95b0a7e2582325c13709dd18f68ab9161097244f20ebc52b03ad189e1da94268bc70fb41f985e28c431b5c28045e3a34a45dc25f91b48bc30fbc1f9814f0a0517561f683f3234a45dc2608fb88ba30fdc1f683f108264f34525451f831e147a290c5490a62295a282c50512b514661f683f111fa28a2287c207075e383a282c4d9031e290c0c68a0503d6009c2d08a45134a0b1464292bf13a113665228511126a143c2908a05271e04fc4f5850509b21e5428c44d98e36136228cc6990d6a291c70e85188a43147c52185210b0f14ac51445218f2a147c52187110a2224d41029323115222749a68a35088a28a228cc30f063641ec4f5450f8a3e290c524852d0a1d1446104812d0395143e52485930b42269451486530772190c8b14505a63a16841bc836b06ea291c4f5897d0db20c6c1b0839f049232f2270c31b26d913764f58ca3148113663cc875a89ab16342cc860f26c1134e3848def0f161a7c44e947a893b062409381ca892b4f2c7ff40439cda010a23ccbf327822b9a021d2f90085117e1d78bfe88471d2c3a387868813172c20f43679ba63a9c42a852711da127427743118d1a12ca139d3c1159901b618d83668087108c03682730136011c90180431cb60c442088097092a117c10284090ce61e2421785770b2e22a4161887f1dce2ca48058b328813125403682730136011c901804306224f6420483cd0ff623bc77590271a7110261398311092a025c036809b00920114435807b082210bc2f9866f0f0e11e42048dd4884701b4139809b008e396c3b7826d084512963a48dd4892b01b4139809b008e396c24a4481866e05ca139c273062201ec20884a5040e1e542408309182e1354601448196de2d1c8ea900a84e709cc2118b4f287909ce0368fc909a6396c21785f3108a053c383867301d60834188886b00f610441f782070f2a12041858309172209cc9068b230f0e05ec38184d5180a483c60442738ff609cc13390411a45135e1d79426890301b47e48e5b085e17cc422814f0e0e024c339924d01d6083443583ef00aa4834591878702f61c0c2408b65241e2d9a240c5f30f0e01b403d841107de15dc45688a910da21fc21e84d7252a043401584810266102226bcb7920162d2a26ac6010255134e38387730eda0834435806d07de03ac422842f029e16645918505021a12cc0a79436894b30541848b728943151c100928e892b1dbc136431180da396c18880fe890348343c3819524f511e6211845f08f20814240853d260222b4436843d168a2cba21ec3f7087912065a08b3488ff189c314878688f32d1c1838b3088bf29bc536445382820dcc9f8445181b619646cf4423969e2cea210c2fd272e37ca20fc6630b5618b4181440f86b24cda204c7450e8e13c2203c6270c5a4ce2202cfff05be3d0a1f3cb3b15924f0459f43e590fe402a18bc3391da50c4e7b084bf1ed10c462f986d708650b1e19c86fc856f4c4c35142b5a08209b2155c5630abe1464276423d8c5a08f2153c0a1018d09c681f82f320d509166d180d2847f08fc1228fbf066e457a122c33d06723e7a11fd0251ffe0cec7b8423d9be60b040588304847309ec0fbc5c118f106be144827b204106ae0a193c328390366070830481ab11140c08869018614443b2870d0e1e11dc0d78479092a120423f85b9007e035406c841e835318b468a41a7829a49ba0c1c3a9253e24346c5415f8752057c16e8e3682bf23d47f682e91e51044e0a3867282131b8c9fa40bf8c2648aa032c04500d60a4c958809b2606186a029c47121ce11cc0328f8b00a6138487c40a38022004ca45842e80cb11ac0328013014647e48768bfb21d5028e05192c51fe5028e08480a30306134c1f38065002612dc10780bf0ffa200c44488e1034e06a407e86790226057c21184968353481487b41a787ce177487a815f8b6e19e431e8ec68213028c0c184df21f901960518473034e43d4084806500ba4b1405184b708e643e47f984df022643f2032d0eb00ca163c2cb91f9002210ba084c0650b1e0422032c0650146060c26990f480cb11cc03290f8821350ec74f4065814612dc26f92c5021247e4032815f08d633ac0d4845d21e506a605184b70226016c81c8e6d21d5057e02e815f21f904262e890fd014611cc08490f5034f134c87c410987da028c2028595021200ac02b85d5096e057e7f9811381fa0fac01b820f017e364446687fc8213028c2e885d5096e11ac239810921da03dc22f850b1fe643f405f87fd11124cd487a410989a6129422f90ee8147) (q (ReplayFast.packedGroup 6 0x3248039017257a225c0778ef50076028406387cd10ce17fc6cb40c990de017c01083ed00320fc41f9872b01360994064916d22ea1434484866b09ce13a419a833b21ce44e468586830202224441a880706320884111837f070200e42dd890fa0fe3d2c0d4917a8cd7290c345851f0cd62922484c3f307da45d425d84bd22fa3e9c19d91db119f44e41e890b68193017c00c80210136099401483f30b8201048e9880510ca225c20184b70972131c7db8139033a03bc0648f60912f017c1f683f101de1af2395c86f0242017c03d85930b36026444b872b0bf6186c31088cf121212e448789830c8e081c3ca812a921f0fc413d8cf708c2431a484c3ef07e6461c323827b21a1233e1f783ed22ce191c466c27b216d1cae02f8099112e0fb41f783f107e62334467872b086a16d4141916d22ea03bc28686bd1cc22604064868b0a9a2622467c05f0132225c1f683f3119e45e4141897d026613a2467c8cd07da0fbc1f885c1008210d48cd84611cae100c13d942c919b0fb41f783f107e646148b39187231611842e0804109720a0c6ce489787da0fbc1f883f3221e44748ed8aef008219b414e912a90df017c1f683f1203e45dc8cc804101de1af47b1880f8142031c3e588051b051ed652d853714a51ec61f683f1112e45f2159d19d056645b42358f4a8d7b418435e916d08d23d2a324cff3066a40922ffc5b90b66408c336902086270fc41f9919109823eba159c46305650a068cd84651ec904860148021004e00647c3408987da0f4489c405f80be285c044828107da0fbc3d1866d22f6048417082e50626401a090c3ed07e202248b683ef0f4619b48bd861f0242099402f8eb907e645d48b383e30bfe401c148904704221794324917d0cf216dc3da464981120fb41f787a302423ae402f82650cda45ec1f8916d0c3e17fc8038291208e203c8b387b10e52192446791f5105e0d3419990e68f63203c3d883ed01123ae42d285930b42166c360833d26fe4adc0b08fa68bff00cc2ff480f87da022488745ff8b7617fa3d8c05f07da0fbc3d887a3142d1ec630c8120862744e41f68089221e3ae41f9833706723e9c0ba890f09da24d2090c3ed01123ae4140812100be25e2090c287221d017e04483ed00be0c4c89c405f81120fb41f8916d07de04843d1866d03a611ac7a5805f14c20714a17431387da022414083d1221d04860138029004200647c383ed07e202248b685a1143211143a3837f058a41fc99982a5139102260908a170626022409082810052008401385a100320fc47c3830713924ccc50c82c506fe1d1c222901705ba452a189c1210f62203c189942e901f1ec4090808907da0fc435e9061133220362c985a11a86477a35ec46108de3d62189c3ed07e606fc0e284e9143621bc2ea421f89820c4c19d8ee081134c1c090828111f2087c0148021004e168400c83f104ca3e1c18389c926664be450c82c5052209241bf89e50e8e02241e88ea5223a44a422285b30d7a3712044ceb32296440c8ad805d088a37142ee80888f63048450b42b388e23d6210fc12107de087c47c9144843f0a041f783d12231048614083ed07de0fc41f987a30566087c21b8035230a461c33681d302424514172829d231e130419e8faa82430fbc1f683f3043e10dc8c382b302420cdc50f83391f5643ac8c7911902c21a0c553421f8566087c01f8e5d05020cdc484421f8566087c1329306843f0fbc75f82b307da1e8c1f9821f0522298c651864792fe104c4bd421f87e23b0c1f98ec507de3afc159821f02420fb43d1828107c639f4108882f0bca203c40687b110ca49f433681d30b72187c23187f70806191c33c92b305ca08fa159c3ed07de3d1c2e088cd0f460a041f889fb1d863a9413d9239100249f433681d305c2187c15949fb87da0fbc7a387a305020fc44fd412187de0fb43d1828107e22a947a3812113f710dc13e89fb230904861f683ef154a3d1c2e088cd02420d2c14080210b360fcc7628e9f0d062ac4130826524723a941e8836d06d6200c75990cb11c2397419d8cef1d992ac61f98ec502021a0c1f88ec307de3afc10782810b420f8c45e8e7d2472018c3fe879d23ea05e405380a101ae0c647458e4b05e20dfca524aa582420d2c1f783ed0f46298c1f78aa5086e43ac88c834d20912a9674f8ea5069a39f2531c0210b360a44130412185020fb41f78a63086e04847a3832b12133acc1e88ea4824301042e083f314c610dc76283ef07da1e8c1408ea504f648e440188e102420cd41968ecd1d6612fc33c89090cda074a090c0410b820a0453184371d4a09ec91c880510ca1f5410f83f11d860fcc762834b00521694194872107da0fbc72e92b301fa100c090846108c6067453081d320de157a531c3ef07da1e8c14083f11d7e461450f8f4704fa27ea50fc3ef1d7e0fb41f9833306624b548c7911902ea3eac49ac161126927ee336918d05c2187c2318cb0921b0c6c1b0835f0eea4ee247cc3ed07e60ce419b84ed1056286a47ad2d51435236e36c9378919b00d40208e7085033a5c1f683ef0d5a23347f3828121b20cf47c2909d02ea05844964281850209941f790c100ba0fcc86883ed216e16f425f8d16919b0fb485b85c11d2e0fbc356828104ca3fac860428192ee23347f38281213923362c989770042166c84e828d04ea) (ReplayFast.packedGroup 6 0x9c2d083e307de1a0c9da882d106247ec2c5882f04860aa417882c32105022602f9307051e09946aa83ed07de0fcc8b3917522f2443c82385dd00c6022419990e7069a4ed440582468113017c1f6910f1aaa45e485b917d0dfa1ba400283370111001641592d5148d000e02f83ed00060014107829522f2443c10f917d0dfa1ba44de421f80060ce41f6872b000b000c983800507e2087c8a5800300be16942c985a10b360a548cd911d0672467c37e86e9250d087e00283f1223a0f448634005800a11944ce421582020e0418c91f32521083e9838002818f16f42db917a801f0da44e1400580060014983400b81423d2a002c9990006017c14a800a80070014001800da4aa017a005c05f07da0fbc0778e60800700147fc800507e24474001803b08ca203a002c00300be008400c83ef000a026c132800f001a404402088a3100a1f2c050800b1ea50286077805e801b0034050800f87e2431c1e8800e801b017c0108019000a03bc04d800d0526099400180270b423c8c77a8f010b82010403185e51a260bc41618b508143017c00c8021000a026c006829304ca000c1f9803b08ca028406387c50f9a1f2c8fa8867100a228c80e8fc70bfe08544178dc11ee20d3425f8648801b017c00c81210042026c132800307da0fbc1f880cb0b8201048e988050f96003421a919b01de398414082a6801b000c1f781210196010402f83ed07e24614077800b1cc1001609083ed07de001472b8121000a017c1f790c10132017c2c9859b0c3603bc310800d1456104c51340cba02210d481040c987e2431a002c3d1000a003e001812100be0fbc1f89185202e452c21a85c1008209ec8cd91d301de2014432800d080621ac189833b233d00361f683f1019100161e880030242017c00285c1008209ec8e988050f962194006800f01de3d0a007c00f00be0fb41f783f101de3984064c66d0565003e02f840301de0fcc10f8f60801b000c005c465054d0016001812100be0fbc8088435204200240778ef5000a19b4811400987e6407426084bf047d001601d829c8007032409083e307da0fbc1f883f322ce45b48ba9007044612dc3fb8003090e123424780051e9600e4050800b04520024402844b1621002e02f85a50b260fb42cd85bb0b6a16fc8bd917922fa0cd4a5990e700ca1884379910f208e0d841a689ec801300e4107889704521074a0440058fee122406440038fee03241f69007044612dc10783f322ea0fc48b683ef22ce048402f802907c6002c8bd85bb0c3e0014004800300723d2c0e0939302d6140c227800d0fea223c43b849b08261152006c6790d060032004c3ed0242401c005917b0b761fdc064822307c60fbc8b383f122da0fcc8ba80050c3e12dc02f8029001e08a400480a10ffa3d2c0e0939302d6140c2278625044219e4006d0e7066a45f2002c61f0b7600340028491045218943fe8415242e1152005c7f701920fb48038223096e0fcc8ba83f122da0fbc8b380290032200420d84891e9600e4245857b0b02161411487fd100a485444487cb0936002c214844701960674413ca2b0bc204e2245c3ed200e032411187f709123d2c01c8801041e0fcc8ba83f122da0fbc8b3812107c6003c080849121ce0cd48be85bf04521ff490b87f9082a1152244c027003236c220dc0c90fee20041f69007044612dc10783f322ea0fc48b683ef22ce048402f85a50052164c1f1859b0832104c20d848b0912209c22a800f10f221dc01c88410fea3d2c2da85bf038245e48be9393066a0194a59815d21ce443c82386e7192d20061f683f122da009c00c80a11001209e1f683f122da009c1f180190af6225c400cdb11e951fde06483ed044620ac3fb917b082f1d3c73a400f841e200420b8413001e1e7444887fd104d20061078455100221e443a841b100e482c413c82709352006007887908a91fde111882b07da401c56f84b707e245b42d285930b76187c114880124fa1fdc36087290c891fde09083ed07e245b41f99175200e088c56f882b07c6188422786250d06439c19788cf270d113e1f683ef22ce105420c8a3684470fb4111917d10de0c3c80380c90242017c2d285930b36113c2dd85b522f645e43fb84e300ca52cc82386f3221e0d841a689ea8fef0fcc1f691750202083c02f802100322b7c7d387f70f9e1ff408f942502ba099404d47f787e60fb48ba81010d060fc48b683ef22ce009c2d083e302f2222418c849706fe106c3ce80a7058a41fa227c3f307da45d443781010d06401c10783f122da0fbc8b3812107c61fdc56f82290ffa222468584970832106c22787f88fef0fb4111917d221e0cec467422387e60fb48ba886f061e401c1f8916d07de459c090805f0b260f8c2cd85bf0fee3e9c887890904460a0c73d806522f124261f983ed22ea1a0c187805f0b26166c3fe880302f223849da8c83069a45e4453c065208d225e10788a690df0fb41f1812107de459c1f8916d07e645d480390e710de45f43fb88971f4d229e01c80a12701225e1f6832d0e551fde33c85bf041e00f445380fd0ffa201c44484970932106420d87f7089f113c3ce486f87da0cbc395d10f07da233a312c20f0b76187ca048228844305e410783f307da45d41f8916d07c61a0c08087f906321e7430f862506fe028448740c990de017c1f683f107e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ed20d1c4170019032e2c985a10196194c0d1420f841e3c3c16f905a841f0b241698f2283470224001942f23bd032e00680030e9e1d4c11082dd05d6435a064c223001b087c044800307da003480380c903460cec89c82dd216d03261f683f122da45dc1f99175000e1394448883506da4ed2006c089004e16841f683f107e6003480b901d203e118408086830a1a4af424c8891111620d4439831928de0dfc1628fd4801b03240d1833b019600348ac40cb80060fcc16e80cb09724342065c00305ba434a064c0070dce0c3c0448003047e0cec10782dd21a603241f990d100821704065420f808217041f883f322aa083c8a5423f8b4a164c01383ed00320fcc274833f0d820f1c3a880d30a31087e04483ed1ff2443c2e08041043d068e1f683f30422175425e84c722e900361f683f322aa12e489c40078346001c04483ed07e20fcc7fc910f2242447489685c10d0612fc35088e310ca370400641a3800e068c11f833b220508fe0448ff900060b7484e41a3800e0fcc8908683020202247fc83ed221e17041f7911900be009c1f193870482188435c8a41047e090c96c81f712fa1ff420c829323ea068c81f909d04e2035a121c0030616427211fc0891ff20fb488783ef047d09061f983ed000e4e1c0448ff9221e0fbc11f800707e64484341810101123fe41f6910f0b820fbc88c800300be009c1f1824104ca0a4c96c903f213a1ff42f282c9034641aa120c5930b36186a11fcaef225249940fb403d81120fb401f803d200d088e044822304533f9c0448fff0006164c2d082e50476408a111c0030b26168411082dd05d608ec86b42218006164c2d090ad05c208ec8ae421f87da0fc41f9910f2242447489391db019508461f683f107e63e9c2748faf1f6e3ee428684b90cd5083e8ac80cb88c20f7c272406580ca09ec1378fc680cb3f9c1349032800f001c044800300be0c2c7f3828321aa03bc33691de8013170496c4007800e0194044805f07de0fcc7f390d12182170470592d921aa1ff40bc93b506960d3481982930b51001e0038065061e000c02f802100320c1c0658009041e087c1498210841f01940038003060e032c004808900be008400c83ef07e6407480893b5105a481c41f944706fa40840ae82930135032e04483ef07e6032c80e820f2021032e2e0804104824b62004c08907e63f1c82585c1276a0abc96c40078042166c1a5834d0012001c13092f88013022400180270b4247641618fc7059240aa003c34d00ca001c044805f07e60dac1e880090526413c7e3904b2086432c19d8f74801302241f783f3043e40748108009019604042d98b59047d087e00180270b420fcc2e082c925b21ff43ff8179240e08848d3908702021a0c10f4221804e16841f783f3288e18148c390830b06040410fc2c506fe0c62032c0890006017c01383e307da0fbc1f9916722ea401c080868300ca087c1a5834d208e16a414990b722f20b242ee85b520fe18140d188c2843f0fb40328089200e0fcc8ba83ef22ce0c3c02f93b5105a47ec903882f208e087c14991790bba16d4302421f80be008400c8211930a25cc981809a80cb0fb404488cd200d001e00183ed000e019410885a906960c2c110821f216d08861f990d0843f16f433d821e8423019433d808907da0fcc73d85bd04220d34134901d043f4ed441a88e519dd08460448fc704f640ca032c0070cf61a64187808907e6261437e83450422087c2de80651f8e412c96c84bf287d019602f85930b36019210fc05f0b260fb42cd88a684230c3c118834d12e6002e36c8360800f001c02f83ed07de0fcc132800b22ce45d48bc8293208e0d34107c2292769002e13280070cf6022402f85bd001612fc35088dd11ca05e440393b5069a4b647e382932041002e132808900be0fbc1f99187203a469c02082932472412c3fe834d23ea20ba003c67b01120fb41f783f3000e0994005918722ea382c80e40078d320c3c04485fb0dfa0d041d4867b07da0fbc4c2828320ca401c00480cb0b52320c1a58006801702241f78265001612fc1078c83202223944038d068017022400183ed200e42dc16f800a841f12fca2388c91905022602f8d55043e1bf412182470112083c3748005066e08441108222841f02241238243043e017c983828f07e646ac110904e8113091c121808900be355410f91b9260e0a3c1f783f3234e462c82685e5041d091e121805f1aaa087c37e8247066e0cac00290fd0dd243ea123c281048e0a9a140c05f1aaa087c37e8c210502424a153c24300be355410f86fd22b6457c87286e905030cc4002424787a2090e10f808900be35541f683ef07e62bbc890912d097e090c870833111e9090e02f8d5507de0fb4577824311f2440a121c05f00064c1c1f991210202087c8968679051e40fc6aa91290bbe42741f7911907da2bbc04491b904ca009c1f182cb20d6068c938421f8112000c02f9307051e355401383e307da0fbc1f98333067a0ce410f91292242446488193871f264274870903f0b66177c16583fd01fa1a0c70d906a843f0ce4983826500be35541f78211043e088c1a68221276a462c114c82d23f620ba111c05f260e0a3c81983d12085088604485b30bbe083a10fc3390666424c1e890e4841f0d34107421187e643441e89154841f0844001930704ca) (ReplayFast.packedGroup 6 0x80c51d837302820d9c5298569070620dc8e1823125f2276c06d87b9030206144b087e1141d0e0e3ec831302cd0b561f683f111fa28ba06ac0d50447088c00241ab876e133206ac00506ce00a4010802700320b540d5893b12360e0c43f889d127a14bc100837d11561fa443d892f126624542d285930b420f8c2cd80d5256d0e0e0028367127622a449e837d8f2224e20d5c00506ce06ac35f814302c6294a0d5c31306fa00141bc81430d8e15ac39484b707c61e4c1018167245206ac91687d90fba16c42ee889510aa50341f084931d8e237c4709207070610d41d989190b150ece1f683f10e1e22ec311910a87075304185800286fb001435f814302c708141f683f300be4b54273807b022e149c0b1931b0ae90d9e2a8868a85ab0014169c55707da0fcc35f864a84830fbc1f986c704810aa677581d8844f41447ee82d5214507668288fdd05a63c6201ec20507050016002803d03ab026402f41a181324b9201ec1a1144a068452e800503aa00f20bec65902f907564c486010bc2294436387910006075437788f30616180a0eac3771311068601e80050bc21e340d0837d044e26144c087090a5a0754454857283ab25dc4bf889512f613ec0ea81d90487483c4bc422786fa00142f08133044e293c52a852d144616942c985a10b364c8445688b510da21641218ea707724a1a121c2090b4a164c2d0859b06d227cc408807b147a4b9c1449279250d089e00282270c020ddc09983ed07e60d9c1dc8002844f0ddc10380050bc22874002878d02661b1c1f683f30e1a13b42938699044d068601e80050342254c4a189630bc22574300820706ee12a20d0c2a9007a001409981a084230c2496841a18a8e080401385a107da0fc41f984ed0d324f243b487090c76090c162872114aa2604041c377278100f600281330b260fb42cd83f314b2296c041896100be000c27683bd007a02644c1861b1442180487d832f22b5020e386852706fa294c5178a5b0b4a164c2d0859b2392190c51d844517fa08441e08a0e800b001404189610342294c1bec5530a3d0686041800512c204dc52d8a59127a142c51787b50f920682108ca2f14b616942c985a10b360fc48e486530c860ee48a841a186f21c240d0878b0dd623ac46c873b0c86000a0d0c3ef07e61b1c3648734827b0f049b740c18ad615a45254083800a28bc0ce85930b420fb41f88653285e0aca006c3f107e61d2a002c3ed07e20fcc00681a1000a067409e83b301061c842af84ef022e0df45c58a5481070ecc09e81a1000a151c3c68201264622ac46c87e91152210c0ce84b707764f041918a110e16020c6f492f10422489c060945a876704f40d083b300090f7e1da92ee87674f041bc8a3087030fbc1f989e9194628da1bec5470f1a080499188ab0fd22c34154c3bd000504f60d08005005200840138019125e24cc2a3878d04024c8c45588d90fd222a444e887f10860fc41f9822112761c84495808326ee189c151846b271a4ccc4934005801a0014154891a800b003409e8963026e001209ec13d0fba22b48e0413d834200341f783f3027a328c1bc82a912ba050c18993f0827b2b8c102878d0ace12dc1f183ed07de0fcc1c084ef0a4e4c8c45688a911da0c4c44e845302ce253448b813b03b2050c09e855313da279c4f785090e124d0494986c31172112c1be86eb0dde176c24b869d28410e0608b813702ca05044a6437d8cfa1a6c37542a9826e4b520d0c94114ba0aa40068765040a1e442939323115a1f740d08163062701ec02f42a9801a217a0d0c3ef07e6050c0a08816801b1a64006894114ba08143c881a10626147c52b82a9264614ac51943138f22081434c83128343003452e87911282081434c896503420c4e2939323055322b4476837905510abe06d8a3e85531e441f783f3055106863c8820507de0fcc1bc81a105531bac40982418d92205a0d0c8f111e61ecc42c893907ba23041d68a12801b003412081a085070fbc1f989c31946274a137c3ef07e61b1c36486a2848f196467242418d32149c0018089007a081c1dc82410ed24b4419782e11fe5090e00180890191090610383b91ffe1da417092d083430fcc08b83ed09d1003634c84b70482003428f813704de06841238fa10672090a123c51f048d068628f878d0d320a0c2968a55127608141bc83ef07e652f40d082a79496328c4f74283804e16847d083c106720b147b98f7b05924b42137c3b904dd0a065ee88aa84df147c2d285930b42166c95b89bd135a14b41bc8f94848f14b42a18a2c84871e342d285930b420fb42cd83f1256e26b410287090a5a4c8c7d48fb11ee622ac67b88d908c61cea120c4e3000600f47c5832f07723e7a108d32b2792081448d400d87e20fcc001800d04220cd419d90f921ca151c33f83b30e42254211fc7950f1e296a111c133044508a62d285930b42166c8e442238d7e4b52110c44524e5087e50387211495068e2e08dc08197083c7f340c9958a3b947f3403d861e02240018593004e1684006803d0196194c06481c507820b1446840cb8112000c01385a10e9e1d4ca0982c5158a35a201ec00d000e1b9c04485a50b26032c01e86c10ea608a201ec3ed0112032c80383f1202e068c81184630b720fcc80e81011ff2003400384b709c63dc401e840310ba219c0bc87d711ce)) (q (ReplayFast.packedGroup 6 0x6ae0348a01078626840d58959031a14420b1c0d50f2215cc45688ed06a601a4222829b141608dc4f7838102c6257c1d8871b0f320f0c3ad8699076b0db437543b181aa0a6c05086ab14ad058e0348a0b014200142d285930b4226b41d886c114ae194c3218162876306341e28510870327bc06a829b0f22028400283ed07e6156c1b6812d0dd61a644984237888a0fbc1f98ca300d2282c00283b1046e15641c043b1800a156c1c0c0a100d20fb41f7874707ee17448b3435380d20d4c499844500190d4e06a82a70f2215cc45688ed014204441a98445249e0e021a9c0d501420fbc1f989ef19460ed452542a794a6111451d411181aa0c4c088426f84de15241d88964846f1c6ca4242238a7a14c4529416387da0fcc0b140a181aa1e4c00283f307e201a4502872114862694050895b030214e41db80c326522912050c005134a02845248069140a0a9c06a80270b4206341e292a328261364161830f0a4e197c5229321115a20e4111830b12fa0364118824913d60db41a94223800a01a450280d51b020db49c789ea8443060429c83b7046d02860028069140a035439483f307e21c845218537148a1564050837d115222741108a34814300140348a0512b60f04282406980d2001411180d501421e2c522854307c6190c4d243e389ae4a2c99043bd87e239d48d142818a86118c1408ac08483393496b917308d63d420dac1b50bc501a611180a10a9216942c9800500d21b042f182230142035434f85a50b26001403486c1036b158c0da87b08447001406a80a1145228bc385820708bd02860348a3300d20fbc1f982231946294406a80051492028452b8a7714b506d60e0882a814301a40028a49014225941d883ef07e6088c6518a510ad60f340da80d5048215bc0c78a5b147e1e442b988ad115223b445c865913c60ed44a08209029a03840fd43b5840e1e441bc8e8e8763149c28f85208447088c1d58002844701a44fb80a112ca0354111851f14b6149c3c883b10ae5088e0348a5b00d2295c4fb80d5000a29242948a7714a2088c1d8c8b510b20dc61b68dd2844715d410285e1128106d61f883f30e061c446628a56814306742d28593000a01a436080d500520fb400c83f304de088c2b08371076a02845168a291f82134c41340a186e20ed43858069033a0014111856104de16942c986c101aa06d41b883b501aa1e2c385817f000a29141008aa1114a18ec05d80a0836b1e2c1f683f107e61a7c8d091af23021cf423284c1036a240a1b8c069033a0014111856104de16942c980050d82178c524426f84de153c2a58a4884df28cc2a68a28844706740348005004e0fb400c83f10ac6088c38183ad04de39d406988fc85ab34cc8a8913f08c2458a137c0d5000a28bc5198a2904022ffa050c00500d206742b180d507da0fc416a851911fa080451983b517fd01a61b883f31b9a009c00c80d300d20dc438c868b06fe008400c83f30006022440683b127ee3aa2034c3710d16149c3e981eb03be05ec1f98dcd01aa00141f683f112c2255c4ad87910ae609bc45688b5128621b44ac895307ee028407a935300f6246c21e820500d211f48b6426f8f2209bc2b988ad11da254c30083770ddd01a62b383ef07e601a43f286a286e70fb41f883f322de464c2608fb0854f035400283ef07e60a9a1b8c00506e2290c5298003145a14f41bf80270b420b1499989d707560c1c968437186e200141c19321115222741de8df906e50ef6002838301aa0fbc1f98a2914ee28ac65189e706da3a9c1d5899c870714a42c3437381aa001451a8a7707020db475383ab13410dc600283ed07e229145178a3b274628821b3c4871fb50a9e36386c909b90a6e1f783f30d8e1b2415340d5853629640028a47146214f41f883f301aa29543908dcd142229743c68ac11156236426b829b07e6035452a8dcd14ba28c42d285930b42166c321928681ab29645188a3d05360014523853d07da0fc4285844501aa156499088a91156227443d8df914220f144de8a2307ee11d423b82ef226d035651e8a31000a0354523429b94620014523829b0ab6295451e80d581aa288a14dc3f107e61c84508836714b2258c1008005148e28c429e92cd05350d9e4b18a310186000a111c3f107e61494665851c82c746b48bf84bf237903561f683f10a6211141fb916e800b088c06a8a5902c63b0400288f682c703542d285930b42166c0b19286800b035452c836713be088c0028ae30492041406c436781aa16942c985a10b364a1c06a8223127e08143ca8bdf02c60c1c96742d3820a19ca0b1c0d5000a0edc169896281ab0d9c06a837302c617841068371013204cc408437192fe0ddc892830b13510d9e06a837302c6178450e89ed0d92017c04c897f0c020dc43f6416382c600143cc83ef07e60e0c651837306ce24a449d8791005200840138019126624bc1de852b088a17ec2b988a9115621fc43d8dfb124e4c541b68d811d4e18ec289892282c70e0c1f783f30a0604ec1b980050d7e058a1dec791005200840138019127624a4497852b0ae622b447693a887670814768438386e6035400283671496017c03d85a10b36164c2d28937004200648e08111115227b443f809b0006022407780eb23be28dc51586671bf6027c4e9437381aa00141f783f3149a328c2f089f1127a) (q (ReplayFast.packedGroup 6 0xf5406a80370b4a164c2d0859b07de0fcc003891d126624f4144828706d204ac49484130201001e0068029000a0fcc961820d01c20f3c06a80050dce009c2d083ef0112001c0d7921f0c8e4ce418282c51bee43ac20785a8805300141f992c3001a0f5c1ea80d50bf6017c001807b0616260c323812a801b07541eb83d5000a0f4406a8037005200842c980270b4200641f783f112460c1c493879b0c324ccc98a8933058a18ec329893d06fe24bc2bb800d115614ac222887b078611d48a78435228504462a183e28203328c49b40d581aa00dc0ea892c81ab03544bb836913c903560028037125a4c0c04e93050636009c2d08772806f00dc02f40a18f36186437c4037806e057400c8021013600141ba85a50052186404488db0652001437383ed07de001c8738ff321f6382c875408584d639a2034c82f0562002201bc3f307e21c841b5803713de0dd44b9806913d2080c4e189f113ce1e54029d47f0aed00de00286d9006e0dd410183f307e21c84270831b135e04ec0f4800b01420924042823f00a628e451d899112b102161018375006e021405040c188263eaa042c0050636002c12486d9135e0fbc1f98ca304060fc4390837f047e02144eb8a53020205f43a34085800a1b644d7823f0636002c124823109c207a409d83f307e21c841f78ca30182080c1bf80d5149a276c48c8a5b0cb21c2402989610d2a060404283bb0f721fcc3f88247060e23ec44f88210d961b3c913881b24e5014e01385a100a5035600286d9135e08fc270813b13222f7c002831b0016092427081e9116a216401385a105860e7c1d483c127ae252c18389468143001418d84e102761b644d783f307e21c844c089890f1e1c244c189910a5a250c1e0930712da0d041dc86992791014e1e08052810b0604156405385860e7a01bc36b06ea00dc029897300d300142c985a10cbe1864a148e790ca5014e0ae836b04060dd401b81db07e60fc439080050db20c6c4d7800b04924aa44c489810f1e1c241218982806f001401b86d9135e001401b86d907e6076c1f8872100a601a404280db11b625ea042c0050f36275c4b882830a5a186499086f911521ae444e92d313a101a64ed80db1475014e15789e2806f270c06d89e8800b03540298379022200dc4ab8037000a28a4034808528260c3c02980a101aa046c03480850e3600dca4289e6823708143c886c902820d52034c03700d227fa088c03700d227fc014800500a6057400c819d0272028401b83f107e61c84514855b0235014e01b806901aa00141f783f107e6014c4ff8a2f023a255c390838306fa156c45a811110b2328c4f38121076e0dc2029c20b010a00dc03480d5000a00a401080270b4200644ff8a2f023a24bc50b83cb254606341c18a270e6222b444c82c301c2483451580530a02104c27a4121806e2672088c3f3234a014e01b800500a628a2080c3f107e6087a050c037145d021608080d5014200dc517810101aa1e44042853f02221cc445588d91b660472088c111023b00dc03483f107e627fc3908a2c82230354080853f0e6222ac46c87910b4a164c00286c10e121cf4001808905d64092029c05323a1040601b80051451028634f8085806e28ca029c03700d20fc41f9872113fd00de05080050356058c050806901aa00142d2859307da0fc41f980370d82014c2ac85630e42284c34f83bd232e45cc96b84c103823ed201bc0690142058c01b805300060fb41f883f3010a45ac8b984c31f4a12247a480c3020244dc1e183c712a104061f683f105c642d2042c3f107e602148cb84cb1f5a12247ab8471232a1d5486282e3229102161f683f1097e13047da84891ebe09043aa90cf05c6454a029c3ed07e20fcc8b79193097e468201bc163014201a41f683f107e600dc8b7919306e60fe41fd8335067a0cec8779019229a2fdc16e90c8806f1a643948163014201a406a83ed07e20fcc3a78753010a45ac8b89137020204847a482290e6222b444984d101fa069401b83bf1092213442581790faa200c08e9259022240149da833300a504860b180d50b4a164c2d0859b017611dc43e88af0e624722080c3ed07e20b9485a40858ea61d3c0b183f107e602148a4919502020b94862410181420fdc090408581420fdc3a9874f02c60fc426080851f3a3ecc09083f105ca3e0a042c0a107f60fe43a9874f02c601a41f88335067a02148a890f120362fdc17484891eb902160b183f108e202142448ef305d63d02042c47101420fdc0b1808507de0fc479590e91fe203bc74e909100ba0892042c47101420fec1fb83f902c601a406a83ed07de0fc4080868317ee0c647b78ef31fee20cc07787c106f239bc02e808482c7028400281630357149c111868b04dd058e050806907e20fcc0b1850b0e42283c0d581b307ee1d1a0d9c3f307e21c840348dcd12a208043e9817b0e3203543c88573115621ec3f483f307e21c844a8802107da00644ca93f7285e030c784847b05b206ca0d5c0d500d20fcc1f881630e42028400285a50b261b04509869f0369058e1a980a100d2035400282a70f2215cc456889902c6280451c81ab0ab608dc2ac42818d920ed211bc71b254608240c683cb004e1684161948513d21b241b380e1241a28da0d5c0d50f22028400285a50b260fb40d586c1147e1a7c38482812301) (ReplayFast.packedGroup 6 0xc93642f7800648ea17ac00311a50ac600191ee855f000c8f642ad800647c2153c00323cd00ae001802a854b000c2d5429b85be0b847a7428384060f6213bc8ef055109be3fd8d2304ee3422135c78f09ad091e13a83148487010445142418f2a2f7a11fca711915027e32f809e846f052c955415182a20c72114cdc702f10896056929884474a6c29a421d86de3f32100c2050cad076e1bc8a9a836b10e43e141b386f24a220d7c54b18e904261428fee80730dac78a400f8f264ea2006c00f001a310c10b821b0191003e4d8800d000a0ea40bc8211137e150c4cd400d878e00160bc821b001a001401c82a520a605e41838038800b087410d800f25c627f4006800502f200942d18a0d08ba264c2aa8307141214ac968400d800a06bc10e821b001e4b8c0bc80250b4603bc22e855502121c1c2ca801723f205e410b821b238a0eac4fc8307001906be01c8005043a086c00792e302f2085c2ca80250b46005c8fc845d1dde0eac4fe89f9060e0fdc3628557140500e6002821d0436003c9718179004a168c4c989b1133e11744cd8555007104264c989b1133e266c01cc7eb135500a678182d11dd100160da821d0436003c9718179043200140848993128a26c40bf8201035e00e4817838905ee0bd40d98029131d06ce0bc82f505ee159c3ca81da835f087410d800f25c606ba014c567043a08643ca93d710ae21440ee8029117106ae2978868821306d410e821b001e4b8c0bc82a5129e0edc61481b2800b06d400282cb05920422002c179043a086c00792e3042e08644a289b11b8e06bc0d585a70b2a168c2ce89210446001494342238646266a0dac21d0436003c97181af20ed003e0078179042e086c1838c431ad1003e007819f0c32088c49089bf043a085c4dc8379036a0cfc1a083bb25fe04dc4a24223801e086410b81aa821305e410b8219043604247ef41b582f2086410d86d1212904267e782f31f89002e10e8219001500e60bc821d0432086c831908f05e640da007c17912d20c2400785a7043a085c2ca85a30432167410d89bf132606d43c7902f1abe3f7c829823305ee09a44c783db0212215c42889a7007250c410186c7256e0274943403982f2087410c821b205e414c847823305ee0bd41c3898f28620774014c6c31345003e0078987044627d40bc82192685003e10e821b073e06344a283bb02f200a4007823312d100a6111898e801f086410b8fc5043a086c814839f031a0e84381800f06fe05e46e38969135625141b4853b03fe4eac0148701007216fc7358ce68447087410c821b07420e7c3ba9384843f053c28341db87120d3c1a8927e83ab0f1c28841b5875e264a0d7c1af128a0eb44c941af87560edc4a74179977627640d789cb02f200942d192d10a8a150c29581b5129106be0ea89cb035e262c10b821b1dce310c3aa89d903b6252406185451e220b2477b41db9316085c10d81d51dce06bc1e38c4283ab05e44c58217043227640ea92d1061625bc077829683ab30a44ec89cb004a168c2a1852b036b27844ea845d0aa906be0bc898b042e086c0d981af1ad206d41648440836b085c10d87af200106ce10b821b036606d477682cd1f9d06d616482df1e0d06ce10b821b27b905e64c583ab077227140bc89e0835f087401285a3035e25244e58c43182627144ec89cd08ba1e54103855513aa0614388920e835f067461441ab81320a5a002c217043200120d2c21d042e04cc1a2400f8332003a0bcc21d04360f0c97141638e861d7c3a0415d882621fc44a84830ece3b3a095c7910199048600180991cfd047621b803500b60d3466c411b8bda0a4c95c410187460e7c31a8cbc81ab199c33786868113316c584853b18ad017e26384c1224500a63c78ce307b50086001871f0e463c5a00cd2330ca5003e10e821b0e4a0e9a003c5bd0801001630c82988007001c00286190112099400180050dce0fb41f78ff9221e44647059128800f003c189800700320014010859b04c2000c1f992f9061227244e189cf13b6081c3ca8577227622b4014889925864d5c4e94019800e0c4c00780210b36098497c801900be27c200cc0d50466006206ac05f13b5006602f89db000600141f783f3147636bc40f87dd1072504452692c30dae142449e813b0406059a003c021001e166c130897325f225c4010801912ee001c4bd8659000a0fcc961888312fd017e0018026806f20f4a0840278f2a308a007c00f00be0014010801911b6026a007c0050006009c2d09303013a053446d9305041a4ccc07082c5072e356a006ce590cda1e8a001c0030032003401080068007000c0068005004e16844c1836913e24c0c04e831b0ee64c12003c09b00bd000e003800f0005001e103800715fd003e007800d260e00dc00283a9076e0eac0808369123a03544a14101801e0034983803702021c6c08d891b290a24a208dc00f0e360fcc1f88721001a4c1c002879b0d6a1d6c1a4812d0266156a080c0051256254406ac6b5175d003e103800d000e00dc0028003001e26244a0836915fe27dc1d5814d09c2284a007c207000e0ee457f400d800a186400380d507da0fbc72b400787ae0f5406a8037000a0fcc006800700524b0c007897f12f6260c0be8970801f00340039305000a00dc014809d0612003a014c91d0612249a003c00d07ae)))) (q (q (ReplayFast.packedGroup 6 0x1efa0eec0611c46138c26f803f0232389c0ff81dd096e0fac2b78cfb030a353c07e8b5900ba047c2bf857d0af216e43e78e2b242a22243ce8847084a10a42268e06823317ec580811903ba17ec58081191a0a379a08cc11900c2388c4858cab03f207d40f381ef1ab638541238808865f3c9415241ff835a06be0d78df683fb0bb423887c683bb018471184df1bcd0756008825e807f075401f8035191107566788031193d072e1e88dd0830b07e40fa81e703de06120d7ccab086e379a0d6c5711ae906166ad8cab02c233ea0c0c3d11ae104be66a8d1d05be35c2030c0610a4e1de40fa877103ce07bc3bf856f025e2f4463481ad1b4a06bc0e583a9030a04fc68786bf030230fc58a875703aa0d8c61a943706d62af20eac7790ee21dfc0ea8c6f01421be45b9830b0cc907560ff856f18d21c4456e885110864d3c1c68c1505464cca0c2c12f00c2072c1d481af035a3694242856f18d20fa46388137078230fc0c281d508d22af20eac56f18d21c2462e857118ce07d42b2877f0286080c0ea927706d60d8c61a41d590aa215c44c884f03ba13dc23e8516839706bc29381e703de072c6c483e883971de43b88ad2835f06bc0fe8466835b149c3bc8771039606b43ad86bf03fa06ba0d6c1cb025e01842b78c690ae2319c293877903ea1dc43bf83a903020f1c0d78b150d7e1d5c197811702660cb40ea8abd06c6050c0d6836b18690cbe0e58527078e06bc35f84ea839704bc030856f18d2149c0fa81e703de1dfc1f48467026e072c0e4925309d60cbc35c8c6f06c630d41b68c411b5906060c08185162a0f1461f41d58cda0e2a097c1d50ef20fa43b88527035e1afc3ad83a90ade018409783f107123b021f8cda114c90e261f487710ef2149c0d786bf0eae194432780610ade0dac1bc837507122dc42978ace871307d43bf80a1071230da0eac12f00c21dfc2b781d503fa119c1f8837906ea124423986b9014107f629381e703de10fc24641d580c2149c0f381ef0ade075429381e703de04dc0e583a91d8107562188459091904be030852703de15bc0fe81d503fa149c0f7933b03ea03bc0974491a80a31ca239cb770a5a2dc2234c1f503ce05ca0eac1d5086107f60fe80610a4e1de40fa87710efe06bc1f4895508d22c5c239837706da2b3c57b86bf16060d943ab8251063911ce1f481af0a4e1de43b88ec107522b4a234c77f0d6507f603085270efe15bc0ce81fd0a5e06bc23486b318d511a62b78bcf076e1de40fa87710efe1afc3ab864f0ca23b041bb836d16e20e24619446780c215bc2188c6918e214cc6304459990e018429387790ee215bc70a84590eae38bc42384bb1a6a381a22ccc871c2a01842b791f7067a379c63f84b91c0e2f2c4468ced24a6234221fc5270ef21dc42b783c7026e1d7464388471a92379c70a8c7f1c0d10c6218853f0a5231b2218cc650a5a317a1f8c43115750fa6030856f042631c4634853b1629084e0fe8b190a5a2c4a0fec52f0a8e31b20d7c0610ade06bc0fe85411a5107f65898529161d0186030856f07e2029e22c8e0680c315bc1f8845908ce1184030866d08e64c7c6f6406188c211a41f885270f061dc43398e2719d233240778c9f00c2344458084db0b9e01346b2828b07d207bc32981fd1a8231f410980a7279e00c42b893e5085a377c02e8439010e2bf43dd8dc30f3a0cac07d8d8483fb06a4056843f01a501866b280ef193e0a2c48085b5006601846a093db239a377c02e90ba80c300cc164885b00c21ff40fe8d4e891f16d4a53448d878e072a1f8c3f10c56381c2348cd507e233a424641fda3ea07f2246c46107e219b471381f90c5a4afc2cb859f0b460c7430e8d411aca084c23083e9120215c42158ddf01de327c21c828b091a0bcc08c8df10b62530446187f90cf219ec6f18da51b0912366058543181d0fc63b8848d08e60fc42478e0d08c237b2247c46d08ce37821f8c58f0b46167c98f83f088e711cc66f84691c1911ce2398467199d12362b792531c5611cc66a41af8ade06bc58d8b150a622c920d7c56f1a6e06bc630448b8c32026437e82a1067a05d2244c4b30d121c543ad44878a8636020d9c20300722e340a082310bf63c140d9426f9a8a09ba241c3af1d4d11de19c931688eb150c753446b8d6e1aa415242b784061e4c88f40418b82010425f82b688bf186473c44558a864b42227c6d70df5112e0f681e523c9110603a8d6c816f02dc31b82c2887f06341e293bc887b08240f481c7019e0344157442981fa126220fc04b063d107638c875885f7196417d431f81560c7a20dce830ce510662f682190b8a1bd491886870c6a0a9220bc60d0af2182a204c5ef2171000e001841e8807000c20443fd800613521fdc003278902fe00180be87f3000c38e43f380061b6a1f8c00326c1064e001819287df000c9b340e5800603921f6c00327390f6e001939a87b3000c88643d78006221a1dfc00324410ef6001922a876b000c78b43b1800639fa1d0c003196d0e7e0018c008713000c60c43878006336a1c1c003087d0e06001939e86ff000c535437d8006127a048c00301210dce0018b2286e3000c590436f800650521b3c003282d0d56001941886a7000c9ff41238006048a1a8c0030f510d3e0018662866b000c70b431d80064c3218cc00325bd0c5600192228627) (ReplayFast.packedGroup 6 0x19443cc80d50e8a123a26aceb30876456a269c04b068d134613f827d1d6912f61de816e89734edc0fb4495897a0b9424a84b92045133610982a48883098c0fe818d27c90ffe2d983fe8113110404444c386162d22260c05b0bbe0a2c01a85b3193912fe2fa80bc892b12f416584b9092a4f6c7ea44958972125225ec4b91ffd11062208307181d12ee0ee93e48973101425793db05c20b748ae44af85920b7483b44ad80b6177c64e449f860e300a192ccbd015a165c19282be89372a541bc8c0c893311ac74144978c321e6c94b88db0927061413144918e36061418e448f830a0a92246c619090b03fc37e85cb07790c9e002877702a60c641938d1888ff0b94811447d83ba034a192c0050056098c0c88325020110169e5840480f30f3410580d1019e03bc07482b100f20f6c0634473860e2b2a234c7330e7242ca233caad18b1116653e8a7b15022a149a38a888217042c0ad44579bba430a133d09d1ff2099c81f445397d22f1c5ed8b93268e2e9a226c3cb004203ea220c5470a5a2c1a21fc195032200aa0d2c6b9026650dc1a281a509d61bec62483bd08ae0aba143c161050e022a144c6e919060a2446f9207082d10c663e8afc88533acc21b9144884b0dac1bc8c36884707d49f24123845a194a073c209011a0d9c06380dd01ce048c0e4442183c64da220cc3cd029a031a207d1c10f7a1eb2205c45308724c62204c20b03b90fd610680e1018d0fc615c819526f60c0a037c07300de031a0cdc397018d001e265879f2506001a087c0f301d6053498180c706e6043c18983670166066a1f5c0f1035d0fa64298e70878b137c9534009801210621c6c0090811035600480d4871700242104389801211fa188c00906210d4600484228627002420742f980124d9214ec009107509d60048514821f00240874269801212ba054c009015108e6004868c8427002434341ff8012271a0fec009200507ee004922482db00240b641f9801234f20fac0091ab907be00485e6817b002405e41e780121a3a0eec00927c506be0048350821b002408641ad80124e2a033c00900cd068e004840a830b002495a4181801224420b7c009062504be0049230820700243d040fd8012040a07dc0090f0d031e00481fa814f35845a18e9880d31e6430c86b5183a1dd436a83bf0eb1018e0048441085d01865938212807f0e3c18d8d20801307bc0fc81f503ce356c0308e2f018e03ec0b78cd500760fd42b8803f108a37dc6318e270ee21dfc2b786fb00122284942866d1c5635c41738063053a029a031c0c70ae215bc25b84bf095a3852004c0c70b7a335401d803f0ae215bc1328295052634746b8812f1a5a00242f2806300d2344c402834d05e621946c78d4d189233b470a8e07097e068a030c1e700c2388c07e8cfb1b7607bc0fc81f50302356a07ec1f903ea079c0f78d5b018e0184711890b1c2a130407e81851a3a170407d816f19aa34046e88753035e0fd42b8803f108a37dc6318e2704d206b469641af818e17040308e230ade1cdc65341ad807e07d43bf8fbb023501a6063826900d106160fc81f503ce07bc6ad8339030103ee07d816f03f207d40f381ef1ab633540c281af1a3a06b406380611c4615bc0fb81fd096e132c71585590e9e38ba0d7c1e703ea061408b817302de33540f781f91ab6031c01f8047035e0a5431f8e070397119494d41af807e07d43bf8ccd035d06160b78cd503de07e40fa81e71ab600fc3bf838b030a34742e4829525c206be1b28b54830b33ec0c281ad84f635c20c2c0611c46366470a80c703ee07f425f8e2b1b9638ba07dc0fb0ee21dfc0c286190dfd06160308e2303ba242c70a80c7030a13046b880c703f207d40f381ef0efe356c11c8aa91a3a0ccc1b14185807e07e40fa81e703de1dfc6ad8cfb008a33341b28aa882df03bc01f411f80d60a4c9a2411984660be207dc0611c4607d40f3877f0ade50dc9768558818f379c01f80491b524cfa020c6790081016625b81f6807f031c655803f1a3a03ec71381ad1bee017402c8de70b82195413e8d7081f72404142848e818f32ac2b880c719ae389a063c1ff00b307e40f3931f01e900fe08c877f0ee200fc37d8059030a07d43bf8d7111de0d8c19581ca80b332ac02c829103f209940b784b703ce03ec07a81ad0cda4c7c0d78a87018e345c6f340fb807e38ba02cc03f1c4e35ac580803f0efe1dc437c8e2704ca06140b784b700c2388c0fa827502c200c45478389071a376c19583631b362abc07d834d023e353c3e8843900b234ba1c6c3b7077229a42ab8ac687132c0413a81610062389c13285b10c124e646a742759c4e240401f826502de12dc65a85b104ea325433d86a484eb324419583d11935091e33d834d1c62486c641418583ea079c0bb416f807e07d40f38119048e09d40b78cfb030a38bc65580310712389c2d88d6b051a18245618df70986349c70a438983ea1dfc0c0832b06c6363c477878303f20a4469683051ae232941a68307152509d608c8337030306046e84247807e07763b8877f0df504660fc81f503ce07bc6ad403f867a0464713818500c2388c4858e1519f6079c0fa816f007e06b468281af1bce130455a403f995607e40fa81e703de356c0308e231216385408c8e2700c2388c26f81ff09c600fc25b81dd00b609d467d818501fa)) (q (ReplayFast.packedGroup 6 0x3cfc1669072815708b4055413d9ca20014099ce33024e38ea06ac001027e394402c822d076e10c4055c327053d02461679146800303bc000405d8a5a14a41fd843b0a690006000830100b208b45f0400180020c0409f8059045608b41328005074248bc07480f100ba02ac18f81b101a604f492183db031e0afc16a8057189a14b42948c3b189e314c340850e80bb01641168001245e0c0409f822b000a0a7c11884df0ff601bc192852d0a521f8c02e915d059e16e428182871eed017602c822d000248bc180833d0a024574288850318a10006623830101de277407880ef027e311c1808059045608b413280050cce19bca5b813303da02ac18f81b101a61274048813d07b6063c02b829f1cda093c12982750686066406a864f0712000437386b9096601740da863d082e07ac4658ead226a3e6c3e08d2e83d745642638f9e836b0c1c60340018d821b9425b84f300023ab489e91351f3600c40da40018002453c882916108c24a6a000c0010b66177468b8eae826704fc337866701e203a40778059045600140998069053e37540f584d300360fc2099c0ef01e204fca5b866f0cce03a4623830100b208ac002829f046207ac73687fb018e01bc1f883870b2e17642fa8251030a3754067819906a213d438c9309080204cc244915522b244e463f914a880309940ad86af09e612dc200800121fe438c2839140880344148b0929b08ce14e457c40018b66181c46188cb242a219438b84011d5e0004213453f855a35f229ec00507060e92180c30101de0a7a180c059045a0a3c180922f1cda1e8a26aceb11d750c0618082310ff6016414782e5059604fc1168265245e03c41d08e6d076e033c26a8cbd057e165c22086352909135674890812116421424ac0350b663a22180c13f27b6311c02c828f05960c04736926a87e308c43fd822d07e20e2407d86530e2a0a921f8c2310ff60e1c131835d01510c0602c813f27b6311c11887fb059608ac00286670cde03a407884df03d60c041c380d300e6093c129806f03ba0c7c0de82750686035418e8bab07a21352180c0ab019e10c41db41eb84621fec0028023003a358c1ed849d09a617d41a88dd4827f01641168005092a036409f805904ca0a3c126824b03d61e9417e83f125420c04962851f09c614dc8ae82e71e8a3cf401a83ff0bba473479f453ba58a14de1fd82e71e8a10ec79e43fba2ca10ec89f4301827e07ac1e884e6851310ec9628f4e83d7092c02c828f027e001411684951b460e1c917933903d60b948e6914522b644e475980350b5d07ae17e805f81ee0f3c07883eb021a46a47de912b22f63b2c64c91b680bb017c880805d1d4104fe144800500b208b424a8305060207ac11e822b07f60c84316813e85130a2402c45058f3611ac1a7c3bd0df10a26125824d051e0d3c002822d079e08ac99980e1080e4d4c07a83f10a0a000c8e6924d0332082c01186750ca6143409c87a3096e2bf4881915b0512457a257cb7b1e6d0d3e00284af25f2368c126824b0a0a4ce217fc00501c20c140a9834f045e004c02382ff1ca23c9229ac2cf20f1049e09383548a673044881453187120d44329452f9ca238ea15ec2bd065d14b675b82cf1d0914a683882cf227d149e1d28723065d148676584f72255147e75b82e71c89147681482cf208914661718f0e8a2f4b8c46381228a2b40a41668efe827f04fc32945139d0a0b3472245119d0650a2286c65f04621fec002864f0f3206641a181e7054a17d412b80bd04e90c663cc867302a6025c18c86a71d050e860028799074219ca193d3d90c5a0b0400d80b30ca60c9c32793d90582006c05980bd271e17d4131450b89b21426172840585c63d9a1f8c3f1080a0e1a283c67b05111416282838689cf139c17282e31e7114166f9840583221012281c2cf20e2118c83a45018fc6016419e915d059e41e4374907c89ef05847de44f58cde08c43fd800504c6165c6ea8185033213a6984834286b708c43fd81e706b60e2415244e79e5a0b9c88344e5a0ee0b347a144e39ca60b9c72a44df815e117406985972486134a26ece8502c23dda02fcea1220a43fc7c685b300be3a4a26dc307152d13667a182e722b91356836906708c241a2269c2310ff6031c15881fc89a31ad43cb87588973013407082310ff6496c2c6858f02a6368c99c80d3058a0e5c03981dc895f054c24ac09726620d3a202c2bb065f0014116832e872f09841ed82b1018d01661cb849525f2101433680ef00b23ffc202849500b2197c6d1866f188e0f3c00280e12666101c07891cd047606a40cc87db095e03440c681dd00de0ab415782b102160d1a257c65f079e00141db8651017a17d400181e717c511fe3ba876b0df10ede1dc83b7161508ee078823a866b03841e780d1031a504c0ee833500de0ab4157810a872f016423f8ffe862b03f418a42dd8426079c1a3423b80960fac18f806e80b30b8416e915d0cda101424a8c4700b24be20d6c5cb0475016616e8059227106662e5848f0ca5016616e840501de135416e84af080a03bc268866f0352125432f862d079e00141cb8653091e02f438d875b0bea0a940f381ad2826066402c855a872f172c2578405015a06a425c8397031a134c06944b9880a03c424a85cb095e0bf416e80ef09a20f3c03783eb0971135e442831c891f) (q (ReplayFast.packedGroup 6 0x284076828f25f100fe01f832484d316442e582ca81db028493180010142038404f92f90cbe18b432985910b9603b409483c91be604dc13440ed80020f3c050865f01c2027c97c824d011e18b432985cb01da164424e8099239a492c37e802f054e4a6c35e85630782070c6f9826999720d12111c4b706222062050c0010542028408a822d000104563cc93150b9e18b417881790cbe0f3c3a480fb077a1d443aa8059066e0f0c1e3829f254247840d4824d0a46000c11c888509d6341498587a30445028600082a101420454116c33702e900c621383271e76132c01840a18cbe0bc40bc94290b9e18b41de83390141045625382a10002017e962829f05fa092c1268339045608b419b865f05e205e41e78115239a19341a682b90792105c719820b1b460bdc3d1838704d2017c40c8c550c86312a15cd2c5053e092c19c822b066e0f0412284f10f460ae2193c42708523cec01882e70b7a0c9a253c2a1045a34aa20bc2f102f20f3c719820b01a2368c0e28d150056163c20b449d8b9a34aa24dc8850786083a15cc2f102f20ae41ca83c30056158c54f82238d7a088a193d11b222a3aac19391308853109c79d8f2f099610a2244cf5b1c9500c67519109222a444c01885ae88cf12bc1738efa886b3cd4173912a88533cbc79b8e431e6246fc19344279db20b9c7cb4115845a0cac19b82f102f2109c72889c11c660f2415d82b9054a0e1c08a84a709561572213c22b1b464912202c3930809105e0868588880b06ec1e444018802101426384c9222d101688884cb225d100690c8f8f098a3e521fdcf79059a3b821f8d06b059a3cd21c6c38d085d0f4637086dd05490d4e73982c91d190d361fc81930a450c9e45f8716864b0b142cf832880bb017417091a885370a6c806431f809e4ff2181c3ed1a2a167c37242ff85e205e41e782bb07260a94172c0c7110a056a171c3c30e9a0f3c02c82fd1be605b401182750f090b2e1a2803f0652008c6f942a79cc20b7c8109007086a4042094d33901c2092c12682f102f20ae401f82a702520d12076c0ed035206bc01f8344841f0f3c17e80591be6031c011815a81af3f5c1668ef880ef083c77a82cd1fa901768038f71098e407a02cc393016637ca000c00500b2000494080d700ee01742e48d5524c2496c00880130f4a4e9416182bf0b2e4a143cd844d09ce1b5c5a283d1086610a489c405d81ae142c03b80d700b20004940818f00ba2d120c7ccbd0b1e496a03bc0d700b200041e780770b92496c3d2865f05fe498402885c9000a4b8497985ed00121e6c36c81fb07f60d0c226863507f21a4c3934077a5f201dc06b805900024a040a9818f0f4a147c29b864d09c607ae1858b62831f016400080050155054e1e7804725ee333411780e104ae069c1fa858f02a60c0c05982c503220392055c0f1097101de97c83cf01ae000402c8005262a1db403b804725ee01ac666933304ae069c1fa80b306a501de06b93150f3201dc0008059000a0edc0708e33041612e203bc0e1079e035c02c80012502001405587a3009a496c02e80771162163c0568d15056200ac0c880f1018d035e336805900024ab4009904125924a0417280d727b207ac16582e3031d0c062e782f3880e194a172c001168a035e02c80010b9e4ab4028801525920bfc203850d0ca5024632f92ad0026410496485cf080e024432940ab85ca0b8c7a78e4f08763db2048d3391ca24abc6f9405d812203bc02e409185960b948459081087603bc7484087879e0abc1fa40018002184402c861901560a446aa92f9010e1e9427380b7258a024428f830109c6127c21b831f085601c4459935301a9024604380ab0a11021e02c800105224be430880ab1aaa08ac20284010fc614b41f88087263e03a40788529086e024403181e9083e0c9c0d0832509b5021e02c8001052202ac20284010a3a3554296805b07e21f8c97c8619012e1844132931f0ce203c42948035010e1eec8fa841703d2149c03180912776035c1a5834d05e604f4831814904e9105e02c800105224be40558401093e03c4074931f080a0fc41158326880b02ac20083d10fc5100602c800105224be430c80970c2208ac1ffc00528ce02b465e82bf0b3e18d4486867101d203c407d80d30dca0ab40ee43fb800a0bd426843f19a760b3c6eb43278152031c06981b124860b52192c1610d2e1372048c09120e50c7e8a382e71e7d0c0689f82e71e790af67218f2f086e3cc2055c66d000302ac00084d901560b940008404851307a41c1829c838f0e2432940ab800202ac0e384e4850f0a9c1aa80b8838f000416580ab0a3104fe10481c681ab0c1c69f8bf906d62a8a055c05901560a3c09f862d058224349ec80b3065e02c4011801b28be08b404c865d01a904f6183849a807700ec1ff40d581e6031c329815b0dbe02f2055c001027e0164115813d01560354143853b0a3d0a1e02c82e505c6393c1448f6c81ab1e9405b805907420edc96284e3093d02ae0008e51027e0164115924d01aa02ac3d182bd03d7144c0f5843b050d0af69ec862d05820af42fb829e8157035400080590456493416582e30156063e71f8f0908763c4a055c13f0156016206ac00100b208ac926813d027e099406a80ab0a2607ac14384c1092a1454736818e850f3cf4166907083d73d141669078831f) (ReplayFast.packedGroup 6 0xc9e3298d2b0c5602e2191c03105a6025c075820b18860e04063808f0132028400081c9063f01dc06b93d901f6008c0ad835d053107261058c430702031c6ea8095066e173c0e486531a5614c42cf862b01720ac437242d3814200c40478001058e0b2e14c80ff0f02125a0e4c3810391035e31a80d6859318e41e842779f860a9a11ac32b074e06540c88386844702a406941ed8cb614120dac0ad275d035e1ca82c080af0e9c1e4403180ae082c05080010782035ca4d81b5138239440fa829d1dce0cdc19592c5188a00c45a287a308ce39b46bc835f0ce61e6c477403180023b9c19c83370142099414f85111cda00c20dac0d72936015c00083c101420ea406780d1037607140df82e3057e032410b8339258a0abc29f87a3168a144409e8317080206d206bc05700020f041e3820b0142035c4e08e510cce51d4719866f053a375403881ed066e173c9628c450ca61e8c3148b45053e07f40fd813d07e107b605082a103da2d1206bc00100ae0f1c10580a1019e03440dd8dd51886035c956829f01d2134a06bc00100ae0f1c6ea81bf037602ec10580a10542311c5a2805b846a018c3d1405780ae0284000805b01ae27045a291df066e0cac19c928125ca119c3d18e6d06be23bc3cd841a81af016c02b80a127ca2d1406b92810912496a0f5c79905a5035e9f2805701422d1406b842f0b2e32f456240d79cee0c7c3d1405b80ae0284000805b0cde51d406b9281255a00445a287a302c70e34252842e81af016ca3a866f0cce015c050800102c60f0c3a4864f04522d1416080fb01ae17cc26b81fe82c7028402b805b169e2d143378e510c7600041d483c916a637541e58b4308e607ac2a38dd9115623640b1869903da018c21781ff041a006c37b93d926fa09da0f6c0d7093a1e8a02dc0a127b6015c96480bb00020ea49f282cb07861d543a48223169e311ca5b81ed0ff608fc6f28d1b271208d429184730592045c5b08c8d1aa21ac402d8e9285974f940508057259218ec00083c91baa2d4c1e5825f1cc611cc0f58223814219bc5a28c47071a1e8a0f5c0a100020ea438184a1169d02261e48dd5041e0e9a02bc00101420b2c14f82310432015c3fd83c90f32041433987550ea21d24328864f030a03ec15283d10472098c008801b003a4f949268cfd1ca20c8c2778523044606d202bc001053e0b2c0508265096627047288e6d00ae477c19c92c50a224dac018c7a3027a00c202bc00107860a7c37880a11baa015c13182a103d6048c31683a680af00041e18dd5053e39b41e5821905961bc413280a10022015c00d924d27b233f43d183a7093e1c8c392820f024606642af80890b5a3bf419383532012499c68b44b380021bc405093e51ac612cc150804d06720e1c7fa8511015a0e9c04b918889670f0c37893db054201340918ff50c520e9a244c58d090310bc3d1441780de096a1c8c22507260bf2192c48902c20b9c76542df85be4052191c0a10f4651e414f430584621fec3a4874d1fea0bf60c281fc859f41ac167912a85c703c407480c6859b38cc1e091e0841332bc7288e330416175c2cb81fc81af0b8c16f82cd01ae0c9421c8e6483c70e240f140a181424cca0f8c3d101f507ae3ba839106c5078e23586f882a703441cb40a186460bc40bc8001262a1db43cc841703d602840f182fd00d6054c255820908320f6c02391de83c7197c000830503c607c424091de82a707ac20b832325ee477a050c1eb082e0c8c98a879b0eda197c05084b3277e02840f58323082e054c8ef44b391de1cb497b92f889570f241c7890483d7105c19193150f321e6c3b680a1000203844e08e3326a219341e4838f06c623bc396928108ce3ccc0f5441786464c543cc83cf0002101420b80ef095605341fa44ab882e000419193150f32101405693150f321e6c05082f102f200048e684ab010e013c3d18b55061609ce5b6827316d1105e0008323262a1e6420280ad01de12cc05080ef262a1e643cd82f102f20f3c00083a901c24be48e680f10972031c1588b4301a2013c20b87a314e62dac5b48b6317162b32259c323262a00043cc840501424c543cd88ef05e205e41e7800107524be48e680f1097201bc1308b430b1a48bc3d18ec116d112ae17881790376034404344a78db23072214c79703f507e61e792f9041a07e2213c2f102f20f3c07d830507a217d4130434d8cbe0bc40bc83cf0f360ef407d4323800218b4050832307861d343a48df300360bc40bc83cf0cbe19441a6924086473754000805901420f3c97c8323034e0fd2191c0e10142000419183c1041637cc0d4920301e90c8e33792f901c218b432985cf0cbe00046ea805901420f3c1e4839501f6109c5a18322884f4ae4079835d018d0c8e05091cd093a0c8c3d18b68864700041e491cd25f218b432985cb0b9e127419182f102f21212191c001071e038405083cf07523b0455f834504760a9c5b58acd064629ca20bcad114f22dfc5be832316ed0d3607d818507a20982193c2c905be3c3478884611e110c9677882cd1fa50286050933285c73c2c16480d7249238f2165c3370541083e31480ed8e3e0a92050c2f102f203b43cc93150ca218b432f83cf00021d2407d83d101420b2c92091e1051e09341258003110a0b8c079820e859700041e180ec8573221436f82a481db))))) (q (q (q (ReplayFast.packedGroup 6 0x86c0188337009a0482018d44f07820f0c1c98cbd0b1e165ca33820d01320a5c018876d045908e611c81b7843606dc13b80ad197a513c07780f101d2165c1c982a1053e01342694277836e477c96280b70752000419c827685272aaca474277a13a307c1598c1b18dd06de0db83371942477a0dbc277036e498a13bc1b70c22185414b867123be08b6657821b274e513c1c9807701e20b8c1ae8390836f355405b80d7036e1e641e1944f057e51d400d92c5071a00040f7d09d0d5a0acc94d41b786560ce41488d55016e035c10d81ef13823944a3a86690ce20d7c96281f70752000476a81b70d8a13c455c84251f1107de10582bc836f184430a85630abe06dc9ac81f683df08ac06c41d387a224120dac4a3079103560598ede81830b1492085ed01c502866aa822c812f0fe429284fd01f5017630a86110eea0f640e94031895606d414b4001806219b4018809725f217b49998bbb01c20f3c06a805d014200049a8810f25710006050879b0062025c97c85ed0cbe4ccc02e800101824ae4901929903f5030604b80a1239a0174018879b0c26197c97c8bbb01c20f3c06a80011c6605bc36c92f3246a48743968011155247e413b40a181aa025c01892f90bda0174899861a812f00c433680d50062000415380970062183c06a80c10416017400081ef1dce4a046aa8e5128ea0cdc5378b4500c602840188ee71aaa0a4a0f7c0d5006207bc000820b01aa2704a3a82bd87820a72060c0310cda0354018800101820a9e8ef829b9aaa0cdc2109350818300c402e80d50cd229bc06081ef9aaa477a060c0970f3601742618031168a08a4307861301aa0004a3a816f0dae477c21a842b05360cdc19280c0812f035402e80310002025c153820d250a228433882bd1aaa03ac77380d705820e4c1e580fb03de483420c86e4857b083406a800101ea175c773833708410a9e02e8001075229bca329469169d043615782e281cf082c0dd80d103ea0e5a06ac0d501c20f3c02e822900620004073820b019e06ec06892f90bda01bc1cb40e781aa01740188001079e4ccc97c865f044a02b42f693e504c219c407d81fb06ba4a1476f82e281ab0174086800100624974114931f01ce19b406a429b86160a6a0b7c60f089a05bc1e440e7819e07140df80d108960ec415780e681ab01745a28031263e49749f280ef1b2a035214dc30716990436018866d0062000408681bf27ca017402580d31b2a480c5a2931f24ba0352086c0310cda0174537803100ba4974077810c85270c941fd41b58bda07f202ec05d036a08e604c8f98842704c41be41f7854a1b940d181d380ee0f220dac05d013203a40da83cf26664be411d8174836b0004018805d013208b430881b4836f084c11c84ec836b0e14106809924a24a3414b81f303f9056e1c9920d0dc904361f482e10a41040e1af836105621dd41e880ed815e18e206cc0ad24d2513a06acf4705c2074a03bc3cb01f6040c076405d806219b4018807701aa186404b800100ba0a4c04a80d9021a06d4064410d81a602b4064405d82b600c403b931f01aa09940008705052e08c43fd82a70416034406781c5037e06ec037802b1b2a032495091e1053604348bd90231d9606dc02e81f6854f035414b82310ff61c140ad80770062186404b861100020f241ec879901f603a415380c91a2a513c2cf809f0dc90a9e018807727ca00040ad83c90f32365430c809701d21c141ec80d5052e08c43fd80fb1ac64c7c30888850dc60ca4131933325420fac206829b1d9644ac0db91b3253613dc57c8545156d056e03b80d500020f049f28031263e186404b86150c22099414b815b019210cc05680d30c9a012c14d917b20463b2c8c685c1036e3faa14dc2e107d23d1c803901708c62aca0adc3c127ca30a41e593f904c64ccc15d822507e619c407d40d5800200c403b861101aa01347fa80f100aa018a06ac03100ee186404b866d05220364026815b054e22cc018861901a602b406a415b8062186404b829101b201dc0008d5502b626d414d93e482b701dc02680011fea00c430c805505c618541958291042e025c1538d6301a6056c05680af06c21dd416442a780ee00040188619012e0a4406c821700f20a6e1e0944f01ab03541674077806219b403b92f90522477a03bc0310cda01dc8ef4277853610dc16f829b086e18bc1708f5480ef01dc018866d13821864148843500020354195835e81430af417391151d5610dc88d4077806235548ef866d006301dc077803080ef01dc13b91de80ef00c403b928104ee010c0508323168909de0508077168a01dc0189041008609da09ed3d900b2517c06e80c680ef00c407782d3012e00c404a808f027a1e64339924d063e00043a487550142015403b838d016e0a9c35e849e863f0b4c04b813d0f3219cc018864f00021d2432880990142085c1e1937500aa0fc407d83d101a904f618f91df063e4b1401882d30132028421a8353064604f21a9c031063e10d414782d30132028442288b301a90c8e73082e7259646da18fc66f00020c8c1e483cb0062023c05080f301d6310c6ea8383018e083c18f815904c60a6218fc2d3012e00c4047809901420c7c000420f9baa310c2e78d2b041e08d2191c66f00aa082c0188c4307020254075808f0142000419182f7064e173c03b83c126e9) (ReplayFast.packedGroup 6 0x416b90511a620a4c298846f20b9021e014803b1c72165c422828f25f203ac07980ef1aaa4b141138031000a0004a4d91c703060e8405b82890582031c23b83a309fe0cc427685252132309201dc029051e4be407580f301de355404c92c5044e00c4000822d0cce19bc11a824700763c746f282d720aa18b49ba8123017a24340e1403b8002023c147808701de099479182d70076092c237862b0c9a211c82e8123035a146c97d84308497218c01d424780023c9c85082d72536417c05b9088846b000472b422d80520a3c97c80ef1aaa023c962822704ca00040c180b71cae08b4043823504733c7417790bc846b0004159803b1e4508b60008f2705de437a113c0310413000485641f18e3214c414988470d89071600082d11d02042482b415f80023af40af82d100021e8c75e8e8720ae3a042da8e8882bf399c7f184951fc100a601482a10cda00a414b8031000235a40af82310ff60a8413280e9263e1934736823b038a435c1758fe6838b3f7c84a90b1215642a474a90a71efe16ec0b08463086e022a0afc029006203dc33682a08207001457e83b71e4a1242014c0ef02be186414c803101ee00a4316813d0f360254047800501e603ac0cc810308fe1be412486d3038907b60008d3105a2340a014c0011d5200a417482d71f9500a6000802883b3000479182e91fcd04f6a2f813c8387193c0478099000a0a249ba80c71e4a304c08586df0639057e01880ef01ee19bc333866d01d603cc04a808f000a0a6411887fb02be4ccc203824d049206640e186530b220d241a081c501fa0e6413a41c586920c541a041c38cde199c002831d03ce0d020afc03101de03dc336829904621fec7e1866f0cce023c04c800502be070c1c4819901960a6411887fb01de03dc07580f326ea0c4c1a041c384621fec07580f301de0d740638289019506de327865105ea07c20afc2310ff6000413184930b1a17d46ea871b0e3214c49ba88470d8a0a4c0ec40f78002057c7ef8f1b05da42c202ec2170f36186414f82310ff601742e78667027203ec0fd83bd080e03da09cc7490c52194a07bc619053e08c43fd879b0272004400d807304a64f641df80f71fea394202ec2170f361864a1483fd0a22174c0f6403180ba00c430c82c680bb00c430c82a1011e017499981030061052e3a887550c9e02240128e57025333f43628a148207186416540a19c6a0822044c79b0ca20d3a02ec05d006218b410d848c80bb00c430c803fa83e03fa018c031266600fc02e8099041a070c10b804d01423fd408183370b9e204414f86f106e20c140444103809a3fd410b949b238e0b8c0a582af019e07ac08140a18386028402e411d84621fec249881505f9017602e81c302524b141328001053e39b43d190d51d2e42dc24a90c0820708d41e4405d838600fc026861506560a443088217025200c4000866d01d203c4334931f0ce23fd4081811d00ba07140db80631ab235dc6f28d7308da0a4a0dbc03f263e070c19c8001066e00c433486710252085c0268615065619b407480f10522040c08e805d038a13e418b86ad213a06dc55a405d842e4f941e4805d046904767fa86110c2a099400083d9078e4f946b1932d085e18e415282e50ff6323c6ac8de51ace04746ab4225989a300c6278c851875070e09481c30541083e15682e28393000470041c3806219b4064412981de00fa08ac001044d03de6ea9333053e098c37881f5011100fe0948337258a000419c8ed5007e04543368129066e4b1406185cf042e394401880010de208ac0448e3306aa03dc74b8f8521aa42dc64c909c8187394400087510eaa47f427c84f121ba312c58280c31e4500fe094811506560ce46aa808f00620004337866701e603ac0e1820f07920154091862b042e00fc0e441c39f860a3c19b875509f242747c290d5206643641239092836f0dac1bc8c30827b000469893df197d04e611887fb04c6129424941298062032e00080ca822b00c404fc00120b6435c16d8f22810f17642ef85dd085e40c202fc00120a2428c16d8f18807f0254047838101720bda018c03100be4f6c07780ad00b2086c01f80870cda4fea01fc05f00624f6c077862d007e0a8408a812280bf00c404f805e82430504141409f813208349a989c101c204f202fc03f0062000402f82a1053e173c962864d1cda35fc3d186c51566313c2078c5080bf00c402f865f249618b497c821b28be06640798095249a19bc147824d01c2027c0478001024234ac13480fd0252070c3628293005d04a697c828f0cbe02541e481290271048632f945f04361d2424d831c80bf023c01f803126ea017c14c83c3041d017e06b945f0cde199c079849301f60d7409e403f8cda00c601892f9024203bc056824b01c2197c1e7821b007e19cc15083eb0f3201341d8805e807f00c497c812101de092c07083cf007e08340d78174807f048411280ad00624be4125824d01c2027c32f83cf043603c433880fb007e0f04181403f8c9a19c401883cf02424be412580e107d603c430a922f013e4bcc11280ad049a197c0008d6305fe00fc1e4840d213a435c863902d0525048601880e126a64be404f8121036e0a8408a805e836f4bcc8ef412180624be414791de806306dc11c944f071e32f42cb9467041a0264018941f053e24142204031815a)) (q (ReplayFast.packedGroup 6 0x66e2c68cfe831f39b46d54159879a05640cd925682b7052413a834481632d8c5b48acd0a8a3602050c0d701f6056c160829d0b3e053c372405f9cc609bc0c2825c809f29d45b9840f16e900c60148031009e072c058933300be03c40c7804d238e507c92d858d042639242c788c529364a0472f81ef0662204455f822d1cda097c3d1806f014206c416a422da83e00041b288b31afa1e8c05090ac84270cac72f418f81624ccc014804f00be496c2c6825d039607ac078949b250200c4000818f0425089e8578e950876429a109c00103de43745aa41f7a706088a0f7c00120a2428c16c9094831f496c2c6804d25020ea47fa80630f462d547fe80ae80bf02c40e5941f0052013c0188183138207d40c189c1066e4b94477805e8163072ca4d804f042e00a4058925b009a03c407480ad031e16342c782c501a64c5497c818d239e0e5a058c64d016200c40e5941f0052013c4e0928100020d8c1b283311cda4b940f741f586560d8a058c031138219340e58029009e4a0410b800103ea07dc9a880b101be021a0fbc029000223bc78c90a305de42520fac9c107520cdc97288ef1e663e4460d8c4e8397013c01880290b924a14930925d25c2186c00989c125f217a4161818305360cac660805e8307060c0008d93253d043606780d103760432072c5ed246a49bc25d404f809e0322057cb5516c62db423a8b6880db00046da404fa3be0724072949b03d603a40788031005201b4057804f1022107c20c40af81d203c42028419015d0726056821b01d203c48e681cb058600442cb842e809f02b407480f10002013c0e481dd03ed072605680e901e236dc11d8170809f02b410d8001055e013c06887a316aa0edc1398fdf215e0a1474a40af815a086c07480f1080a0b8c90682af1afa013c06887a316aa500c139406d81ca526c0f591c7283e477c0188029000206f40e482e3080a07d48e68e6d00da02ba0fac0ad000207d4a4281f781a6013c3d183b702133f7c8578e95021242a20fac0011a2a163c91787a3038642b20e4c15502b210b47f38e9721aa042486041bd800223bc84e40e5a3be039406441899fda40d44d98e9a8267000422b8e59039210dc67a410b8bd21b92072c029250a03a4a338cbd1a2a4be4970823b0b8a027e1a4838f0689021e106821325c901a64e094751c6603840fb4031805203ac079926325023554023822f0b1e1f9c018803b01de027a01dc0b3058a0b0c0c8865f01c900c6a4d800100ce031c04d816b265e395c5aa909c805300c40148217044e4b1401d8619010e03bc02680f10216199c2e781ad00d20a7c3298e6d0c521e8c72481c28217013430c879b258a00048e38673262a4e9c72481f481430e840e14087807618640148031044e021c0508e6d053e085c71c80691ba902860148031044e00ec04386670c321e6c962810b1ca21e8c050821700d2375429381c2821700a401882270076021c2e78619258a085c03486530c5a18a429e82350385021e30c879b042e060c33983fd262a18c49d28881032a0cba01dc087007619b40858e6d053d042e01480870b9e199c336803b258a00c410b87a30266013407881ad26660a7c11887fb0216145c724832106360cc41cd806f09e9042e0148031044e021c01d866d258a1e8c099804d042e0a7c11887fb0cde2bf40e1864f091e042c0c483db037a06e412784e90eb5042e06782310ff603a4078806f05c60fb41be82b102160be41a141ad835218b49ed80ad0ca6091419a92f8826700ec043866d0cde3944a3a80310052085c113822b053e04cc08140a18052173c3168653053e51d472882270062001408180a1012f09440db4087806200a401d8087012e01340d691c7000a473407480f1039639249628227000207d61d090dd0385072e056944f0a7e11f20d6c03b010e025c07880e90052013473692c5044e00c400086110cd219c46ca81ad00ea4f9411c82e303ba490c0d881cb175607d486690db08c242f20fac00105b240b482c40979cda27047289475012e0a7a057c2c1057e165c9004097844e060c3268e6d239a00a49628031000a000430a86110cd219c46ca80710856006c0fa80971b6e0b0c03b863509fa11dc1d187590662157c76a84ed11fa3e02043c03b00524b141138031000a021c02680e901e202bca0f91c70f460e841db80cf03860dfc0c681dd07460abc156810b00e60a7a107c7990eb1070e1dc83ab187902be0148087258a089c01880010c220a440d680af217a0b6482a40af806219a43388029010e1844148804d0c2a06b41138239000a02bc0e141f1825a0dc2057c8c5015e21c42cf80d301f601e4921820f0dc9070e1138029258a00ec01880870c220a440d681c3047219c43348001039608b454e81e903e108e60008d3105b235da116c03100521844148804d035a19c43348227000a00040e583b707b607c62938bab218e118c86b41cb8c22185400283d90eb218e426641c38002396416c8e81086e415a0d6d2f90cd201341ff4087807600a411392c5035a060c3268f99010d06b60008238810f00040438e411e323c7c7948f21086e3822043c00105de43348518e59039500ee01492c5044e000404c808f051e03bc01d8fc91c721f9c42285f31166021c3378dd5017a08f40e182d7035a41520e1c001197e3c640f8838c835b) (q (ReplayFast.packedGroup 6 0x3a0202ccfe10876399a02bcb6916c60eac3ca805716b900ce006866d0112005c002800d005202bc623803328be4f6c05680e125f2016407881c91baa1e8c1db809b00de054a02cd2f9002e00047368108806702240068c47015e005c0148001266603c46ea90dd00023af401981ed00b2026c12e80631cc6057a019c2271fbe3a5408485b500661dbc036902e815f03bc044c1d900e3005c1044069800a0edc0e1820b1c760774033c135024d012e0359349286633342cc81850832012c0c9802b03221c9a02fc005039a073c02283da80b707a405c82b080b3026c0e1831b0201015e00092a30e7e2b341108b668097065c0ca872680831b640f1402580e2018c0dd80f4802f010400680171976375462180250f3603241d480290002012c33380e9188e437437e9297080607ec02f8068809703bc020c00d00ae083402085cd287607444924041804a015c00680171baa03241d48029000204f4020935101be0384038825f0f46012a020c20d1886024c0758041018e0abc37e85cb064d015e006801700ae1274065405780ae003400b8dd5188600943cd80c90052000402c81e103ca082c1e484e100b61e8c55494030161016e21580670dae0e24235405980ae003402c80f480af003400b80250f36032409e805700330e2400c4057801a00a490180250f361dd436c818101d9005e02b8017001a194401287490c9e0d343a8879b019200a433380f1188e10a408e8e630df21b5436b83bd0856208a02bc0ef002f015c00b808d001a3f0c012879b0192000409e81630295015e02b8017801a1d24012866708521944327834d0f360324014947501f61b5436b83bd04ba10ac00b8e63249a208a02bc00d0c9e1d4401280c90052007c0444025801a035c106802500ae0f340a6805b05c6107c408405ba6a2016607080dd01c9015e00680f71baa310c06b820d004a0324014800101fa311c02c80570ef6018c08682e30f46069c5aa8e630161016600680fd188e03dc6ea802501920ea4014805903764ccc9f2825d085e398c3d180ae80af003407e8c47017619bc07b8dd501ae083401280c9075200a40fc825d27b6398c02b805b015d03f600680f71baa035c106802501920ea4014947526a239444e0806301c2105c73180af0f4617340e8817081ef00343a486510c9e1e6401280c90752199c07e83cd01f60f4400b8219249a398c07b40fd801a194406b820d004a032401480fd03a2311c49240fd8002029c1d480691f22306c5ab40d7801a03f42e6813901ae199c00685cd23f2005c62383cd0cde03ec1e8862d019503f6064802501fa029e053940281fb009406480290752000486e806881ef0f3400680290002199c03480fb0f461c1c1e840d7805206f206ac6df0bf1028605c83db032a0f22012c0ef001a199c012404fa5f24f62012c00d027a00a433780eb01e6013c04680250b1a16442ca865101aa098497c80a101950356049804108310096006813d009e024c07980eb004a194c6218d2b0c560e7c02080c6804b003409e866f1f8603ac027808d02c604e407d80d7005200043278755084e00941e880d4804b009409440d58052003432787ef16aa0aa2027c0f301d60034337813d0052480c027858d0b1e03dc065800d01aa4f6494c80c725f20d7407d40f7801a00a490192b901db4be4072d3d90195035e0648234809f0034014920319fa007c7e1866f027a0324000813901f6035c327875507a21b140c0826d009d03661de844c81af34ac06540c98cda003202bc1bf00ad01d603a814f086502fe10b846a810f085c043409b876e06340e1406d84f212b202bc32d00ad01060468367087e0f22018c2af005603f40b9400d80620104006802080d3306c5b44021801605b2006c03100821b641e68029000219a4307802100d203bc078931f24ba35a405f8213019e03440dd813305c60ac4006897480d323440c18d55138207d2010c04100621e6c33481fb0c26183c36c83cd0052086c31a8021054a34541609241058a079c12a8013260608bc04d80f700d205ba020c0d700621e6c014804124b649742e9841a8083035c01880ef0f3600a4000806d00824c5433981eb274e404c6d3804b9cc62d8c5b4845516d9010603680d7006203bc0148669008200046b4804b02ea2aa408a40bf8c261e6c614816e80971e6c02581bf0676218437d8c2901a603b405f40418062183c33480d701d203c43cd80290436519c05680e50062035c334946704364c7c03680f101d203bc3cd802900024a9465e944f0b3e18d4226812f0dae3d340c480c906920fac07e93e5046e070409b8aa9213e12c47ee90a5212e11a4020909a819332f431a944f01b2012c0f7406d81ae03c407780310f360004064949b262a19cc32e93a700da380c6b4843908ae07fc6bc42139b2a07fe40a80628193035c0ff80c881cb4be4004823b01ca48d4937801d27ca09d4073834283ff072498f80ef00021ab208cc4450231035e8ef80d7042e00c40b6c79b07fa507c33986f90cb611aa06bd1df005249840088d951aaa4a040008f990d5a2aa484e406788fe1bdc0ff402381ae019c0f78db70582008c901859f02e60ca40f9816c83df0f2c1c7816d825e0d12033c21b008a0ceca2180fd00ce05b4059836e80cf026c901806707260afa051cbfb014608ba0e5c42b085a) (ReplayFast.packedGroup 6 0x4a04a24400b8012000c00382650002398c005941f00c60d944e08025805e496a005c26525020f3433792ad0b9e375400880510ca610bc1c488b30d861e8c5408bc5178e2f0c5dc8bbf040a0dec0a28201096a4ec45de40038012001c132800101de480c0058ccd1cda012400180252692165c22e8020804b002c0018265199a0124736800901de001c00093330c9a00861598bd3177218046d582b323162f242098bcc8007099400f800901d600046ea8cbb2692000c031802e80170994003800b283e09b400ec0471225002e13282b48013007408280070db20f3400e81a30012183c309800b09790076004860f0c26001c36c879b079a19a40fd8091004a086403b801d266618d468a83b51382079c9b6401d800e00243348091004a0204000879b04ca0084736860f0db2184c10c807703f60fe443883cd268a004400e80df02aa49848fc806105c6107c0d883490d720c44612811d010e09ec7a34061800238cc2af88fd17a22e1c0308bab042102063cd860f0db2184c10c807703f60f34132816f0102097c99986351a2a0b32040c20b04320f3400d80df02aa039c07a402581221e6c13280070012184c307866903f61b6400092f9004a00141fc83651166270492e88bd010101e60438afd002d00963cd86690c1e184c36c83cd001605bc1b2820b004a01e44e04091800e1e6c004866903f6183c30986d904ca480c00f80770122047c9e9933281230024032cd5500ca099a045c087002d020604580f08043184c36c879b079a071a00cc20b000a005407491d6802b03d406380d107b5002600384a7001100363d180ec8013001c01086d90f360f3400c400784ca00040938007001200542fd866d250a0204184800d26664be406092e10e36171410783a902410206093802701ca2e8c5f78081178500560048265000e1e64000812701ee0c241148319001a4ccc97c80fd28064ab40098d1f255a005432892f901220cc428640fda406060438d8df281ef009c8508bef0c022f0a040c081056d0026000812700124274184800d026a4be2004c00704ca1ad43cc81eb0ca2193c0048229069d003609381330f2a2e3a004c0070c9e194435a81050f320004093826501ca009c10189b117462f0c1de8141010202f4141816707522b943ec87dd25f620dc42a800d07c24be43b0935c800f0004093800901ee02e453380fd000e15dc76088ad015e043410e8b9915aa2e2c5d34135a5e6046c08ecea504fa3fe207ec0f70012000405d811c81ef0024000812704ca1e6c003814701ee4ccc97c864d01fa184c336923500224f948fc8f3317a22b6c9e08bd481fb4be413286731baa0c0495c9402815b02b400b40f78612049c1328b530f1e04ca003c12701ca03f407b80270102001a065cb8726862e62004c001001202e409380cb061204cc08c92f881c716342c780e324de0774162411984ca00bc9709129051609fc75292f71ff100263cd8119075200141058001024e0994065814707a60c2409983cf2666038497c813507fa4c5413092b924de4bcc004801d00de38cc0ee827503720d1a09acdd5025104ce5c78b8114f62e14040913a8253082c99980e125f2038c93781dd1be5032e09380cb004e03b41018ba317e202040a0936280cf001403383488233000408c812786ea0da453e41219d8204760008a8d17de2e8c01c823104664be45c7411980023b045468ba317e205043c78ee301022f0a08ac0c91d4d0446208900a821b2b9c1dd8bf2821304b421e938282071a64107410187ae083c02a812e81fb021c5e18ad9177215147fd40f7817602bc1ba802680a729ec5468a83150a2a2c3ca820700a5022e04d8375040602040138b8f17ae2f9406d808a81e3021c5e18bb9178214ac7fd409b81362a32076c08717862f1c2438bb881cb009c54640d7827605040ee9487174d032e5468d8101932a442a18a8281872a441d78a7e817751545f840b98f261e3c5f940b1875e2ea2057ca910776297a045c1430115026e1038795151229ec04d8a80815b2f1c1dd8ad8813705f4542408b82ce05743ec4089a7c22eca043c375150101c67608bee806711c4019406d883202d41b7406986ee0da45d2406386ee0dd4547405994da0dac5954057878204b40ad8172809f2cec5988b2d0f1a0442016c3bf0daa3072014c65b0cba126200bcec1178500365e88b8f16762e8c5eb811917d5001e0908ba280030004014800d002e4a04820866d21ba0034014801725024b2482092ad002219b400383a9005a0144297866f1ca251d400984310206013a016c3a91ca227046ea848100d1001e006801700524ab40098cfd0cda014482092c9250200040038e951e36429c7bf90af044e42ac84a85b3051a11940b0808a800f00a400b800d255a4104964866d00a24a040618001001a005c2e780290cda410494092ad002219bc964947502c61e8c09c832b0672270400980871ca2014401683011baa34ac12f81b506be06745548f7d212e4294003908c806740f413c8ea2802f00343368071015e003401986510c9e1e640448017000a00a433380f101d252dc02b93331a2a06b438d8011084d015e3338c470ca21e64002800127b63af40f6805900ae398c3b781c51fc23f9403185f5030a02f42988719044a11847f440638f3206dc12e40598002016416890550876)))) (q (q (ReplayFast.packedGroup 6 0x1fc43f87b910f610dc20a8dfb271a05ec07c8b390886029422387ab0f3a1e9c3e2802b033a05fc9ac8725165900ae3db80c5286211ec36686410fe9009623c802515d22edc1d69468804b4f0456b83af28d1008e3ca8ec122763daa00fca8d01860452005c00b02822e8c009ce1f174d003605781148017059c3ee885501724c4405d83dc80132a045e293e71785001e02a800880070994001820d000e002c006823f002617b400f88110046107c7284023834e083403783f504bd004e00382650006002c0068013000238449048068803f002c0098007000608341329235254a004400d80df26664d4406980e325c100665c78b9117622e02005c00700060834132800b014e006400f941f029a20441988362803f09940038003041a008c999865f01c24d4492d8da3009a007a011c25d0336096a00fc0e301a5007632f9333003e375425f81a88017004c001800704ca000497c8e630032507c9a580690016032c01282652502007457084af014600cc26a4013800e000c13280130046183c0d392508047004c10c800700060994053816d00334b2400c401f84c204a49f2401384ca000c0038013001a000497c809d0016183c00f400da4ba49844e0800c803f007c1068f9902ee4c7c03a8f46803f1d8c04240138f36001c73182170052001c731800304ca004c339801993824ab4006c05125c9001e001820d04ca02340498007001a0864a1a811f246a4ccc07084190076043c942400d80ca001e00387990006023410682650002003410c94350be219cc07786510c9e3f0c0cc8019003e02f407d83510e321d24319805f00431af45e98adb185614ca00fc2190eea0f440c04019877a31da006c265000e09b482081ea80130ef41a7874501f5001e0018093011a083413280070012003408f9285246a4ccc070803b08310036001800d029a099400394350432024c046820d00324ccc07083f5016600c200cc009000209940038003041a023404994351cda00340a6817304324d242c6859703a6041c1aa802b009601b4054943b0cde0082006c0070012000403481192139002613280070be250d40018093011a1e6c004860f023e48d40d3933307ea07ec31a803a80131e6c1328007286a086400186731baa4ae49a4810f2665001e032800725f2000c0498265000209b49409041045e507c3f3934b001601a45774007800e196c32e86691d0602fc13640078006027497c820d0002001c309943b001207cc3fd8de50196002c1fb94372075002e5cb93431709002600092f900060274065800b000e184ca1d866d01d603bc1068009018e50dc1b98ccb11fa02d422d40098002000c04e800b000e355430786130f3605ac0a4800906920b7419f86f300ee0ca2004c0030126000404e800b055e05240b580070c1e0234217821f0c2650ec07580ef1aaa1e6c97c820d04ca008c00480a0801705e49a1898e80130274438812f01f6015c15586d3034a12c440c8b9d26862e22003c79b04ca0ad4339400380060414004800b04ca0004003800d24ba0062006c0070016000c3cc82650ce64b240534007801a002400582650002001c97085c90033018c08e909c800f002c4e0800d1cda08640018799000e0f3413280010ce6194432781b707a214c40c28259017a1d2400c80790f464a04024400d8016000c3cc8265001a004c92e80868027099433992c91cc50036004800b1382003400980b10cda4be40008080803b0acc030400d8016000c3cc80070ce6398c328864f042e0f441b2400b81de000c08280010012018c13280070006480c3cc800d00d64fac00e86730bf64a1408f845d2666002c05e82c4803b099403593eb00c6007c9018799079a19440db864f19fa0f4412b83510d7a0182006c0010012018c13280070006007c90192f900c200346d4866d250a0242006c799079a19cc32881b71f86193c67e83d10bf20d4402186c48007000c334801d001200040a3800704ca018c022929d001a4a04a01404584ca398c94088b30396003200ec265000e000c3be865f1f460074334826c800709940018009250a011400383cd010603a492e808725c21714055933304aa34541f5809e8157000c0048265000e0114041925d010e4b842e283cd268a00440aa8423083e3fd41a4408384ca000c00492850cda011400080b1015603843488e330566020a058c2652502171c970808681570004004806300c2011400182650cda02ac159801384ca4a1422e801324c2021a055d285268a006c048c45d0565021e45e8cc2808b000c2fd8009000e0f3413280011b52021c08f93330ce219b4077864d24064a14666806300160acc162804501f6020c1ce83951c75022e2e182f2810f099400180091b52000497c866d01de480c942845d01030acc5e98a8306f601865e98bd1170e0c24892400b8d860acc5e987ed17a1000e00482650002000c00582191cda02048e3806301160184a01928124b60134006858f015632f472487a3010d022e8e38e6d0012001c1328001138239440459281012202c2041cbd317a22f540418ada81631e8c01080870c9a0e92048d41f03ea001a045c0010012018ca0140499dae0124145827f1ce1021e5e380b101150186004800100c60182040c00b000609946ea80a70602075495640618752005c0388601009309943d18ed71d92) (q (ReplayFast.packedGroup 6 0x56004879b0cbe2eec33984070909002e73685eb116610aa004c001005200240088015001500460088a8c802b005410280b906f2016c0c788b2802b29ec0648a8500ea02e4103803080230de45f74009803239b4000800b004200a400485fb017200445f78bc317ae37248c140118002002c0108203005202e4004801900360a4430a824f0bda086400886710cd20f342fd8ec10aee0ea445688ed0046497c37686c30d3201dc01283410416019c1ac8014804702e402d93f90089006e004800300022cfc59d83e7268a01441d7820b01be01cc0ee8b2c80330044005834b0012014c14b88b30c224b14215903f213a3a9488c910f006a10dc9dd40118002002c01080090cda00a403d811f1aaa03cc0778da900a60254047940f133601045e8400b805200242fd80030002329400686690cda19c401586110c2a002c38280b9003200445f78ba3258a338448340118172080c0088019171e2fbc5e18bf117462f5c36480cd056e2e342b6865911d210dc45c872f2229006600f80230c2e1fb45d38b990d86150c03b803a802302e40088b8f17de2e8c5eb80cd22d2402a008c01f0482008c00c88a90c2e21fc8058b9a8017329403d80f301d602e4101800b00222fbc15b8ba2802301c4760400d994a012454640098052000c00080091cda00348e3801100ea006c01982a1258a00e41bc87a3178900e600d8001000600a400691c700220024736807500660a8401c92c5008d00e60008003238e00cc150941f04323b041d48001045626341bf802501ba033c7194033967e2cf459d837928d20f9c1d794851659006e0008029001239b40088075001a0864001806b01de03cc00d828f00f2025403d8075040601045f78bc317ae4f1c8c1401b80d62cc49a4920327d6522c159401180520024736800300023294015801105424b1400d82a1258a00cc3d18bc280670a8496287a3003d008e5c88bf32782012a00fcbc50c2e2e5a00dc7a315010046000800300523294015800d238e002411887fb043203bc035826301721634a1d8022801b00a40048e6d04621fec10c80010cde199c6ea806f001a01d400882a10b9e4b14329835b0c5618b41c492570d861e8c5e38bc517722f0c5df8079040251a425a90e120d6447434d82148023000401480091cda003403a863b00062cfc5948b2f16662cec05c8203009e05f49fc8b36801b0004014800900de37541188ca504ba098c15080110036037c039812327b218a40068001003e2fbc5f88ba300720ea405d83af0111007e00080b90ff63b0401983a923c6010c293400d951a0034204801e80df3754736821900d64d24147826300de01d403cc0b904060de46d5805a80eb36ac04d406f812a03bc07980211f8601ec020804795de2f0a020c0b91d8205a41d4811707de0cfc18d80248043007c9fc809a801300a40008021283e014c14c829f258a01ec047804111660d941b0842d02760ccc02381130f12002404d83d500db0de402d400995de002202dcbc517222fbc5ec817d17cd011e72b8c21178901060108053053e03bc047807b05324b140cf8029238e526c0008ca500de00dc3c4802380f6329407580f30046080c0058381018e04ec330940f17a1008e5468a83004602dc7994037a38e526c089838d02ad008601480011886014c14c829f008e173c962808f01e603bc07586530c5618b401b83cd02a2016c1c3828706be23fc050838303160ccc2af8020806f375471c807b258a00046528aef00dd00a600180010f3600a410c80370c3217b49528613167e1b64599866916622cec01fc1fb00ee0fe459684cf167100de01f8001005239b410c8dd50f3601b411887fb0082098c008806b249a0a8409183890dae114c22c87a317722f0c5cb8bbf15820dac01b402980521864029c00300022ccc59f878f14da080c5948b2f167605f459b88b316560dac015402980da0a64000829f258a03ac079807b033e1e6c0b68029024618ec6ea862d0c5238e40fd806f00a62a345d1836b15dd014e03d806f011e011c3ca8207048222a443f802300a60dac5c08ba717362e646fd817d0a862e845cf83e303261bdc23b8b9480a7090445588d91522014c22c80c904d6064c37b847714fd008e3ca807b1d820ea429e801f004601c606b866080df2a045e38b9717861e3c1b5913a80db1e6c001800112d22cbc5368b3f16521e3c1018b33167605f459b816d00521bdc36b863b1baa1adc03b804e80d31e6411887fb0432025a032c05301361c6415c80fa806709040198ec1008a0ebc9b88ba680c70ea417d938d1bf60a8c2218b390e7e2cb41d783ad167e15545644061800a17ec33683d902061bb202fd3730e25015e000800316762cfc028c003000211d4598404d83b601c2025c241115221fc45687dd017208142b389b713762e945ec8bd317e6050489d80db271a37ec2a1848307661ee4613807d089203e40c3404994fa2ec4547404597e60ebc5da40078ca2193c003404383be07a41118e508077081498088ad11521f74476887f00762e4c5e38ba717e62f6c80580b9081500ee10293010f1a120c019c8a910fe22b447687dd176a2e545c18ba9175a102c805403188221142015cb2912ce25ac5368b2b167e2cec5998b31165e05043c68567040a46ec06d8659268e150c48f83b3115222ac59b845100fa) (ReplayFast.packedGroup 6 0x2cf45998b310a861cc4454889d0022004e4088131024a0d540fb9350802325a4106808d012603ac063837307b62ce45648709088a06aa007c005029a0f340008003040e25a4106809d165e2ccc736821f166e05f4594933301c209541fa810f26a206bc96340098002000c103878f000e00141068b2b06da2cf45978b331662150c99188ad11324d5c59b86d7002203fa003c005041a000400480150bf6001c04c838500262fbc5e18bd7001e2e8a00bc1a101321c14106801a8027000400480150bf6001c002820d0132005c00982411d8222b41d4889911da01845ec8ba5003b4d5c8f48be6802f2f145d88b968027001400380010026005c1c28ba280370064098812504460d549a94017800a083400380990002004c5eb800917de005c00a85fb001f003c478889b26ae47a45f24013800e00141c28001002a00242fd801b04824b74009401b800a0064003401388f204ac009401981321c140f840178002001c00280990e0a0062003c0150bf600240018001167a1e4c00387990cd219b45998b311676081c760824124be0ea445686c30ece23b405e86ed165a1a640eb841d1671001e0018001000e2cea00ac005002a026414f82a1258a39b43d1801b0002001400a8099041a067c14f82a1001208c43fd8bc51786005c1208027115a051c18c883900d2193c5cb86c906ae04ec115938303ee010c7ec84308037001400a8099053e0a8473692c50f4600040028015033e00660f880ac802b00240028003000225a459e879316662cc45978b3b1d82081c00391250aee1e640a3831911521944327881d10fe00541e6814d07a206dc00f8364802b00040018009167a1e4c1038577115a23b444c864f11521e647608b3112d200141068b2b0d924d5c140812b166e16c42fe814f002a2ca41e7933325f20fd400e80b31fb20e2c1b740158d3221fc39483a90ada25ac4b386591bf64e3445c8b39088e19dc97d805f116d0026002820d00060004004861900223b746ba91188023087c0a78e5b02ed0026002848b0011003604c829f04621fec150820d1baa0c0413181fd0212361a004c00300022cec3ca820716662cbc0038015165205f459b86d71839001e000800312d2001459f805107520ebc1dd8b2d15920f2c0c6812d027e10f41714005800600040048799000e00640028ca51fa20f34006810500360f6407d86e30016004403a82050f2a01b200dc92106f226e2002c0190bf6001c00487990002008400283cd0cd2002c00680750036008ca4183d901f5008e36186e3213a080c02683d300b61fb45eb8dc917c9006e1e685fb0f32265c5e28af117860f6425480fb0dc62efa006c24925f100160008009000e006401086690cda000c00d85fb001a00141ec80230c2a1e643948055213a44ac07d86c30572013430e83a90eba083c1e2910f0b72191446a88d70f96201c4148243061a3fe4178829525e63a94138807f086e02dc88c911d0392334479a40238bf61e6402a80fb0d86042c342804d0752083a002c217000a263c4dc83a90365008600c85fb000e000c0008a6d167a1e4c0108b2b16662cbc0058dc91b790086000800314da001c59e8203003217ec0048141056e003c5c6807b11e223a41d487df106e059483d8117061e0d0c19f86bf24ba2cd4297935b1591006600380090006000400c8ca51fa2008c0f5401980121e6400080190042008c089909c8047067c1e687990ca2193c33381b707a201a414f88b3108a17e2010c019079a001c0048799000600044b48a6d167a2ccc5988b2f16763b041208027115a22a40a383191132207443f81b727422cdc459801f8462095c0318b288033001c00180010036007c8e68018803f001c00080030036007ca3c8018803f001c004801f0002000c00d819f0f320a6414f92c500f6023c01b86670042080c0118025171e2e8c5eb934702822f940b380d50fb210441f240258f2a0904330913b11524fb45c08b9b10fe044406a40239c720062010c0090c9e1944000879900aa019200fc007000600045368b3d1656080c0a086c90036007c5998b3b262208c492f91c108724be445483e51651001e00480030002117c4b4802107ae001c02c81050851008600080030012117c53682030f3200545978b3b16521e54599817d166e1ad437b4015a5f22eec3cc80212629001e00480030002001c30c89691676009c7608147075219b40804007802a001a010c2310ff61e64328864f091e0d3a00ac19f001200b40f54007800200243cc800312d22cec0138147000e0c62004c00925f2000c0008015004232941248fd08043005400492f901c24ccc0018001004217ec012824914da2cfc59e8b3116760f9c2a1820b090637ac59686c7004500960048021011617ec00a92f905e2000c000811b25e6003400d909d22563a947fc830d00fe16ec4124021802a002497c80e12666000c0008021049229b459f8b3d165e2cc459d83e7007a11d410588ad075e22645968b332742008e0ac8b368043005400480030002473400c801a803f29b459e8b3b26e22caa00dcb2f1502007c5e14019a25244640178aef087250ec75240158012197c5dd800300021e6c00c80150c32184c3078a6d167e2cc459d836b16662cac36c803e803300243cd865f26662eec0018001002a18643098b3f00ae0ebc59682bb01b1))) (q (ReplayFast.packedGroup 3 0x68400b811707960f7c5ca40118276053c27d8b9e801f0004003800900160014001800d813208345d28bd9048222b444c801c80172f141b68b968013000c00280990e0a1e6c30c829f0542017400694290a224c5454c833d0341000e00180011676000c0008009167e25a4002820d001e0f340a6810516062ccc5988b2f048222b4454886d10fe00440f585fb0016004c03d92e7166e1b8c9ca4011879a1e644b486510c9e0c741e8836501f6095c38c86bb1651003e001800100122cfc3cc800716560db459e8b33165e1ad42278b3726ae4eb412040098002000c59d800100061e3c4b48005041a00241e6814d001e) (q (ReplayFast.packedGroup 2 0xe14005400d80060e14002400b801a001400180070002003c22f8019001609041b688ad11562e6c5cc8ad511321fa42a280110342005c08b83cb25e22e52006c001000e000c007845f00160034002400f801e00040038009001600140018019040e09041b688ad11562e9c5cd8b9915aa22643f485430022) (ReplayFast.packedGroup 0 0x1a0014001800700022e8c1b68bef08be0022002c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37908 : (runProg 6 (evenMask 217) (s37908,get4 s37908 0) p37908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h44 h72 h86 h88 h90 h92 h102 h104 h108 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u72 Z2066 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37908 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7246,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R Z4484 u103 103),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1736,Z5453,Z1736,Z1736⟩,⟨Z2667,Z6598,Z2667,Z2667⟩⟩,⟨⟨Z161,Z3682,Z7451,Z161⟩,⟨Z984,(R (R Z4942 u86 86) u100 100),Z984,Z984⟩,⟨(R Z2001 u40 40),(R (R Z5935 u44 44) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2930 49),(R Z6779 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3876,(R Z7634 u92 92),(R u1 Z426 1)⟩,⟨(R Z1177 u88 88),Z5136,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2236 u108 108),Z6162,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R Z6927 u44 44) u108 108),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4236,Z7765,(R u15 Z622 15)⟩,⟨Z1452,(R Z5314 u86 86),Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6408,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R Z7085 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,(R (R Z7284 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R Z885 u26 26),(R (R Z4576 u100 100) u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1783,Z5494,Z1783,Z1783⟩,⟨(R u49 Z2707 49),(R (R Z6674 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3738,(R (R Z7509 u88 88) u92 92),(R u1 Z201 1)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z4962 u112 112),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2113,Z5994,Z2113,Z2113⟩,⟨(R Z2989 u26 26),(R Z6818 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4058 u86 86),(R (R (R Z7673 u44 44) u92 92) u108 108),(R Z484 u26 26)⟩,⟨(R u90 Z1267 90),Z5178,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2344,Z6220,Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z6951 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z677,(R (R Z4284 u86 86) u103 103),Z7814,Z677⟩,⟨Z1495,(R Z5347 u86 86),Z1495,Z1495⟩,⟨(R u113 Z2535 113),(R Z6454 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z7124,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3587,(R Z7340 u92 92),(R u1 Z45 1)⟩,⟨Z938,Z4652,Z938,Z938⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5678 u102 102),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2770,(R Z6717 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z265,Z3774,(R (R (R Z7534 u44 44) u88 88) u108 108),Z265⟩,⟨(R Z1071 u86 86),(R Z5028 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2145,Z6050,Z2145,Z2145⟩,⟨Z3012,Z6854,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z518 15),Z4120,Z7696,(R u15 Z518 15)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5209,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2361,Z6312,Z2361,Z2361⟩,⟨Z3202,Z6984,Z3202,Z3202⟩⟩,⟨⟨Z715,(R Z4312 u86 86),Z715,Z715⟩,⟨(R u90 Z1532 90),(R (R Z5377 u86 86) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2551 49),Z6494,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,Z7169,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R Z7409 u88 88),(R u1 Z102 1)⟩,⟨Z967,Z4906,Z967,Z967⟩,⟨Z1929,(R (R Z5798 u102 102) u112 112),Z1929,Z1929⟩,⟨(R u127 Z2847 127),Z6747,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3847,(R (R (R Z7573 u44 44) u92 92) u108 108),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1089,(R Z5082 u86 86),Z1089,Z1089⟩,⟨Z2180,Z6098,Z2180,Z2180⟩,⟨(R u127 Z3062 127),(R (R Z6896 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,(R Z4176 u112 112),Z7727,Z579⟩,⟨(R Z1389 u92 92),Z5253,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2399 u102 102),(R Z6360 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3233 63),(R (R Z7022 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4366,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5401 u86 86),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2607 49),Z6540,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3439,(R Z7205 u88 88),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3498,Z7253,(R u1 Z8 1)⟩,⟨(R u79 Z785 79),Z4494,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5468 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2671,Z6616,Z2671,Z2671⟩⟩,⟨⟨Z165,Z3697,(R (R Z7481 u44 44) u108 108),Z165⟩,⟨Z988,(R Z4946 u86 86),Z988,Z988⟩,⟨Z2086,Z5960,Z2086,Z2086⟩,⟨(R u113 Z2946 113),Z6785,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R Z7643 u92 92),(R u65 Z441 65)⟩,⟨(R u32 Z1187 32),(R (R Z5153 u100 100) u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2241,(R Z6186 u92 92),Z2241,Z2241⟩,⟨(R u63 Z3127 63),Z6936,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4252,(R (R Z7787 u44 44) u108 108),(R u79 Z645 79)⟩,⟨Z1465,(R Z5320 u86 86),Z1465,Z1465⟩,⟨(R u49 Z2522 49),Z6418,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3264,(R Z7094 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,Z7296,(R u65 Z32 65)⟩,⟨(R Z889 u26 26),(R Z4596 u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1791,(R Z5505 u112 112),Z1791,Z1791⟩,⟨(R u113 Z2731 113),(R (R Z6682 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R Z7513 u88 88),(R u65 Z221 65)⟩,⟨Z1027,(R Z4981 u100 100),Z1027,Z1027⟩,⟨Z2121,(R (R Z6010 u44 44) u108 108),Z2121,Z2121⟩,⟨(R u90 Z2995 90),(R Z6826 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z495 90),Z4072,(R (R (R Z7679 u44 44) u92 92) u108 108),(R u90 Z495 90)⟩,⟨Z1287,(R Z5193 u86 86),Z1287,Z1287⟩,⟨Z2349,Z6256,Z2349,Z2349⟩,⟨Z3177,(R Z6957 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z690,(R Z4292 u86 86),(R (R Z7835 u44 44) u108 108),Z690⟩,⟨Z1500,(R (R Z5353 u86 86) u100 100),Z1500,Z1500⟩,⟨(R u113 Z2539 113),(R Z6464 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,Z7133,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R (R Z7365 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z948,Z4672,Z948,Z948⟩,⟨Z1875,(R (R (R Z5753 u100 100) u102 102) u103 103),Z1875,Z1875⟩,⟨(R Z2777 u56 56),Z6723,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R Z271 u8 8),Z3797,(R Z7542 u88 88),(R Z271 u8 8)⟩,⟨Z1077,(R Z5057 u86 86),Z1077,Z1077⟩,⟨Z2155,Z6064,Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R (R Z6875 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4130,Z7706,(R u79 Z539 79)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z5214 u103 103),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2365,Z6328,Z2365,Z2365⟩,⟨Z3212,Z6993,Z3212,Z3212⟩⟩,⟨⟨Z719,(R Z4332 u100 100),Z719,Z719⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R (R Z5382 u86 86) u102 102) u103 103),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2571 113),Z6504,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3376,Z7185,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R Z7426 u92 92),(R u65 Z116 65)⟩,⟨Z972,Z4919,Z972,Z972⟩,⟨Z1933,(R (R Z5807 u102 102) u112 112),Z1933,Z1933⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z6752 u92 92),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3858,Z7597,(R u104 (R u72 Z383 72) 104)⟩,⟨Z1093,(R Z5087 u86 86),Z1093,Z1093⟩,⟨(R Z2184 u108 108),Z6118,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3086,(R Z6903 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R Z591 u44 44),(R Z4190 u86 86),Z7739,(R Z591 u44 44)⟩,⟨(R u32 Z1399 32),(R (R Z5273 u100 100) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6372 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7030 u44 44) u108 108),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4440 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5407 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z6556,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R Z7211 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R (R Z7260 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4508,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,(R Z5474 u102 102),Z1765,Z1765⟩,⟨(R u120 Z2680 120),Z6628,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z175,Z3706,(R Z7493 u88 88),Z175⟩,⟨Z1000,(R Z4951 u86 86),Z1000,Z1000⟩,⟨Z2093,(R Z5976 u88 88),Z2093,Z2093⟩,⟨(R u113 Z2955 113),Z6791,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3885,(R Z7648 u92 92),(R u65 Z450 65)⟩,⟨Z1247,(R Z5159 u102 102),Z1247,Z1247⟩,⟨Z2317,Z6196,Z2317,Z2317⟩,⟨(R u63 Z3140 63),Z6942,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4264 u86 86),(R (R Z7803 u44 44) u108 108),(R u79 Z656 79)⟩,⟨Z1480,(R Z5325 u86 86),Z1480,Z1480⟩,⟨(R u113 Z2527 113),Z6434,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R Z7112 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,(R Z7311 u88 88),(R u1 Z37 1)⟩,⟨Z917,(R Z4616 u102 102),Z917,Z917⟩,⟨(R Z1815 u100 100),(R Z5615 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),Z6696,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R Z7520 u88 88),(R u65 Z232 65)⟩,⟨Z1044,Z4990,Z1044,Z1044⟩,⟨Z2133,Z6022,Z2133,Z2133⟩,⟨Z3002,Z6831,Z3002,Z3002⟩⟩,⟨⟨(R u90 Z499 90),(R Z4088 u102 102),(R Z7685 u92 92),(R u90 Z499 90)⟩,⟨(R u90 Z1322 90),(R (R Z5199 u86 86) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2353,(R Z6294 u88 88),Z2353,Z2353⟩,⟨Z3188,(R Z6973 u92 92),Z3188,Z3188⟩⟩,⟨⟨Z694,(R (R Z4298 u86 86) u112 112),(R (R Z7843 u44 44) u108 108),Z694⟩,⟨Z1508,(R Z5357 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2543 49),(R (R (R Z6475 u44 44) u92 92) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,Z7148,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R (R Z7399 u88 88) u92 92),(R u65 Z69 65)⟩,⟨Z952,Z4692,Z952,Z952⟩,⟨Z1894,(R (R Z5759 u100 100) u102 102),Z1894,Z1894⟩,⟨(R u120 Z2790 120),Z6731,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u72 Z284 72),Z3811,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u72 Z284 72)⟩,⟨Z1081,Z5072,Z1081,Z1081⟩,⟨(R Z2162 u44 44),Z6078,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3037 63),Z6884,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4144,Z7710,(R u79 Z550 79)⟩,⟨Z1356,Z5220,Z1356,Z1356⟩,⟨Z2380,Z6338,Z2380,Z2380⟩,⟨Z3221,Z7000,Z3221,Z3221⟩⟩,⟨⟨Z723,Z4344,Z723,Z723⟩,⟨(R u32 Z1617 32),(R (R (R Z5386 u86 86) u102 102) u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2575 113),(R (R Z6516 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3413,Z7192,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,Z7434,(R u65 Z127 65)⟩,⟨Z976,Z4924,Z976,Z976⟩,⟨Z1943,(R (R Z5813 u102 102) u112 112),Z1943,Z1943⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z6759 u44 44) u108 108),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z3863,Z7610,(R u104 (R u72 Z394 72) 104)⟩,⟨Z1129,Z5100,Z1129,Z1129⟩,⟨(R Z2188 u108 108),Z6132,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3097 u44 44),Z6908,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z613 u108 108),Z4196,Z7746,(R Z613 u108 108)⟩,⟨Z1403,(R Z5280 u102 102),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z7048 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4456 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5414 u86 86) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6568,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,Z7219,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,Z7268,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4560 u100 100) u103 103),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1773,(R (R Z5484 u103 103) u112 112),Z1773,Z1773⟩,⟨(R u120 Z2691 120),Z6662,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u72 Z184 72),Z3719,(R (R Z7503 u88 88) u92 92),(R u72 Z184 72)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4958 u103 103),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2108,Z5986,Z2108,Z2108⟩,⟨Z2965,(R Z6803 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z463,(R Z3958 u112 112),(R (R (R Z7655 u44 44) u92 92) u108 108),Z463⟩,⟨(R Z1260 u26 26),(R Z5164 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2326,Z6212,Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R (R Z6947 u88 88) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4276 u86 86) u100 100),(R (R Z7808 u44 44) u108 108),(R u79 Z660 79)⟩,⟨Z1491,(R (R Z5343 u86 86) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z6444,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7117 u92 92),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R (R Z7327 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z934,(R Z4632 u103 103),Z934,Z934⟩,⟨Z1828,Z5652,Z1828,Z1828⟩,⟨Z2750,Z6710,Z2750,Z2750⟩⟩,⟨⟨Z244,Z3767,(R Z7527 u88 88),Z244⟩,⟨Z1063,(R Z5022 u102 102),Z1063,Z1063⟩,⟨Z2141,Z6034,Z2141,Z2141⟩,⟨(R u90 Z3007 90),(R (R Z6843 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z507,Z4100,(R (R Z7692 u44 44) u108 108),Z507⟩,⟨(R u90 Z1332 90),(R Z5203 u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2357,(R Z6302 u92 92),Z2357,Z2357⟩,⟨Z3197,(R Z6980 u92 92),Z3197,Z3197⟩⟩,⟨⟨Z702,(R Z4306 u86 86),(R (R Z7847 u44 44) u108 108),Z702⟩,⟨(R u32 Z1515 32),(R (R (R Z5373 u86 86) u100 100) u102 102),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2547 49),(R Z6482 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3345,(R (R Z7163 u44 44) u108 108),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R Z7403 u88 88),(R u1 Z89 1)⟩,⟨Z963,(R Z4716 u112 112),Z963,Z963⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z5781 u100 100),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u63 Z2826 63),Z6739,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3823,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u15 Z318 15)⟩,⟨Z1085,(R (R Z5078 u86 86) u100 100),Z1085,Z1085⟩,⟨Z2170,Z6088,Z2170,Z2170⟩,⟨(R u127 Z3051 127),(R Z6889 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4160 u103 103),(R (R Z7723 u44 44) u108 108),(R u79 Z557 79)⟩,⟨Z1381,Z5245,Z1381,Z1381⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6354 u88 88) u92 92),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3225,(R (R Z7011 u44 44) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z731 15),(R Z4354 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R Z5395 u86 86) u103 103),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2594,Z6530,Z2594,Z2594⟩,⟨Z3432,Z7200,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3670,Z7441,Z139⟩,⟨Z980,Z4936,Z980,Z980⟩,⟨(R Z1948 u40 40),(R Z5848 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6765 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3869,(R (R Z7623 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R Z1154 u31 31),Z5125,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2212 u44 44),(R (R Z6150 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3119 u92 92),Z6914,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4220 u102 102),(R (R Z7760 u44 44) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u32 Z1413 32),(R Z5285 u103 103),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2509 49),(R Z6396 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R (R Z7077 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4474 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1729,Z5441,Z1729,Z1729⟩,⟨Z2645,Z6586,Z2645,Z2645⟩,⟨Z3465,(R (R (R Z7233 u44 44) u92 92) u108 108),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,Z7248,(R u1 Z4 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4486,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1737,(R (R Z5464 u100 100) u102 102),Z1737,Z1737⟩,⟨(R Z2668 u56 56),Z6608,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R Z162 u8 8),Z3683,(R (R Z7456 u44 44) u108 108),(R Z162 u8 8)⟩,⟨Z985,(R (R Z4943 u86 86) u102 102),Z985,Z985⟩,⟨(R Z2002 u40 40),Z5954,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2932 49),(R Z6781 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R (R (R Z7638 u44 44) u92 92) u108 108),(R u65 Z434 65)⟩,⟨(R Z1179 u88 88),(R (R Z5148 u100 100) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2237 u108 108),(R Z6178 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3124,(R Z6932 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z631 15),(R Z4240 u112 112),Z7768,(R u15 Z631 15)⟩,⟨Z1453,(R Z5315 u86 86),Z1453,Z1453⟩,⟨(R u49 Z2515 49),Z6410,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R Z7087 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,(R (R Z7285 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R Z886 u26 26),(R Z4584 u100 100),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1785,(R Z5499 u112 112),Z1785,Z1785⟩,⟨(R u49 Z2712 49),(R (R Z6676 u44 44) u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3739,(R (R Z7510 u88 88) u92 92),(R u1 Z206 1)⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨Z2115,Z5998,Z2115,Z2115⟩,⟨(R Z2990 u26 26),(R Z6819 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z486,(R Z4060 u86 86),(R Z7674 u92 92),Z486⟩,⟨(R u90 Z1268 90),(R Z5179 u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2345,Z6222,Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z682,(R Z4286 u86 86),Z7817,Z682⟩,⟨Z1496,(R (R Z5348 u86 86) u112 112),Z1496,Z1496⟩,⟨(R u113 Z2536 113),(R Z6456 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,Z7126,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R (R Z7348 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z939,Z4656,Z939,Z939⟩,⟨Z1871,(R Z5679 u102 102),Z1871,Z1871⟩,⟨Z2773,(R Z6719 u92 92),Z2773,Z2773⟩⟩,⟨⟨Z267,Z3793,(R Z7537 u88 88),Z267⟩,⟨(R Z1072 u86 86),Z5040,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2146,(R Z6054 u92 92),Z2146,Z2146⟩,⟨Z3018,(R (R Z6858 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),Z4124,Z7697,(R u15 Z519 15)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5210,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2362,Z6314,Z2362,Z2362⟩,⟨Z3203,(R (R Z6987 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z716,Z4320,Z716,Z716⟩,⟨(R u90 Z1533 90),(R (R (R Z5378 u86 86) u100 100) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2568 113),Z6496,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3359,(R Z7176 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,Z7412,(R u1 Z104 1)⟩,⟨Z969,Z4908,Z969,Z969⟩,⟨Z1930,(R Z5800 u102 102),Z1930,Z1930⟩,⟨(R u127 Z2850 127),Z6748,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3848,Z7578,(R u79 Z340 79)⟩,⟨Z1090,(R Z5083 u86 86),Z1090,Z1090⟩,⟨Z2181,Z6102,Z2181,Z2181⟩,⟨(R u127 Z3063 127),Z6899,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4184,Z7728,(R Z587 u44 44)⟩,⟨(R Z1390 u92 92),(R (R Z5268 u100 100) u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6362 u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3237 63),(R (R Z7027 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4368,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1659,(R Z5402 u86 86),Z1659,Z1659⟩,⟨(R u49 Z2609 49),Z6548,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3445,(R Z7206 u88 88),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,Z7254,(R u1 Z9 1)⟩,⟨(R u79 (R u72 Z786 72) 79),Z4496,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5469 u100 100) u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2672 u56 56),Z6622,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R Z167 u8 8),Z3701,Z7486,(R Z167 u8 8)⟩,⟨Z989,(R Z4947 u86 86),Z989,Z989⟩,⟨Z2087,Z5962,Z2087,Z2087⟩,⟨(R u113 Z2947 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R Z7644 u92 92),(R u65 Z446 65)⟩,⟨(R u32 Z1193 32),(R Z5156 u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2295,Z6190,Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z6937,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4254 u86 86),(R (R Z7788 u44 44) u108 108),(R u79 Z646 79)⟩,⟨(R Z1470 u31 31),(R Z5321 u86 86),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2524 49),Z6428,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R (R Z7102 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R (R Z7302 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u90 Z904 90),(R Z4600 u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5508,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2732 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,(R Z7514 u88 88),(R u65 Z225 65)⟩,⟨Z1031,(R Z4982 u102 102),Z1031,Z1031⟩,⟨Z2128,(R (R Z6012 u44 44) u108 108),Z2128,Z2128⟩,⟨Z2997,(R Z6827 u92 92),Z2997,Z2997⟩⟩,⟨⟨Z496,Z4076,(R (R (R Z7680 u44 44) u92 92) u108 108),Z496⟩,⟨(R u90 Z1319 90),(R Z5195 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2350,(R (R Z6274 u44 44) u108 108),Z2350,Z2350⟩,⟨Z3182,Z6963,Z3182,Z3182⟩⟩,⟨⟨Z691,(R Z4294 u86 86),(R (R Z7836 u44 44) u108 108),Z691⟩,⟨(R u32 Z1502 32),(R (R Z5354 u86 86) u102 102),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2540 113),(R Z6470 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R (R Z7140 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3602,(R (R Z7383 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z949,Z4676,Z949,Z949⟩,⟨Z1879,(R (R Z5754 u100 100) u102 102),Z1879,Z1879⟩,⟨Z2778,(R (R Z6726 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z272,Z3799,(R Z7543 u88 88),Z272⟩,⟨Z1078,Z5058,Z1078,Z1078⟩,⟨Z2156,Z6066,Z2156,Z2156⟩,⟨(R u63 Z3030 63),(R (R Z6876 u44 44) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4132,(R (R Z7707 u44 44) u108 108),(R u79 Z543 79)⟩,⟨Z1341,Z5215,Z1341,Z1341⟩,⟨Z2366,(R (R Z6330 u44 44) u108 108),Z2366,Z2366⟩,⟨Z3217,(R (R Z6996 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨Z720,(R Z4334 u102 102),Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5383 u86 86) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),Z6510,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,(R Z7188 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R (R (R Z7429 u44 44) u92 92) u108 108),(R u65 Z117 65)⟩,⟨Z973,Z4920,Z973,Z973⟩,⟨Z1934,(R Z5809 u102 102),Z1934,Z1934⟩,⟨(R u120 Z2896 120),Z6754,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3859,(R (R Z7600 u44 44) u108 108),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1094,Z5090,Z1094,Z1094⟩,⟨(R Z2185 u108 108),(R Z6122 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3094 u44 44),(R Z6905 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z593,(R Z4191 u86 86),Z7742,Z593⟩,⟨(R u32 Z1400 32),(R Z5275 u100 100),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6378 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z7032,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4444,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5408 u86 86) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z6558,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3454,(R Z7212 u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z7262,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4512,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1770,(R Z5476 u102 102),Z1770,Z1770⟩,⟨(R u120 Z2684 120),(R (R Z6654 u44 44) u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u72 Z178 72),Z3710,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u72 Z178 72)⟩,⟨Z1006,Z4953,Z1006,Z1006⟩,⟨Z2095,Z5978,Z2095,Z2095⟩,⟨(R u113 Z2956 113),(R (R Z6794 u88 88) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R Z7649 u92 92),(R u65 Z452 65)⟩,⟨(R Z1256 u26 26),(R Z5160 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2318,Z6198,Z2318,Z2318⟩,⟨Z3149,Z6943,Z3149,Z3149⟩⟩,⟨⟨(R u79 Z657 79),(R Z4266 u86 86),Z7804,(R u79 Z657 79)⟩,⟨Z1481,(R Z5326 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2528 113),Z6436,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R (R Z7113 u44 44) u92 92) u108 108),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u1 Z38 1)⟩,⟨Z922,(R Z4620 u102 102),Z922,Z922⟩,⟨(R Z1817 u103 103),(R Z5620 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2743 113),Z6700,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R Z7521 u88 88),(R u65 Z237 65)⟩,⟨Z1045,(R (R Z5012 u100 100) u102 102),Z1045,Z1045⟩,⟨Z2134,Z6026,Z2134,Z2134⟩,⟨Z3003,(R (R Z6834 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u90 Z501 90),(R Z4092 u103 103),(R Z7687 u92 92),(R u90 Z501 90)⟩,⟨(R u90 Z1323 90),(R (R Z5200 u86 86) u103 103),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2354,(R Z6296 u88 88),Z2354,Z2354⟩,⟨Z3194,(R Z6974 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z695,(R (R Z4299 u86 86) u112 112),(R (R Z7844 u44 44) u108 108),Z695⟩,⟨Z1509,(R (R Z5359 u86 86) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2544 49),(R (R (R Z6476 u44 44) u92 92) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3331,Z7150,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R Z7400 u88 88),(R u65 Z70 65)⟩,⟨Z953,(R Z4696 u112 112),Z953,Z953⟩,⟨Z1896,(R (R Z5760 u100 100) u102 102),Z1896,Z1896⟩,⟨(R (R Z2804 u86 86) u102 102),Z6733,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3813,(R (R (R Z7557 u44 44) u88 88) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1082,(R Z5073 u86 86),Z1082,Z1082⟩,⟨Z2167,(R (R Z6082 u44 44) u108 108),Z2167,Z2167⟩,⟨(R u127 Z3045 127),Z6886,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4152 u100 100),Z7711,(R u79 Z551 79)⟩,⟨(R Z1363 u31 31),Z5221,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2381,Z6346,Z2381,Z2381⟩,⟨Z3222,(R (R Z7004 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z726 15),Z4348,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 Z1621 32),(R (R Z5388 u86 86) u102 102),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u113 Z2576 113),Z6520,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3417,Z7193,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,Z7435,(R u65 Z128 65)⟩,⟨Z977,(R Z4927 u100 100),Z977,Z977⟩,⟨Z1944,(R Z5816 u102 102),Z1944,Z1944⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6760,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z3864,Z7611,(R u104 (R u72 Z397 72) 104)⟩,⟨Z1130,Z5101,Z1130,Z1130⟩,⟨Z2189,Z6134,Z2189,Z2189⟩,⟨Z3099,Z6909,Z3099,Z3099⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4204,Z7747,(R (R Z614 u92 92) u108 108)⟩,⟨Z1404,(R (R Z5281 u102 102) u112 112),Z1404,Z1404⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6386 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3252 127),Z7049,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4464,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5417 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6578,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,(R (R Z7222 u44 44) u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,Z7270,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4564 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1774,(R Z5486 u103 103),Z1774,Z1774⟩,⟨(R Z2697 u100 100),Z6668,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z191 u100 100),Z3722,(R (R Z7506 u88 88) u92 92),(R Z191 u100 100)⟩,⟨(R Z1019 u88 88),Z4959,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2109,Z5988,Z2109,Z2109⟩,⟨Z2966,(R Z6804 u88 88),Z2966,Z2966⟩⟩,⟨⟨Z472,Z4052,(R Z7658 u92 92),Z472⟩,⟨(R u90 Z1262 90),(R Z5174 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2330,(R (R Z6214 u44 44) u108 108),Z2330,Z2330⟩,⟨(R u127 Z3154 127),(R Z6948 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,(R (R Z4278 u86 86) u102 102),(R (R Z7809 u44 44) u108 108),Z669⟩,⟨Z1492,(R (R Z5344 u86 86) u103 103),Z1492,Z1492⟩,⟨(R u113 Z2532 113),Z6448,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7118,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R Z7332 u92 92),(R u1 Z42 1)⟩,⟨Z935,(R (R Z4636 u103 103) u112 112),Z935,Z935⟩,⟨Z1834,(R (R Z5663 u100 100) u102 102),Z1834,Z1834⟩,⟨Z2753,Z6713,Z2753,Z2753⟩⟩,⟨⟨Z247,Z3769,(R Z7528 u88 88),Z247⟩,⟨Z1064,(R Z5024 u102 102),Z1064,Z1064⟩,⟨Z2142,Z6036,Z2142,Z2142⟩,⟨Z3008,Z6846,Z3008,Z3008⟩⟩,⟨⟨Z512,Z4104,Z7693,Z512⟩,⟨(R u90 Z1333 90),(R (R Z5204 u86 86) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2358,Z6306,Z2358,Z2358⟩,⟨Z3198,(R Z6981 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z705,(R Z4307 u86 86),(R (R Z7848 u44 44) u108 108),Z705⟩,⟨(R u32 Z1516 32),(R (R (R Z5374 u86 86) u100 100) u103 103),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2548 49),(R Z6486 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,(R (R Z7164 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u1 Z91 1)⟩,⟨Z964,(R Z4720 u112 112),Z964,Z964⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5785 u100 100) u112 112),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6740,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3830,(R Z7562 u88 88),(R u15 Z320 15)⟩,⟨Z1086,(R (R Z5079 u86 86) u102 102),Z1086,Z1086⟩,⟨Z2171,Z6090,Z2171,Z2171⟩,⟨(R u127 Z3056 127),Z6890,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z562,Z4164,(R (R Z7724 u44 44) u108 108),Z562⟩,⟨Z1382,Z5246,Z1382,Z1382⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6356 u88 88) u92 92),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3226,Z7012,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z732 15),(R Z4356 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R (R Z5396 u86 86) u103 103),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u49 Z2595 49),Z6532,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3433,Z7201,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3672,Z7442,Z141⟩,⟨Z981,(R Z4937 u86 86),Z981,Z981⟩,⟨(R Z1950 u40 40),(R Z5864 u112 112),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2921 49),(R Z6767 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R (R Z7624 u44 44) u108 108),(R u1 Z414 1)⟩,⟨(R Z1155 u31 31),Z5126,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2214 u44 44),(R (R Z6152 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6915,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z618,(R Z4224 u103 103),(R (R Z7761 u44 44) u108 108),Z618⟩,⟨Z1414,(R Z5308 u112 112),Z1414,Z1414⟩,⟨(R u49 Z2510 49),(R Z6398 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),Z7078,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4476 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1730,Z5447,Z1730,Z1730⟩,⟨Z2647,Z6588,Z2647,Z2647⟩,⟨Z3467,(R Z7235 u92 92),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z7249,(R u1 Z5 1)⟩,⟨(R u15 Z765 15),Z4488,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1758,(R (R Z5465 u100 100) u103 103),Z1758,Z1758⟩,⟨(R Z2669 u56 56),(R (R Z6610 u44 44) u108 108),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R Z163 u8 8),Z3684,Z7459,(R Z163 u8 8)⟩,⟨Z986,(R (R Z4944 u86 86) u103 103),Z986,Z986⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨(R u113 Z2940 113),Z6782,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R Z7640 u92 92),(R u65 Z437 65)⟩,⟨(R Z1180 u88 88),(R Z5150 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2238 u108 108),(R Z6180 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3125 63),(R Z6934 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4248,(R (R Z7771 u44 44) u108 108),(R u15 Z634 15)⟩,⟨Z1454,(R (R Z5317 u86 86) u100 100),Z1454,Z1454⟩,⟨(R u49 Z2518 49),Z6412,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R (R Z7286 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z887,(R Z4588 u100 100),Z887,Z887⟩,⟨Z1788,Z5501,Z1788,Z1788⟩,⟨(R u49 Z2719 49),(R (R Z6678 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3741,(R (R Z7511 u88 88) u92 92),(R u1 Z212 1)⟩,⟨Z1025,Z4965,Z1025,Z1025⟩,⟨Z2116,Z6006,Z2116,Z2116⟩,⟨(R Z2991 u26 26),(R (R (R Z6824 u44 44) u92 92) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),Z4062,(R Z7677 u92 92),(R u90 Z488 90)⟩,⟨Z1273,(R Z5183 u112 112),Z1273,Z1273⟩,⟨Z2347,Z6230,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R Z6955 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R Z4288 u86 86),(R (R Z7833 u44 44) u108 108),Z688⟩,⟨Z1497,(R Z5350 u86 86),Z1497,Z1497⟩,⟨(R u113 Z2537 113),(R Z6458 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3322,Z7129,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,Z7351,(R u65 Z63 65)⟩,⟨Z940,(R Z4660 u112 112),Z940,Z940⟩,⟨Z1873,Z5691,Z1873,Z1873⟩,⟨(R Z2775 u56 56),Z6720,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R Z268 u8 8),Z3794,(R Z7540 u88 88),(R Z268 u8 8)⟩,⟨(R Z1074 u86 86),(R Z5052 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2153,Z6058,Z2153,Z2153⟩,⟨(R u63 Z3023 63),(R (R Z6869 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4126 u86 86),(R (R Z7700 u44 44) u108 108),(R u15 Z530 15)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5212 u100 100),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2363,Z6320,Z2363,Z2363⟩,⟨Z3208,Z6989,Z3208,Z3208⟩⟩,⟨⟨Z717,Z4322,Z717,Z717⟩,⟨Z1536,(R (R Z5380 u86 86) u100 100),Z1536,Z1536⟩,⟨(R u113 Z2569 113),Z6498,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,Z7177,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z113,Z3639,(R Z7423 u92 92),Z113⟩,⟨Z970,(R Z4912 u102 102),Z970,Z970⟩,⟨Z1931,(R Z5801 u102 102),Z1931,Z1931⟩,⟨(R u120 Z2886 120),Z6749,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3849,(R (R Z7583 u44 44) u108 108),(R u79 Z343 79)⟩,⟨Z1091,(R (R Z5084 u86 86) u112 112),Z1091,Z1091⟩,⟨Z2182,Z6110,Z2182,Z2182⟩,⟨Z3068,Z6900,Z3068,Z3068⟩⟩,⟨⟨(R Z588 u44 44),Z4188,Z7730,(R Z588 u44 44)⟩,⟨(R Z1392 u92 92),(R (R Z5269 u100 100) u103 103),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,(R Z6364 u88 88),Z2401,Z2401⟩,⟨(R u63 Z3238 63),(R (R Z7028 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4432 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5404 u86 86) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z6550 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3446,(R Z7207 u88 88),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,Z7255,(R u1 Z12 1)⟩,⟨(R u79 (R u72 Z789 72) 79),(R Z4498 u112 112),(R u79 (R u72 Z789 72) 79),(R u79 (R u72 Z789 72) 79)⟩,⟨(R Z1762 u100 100),(R Z5471 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2673 u56 56),Z6624,(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u72 Z172 72),Z3703,(R (R Z7489 u88 88) u92 92),(R u72 Z172 72)⟩,⟨Z990,(R (R Z4948 u86 86) u112 112),Z990,Z990⟩,⟨Z2089,Z5970,Z2089,Z2089⟩,⟨(R u113 Z2952 113),Z6789,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R Z7646 u92 92),(R u65 Z447 65)⟩,⟨(R (R Z1205 u8 8) u56 56),(R (R Z5157 u102 102) u103 103),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨Z2300,Z6192,Z2300,Z2300⟩,⟨(R u63 Z3136 63),Z6938,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4256 u86 86),(R (R Z7789 u44 44) u108 108),(R u79 Z647 79)⟩,⟨(R Z1471 u31 31),(R Z5322 u86 86),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2525 113),(R (R Z6430 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R Z7107 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z35,Z3555,(R (R Z7308 u88 88) u92 92),Z35⟩,⟨(R u90 Z905 90),(R Z4604 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5591,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2733 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R (R (R Z7517 u44 44) u88 88) u108 108),(R u65 Z226 65)⟩,⟨Z1032,Z4986,Z1032,Z1032⟩,⟨Z2130,Z6014,Z2130,Z2130⟩,⟨(R u90 Z2998 90),Z6829,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4084 u100 100),(R (R (R Z7681 u44 44) u92 92) u108 108),(R u90 Z497 90)⟩,⟨(R u90 Z1320 90),(R Z5196 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2351,(R (R Z6276 u44 44) u108 108),Z2351,Z2351⟩,⟨Z3184,(R Z6971 u92 92),Z3184,Z3184⟩⟩,⟨⟨Z692,(R Z4296 u86 86),Z7838,Z692⟩,⟨(R u32 Z1503 32),(R (R Z5355 u86 86) u103 103),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2541,(R Z6472 u92 92),Z2541,Z2541⟩,⟨Z3326,Z7146,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3603,(R (R Z7389 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z950,(R Z4680 u112 112),Z950,Z950⟩,⟨Z1886,(R (R Z5756 u100 100) u102 102),Z1886,Z1886⟩,⟨(R Z2779 u56 56),Z6727,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R Z273 u8 8),Z3800,(R Z7544 u88 88),(R Z273 u8 8)⟩,⟨Z1079,(R Z5063 u100 100),Z1079,Z1079⟩,⟨(R Z2158 u44 44),Z6070,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3031 63),(R (R Z6877 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4140,Z7708,(R u79 Z544 79)⟩,⟨Z1343,Z5216,Z1343,Z1343⟩,⟨Z2367,(R (R Z6332 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3218,Z6997,Z3218,Z3218⟩⟩,⟨⟨Z721,(R Z4338 u103 103),Z721,Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5384 u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),Z6512,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3380,(R Z7190 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R Z7430 u92 92),(R u65 Z118 65)⟩,⟨Z974,(R Z4921 u86 86),Z974,Z974⟩,⟨Z1941,(R Z5810 u102 102),Z1941,Z1941⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6755,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u72 Z390 72),Z3860,(R (R Z7607 u44 44) u108 108),(R u72 Z390 72)⟩,⟨Z1095,(R Z5093 u102 102),Z1095,Z1095⟩,⟨(R Z2186 u108 108),Z6126,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3095 u44 44),Z6906,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z602,(R Z4192 u86 86),(R (R Z7743 u44 44) u108 108),Z602⟩,⟨(R u32 Z1401 32),(R Z5276 u100 100),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6380 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),Z7034,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4448,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5410 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z6564,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R Z7213 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z7263,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4554 u100 100) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1771,(R (R Z5477 u102 102) u112 112),Z1771,Z1771⟩,⟨(R u120 Z2686 120),(R (R Z6656 u44 44) u108 108),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u72 Z179 72),Z3716,(R (R Z7501 u88 88) u92 92),(R u72 Z179 72)⟩,⟨Z1012,(R Z4956 u100 100),Z1012,Z1012⟩,⟨Z2096,Z5980,Z2096,Z2096⟩,⟨(R u113 Z2958 113),(R Z6795 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,Z3898,(R Z7650 u92 92),Z455⟩,⟨(R Z1257 u26 26),(R (R Z5161 u102 102) u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2319,Z6204,Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z6944,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4268 u86 86),Z7806,(R u79 Z658 79)⟩,⟨Z1482,(R Z5340 u86 86),Z1482,Z1482⟩,⟨(R u113 Z2529 113),Z6438,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7114 u92 92),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,(R Z7318 u88 88),(R u1 Z39 1)⟩,⟨Z925,(R Z4624 u103 103),Z925,Z925⟩,⟨Z1821,(R (R Z5621 u102 102) u112 112),Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z6702,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3764,(R Z7523 u88 88),(R u65 Z238 65)⟩,⟨Z1046,(R Z5014 u100 100),Z1046,Z1046⟩,⟨Z2135,Z6028,Z2135,Z2135⟩,⟨(R u90 Z3004 90),Z6836,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4096,Z7688,(R u90 Z502 90)⟩,⟨(R u90 Z1324 90),(R Z5201 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2355,Z6298,Z2355,Z2355⟩,⟨Z3195,(R (R (R Z6977 u44 44) u92 92) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z696,(R (R Z4300 u86 86) u112 112),(R (R Z7845 u44 44) u108 108),Z696⟩,⟨Z1510,(R Z5361 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2545 49),(R Z6478 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3341,Z7151,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R Z7401 u88 88),(R u65 Z71 65)⟩,⟨Z960,Z4704,Z960,Z960⟩,⟨Z1897,(R Z5773 u100 100),Z1897,Z1897⟩,⟨Z2806,Z6735,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z315 15),Z3816,(R (R (R Z7558 u44 44) u88 88) u108 108),(R u15 Z315 15)⟩,⟨Z1083,(R Z5075 u86 86),Z1083,Z1083⟩,⟨Z2168,(R (R Z6084 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u127 Z3049 127),(R Z6887 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4154 u102 102),(R (R Z7718 u44 44) u108 108),(R u79 Z555 79)⟩,⟨(R Z1364 u31 31),(R Z5237 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2384,Z6348,Z2384,Z2384⟩,⟨Z3223,Z7007,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z727 15),Z4350,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 Z1623 32),(R (R Z5389 u86 86) u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2577 113),Z6522,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3418,(R (R Z7197 u44 44) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,Z7436,(R u65 Z129 65)⟩,⟨Z978,(R Z4928 u102 102),Z978,Z978⟩,⟨(R Z1945 u40 40),(R Z5843 u112 112),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2912,Z6761,Z2912,Z2912⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3866,(R (R Z7618 u44 44) u108 108),(R (R u72 Z400 72) u88 88)⟩,⟨Z1141,Z5115,Z1141,Z1141⟩,⟨(R Z2210 u44 44),Z6138,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3108,(R (R Z6912 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4214 u100 100),(R (R Z7754 u44 44) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u32 Z1411 32),(R Z5283 u102 102),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R Z2477 u44 44),(R Z6390 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z7063 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4466,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1712,(R Z5434 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R Z7229 u92 92),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R (R Z7278 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4568 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1775,(R Z5490 u112 112),Z1775,Z1775⟩,⟨Z2700,Z6670,Z2700,Z2700⟩⟩,⟨⟨Z194,Z3733,(R (R (R (R Z7507 u44 44) u88 88) u92 92) u108 108),Z194⟩,⟨(R Z1020 u92 92),Z4960,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2110,Z5990,Z2110,Z2110⟩,⟨Z2976,Z6810,Z2976,Z2976⟩⟩,⟨⟨(R Z480 u26 26),Z4056,(R (R (R Z7662 u44 44) u92 92) u108 108),(R Z480 u26 26)⟩,⟨(R u90 Z1264 90),Z5176,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2342,(R (R Z6216 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z6949 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,(R (R Z4280 u86 86) u102 102),(R (R Z7810 u44 44) u108 108),Z671⟩,⟨Z1493,(R Z5345 u86 86),Z1493,Z1493⟩,⟨(R u113 Z2533 113),(R Z6450 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,Z7120,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R Z7333 u92 92),(R u1 Z43 1)⟩,⟨Z936,(R Z4644 u103 103),Z936,Z936⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5671 u100 100),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2761,Z6714,Z2761,Z2761⟩⟩,⟨⟨Z255,Z3771,(R Z7529 u88 88),Z255⟩,⟨Z1069,(R (R Z5025 u102 102) u112 112),Z1069,Z1069⟩,⟨Z2143,Z6042,Z2143,Z2143⟩,⟨(R u90 Z3009 90),Z6848,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4108 u112 112),Z7694,(R u15 Z513 15)⟩,⟨(R u90 Z1334 90),(R Z5206 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2359,Z6308,Z2359,Z2359⟩,⟨Z3200,Z6982,Z3200,Z3200⟩⟩,⟨⟨Z706,(R Z4308 u86 86),Z7851,Z706⟩,⟨Z1520,(R (R Z5375 u86 86) u100 100),Z1520,Z1520⟩,⟨(R u49 Z2549 49),(R Z6490 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R (R Z7165 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R Z7407 u88 88),(R u1 Z92 1)⟩,⟨Z965,Z4732,Z965,Z965⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R (R Z5792 u102 102) u103 103) u112 112),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R Z6743 u44 44) u108 108),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3842,(R Z7563 u88 88),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1087,(R (R Z5080 u86 86) u103 103),Z1087,Z1087⟩,⟨Z2172,Z6094,Z2172,Z2172⟩,⟨(R u127 Z3057 127),Z6892,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z565,Z4168,(R (R Z7725 u44 44) u108 108),Z565⟩,⟨Z1387,(R Z5248 u100 100),Z1387,Z1387⟩,⟨(R Z2397 u112 112),(R Z6358 u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3227,Z7014,Z3227,Z3227⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4362,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5397 u86 86),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2597 49),Z6534,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R (R Z7203 u88 88) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z150,Z3675,Z7443,Z150⟩,⟨Z982,(R Z4939 u86 86),Z982,Z982⟩,⟨Z1990,Z5868,Z1990,Z1990⟩,⟨(R u49 Z2926 49),(R (R Z6774 u44 44) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R (R Z7626 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1167,(R Z5128 u100 100),Z1167,Z1167⟩,⟨Z2229,Z6154,Z2229,Z2229⟩,⟨(R (R Z3121 u92 92) u108 108),Z6916,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z619 15),Z4228,(R (R Z7762 u44 44) u108 108),(R u15 Z619 15)⟩,⟨(R Z1418 u26 26),(R Z5309 u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2511 49),(R Z6400 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R (R Z7083 u88 88) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4478 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1733,(R Z5450 u112 112),Z1733,Z1733⟩,⟨Z2655,Z6590,Z2655,Z2655⟩,⟨Z3488,(R Z7236 u92 92),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,(R (R Z7252 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4492,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5466 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2670 u56 56),(R (R Z6612 u44 44) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R Z164 u8 8),Z3686,(R (R Z7480 u44 44) u108 108),(R Z164 u8 8)⟩,⟨Z987,(R Z4945 u86 86),Z987,Z987⟩,⟨Z2084,Z5959,Z2084,Z2084⟩,⟨(R u113 Z2943 113),Z6783,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R Z7641 u92 92),(R u65 Z440 65)⟩,⟨(R u32 Z1184 32),(R Z5152 u100 100),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2240 u108 108),Z6184,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3126 63),Z6935,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z643,Z4250,(R (R Z7782 u44 44) u108 108),Z643⟩,⟨Z1464,(R (R Z5318 u86 86) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2521 49),Z6414,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3263 127),(R Z7091 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z7290,(R u65 Z30 65)⟩,⟨(R Z888 u26 26),(R (R Z4592 u102 102) u103 103),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1789,(R Z5504 u112 112),Z1789,Z1789⟩,⟨(R u113 Z2727 113),(R (R Z6680 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,(R Z7512 u88 88),(R u1 Z213 1)⟩,⟨Z1026,Z4979,Z1026,Z1026⟩,⟨Z2119,Z6008,Z2119,Z2119⟩,⟨Z2992,(R Z6825 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u90 Z491 90),Z4064,(R (R (R Z7678 u44 44) u92 92) u108 108),(R u90 Z491 90)⟩,⟨Z1274,Z5186,Z1274,Z1274⟩,⟨Z2348,Z6232,Z2348,Z2348⟩,⟨Z3175,(R Z6956 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z689,(R Z4290 u86 86),(R (R Z7834 u44 44) u108 108),Z689⟩,⟨Z1499,(R Z5351 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2538 113),(R Z6462 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R (R Z7132 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R (R Z7357 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z941,Z4668,Z941,Z941⟩,⟨Z1874,Z5707,Z1874,Z1874⟩,⟨(R Z2776 u56 56),Z6722,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R Z270 u8 8),Z3795,(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z270 u8 8)⟩,⟨Z1075,Z5056,Z1075,Z1075⟩,⟨Z2154,Z6062,Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R (R Z6874 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4128 u86 86),Z7703,(R u15 Z531 15)⟩,⟨(R u90 Z1339 90),(R Z5213 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2364,Z6326,Z2364,Z2364⟩,⟨Z3211,Z6990,Z3211,Z3211⟩⟩,⟨⟨Z718,Z4324,Z718,Z718⟩,⟨(R u90 Z1545 90),(R (R Z5381 u86 86) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2570 113),Z6500,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,(R (R Z7183 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R Z7424 u92 92),(R u65 Z115 65)⟩,⟨Z971,(R Z4917 u112 112),Z971,Z971⟩,⟨Z1932,(R (R Z5803 u102 102) u112 112),Z1932,Z1932⟩,⟨(R u120 (R u104 Z2888 104) 120),(R Z6750 u88 88),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u72 Z380 72),Z3854,(R (R Z7592 u44 44) u108 108),(R u72 Z380 72)⟩,⟨Z1092,(R Z5086 u86 86),Z1092,Z1092⟩,⟨(R Z2183 u108 108),(R Z6114 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3071,Z6902,Z3071,Z3071⟩⟩,⟨⟨(R Z590 u44 44),(R Z4189 u86 86),(R (R Z7736 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1393,(R Z5272 u100 100),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6366 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z7029 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4436 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5406 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6552 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,(R (R (R Z7210 u44 44) u88 88) u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,Z7257,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4500 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1763 u102 102),(R Z5472 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2678 120),Z6626,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u72 Z173 72),Z3704,(R Z7490 u88 88),(R u72 Z173 72)⟩,⟨Z999,(R Z4950 u86 86),Z999,Z999⟩,⟨Z2090,(R Z5974 u88 88),Z2090,Z2090⟩,⟨(R u113 Z2953 113),Z6790,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3884,(R (R (R Z7647 u44 44) u92 92) u108 108),(R u65 Z449 65)⟩,⟨Z1235,(R Z5158 u102 102),Z1235,Z1235⟩,⟨Z2312,Z6194,Z2312,Z2312⟩,⟨(R u63 Z3138 63),(R (R Z6941 u44 44) u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4262 u86 86),(R (R Z7790 u44 44) u108 108),(R u79 Z648 79)⟩,⟨Z1478,(R (R Z5323 u86 86) u112 112),Z1478,Z1478⟩,⟨(R u113 Z2526 113),(R (R Z6432 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7108 u92 92),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3557,(R Z7309 u88 88),(R u1 Z36 1)⟩,⟨(R Z913 u86 86),(R (R Z4608 u102 102) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5597,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2738 113),(R (R Z6688 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R Z7519 u88 88),(R u65 Z227 65)⟩,⟨Z1037,Z4989,Z1037,Z1037⟩,⟨Z2131,Z6018,Z2131,Z2131⟩,⟨(R u90 Z3001 90),Z6830,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z498,(R Z4086 u102 102),(R Z7684 u92 92),Z498⟩,⟨(R u90 Z1321 90),(R (R Z5198 u86 86) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2352,Z6280,Z2352,Z2352⟩,⟨Z3186,(R Z6972 u92 92),Z3186,Z3186⟩⟩,⟨⟨Z693,(R (R Z4297 u86 86) u112 112),Z7839,Z693⟩,⟨(R u32 Z1504 32),(R Z5356 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2542 49),(R (R (R Z6474 u44 44) u92 92) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R (R Z7147 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R (R Z7391 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z951,Z4688,Z951,Z951⟩,⟨Z1891,(R (R (R Z5757 u100 100) u102 102) u112 112),Z1891,Z1891⟩,⟨(R u120 Z2781 120),Z6729,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u72 Z275 72),Z3810,(R Z7545 u88 88),(R u72 Z275 72)⟩,⟨Z1080,(R Z5064 u102 102),Z1080,Z1080⟩,⟨(R Z2159 u44 44),Z6072,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3035 63),Z6881,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4142,Z7709,(R u79 Z545 79)⟩,⟨Z1355,(R Z5218 u112 112),Z1355,Z1355⟩,⟨Z2368,Z6336,Z2368,Z2368⟩,⟨Z3220,Z6999,Z3220,Z3220⟩⟩,⟨⟨Z722,(R Z4340 u103 103),Z722,Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5385 u86 86) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2574 113),(R (R Z6514 u44 44) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3412,Z7191,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R Z7432 u92 92),(R u65 Z126 65)⟩,⟨Z975,Z4922,Z975,Z975⟩,⟨Z1942,(R (R Z5812 u102 102) u112 112),Z1942,Z1942⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6756,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3861,Z7608,(R u104 (R u72 Z392 72) 104)⟩,⟨Z1096,(R Z5098 u112 112),Z1096,Z1096⟩,⟨Z2187,Z6130,Z2187,Z2187⟩,⟨(R Z3096 u44 44),Z6907,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z612 u92 92),Z4194,Z7744,(R Z612 u92 92)⟩,⟨Z1402,(R (R Z5277 u102 102) u103 103),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z7036,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4452,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5413 u86 86) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6566,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R Z7214 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R (R Z7267 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4556 u100 100) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1772,(R Z5479 u102 102),Z1772,Z1772⟩,⟨Z2688,Z6660,Z2688,Z2688⟩⟩,⟨⟨Z181,Z3718,(R (R Z7502 u88 88) u92 92),Z181⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4957 u102 102),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2107,(R Z5982 u92 92),Z2107,Z2107⟩,⟨Z2961,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z459,Z3922,(R Z7651 u92 92),Z459⟩,⟨(R Z1259 u26 26),(R Z5163 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2321,Z6210,Z2321,Z2321⟩,⟨(R u127 Z3152 127),Z6945,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4274 u86 86) u100 100),Z7807,(R u79 Z659 79)⟩,⟨Z1490,(R (R Z5342 u86 86) u100 100),Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z6442,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),(R Z7116 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,Z7321,(R u1 Z40 1)⟩,⟨Z926,(R Z4628 u103 103),Z926,Z926⟩,⟨Z1822,(R Z5623 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2745 113),Z6706,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u65 Z239 65)⟩,⟨Z1048,(R (R Z5017 u100 100) u112 112),Z1048,Z1048⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨(R u90 Z3006 90),Z6837,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z504 90),Z4098,Z7689,(R u90 Z504 90)⟩,⟨(R u90 Z1331 90),(R Z5202 u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2356,Z6300,Z2356,Z2356⟩,⟨Z3196,(R Z6979 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z697,(R Z4305 u86 86),(R (R Z7846 u44 44) u108 108),Z697⟩,⟨(R u32 Z1514 32),(R Z5362 u86 86),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2546 49),(R Z6480 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3342,(R (R Z7158 u44 44) u108 108),Z3342,Z3342⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R Z7402 u88 88),Z88⟩,⟨Z961,Z4708,Z961,Z961⟩,⟨Z1917,(R (R Z5779 u100 100) u112 112),Z1917,Z1917⟩,⟨(R u63 Z2824 63),(R Z6736 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3817,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u15 Z317 15)⟩,⟨Z1084,(R Z5076 u86 86),Z1084,Z1084⟩,⟨Z2169,Z6086,Z2169,Z2169⟩,⟨(R u127 Z3050 127),Z6888,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4156 u102 102),Z7720,(R u79 Z556 79)⟩,⟨(R Z1366 u31 31),(R Z5243 u112 112),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2393,(R Z6350 u88 88),Z2393,Z2393⟩,⟨Z3224,Z7010,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z728 15),Z4352,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 Z1624 32),(R (R (R Z5393 u86 86) u103 103) u112 112),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨Z2593,Z6526,Z2593,Z2593⟩,⟨Z3420,Z7199,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R (R Z7439 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z979,Z4935,Z979,Z979⟩,⟨(R Z1946 u40 40),Z5845,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2917 49),Z6762,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z406,Z3868,Z7620,Z406⟩,⟨Z1142,(R Z5118 u102 102),Z1142,Z1142⟩,⟨(R Z2211 u44 44),Z6146,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3118 u108 108),Z6913,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4216 u100 100),(R (R Z7759 u44 44) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u32 Z1412 32),(R Z5284 u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6394 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),Z7071,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4468,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1723,Z5436,Z1723,Z1723⟩,⟨(R u113 Z2636 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,(R Z7230 u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,(R (R Z7283 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z864,(R Z4572 u100 100),Z864,Z864⟩,⟨Z1782,Z5492,Z1782,Z1782⟩,⟨(R u49 Z2706 49),Z6672,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3735,(R (R Z7508 u88 88) u92 92),(R u1 Z200 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4961,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2112,Z5992,Z2112,Z2112⟩,⟨Z2977,(R (R Z6813 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R Z483 u26 26),(R Z4057 u86 86),(R Z7665 u92 92),(R Z483 u26 26)⟩,⟨(R u90 Z1265 90),Z5177,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2343,Z6218,Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R Z6950 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,(R (R Z4282 u86 86) u103 103),(R (R Z7811 u44 44) u108 108),Z676⟩,⟨Z1494,(R Z5346 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2534 113),(R Z6452 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R (R Z7123 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R (R (R Z7338 u44 44) u92 92) u108 108),(R u1 Z44 1)⟩,⟨Z937,(R Z4648 u103 103),Z937,Z937⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5676 u102 102) u112 112),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2762,Z6716,Z2762,Z2762⟩⟩,⟨⟨Z256,Z3773,(R Z7530 u88 88),Z256⟩,⟨(R Z1070 u86 86),(R Z5027 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2144,(R Z6046 u88 88),Z2144,Z2144⟩,⟨(R u90 Z3010 90),(R (R Z6851 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z517 15),Z4116,Z7695,(R u15 Z517 15)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z5207 u86 86),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2360,Z6310,Z2360,Z2360⟩,⟨Z3201,Z6983,Z3201,Z3201⟩⟩,⟨⟨Z714,(R Z4310 u86 86),Z7852,Z714⟩,⟨(R Z1525 u26 26),(R (R Z5376 u86 86) u100 100),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2550 49),(R Z6492 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3355,(R (R Z7166 u44 44) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R Z7408 u88 88),(R u1 Z100 1)⟩,⟨Z966,(R Z4905 u86 86),Z966,Z966⟩,⟨(R Z1922 u102 102),(R Z5797 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6746,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3843,(R Z7564 u88 88),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1088,(R Z5081 u86 86),Z1088,Z1088⟩,⟨Z2179,Z6096,Z2179,Z2179⟩,⟨(R u127 Z3061 127),Z6893,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z577,Z4172,(R (R Z7726 u44 44) u108 108),Z577⟩,⟨(R Z1388 u92 92),Z5251,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6359 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3232 63),Z7015,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4364,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R Z5399 u86 86) u112 112),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2598 49),Z6536,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3437,(R Z7204 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z156,Z3680,(R (R Z7448 u44 44) u108 108),Z156⟩,⟨Z983,(R Z4940 u86 86),Z983,Z983⟩,⟨(R Z1998 u40 40),(R Z5871 u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2927 49),Z6776,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3875,(R Z7633 u92 92),(R u1 Z424 1)⟩,⟨(R Z1176 u88 88),(R Z5134 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2230,Z6158,Z2230,Z2230⟩,⟨(R (R Z3122 u92 92) u108 108),Z6921,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4232,Z7764,(R u15 Z621 15)⟩,⟨Z1447,Z5312,Z1447,Z1447⟩,⟨(R u49 Z2513 49),(R Z6402 u92 92),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3258 127),(R Z7084 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4480 u102 102),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1735,Z5452,Z1735,Z1735⟩,⟨Z2656,Z6594,Z2656,Z2656⟩,⟨Z3489,(R (R Z7243 u44 44) u108 108),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37908 ok37908)
