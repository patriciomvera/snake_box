import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s15391 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 113260972589120) (lf 90117) (lf 90117)) (node (lf 11289920813158002606098) (lf 111057050353734) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 16175194343) (lf 3539321)) (node (node (lf 79174300680324) (lf 131953610063926) (lf 79174300680324) (lf 79174300680324)) (node (lf 12027736550504854511682) (lf 101158828245028) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 13872528070710259515448) (lf 1335360)) (node (node (lf 10268893319) (lf 1008923972597448790) (lf 10268893319) (lf 10268893319)) (lf 15101255893) (lf 3326217) (lf 819734305340571664)) (node (node (lf 1400995) (lf 105015306240036) (lf 1400995) (lf 1400995)) (lf 1925349) (lf 3178821) (lf 10201071640))) (node (node (node (lf 1335443) (lf 116559507849300) (lf 1335443) (lf 1335443)) (node (lf 93696104730989123407757334) (lf 134153237332072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 140753663541484) (lf 10939924496)) (node (node (lf 7600842263877932630150) (lf 1117015860944044090) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071978770998050958) (lf 115454224416804) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 114852675792889672658419804) (lf 16643981347)) (node (node (lf 1269787) (lf 120952655151112) (lf 1269787) (lf 1269787)) (lf 138003542139035) (lf 3391773) (lf 123154966773776)) (node (node (lf 100617059360903) (lf 105014501081126) (lf 100617059360903) (lf 100617059360903)) (lf 7852630117) (lf 3490127) (lf 100066832859164))) (node (node (node (lf 1105927) (lf 954858784151830574) (lf 1105927) (lf 1105927)) (node (lf 16711622825) (lf 120952453464072) (lf 16711622825) (lf 16711622825)) (lf 9224480056519836713138) (lf 1116999920173121560)) (node (node (lf 5570207763) (lf 1080981565829988416) (lf 5570207763) (lf 5570207763)) (node (lf 133605361361107) (lf 4698177584) (lf 133605361361107) (lf 133605361361107)) (lf 2023663) (lf 684626316519211024)) (node (node (lf 221199) (lf 909832137485139980) (lf 221199) (lf 221199)) (lf 68725987057693) (lf 3309863) (lf 1116971880747565072)) (node (node (lf 1053937981793255562) (lf 115455096930352) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 135255904018598) (lf 3440993) (lf 123151745286172))) (node (node (node (lf 2885804043) (lf 1008901982364893230) (lf 2885804043) (lf 2885804043)) (node (lf 11806492703664705568816) (lf 81368424251412) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 7986896951) (lf 107214061174830)) (node (node (lf 10182981044251920580612) (lf 123159664394326) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 64327672045589) (lf 1098993765584617540) (lf 64327672045589) (lf 64327672045589)) (lf 17249018097) (lf 92368641425424)) (node (node (lf 4362346525) (lf 81370236370964) (lf 4362346525) (lf 4362346525)) (lf 1827023) (lf 3424567) (lf 783709901938868248)) (node (node (lf 855780147877691534) (lf 1062954527768805432) (lf 855780147877691534) (lf 855780147877691534)) (lf 1941613) (lf 3244397) (lf 95668786429998)))) (node (node (node (node (lf 155659) (lf 131952670539840) (lf 155659) (lf 155659)) (node (lf 1515699) (lf 6980100166) (lf 1515699) (lf 1515699)) (lf 16040911023) (lf 3391869)) (node (node (lf 3154255887) (lf 8855446061760190873654) (lf 3154255887) (lf 3154255887)) (node (lf 58829979607051) (lf 115454224236580) (lf 58829979607051) (lf 58829979607051)) (lf 8389615731) (lf 136347495432227)) (node (node (lf 14429642887) (lf 1117024657305698416) (lf 14429642887) (lf 14429642887)) (lf 2040023) (lf 3326221) (lf 1080943082922786832)) (node (node (lf 1315106069256880132) (lf 12818366500) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1925351) (lf 3293509) (lf 113259898847256))) (node (node (node (lf 872488965) (lf 1117024660258488432) (lf 872488965) (lf 872488965)) (node (lf 9076653869361651826838) (lf 81366276538376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7852679219) (lf 92369916723224)) (node (node (lf 26939175837705) (lf 14227767360) (lf 26939175837705) (lf 26939175837705)) (node (lf 1974497) (lf 111057654333476) (lf 1974497) (lf 1974497)) (lf 1056879) (lf 1117012567442522202)) (node (node (lf 3959644179) (lf 134153237331976) (lf 3959644179) (lf 3959644179)) (lf 8191345281055680184474) (lf 3359007) (lf 8265069165716397735952)) (node (node (lf 12349415590) (lf 860288695306485802) (lf 12349415590) (lf 12349415590)) (lf 7852564517) (lf 3277139) (lf 131952670539804))) (node (node (node (lf 2617368583) (lf 95665833639982) (lf 2617368583) (lf 2617368583)) (node (lf 11585104751532957909034) (lf 129749620391944) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 68727597867093) (lf 1335324)) (node (node (lf 10403094675) (lf 1117015860944044096) (lf 10403094675) (lf 10403094675)) (node (lf 8929206034056162730178) (lf 134148203774000) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 9445859000902036996286) (lf 954842291477118992)) (node (node (lf 1319055) (lf 76972794044428) (lf 1319055) (lf 1319055)) (lf 123160135155924) (lf 3309867) (lf 10200776728)) (node (node (lf 1941645) (lf 134153237332016) (lf 1941645) (lf 1941645)) (lf 7449976939) (lf 3539297) (lf 13825064988))) (node (node (node (lf 10403029131) (lf 100059853570102) (lf 10403029131) (lf 10403029131)) (node (lf 1597507) (lf 1098959680723877908) (lf 1597507) (lf 1597507)) (lf 16712130803) (lf 1116988373152940067)) (node (node (lf 10268876933) (lf 136354475212896) (lf 10268876933) (lf 10268876933)) (node (lf 14295916693) (lf 129749620686916) (lf 14295916693) (lf 14295916693)) (lf 3187075) (lf 7822203192758487072784)) (node (node (lf 6509830169) (lf 945837291984273428) (lf 6509830169) (lf 6509830169)) (lf 1585337444088922144) (lf 3391803) (lf 8264925054926368129048)) (node (node (lf 8781505959233624260750) (lf 111063492804676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16175177963) (lf 3375473) (lf 95668786921518)))) (node (node (node (node (lf 1335429) (lf 14228455508) (lf 1335429) (lf 1335429)) (node (lf 1515669) (lf 990907373118521426) (lf 1515669) (lf 1515669)) (lf 62129856946281) (lf 3359103)) (node (node (lf 5301985295) (lf 119852807749690) (lf 5301985295) (lf 5301985295)) (node (lf 99740291233317385788735498) (lf 134148203610148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8255332411) (lf 13826023502)) (node (node (lf 31337759285257) (lf 105012755791880) (lf 31337759285257) (lf 31337759285257)) (lf 1745049) (lf 3178773) (lf 954842291477413904)) (node (node (lf 10847144907794593103878) (lf 120959097602084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1990851) (lf 3227975) (lf 131951596797976))) (node (node (node (lf 1409392645) (lf 8264961095818015064110) (lf 1409392645) (lf 1409392645)) (node (lf 66524816023607) (lf 3221520392) (lf 66524816023607) (lf 66524816023607)) (lf 7718199347) (lf 83567178965016)) (node (node (lf 10035244966473436872712) (lf 16643981376) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1728595) (lf 1098999263142838308) (lf 1728595) (lf 1728595)) (lf 115457138689183988937637950) (lf 6715299469142098378768)) (node (node (lf 119857170497674) (lf 76972189581324) (lf 119857170497674) (lf 119857170497674)) (lf 1810525) (lf 3178789) (lf 9150539902853831098384)) (node (node (lf 12349415590) (lf 1062954526829281322) (lf 12349415590) (lf 12349415590)) (lf 1892455) (lf 3359067) (lf 1008901980485435420))) (node (node (node (lf 13745036271623) (lf 136351119769646) (lf 13745036271623) (lf 13745036271623)) (node (lf 532543) (lf 666609713080860684) (lf 532543) (lf 532543)) (lf 16443662549) (lf 1376419)) (node (node (lf 14161207443) (lf 136347764326464) (lf 14161207443) (lf 14161207443)) (node (lf 51132995625029) (lf 1098999263142838320) (lf 51132995625029) (lf 51132995625029)) (lf 8658067553) (lf 783718703803252752)) (node (node (lf 1564827) (lf 105013292859412) (lf 1564827) (lf 1564827)) (lf 15034196180) (lf 3211569) (lf 819747501359153176)) (node (node (lf 26941189349391) (lf 105015306403890) (lf 26941189349391) (lf 26941189349391)) (lf 16040960235) (lf 3342691) (lf 15033171996))) (node (node (node (lf 13624500363) (lf 12214337590) (lf 13624500363) (lf 13624500363)) (node (lf 680003) (lf 1098959680724041748) (lf 680003) (lf 680003)) (lf 16577880247) (lf 107214598045750)) (node (node (lf 1237015) (lf 16644014200) (lf 1237015) (lf 1237015)) (node (lf 1098999269653364884) (lf 1062970465587101788) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3285391) (lf 9150368766067990708240)) (node (node (lf 10805780625) (lf 81370840555540) (lf 10805780625) (lf 10805780625)) (lf 843877) (lf 3350935) (lf 819738699360550936)) (node (node (lf 62126769446929) (lf 120959097602116) (lf 62126769446929) (lf 62126769446929)) (lf 7584211023) (lf 3539313) (lf 1116992774421282870)))) (node (node (node (node (lf 1597575) (lf 16644374648) (lf 1597575) (lf 1597575)) (node (lf 1499191) (lf 1062964968028889170) (lf 1499191) (lf 1499191)) (lf 13577380161132323242032) (lf 3539327)) (node (node (lf 13892722831) (lf 8322023482) (lf 13892722831) (lf 13892722831)) (node (lf 1695823) (lf 115454224400420) (lf 1695823) (lf 1695823)) (lf 138004951548122) (lf 14362894422)) (node (node (lf 10330428900450345598984) (lf 6375637000) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1117015867253227672) (lf 3424537) (lf 1116971880478670864)) (node (node (lf 127005338443943) (lf 6980100132) (lf 127005338443943) (lf 127005338443943)) (lf 7315726437) (lf 3244363) (lf 8855446045267516456984))) (node (node (node (lf 4630683653) (lf 1008901980485533742) (lf 4630683653) (lf 4630683653)) (node (lf 16711622839) (lf 129749620129800) (lf 16711622839) (lf 16711622839)) (lf 16443662515) (lf 10939990040)) (node (node (lf 87970662170764) (lf 1080980466318344256) (lf 87970662170764) (lf 87970662170764)) (node (lf 102157552558725185994768402) (lf 101159633616944) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2105535) (lf 7600743184681767469072)) (node (node (lf 10478164982626875818004) (lf 860288693293219852) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 51133398294557) (lf 3309861) (lf 9150593946049359642640)) (node (node (lf 10994736874783047434250) (lf 101161445556272) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 7449927751) (lf 3277149) (lf 12214255644))) (node (node (node (lf 1138699) (lf 8855392014166615818286) (lf 1138699) (lf 1138699)) (node (lf 1564855) (lf 990868890010025996) (lf 1564855) (lf 1564855)) (lf 1117027414004498644) (lf 119858043052122)) (node (node (lf 7748434236364146507923) (lf 123159530176596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734814781461) (lf 129749620408388) (lf 46734814781461) (lf 46734814781461)) (lf 8658034753) (lf 954855489643642896)) (node (node (lf 1564815) (lf 860285395295158292) (lf 1564815) (lf 1564815)) (lf 778319) (lf 3195187) (lf 1080956279747117080)) (node (node (lf 91277957943850287122169870) (lf 1098983324385181746) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16040943787) (lf 3309929) (lf 1117009263874179100))) (node (node (node (lf 1206973497100812292) (lf 100063880151094) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1459212463387459588) (lf 9003001981259928535060) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 2039929) (lf 1116999922186387510)) (node (node (lf 5838675991) (lf 9150593983432754987092) (lf 5838675991) (lf 5838675991)) (lf 12618104422856248573974) (lf 3350935) (lf 7822239221555506102288)) (node (node (lf 319523) (lf 105014500835364) (lf 319523) (lf 319523)) (lf 942183) (lf 3473729) (lf 1008889885857628184)) (node (node (lf 1466419) (lf 6980100164) (lf 1466419) (lf 1466419)) (lf 7449927727) (lf 3252619) (lf 116559507521594))))) (node (node (node (node (node (lf 155653) (lf 116559507521600) (lf 155653) (lf 155653)) (node (lf 11289920815357025861650) (lf 115461539381318) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 16175194319) (lf 3187075)) (node (node (lf 1171471) (lf 136351656640566) (lf 1171471) (lf 1171471)) (node (lf 12027664488512300269574) (lf 4563796004) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13872528070710259417144) (lf 548928)) (node (node (lf 12282175639) (lf 9150666047623862812768) (lf 12282175639) (lf 12282175639)) (lf 1761493) (lf 3178765) (lf 79169132642320)) (node (node (lf 1466531) (lf 105015708942372) (lf 1466531) (lf 1466531)) (lf 1990885) (lf 3195205) (lf 1008889885857677336))) (node (node (node (lf 1597587) (lf 1080981569588297814) (lf 1597587) (lf 1597587)) (node (lf 93696104730988573316399126) (lf 1099008064269221996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1990771) (lf 13087408144)) (node (node (lf 1187857) (lf 1117024657037197370) (lf 1187857) (lf 1187857)) (node (lf 1843407) (lf 120952453644324) (lf 1843407) (lf 1843407)) (lf 14020102025499227619436) (lf 16643981379)) (node (node (lf 1946378259) (lf 6980100104) (lf 1946378259) (lf 1946378259)) (lf 138003407855819) (lf 3440925) (lf 131951059927056)) (node (node (lf 6715398561535624495238) (lf 91265841004582) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7315693637) (lf 3162451) (lf 11274813468))) (node (node (node (lf 1006706695) (lf 963865983540789294) (lf 1006706695) (lf 1006706695)) (node (lf 1116994424628641944) (lf 134148203610120) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 2007157) (lf 11275624476)) (node (node (lf 5570256915) (lf 117656066375744) (lf 5570256915) (lf 5570256915)) (node (lf 120410819158163) (lf 120952453627952) (lf 120410819158163) (lf 120410819158163)) (lf 2023615) (lf 92368640638992)) (node (node (lf 86441664369572614215221262) (lf 909804096918732812) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 68725718556701) (lf 3326247) (lf 783709901133414424)) (node (node (lf 1400973) (lf 120952655151152) (lf 1400973) (lf 1400973)) (lf 1621357445551800420) (lf 3473761) (lf 131948912050204))) (node (node (node (lf 2885902347) (lf 9150666020136072118318) (lf 2885902347) (lf 2885902347)) (node (lf 11806492703664705568800) (lf 990873288056373268) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7986798679) (lf 11678277678)) (node (node (lf 10182981046450943836164) (lf 123159932829786) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 64327135043605) (lf 120953259130948) (lf 64327135043605) (lf 64327135043605)) (lf 17248952545) (lf 6715398548333900709904)) (node (node (lf 6509830173) (lf 909832138022010900) (lf 6509830173) (lf 6509830173)) (lf 1843297) (lf 3506487) (lf 783709902341521432)) (node (node (lf 1071961176664260774) (lf 1062950674377728056) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 68727060930661) (lf 3342701) (lf 11678318638)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136350717116480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466517) (lf 129755190755398) (lf 1466517) (lf 1466517)) (lf 16040714415) (lf 3416479)) (node (node (lf 5301739535) (lf 1008906380411404342) (lf 5301739535) (lf 5301739535)) (node (lf 12175328519692063694914) (lf 120952453464100) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 8389615723) (lf 136347495456832)) (node (node (lf 14429905047) (lf 12818571300) (lf 14429905047) (lf 14429905047)) (lf 1761433) (lf 3457297) (lf 1116971880478621712)) (node (node (lf 1315106069256880132) (lf 6375915556) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1990887) (lf 3342661) (lf 116558433779736))) (node (node (node (lf 1409359877) (lf 131952670638192) (lf 1409359877) (lf 1409359877)) (node (lf 9076653868811560468630) (lf 81367081844744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7986896979) (lf 783709901133471768)) (node (node (lf 10035172900632860393480) (lf 14362001472) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1843345) (lf 115455700910116) (lf 1843345) (lf 1843345)) (lf 1007735) (lf 684626310076760080)) (node (node (lf 3959644171) (lf 860268902083624972) (lf 3959644171) (lf 3959644171)) (lf 9224371956933029675162) (lf 3440927) (lf 9150512881256066826256)) (node (node (lf 12349415590) (lf 105014769516586) (lf 12349415590) (lf 12349415590)) (lf 6778560549) (lf 3359063) (lf 11275304988))) (node (node (node (lf 4765048839) (lf 116559910174766) (lf 4765048839) (lf 4765048839)) (node (lf 11585104751532957909018) (lf 120953259130888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 13724918087124272316500) (lf 1597468)) (node (node (lf 12013707411) (lf 123153624596544) (lf 12013707411) (lf 12013707411)) (node (lf 8929188018558074372242) (lf 115454224416816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2105473) (lf 1008885487810871312)) (node (node (lf 1564833) (lf 1062954524816015372) (lf 1564833) (lf 1564833)) (lf 123160135155924) (lf 3326251) (lf 1008889885857382424)) (node (node (lf 15839084684) (lf 134148203995184) (lf 15839084684) (lf 15839084684)) (lf 7315742795) (lf 3162467) (lf 14227767324))) (node (node (node (lf 11476770955) (lf 12214288438) (lf 11476770955) (lf 11476770955)) (node (lf 565315) (lf 945837291111743508) (lf 565315) (lf 565315)) (lf 16712130791) (lf 1116988373153112110)) (node (node (lf 14295441557) (lf 15033401440) (lf 14295441557) (lf 14295441557)) (node (lf 121510330785941) (lf 134148204068932) (lf 121510330785941) (lf 121510330785941)) (lf 3195139) (lf 7895990169053459496976)) (node (node (lf 4362346513) (lf 990896931314827284) (lf 4362346513) (lf 4362346513)) (lf 1843421) (lf 3440955) (lf 8855220865286147522584)) (node (node (lf 35737416622097) (lf 111057050353732) (lf 35737416622097) (lf 35737416622097)) (lf 16175177957) (lf 3457393) (lf 100066832941110)))) (node (node (node (node (lf 1597573) (lf 14362673238) (lf 1597573) (lf 1597573)) (node (lf 2007225) (lf 115461539561554) (lf 2007225) (lf 2007225)) (lf 62129856913457) (lf 3383707)) (node (node (lf 9731956875) (lf 123151745286202) (lf 9731956875) (lf 9731956875)) (node (lf 981897982089117834) (lf 97861098684452) (lf 981897982089117834) (lf 981897982089117834)) (lf 8255135803) (lf 14228414548)) (node (node (lf 84626873552489231146975240) (lf 76972189384712) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 2040033) (lf 3277077) (lf 963849490866372624)) (node (node (lf 10847144912192639614982) (lf 120952655151140) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1990819) (lf 3293511) (lf 136349643374616))) (node (node (node (lf 2483134469) (lf 8855256906177794457646) (lf 2483134469) (lf 2483134469)) (node (lf 66524279136281) (lf 97859890610184) (lf 66524279136281) (lf 66524279136281)) (lf 16577896691) (lf 83567380529176)) (node (node (lf 10035244966473436856328) (lf 1015872) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 50033618231379) (lf 129749620686884) (lf 50033618231379) (lf 50033618231379)) (lf 2105595) (lf 684626312090026000)) (node (node (lf 15944730714125) (lf 860280996711710732) (lf 15944730714125) (lf 15944730714125)) (lf 68725987057755) (lf 3195173) (lf 954842294161932304)) (node (node (lf 1507497) (lf 1098983323848310826) (lf 1507497) (lf 1507497)) (lf 7449944167) (lf 3539291) (lf 1080959575597105180))) (node (node (node (lf 13745036271621) (lf 11677958190) (lf 13745036271621) (lf 13745036271621)) (node (lf 516155) (lf 8117234002149041668108) (lf 516155) (lf 516155)) (lf 16712114405) (lf 1597608)) (node (node (lf 12013756563) (lf 116562057658446) (lf 12013756563) (lf 12013756563)) (node (lf 64327672045651) (lf 134148204068912) (lf 64327672045651) (lf 64327672045651)) (lf 8658067521) (lf 92368640884752)) (node (node (lf 1826971) (lf 860280997248581652) (lf 1826971) (lf 1826971)) (lf 794719) (lf 3309873) (lf 92369177755672)) (node (node (lf 61026184060971) (lf 990889780932476978) (lf 61026184060971) (lf 61026184060971)) (lf 15906726091) (lf 3178857) (lf 16107044892))) (node (node (node (lf 1155085) (lf 954863182198341686) (lf 1155085) (lf 1155085)) (node (lf 1663171) (lf 8117513229723985657876) (lf 1663171) (lf 1663171)) (lf 16577781943) (lf 12215148598)) (node (node (lf 1677910035) (lf 8265105228598277226574) (lf 1677910035) (lf 1677910035)) (node (lf 1761367) (lf 1098999263142936668) (lf 1761367) (lf 1761367)) (lf 3293443) (lf 783705508321542160)) (node (node (lf 15100813457) (lf 1062954525352886292) (lf 15100813457) (lf 15100813457)) (lf 876645) (lf 3375425) (lf 100065759117336)) (node (node (lf 1369129474381430800) (lf 120952655151172) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 7584210991) (lf 3178869) (lf 100066833432630)))) (node (node (node (node (lf 1204363) (lf 1376380) (lf 1204363) (lf 1204363)) (node (lf 31339772796967) (lf 1098993770618060882) (lf 31339772796967) (lf 31339772796967)) (lf 13577380161132323209264) (lf 13086515228)) (node (node (lf 11745222795) (lf 14227767354) (lf 11745222795) (lf 11745222795)) (node (lf 12322920488879339945998) (lf 6979878948) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 68727732084845) (lf 14631067738)) (node (node (lf 10268893333) (lf 6375735304) (lf 10268893333) (lf 10268893333)) (lf 1794139) (lf 3490073) (lf 79173159223312)) (node (node (lf 100616656707719) (lf 129755190755364) (lf 100616656707719) (lf 100616656707719)) (lf 7852597349) (lf 3293515) (lf 1008889887736987672))) (node (node (node (lf 4630814725) (lf 1080959575597203502) (lf 4630814725) (lf 4630814725)) (node (lf 101717107875993) (lf 134148203511816) (lf 101717107875993) (lf 101717107875993)) (lf 16577880275) (lf 10201096216)) (node (node (lf 1204243) (lf 1117009263874179136) (lf 1204243) (lf 1204243)) (node (lf 102158438020455122562727954) (lf 101159767834672) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2056439) (lf 8264825971336519286800)) (node (node (lf 10478164982626875817996) (lf 105012756250636) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 68725718605853) (lf 3326245) (lf 1008885489690476560)) (node (node (lf 10994736881380117200906) (lf 12818350128) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 6912794663) (lf 3318163) (lf 4295442460))) (node (node (node (lf 1812045835) (lf 8855401021365870575662) (lf 1812045835) (lf 1812045835)) (node (lf 1564847) (lf 9003001976861882023948) (lf 1564847) (lf 1564847)) (lf 2023543) (lf 11275624572)) (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (node (lf 64327135158293) (lf 111057654333508) (lf 64327135158293) (lf 64327135158293)) (lf 8657969249) (lf 1008898685172187152)) (node (node (lf 8191210140627507527822) (lf 860288693830090772) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1843423) (lf 3309875) (lf 1116985076766146584)) (node (node (lf 91277957943850287122137102) (lf 105015709040696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16846250187) (lf 3342697) (lf 1117024657037197340))) (node (node (node (lf 1206980094170578948) (lf 116560447045686) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1459221259480481796) (lf 1098959680724336660) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 66528440393833) (lf 1335354)) (node (node (lf 5838659603) (lf 1008922873085821012) (lf 5838659603) (lf 5838659603)) (lf 16577650899) (lf 3178761) (lf 8264961079325340647440)) (node (node (lf 352291) (lf 105014769303588) (lf 352291) (lf 352291)) (lf 942187) (lf 3506497) (lf 1080947480969297944)) (node (node (lf 63225878470707) (lf 129755190755396) (lf 63225878470707) (lf 63225878470707)) (lf 7449731119) (lf 3424633) (lf 131952670539834))))) (node (node (node (node (node (lf 90119) (lf 117659019165760) (lf 90119) (lf 90119)) (node (lf 12282388627) (lf 115455096930374) (lf 12282388627) (lf 12282388627)) (lf 16175194287) (lf 3219847)) (node (node (lf 1140973579) (lf 12214829110) (lf 1140973579) (lf 1140973579)) (node (lf 12027736546106338197510) (lf 4698013732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1153058410315284664) (lf 1597504)) (node (node (lf 12282159251) (lf 1080987064193646688) (lf 12282159251) (lf 12282159251)) (lf 1843415) (lf 3244301) (lf 9664151568)) (node (node (lf 160531180961796) (lf 12818350116) (lf 160531180961796) (lf 160531180961796)) (lf 1876163) (lf 3227973) (lf 1080947480969347096))) (node (node (node (lf 7158066364012550996100) (lf 1080987067146436704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076653869361651925158) (lf 666609712007053320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8255348851) (lf 1080971122617221136)) (node (node (lf 26939175854093) (lf 136347764326458) (lf 26939175854093) (lf 26939175854093)) (node (lf 1974479) (lf 129749620408356) (lf 1974479) (lf 1974479)) (lf 14020102025499227619420) (lf 16644595832)) (node (node (lf 3959660571) (lf 129755190755336) (lf 3959660571) (lf 3959660571)) (lf 138003407855771) (lf 3490077) (lf 136349106503696)) (node (node (lf 8486322024707362447522) (lf 105014769352746) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 7315693605) (lf 3195219) (lf 1376284))) (node (node (node (lf 2617319431) (lf 1008901980485582894) (lf 2617319431) (lf 2617319431)) (node (lf 32439015923739) (lf 120952453627912) (lf 32439015923739) (lf 32439015923739)) (lf 68727597867123) (lf 107214597963804)) (node (node (lf 5570453523) (lf 119855089664064) (lf 5570453523) (lf 5570453523)) (node (lf 133604958691475) (lf 6979878960) (lf 133604958691475) (lf 133604958691475)) (lf 1958111) (lf 79169132396560)) (node (node (lf 1319067) (lf 945832893937762316) (lf 1319067) (lf 1319067)) (lf 12839492374438441861204) (lf 3162411) (lf 83566776254488)) (node (node (lf 1941675) (lf 12818645040) (lf 1941675) (lf 1941675)) (lf 1621361843598311524) (lf 3490145) (lf 136347495432220))) (node (node (node (lf 5033517067) (lf 1080959576402952238) (lf 5033517067) (lf 5033517067)) (node (lf 11806492703664705503264) (lf 81370840170516) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 7986798647) (lf 13087653934)) (node (node (lf 10268876947) (lf 14630748250) (lf 10268876947) (lf 10268876947)) (node (lf 14832804051) (lf 1062970465587003460) (lf 14832804051) (lf 14832804051)) (lf 141303889133792) (lf 783705504295010320)) (node (node (lf 2214797329) (lf 909808494965243924) (lf 2214797329) (lf 2214797329)) (lf 1585320401457348640) (lf 3522871) (lf 95667712540696)) (node (node (lf 1071961176664260750) (lf 12818366532) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1639371844329750628) (lf 3211631) (lf 1008901985317683246)))) (node (node (node (node (lf 1106053) (lf 11275305024) (lf 1106053) (lf 1106053)) (node (lf 2007219) (lf 129749620613190) (lf 2007219) (lf 2007219)) (lf 8855513644349823500462) (lf 3506557)) (node (node (lf 5301723147) (lf 1080963974449463350) (lf 5301723147) (lf 5301723147)) (node (lf 12175256455500754599946) (lf 6979715108) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8389615707) (lf 136352529055808)) (node (node (lf 7896026202252887867526) (lf 12818571332) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1843413) (lf 3490065) (lf 9664200720)) (node (node (lf 1368103) (lf 111063492804644) (lf 1368103) (lf 1368103)) (lf 1990891) (lf 3162439) (lf 117657945423896))) (node (node (node (lf 2483101701) (lf 819750793988456494) (lf 2483101701) (lf 2483101701)) (node (lf 1515577) (lf 81368424022024) (lf 1515577) (lf 1515577)) (lf 7986896947) (lf 783709902542848024)) (node (node (lf 10035244958226898321416) (lf 15033172032) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1974417) (lf 120953259130916) (lf 1974417) (lf 1974417)) (lf 1007727) (lf 756688309945827344)) (node (node (lf 6107389979) (lf 666609717040283660) (lf 6107389979) (lf 6107389979)) (lf 9224371956933029609626) (lf 3490079) (lf 8265096187314162008080)) (node (node (lf 1384614) (lf 93464864260138) (lf 1384614) (lf 1384614)) (lf 16443613413) (lf 3424599) (lf 95661806960668))) (node (node (node (lf 11208351879) (lf 123156980039726) (lf 11208351879) (lf 11208351879)) (node (lf 11585104751532957843482) (lf 1062970465587003400) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 13724936101522781798484) (lf 117660831105052)) (node (node (lf 14161191059) (lf 1117024657037197376) (lf 14161191059) (lf 14161191059)) (node (lf 8929206032956583854226) (lf 120952453644336) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 8658067577) (lf 1080943082922541072)) (node (node (lf 1269911) (lf 1062926485121916940) (lf 1269911) (lf 1269911)) (lf 15034196186) (lf 3359023) (lf 1080947480969052184)) (node (node (lf 1433647) (lf 105015306387506) (lf 1433647) (lf 1433647)) (lf 7315742763) (lf 3195235) (lf 14362001436))) (node (node (node (lf 13624254603) (lf 1008906378532044854) (lf 13624254603) (lf 13624254603)) (node (lf 581699) (lf 990873288056537108) (lf 581699) (lf 581699)) (lf 16712130743) (lf 100059853537315)) (node (node (lf 14295408773) (lf 136355548954736) (lf 14295408773) (lf 14295408773)) (node (lf 16443482325) (lf 1062970465587003462) (lf 16443482325) (lf 16443482325)) (lf 3219847) (lf 8264925050528321617936)) (node (node (lf 6509830161) (lf 990873288258060308) (lf 6509830161) (lf 6509830161)) (lf 17248821469) (lf 3506491) (lf 783709906368053272)) (node (node (lf 62126769446959) (lf 115461539381316) (lf 62126769446959) (lf 62126769446959)) (lf 131957302051044) (lf 3482023) (lf 12215189558)))) (node (node (node (node (lf 1138823) (lf 15033761888) (lf 1138823) (lf 1138823)) (node (lf 2007189) (lf 115455701016658) (lf 2007189) (lf 2007189)) (lf 62129722695729) (lf 3408255)) (node (node (lf 9731956871) (lf 131948912050234) (lf 9731956871) (lf 9731956871)) (node (lf 1053955576127045770) (lf 97861232902180) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16846315739) (lf 14228676692)) (node (node (lf 10330320810210796666888) (lf 81370235961352) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1843353) (lf 3293461) (lf 1008885487811166224)) (node (node (lf 100617059377319) (lf 122610311200804) (lf 100617059377319) (lf 100617059377319)) (lf 8929278100447367282850) (lf 3342663) (lf 10201563160))) (node (node (node (lf 4630618117) (lf 819750798014988334) (lf 4630618117) (lf 4630618117)) (node (lf 66524816023577) (lf 4563697672) (lf 66524816023577) (lf 66524816023577)) (lf 16846332147) (lf 107212584779800)) (node (node (lf 9731956877) (lf 1008919572671742016) (lf 9731956877) (lf 9731956877)) (node (lf 47834460741651) (lf 134148204068900) (lf 47834460741651) (lf 47834460741651)) (lf 2105591) (lf 684626312492679184)) (node (node (lf 51129237020685) (lf 76972189679628) (lf 51129237020685) (lf 51129237020685)) (lf 53332555816989) (lf 3227941) (lf 8855401004873196158992)) (node (node (lf 1400875) (lf 105015306240048) (lf 1400875) (lf 1400875)) (lf 7047274567) (lf 3178845) (lf 1116988373152940060))) (node (node (node (lf 1188959098322862084) (lf 8265069182209072152622) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 516151) (lf 990868890009763852) (lf 516151) (lf 516151)) (lf 16712114389) (lf 116559508168788)) (node (node (lf 14161240211) (lf 123159127523406) (lf 14161240211) (lf 14161240211)) (node (lf 51132995624981) (lf 1099008059235991600) (lf 51132995624981) (lf 51132995624981)) (lf 8658034801) (lf 92368640933904)) (node (node (lf 1237135) (lf 105013292957716) (lf 1237135) (lf 1237135)) (lf 778331) (lf 3326257) (lf 92369177804824)) (node (node (lf 61026184060967) (lf 105015306682418) (lf 61026184060967) (lf 61026184060967)) (lf 15906726059) (lf 3211625) (lf 16643981340))) (node (node (node (lf 15944059559947) (lf 1008906378532094006) (lf 15944059559947) (lf 15944059559947)) (node (lf 1728707) (lf 9002956945263654748180) (lf 1728707) (lf 1728707)) (lf 16577650871) (lf 13087719478)) (node (node (lf 1677910023) (lf 8265123246295321624660) (lf 1677910023) (lf 1677910023)) (node (lf 65426780905495) (lf 9003074078436385194076) (lf 65426780905495) (lf 65426780905495)) (lf 3318163) (lf 819734301314039824)) (node (node (lf 123156108083344) (lf 1062930883168428052) (lf 123156108083344) (lf 123156108083344)) (lf 942181) (lf 3408193) (lf 83567179153432)) (node (node (lf 1369155863667154990) (lf 122610311200836) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 7449960527) (lf 3277173) (lf 11274813498)))) (node (node (node (node (lf 1335435) (lf 1008922876038611028) (lf 1335435) (lf 1335435)) (node (lf 93694038668630720082395158) (lf 120953259155548) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16175194349) (lf 878297594512916496)) (node (node (lf 11745222791) (lf 15033172026) (lf 11745222791) (lf 11745222791)) (node (lf 12322920488879339913230) (lf 129749620391972) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 70926889558125) (lf 14631329882)) (node (node (lf 10805780629) (lf 12818350088) (lf 10805780629) (lf 10805780629)) (lf 104576584825608357357961242) (lf 3522841) (lf 113259361976336)) (node (node (lf 127005875314855) (lf 129749620613156) (lf 127005875314855) (lf 127005875314855)) (lf 7047258181) (lf 3342667) (lf 1080947481775046680))) (node (node (node (lf 10000375941) (lf 1116988373153038382) (lf 10000375941) (lf 10000375941)) (node (lf 136901614297257) (lf 101158828245000) (lf 136901614297257) (lf 136901614297257)) (lf 16846315731) (lf 13087473688)) (node (node (lf 1812111379) (lf 116556554731584) (lf 1812111379) (lf 1812111379)) (node (lf 102158438020456222074355730) (lf 101162049536048) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2056431) (lf 8855121781696298680336)) (node (node (lf 270351) (lf 76972189843468) (lf 270351) (lf 270351)) (lf 68725987057749) (lf 3162407) (lf 9150666003643397701648)) (node (node (lf 11745452171) (lf 6375899184) (lf 11745452171) (lf 11745452171)) (lf 16040911015) (lf 3375457) (lf 136347495383068))) (node (node (node (lf 2885787659) (lf 8855446057362144362542) (lf 2885787659) (lf 2885787659)) (node (lf 70922862534705) (lf 81367081975828) (lf 70922862534705) (lf 70922862534705)) (lf 8121147479) (lf 95661806960675)) (node (node (lf 15944596496403) (lf 136353669906516) (lf 15944596496403) (lf 15944596496403)) (node (lf 64327672045637) (lf 1062960569982206020) (lf 64327672045637) (lf 64327672045637)) (lf 8657969217) (lf 1080956279210246160)) (node (node (lf 2214830105) (lf 105013293121556) (lf 2214830105) (lf 2214830105)) (lf 1827035) (lf 3326259) (lf 92369178296344)) (node (node (lf 91277957943849737030778894) (lf 101161445654584) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 15772246187) (lf 3178861) (lf 819750800967778350))) (node (node (node (lf 9731940491) (lf 117659958689846) (lf 9731940491) (lf 9731940491)) (node (lf 11953940565910645915652) (lf 93461709930532) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 66528306077753) (lf 1597498)) (node (node (lf 5838921751) (lf 9150666041026793046100) (lf 5838921751) (lf 5838921751)) (lf 14430134423) (lf 3211529) (lf 8855256889685120040976)) (node (node (lf 417827) (lf 12818186276) (lf 417827) (lf 417827)) (lf 106994141370981130044981282) (lf 3522881) (lf 1116976278525132824)) (node (node (lf 63225878437907) (lf 129749620613188) (lf 63225878437907) (lf 63225878437907)) (lf 110620845065368920025317422) (lf 3449251) (lf 11275305018))))) (node (node (node (node (node (lf 155655) (lf 123156577386560) (lf 155655) (lf 155655)) (node (lf 1089971177395601554) (lf 120952655151174) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 16040943791) (lf 3375485)) (node (node (lf 1140973575) (lf 8855392018564662329398) (lf 1140973575) (lf 1140973575)) (node (lf 12027736550504384708614) (lf 111055640854564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2056315) (lf 131954482479168)) (node (node (lf 12282159239) (lf 1117015861212676192) (lf 12282159239) (lf 12282159239)) (lf 15101255833) (lf 3293453) (lf 1008885487811117072)) (node (node (lf 160535408844834) (lf 6375899172) (lf 160535408844834) (lf 160535408844834)) (lf 1876131) (lf 3260741) (lf 83571205734424))) (node (node (node (lf 1089541) (lf 123156577615968) (lf 1089541) (lf 1089541)) (node (lf 9076653869361651925142) (lf 76968229961736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7852679251) (lf 107212584484888)) (node (node (lf 26939175854089) (lf 13825065024) (lf 26939175854089) (lf 26939175854089)) (node (lf 1695889) (lf 134148203790372) (lf 1695889) (lf 1695889)) (lf 14020102025499227553884) (lf 1597564)) (node (node (lf 6107144219) (lf 129749620613128) (lf 6107144219) (lf 6107144219)) (lf 9224371956933029675210) (lf 3522845) (lf 9664692240)) (node (node (lf 8486322024707295297670) (lf 860285396771553322) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7852564549) (lf 3227987) (lf 116559507521564))) (node (node (node (lf 4764803079) (lf 1116988373153087534) (lf 4764803079) (lf 4764803079)) (node (lf 11584834533905444192282) (lf 6979878920) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 68727597867109) (lf 13086703644)) (node (node (lf 10134659219) (lf 1080987063388209216) (lf 10134659219) (lf 10134659219)) (node (lf 133605092909203) (lf 129749620391984) (lf 133605092909203) (lf 133605092909203)) (lf 1958079) (lf 9663905808)) (node (node (lf 1319063) (lf 990868890211549196) (lf 1319063) (lf 1319063)) (lf 12839366271999406669852) (lf 3195179) (lf 83567178907672)) (node (node (lf 15906201741) (lf 6980100144) (lf 15906201741) (lf 15906201741)) (lf 1925227) (lf 3514795) (lf 8322023452))) (node (node (node (lf 9597722763) (lf 1116988373421981742) (lf 9597722763) (lf 9597722763)) (node (lf 96718788228421268019740704) (lf 1062930883168043028) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 7986667575) (lf 1080971124630487086)) (node (node (lf 14295408787) (lf 131956428636256) (lf 14295408787) (lf 14295408787)) (node (lf 16443416787) (lf 1098999263142838340) (lf 16443416787) (lf 16443416787)) (lf 3162371) (lf 95667175669776)) (node (node (lf 4362346521) (lf 945860935041040404) (lf 4362346521) (lf 4362346521)) (lf 12987084341976450695200) (lf 3359035) (lf 7822203197156533583896)) (node (node (lf 1071961176664227982) (lf 6375915588) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1639378441399517284) (lf 3285391) (lf 1080959579355742254)))) (node (node (node (node (lf 1204357) (lf 13825802318) (lf 1204357) (lf 1204357)) (node (lf 16443138197) (lf 1062960575552520266) (lf 16443138197) (lf 16443138197)) (lf 1974385) (lf 3539325)) (node (node (lf 5301723143) (lf 524346) (lf 5301723143) (lf 5301723143)) (node (lf 12175328519691862294538) (lf 129749620228132) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8389615675) (lf 13825761358)) (node (node (lf 1253401) (lf 12818645087) (lf 1253401) (lf 1253401)) (lf 2040021) (lf 3522833) (lf 927820693310537744)) (node (node (lf 10847144912193109418018) (lf 115461539381284) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1925283) (lf 3211591) (lf 123155503644696))) (node (node (node (lf 4630585349) (lf 7822239238048180518958) (lf 4630585349) (lf 4630585349)) (node (lf 35737953558553) (lf 990873288056143880) (lf 35737953558553) (lf 35737953558553)) (lf 8255332403) (lf 878301993096364056)) (node (node (lf 10035244966473436872716) (lf 16107044928) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 131956429406352) (lf 1062970465587003428) (lf 131956429406352) (lf 131956429406352)) (lf 974959) (lf 6420151563962208682000)) (node (node (lf 14698111123) (lf 105012755988492) (lf 14698111123) (lf 14698111123)) (lf 9224371956382669815962) (lf 3522847) (lf 8855391997673941401616)) (node (node (lf 12349415590) (lf 105014769811498) (lf 12349415590) (lf 12349415590)) (lf 16376496357) (lf 3490135) (lf 11677319196))) (node (node (node (lf 11208417415) (lf 131953073193006) (lf 11208417415) (lf 11208417415)) (node (lf 1564735) (lf 1098999263142838280) (lf 1564735) (lf 1564735)) (lf 16712114419) (lf 136352529055772)) (node (node (lf 12013723795) (lf 131949717749824) (lf 12013723795) (lf 12013723795)) (node (lf 1744981) (lf 120953259130928) (lf 1744981) (lf 1744981)) (lf 8658067569) (lf 1116971880478375952)) (node (node (lf 1269903) (lf 1098983321835044876) (lf 1269903) (lf 1269903)) (lf 14832845012) (lf 3178801) (lf 783718704340123672)) (node (node (lf 26941189349415) (lf 97862910771250) (lf 26941189349415) (lf 26941189349415)) (lf 7181262891) (lf 3309923) (lf 14630469660))) (node (node (node (lf 13624270987) (lf 1116992771199549494) (lf 13624270987) (lf 13624270987)) (node (lf 614467) (lf 81370840334356) (lf 614467) (lf 614467)) (lf 16577880279) (lf 100060054945846)) (node (node (lf 954846693886673028) (lf 16107143280) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14832803989) (lf 9003002015344788996178) (lf 14832803989) (lf 14832803989)) (lf 3227907) (lf 8855220860888101011472)) (node (node (lf 6510092321) (lf 105013293416468) (lf 6510092321) (lf 6510092321)) (lf 1843361) (lf 3522875) (lf 819738698957897752)) (node (node (lf 62125695688721) (lf 115455096930372) (lf 62125695688721) (lf 62125695688721)) (lf 1957999) (lf 3506545) (lf 1080963977402253366)))) (node (node (node (node (lf 1204359) (lf 16107503728) (lf 1204359) (lf 1204359)) (node (lf 134152768077972) (lf 1062964973599031378) (lf 134152768077972) (lf 134152768077972)) (lf 13577380161132323242088) (lf 3506559)) (node (node (lf 11745239183) (lf 136347495432250) (lf 11745239183) (lf 11745239183)) (node (lf 1053962173196812426) (lf 4698177572) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16846250203) (lf 14362632278)) (node (node (lf 10330428900450345598996) (lf 12818087944) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 2039961) (lf 3326229) (lf 1080943082922835984)) (node (node (lf 96218610196615) (lf 12818645028) (lf 96218610196615) (lf 96218610196615)) (lf 1876069) (lf 3162443) (lf 927825094444171288))) (node (node (node (lf 2483200005) (lf 95661807058990) (lf 2483200005) (lf 2483200005)) (node (lf 12416639145) (lf 120952453365768) (lf 12416639145) (lf 12416639145)) (lf 16443662547) (lf 10200834072)) (node (node (lf 10805715085) (lf 113258019799104) (lf 10805715085) (lf 10805715085)) (node (lf 102158438020456222141603906) (lf 97861098684464) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2105583) (lf 83572547584016)) (node (node (lf 10477894764999764770828) (lf 860285394758287372) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 68725718605909) (lf 3260709) (lf 8855446040869469945872)) (node (node (lf 10994736881380318601250) (lf 105015708942384) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 7047274535) (lf 3244381) (lf 100059853537308))) (node (node (node (lf 1188963496369373188) (lf 8265096203806836424750) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 516143) (lf 828739301008605196) (lf 516143) (lf 516143)) (lf 16443547861) (lf 117659019796566)) (node (node (lf 14161436819) (lf 117661971955796) (lf 14161436819) (lf 14161436819)) (node (lf 64327135158341) (lf 6979895364) (lf 64327135158341) (lf 64327135158341)) (lf 8658034785) (lf 11275468816)) (node (node (lf 1564823) (lf 81370236190740) (lf 1564823) (lf 1564823)) (lf 778327) (lf 3162419) (lf 11275534360)) (node (node (lf 61026049777679) (lf 1062954527366152242) (lf 61026049777679) (lf 61026049777679)) (lf 16040943819) (lf 3228009) (lf 1015836))) (node (node (node (lf 15944059559941) (lf 1080963973643763766) (lf 15944059559941) (lf 15944059559941)) (node (lf 1459221260487139394) (lf 990873288862040084) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 9150697582724241866934) (lf 963877534855512118)) (node (node (lf 3691192343) (lf 8855446078252865290324) (lf 3691192343) (lf 3691192343)) (lf 12618104422856248672278) (lf 3326211) (lf 100065222246416)) (node (node (lf 303139) (lf 1098983322371915796) (lf 303139) (lf 303139)) (lf 876647) (lf 3440961) (lf 10201022488)) (node (node (lf 1369155863667154960) (lf 12818645060) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 7449960495) (lf 3309941) (lf 1376314)))) (node (node (node (node (lf 1597579) (lf 1080980470076670036) (lf 1597579) (lf 1597579)) (node (lf 93696104730989123407855638) (lf 129749620686943) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 17248952557) (lf 107212047908880)) (node (node (lf 13892968591) (lf 16643981370) (lf 13892968591) (lf 13892968591)) (node (lf 13893197967) (lf 134148203773988) (lf 13893197967) (lf 13893197967)) (lf 68727329366109) (lf 15033983072)) (node (node (lf 828750302635278484) (lf 6375899144) (lf 828750302635278484) (lf 828750302635278484)) (lf 121510733439179) (lf 3375389) (lf 116557896908816)) (node (node (lf 127004935774343) (lf 134153237332004) (lf 127004935774343) (lf 127004935774343)) (lf 7047258149) (lf 3359055) (lf 95668786282524))) (node (node (node (lf 9933258885) (lf 11677466670) (lf 9933258885) (lf 9933258885)) (node (lf 12416524441) (lf 4563795976) (lf 12416524441) (lf 12416524441)) (lf 16309182643) (lf 981891931351760920)) (node (node (lf 3422724115) (lf 1008923970718318656) (lf 3422724115) (lf 3422724115)) (node (lf 120410953392339) (lf 1062950674377408560) (lf 120410953392339) (lf 120410953392339)) (lf 2056383) (lf 9150269686876188377104)) (node (node (lf 221207) (lf 76972189859852) (lf 221207) (lf 221207)) (lf 53332555767837) (lf 3211559) (lf 1080943083728535568)) (node (node (lf 15772016811) (lf 6375915568) (lf 15772016811) (lf 15772016811)) (lf 16577781927) (lf 3408225) (lf 524316))) (node (node (node (lf 5033271307) (lf 9150593962542034059310) (lf 5033271307) (lf 5033271307)) (node (lf 11806208975238511067168) (lf 81368424153108) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 8121147447) (lf 95662008434734)) (node (node (lf 46731190542357) (lf 14228095060) (lf 46731190542357) (lf 46731190542357)) (node (lf 51132995510293) (lf 990907372917112900) (lf 51132995510293) (lf 51132995510293)) (lf 8657838145) (lf 1116985076229275664)) (node (node (lf 2214830097) (lf 81370236354580) (lf 2214830097) (lf 2214830097)) (lf 1827031) (lf 3359031) (lf 6715398552731947221016)) (node (node (lf 131403384971431) (lf 105015709335608) (lf 131403384971431) (lf 131403384971431)) (lf 9224444023324234301610) (lf 3195245) (lf 95668786380846))) (node (node (node (lf 9731940485) (lf 123157516910646) (lf 9731940485) (lf 9731940485)) (node (lf 11953940565910645915652) (lf 97859890708516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13872528070710259515496) (lf 524323)) (node (node (lf 10268893331) (lf 1117009264142909524) (lf 10268893331) (lf 10268893331)) (lf 1108007568553951382) (lf 3293449) (lf 9150404794865009737744)) (node (node (lf 1368227) (lf 6375735332) (lf 1368227) (lf 1368227)) (lf 1892581) (lf 3547567) (lf 83571205685272)) (node (node (lf 11289668611578869858322) (lf 134153237332036) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 16175194347) (lf 3506553) (lf 1376320))))))
set_option maxRecDepth 524288 in
private def p15391 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2d0620281e49677102c0f241db87f6076a59cc5a90b0d2cce1b384a7165f179c2df4b2b8af617145904b298b1214b258cc5cd0b792c5627b85bc961b050c2e74aff874e2d7a57ec08b01612bde54183a715211d6e268875186820d9a30cc40503c515be126856f0b91185e25283a1094d18560bd8b488c270d4c57e4611805a2c52305c3a1161904b61aa812c8c1300bc59d460584ae2d02301c7510eb517f61288b3284ff09ac13f45f984d62caa2fac039167117b61e78b2e8b1f09b42c745c7806e2bfa2ddc039163116861cf818883ff05f40ff418582ee0612133c25104cd076612b81d8836f05ec0db41bb82f606ea0dcc17b03710a461378290850309b4140428784da0a1a110c2550441064e0bc8192831f05e40c7419182f206420edc25703b5088e12a8222843b095410e424984a609220eec25703b9061e0bb8186840705f4101457f84a22bda131c25104c50986128826084bf094412f427b84d609ea13bc26b04ed0a0e1368282850b09b414242b784e20ada15ec27105790ae613882b885370d6414d452b8afe14aa2bec57f0af915be2bf856e8acb15fc2b2451d8afe1472287c57f0a1d050e2e381428a4b171c29245718b8e1682286c5c70a19002e2b8800a8aab15c42aa453b8ae214ea284c5710a1114062b885008abb15c42ae44f38b7613ca283c5bb0a0d17ae2f685ea8b5b17f42d645e78c1618222b4c60b0ad1173630985cc89ef184c27b45b18c2616c22d5c6130b55167e309859e8acf184c2b3455f8c26157a2f2c5e70be916e62f385b88b6f17e42db45998bf21662282c5f90a090ff630283fc8aa318142a845cb8c06172a273c60309cd168e30185a28963186425845d18c2a12c22e7c6170961173630884b087fb17941fe437d8b9a0df22e5c5cb06f914be2e8837c8a5b173c1be41438a5a050a295c52f028514a6295814289ef14a40a1400b89ee002a279c4f3001513be277800a89d713ac00544e789ce002a123c253048d092e129824a849b094c126431d86aa0c7217bc35705ed0be61ab82f8853b0d6414e428d84de0a32147c26f051d0a2e137828a857709c415d436786a60d9a1b2c35306c92c860b78b589637137c58d4b1f84e62ca214bc273052d2c0e1358b02962f0e940c5468784e62c8230fc26d162d0d861ae8b1e86bf096c34341e384b6078a0f4c25b03d10a861b082a0864f0d74193429384e60a4a112c259044908a612c82288457096411542c984ea0b220d2c17f0349069e0bf81a6834705fc0d142ff86be0bfa113c259044d026e04d861e840f060c10341c18302070214ac27305290b3613a82cc865f0d74197432b86ba0caa194c35d06510cb61ae832c968b09d45a24b0584b22c125b3c11716cb170428cc5fd0a312d8e01c827c8b5f171c2d745618bfa15825b0c40508412d7e22585f784fa16242fb4b5d817e2d1a5adc09d0136009213ec26b04f92d661a984df06cd2d5626f833f01be2bbc5918b5496af0cfc2494b5582c22d4e092813895bf0b6c56f4b4b82c6172409c85278afe149a249c16f169504b6096849305660c725a8c171023d0da61a98368969f10041ff8394969b17042fdc5fd0bf52bbe1a98163067e0d9a3a8caef0eaa08c43a84aef846a08cc3f54ae794f22b9c16c8aee968f09ac01c80e1166e09f23adcb470eb52d2e1a984df06ce2c741324b49879a01741be81b90ba2152e2b8854a968f202c11787f0968b0d741af82c8877f0efc1de84c8840305f4100484783de211a165c27505952d0e1da8047078a015c2f4c5d909ff16ec27f454d8bd215325a0c08903b5079e12d81e6967f0e741e24add879a0f3c56e4b3d8812101c1ca427984d609e259dc39d04f909fe1d1827e8b1316ec2c445158b76145259cc26b026a2c0c58c8b378b16145e2b8851689330e241c58498966b0fcc12b81ef01120762599c4d304c52cc613583a304f52cbe03281b88aaf180c2ab421f84aa087a596c4fd0b052c6e1288b1a965700bc13d4b2980da0a4a593c573164b184c2a64b238b7e14863058520964301b414a429780da0a5a58fc49505820caa58ec57b0b8b171c2e24b1b82de099a58cc2e3017e038a58bc3bb00960a1a58ac1891627015429984fd8c0a13f2588c5e10a692c3e2748580961b127c170844c831705dc019818a96170f2c1f24b09879a0f92583c5850bc317e42f044f189e217d42264b0588ea042c11345978b2e180c2c04b03874e00e4171827e96030b6c06080e295ff0ea40c54afd82c6050c1b385290c2616f257dc0e30bff14dc289c5e70a25146e28d85c70bfd1a1e20281e68ccf09cc1ee80710529150e06480c702b5079612d81e489f313e42a146618a82164e2dd85928bd3184c2f4458d8c06165a274c4e90b1917562c686030ba5151630185448b5313c42d4458f876a0a12276c4ed0ba91566276858e8a7f14fc302855889eb13d42a4459b8c0a14fa0f0c25b03c113d627a859a8a8f14fc30285468a7b180c29e450b8b86041e2f6850a8203041c082802481ff040407f80248c4b159c309860684cb0944132461f897212dc0de81e4831305dc0c4461d8c3a1a1c30f81ef0cc1187630e866703d6189230ec1ed03e2187257cc04d009e056a528c1ed03e21bc2512caf9144a00a40168a50944b2be4514803314492be60158031006e289a57bc16f04c5) (q (ReplayFast.packedGroup 6 0x263c1e78c00921b11e44c489970972130c4c18485122e00bc5a18111042a25422d0c2e316b914b601d890d031112fe0238056887302a402a4423884627944fb898513f60ed448e802d0b420622211c423087212fc5fd8988897f14b425f899b18362492486c53309da2f9a25fc52d08522fec48b802f12160ed40be826b049e12fc4c683dd12f60f342e58581166110e62118439132e275401d80d70bae284a21cc43913122744505803b01ae280c16b81890a72162413f4439982e035c21c899b142e00ec2ebc2d7171510e606b83b504d6096412d8bfb131e109c16b8439034e0e241c582070036032c0e0895112f600e40bd83cd165209f221cc26b04b2096c0208015002e081c48b838d0c1207042c0897b02f63042217c25904b6068c0d280171809108e12c84230bae305c2178017040e10e44ff8929133e00bc4868188885f305c2178c148b4314cc27683c3082a26ea217c25904b6069c1c582070196035c217899b142e25cc01d85a105b22e22217c25904b6069c1c5820701960ec406b842f131e254416c803904fa160c27683c3082a25f260bc9cd13a226044eb803b0b420ed429984ed078610544da4c1593fe08344e645d7944208344ea4423884627dc296cbfb132d01ae03581c08847108c2968bfb123916be2c0827a8a5b26244cd83b512fa10541e185d70bc214b4585898c8a5b0f74584897a8847108c4f28989085f00ec60c827a8847093c21189851216266c25f842f131912fe01783b5008e09b40be83cb04f616042c5858309d2172c2808c14885f00bc48583b5008e09b40be824f07ba25ec1e684bf0bb214b41e183c5086210bc21684d50822173c2d7827b0b02162c2748501050e2f4402b490d8a7212fe2c485f888470ed4023826d02fa12fc2638159049e05440168c1b121a27ec2d08c170a6214e429989ab09d213fc27683dd050e01541e182a113d20bcc051840f0796172c157842308620c341b589ed065a0b221eec25b00e30f7403881c0983b10541e14c1b807617e460cc58b0a76168260bc3b5008e05f41e681890a6214e429984e90b9613fc60ac4ed0b1e0a1c218842f085a015c1e183c507e22f4426a85af0b9d304e01685a098230ed41368c1097c72f8c3054c1189d2172c2c783cf079a0a6414a8a0e97432e841e14c0f83e230360f7883e98171e4c603cc071105302638686e703da1c8a603c22f046622c2602c38b040d2e8e1cf8ba30b41300e1ac809102851ac635882310d69300621885ca852f0f4c14b4bff802a02024d0c03b07562e2a4bcc97913422ff61d58bfa8bc70f942f1853b030d0a061da828097f700ec0c485390b1209ea5fcc31f052d2fde03283cf051d2fd6171827c97e710dc22c40d784b2035c21f820697e301cc5bf4beb97d601e25f7c05d00f52fb61b5835097d7141429a4be9876a011c14345ff806e03842ff818897cf0ed459f4be58312112c5f1c5e50a6d2efe1f98bbe97c3094c24785cc97bf157c2b9460f89ba05ac0f8860e97bb00ec5c5cb8b04ed2f6e0c0817f03c5129e24784a6976b00945ad8bb497b307940f381bf03320e5225ac4b5098210825ebc45d01f20be2597c4d1165d04ce092848f049502ae0af85bd0b8613dc083813301552e9e0b68ba697ab119c07e822097a70d0409d4bd181f2117417b4bcf8ac215aa5e6c5690ba12f2e1b48bc90aca172206ac23301a915be09281630eb6123c2b74bc9846603dc22f8220978f094c24783f10b992f1608582fe962b1234599411982d2046206ac0f71629034606a80d102b52e4e3ca83410e912dae07b80f910f92c5626b8169172514a62b485748a4705bc5b5450b813a06840f3413782da142c058411386a603e458a8368814f0494129815f014e04dc05280a90a52146408940a78a46147c28c84f7014e044a5e1c04503252ee62058bb8978307840aa822a977f07bc20c4bbd91d20d043ea4b2f86ce2cbc25244b18aca12c2599c4d116652eee13a827306512de61f78b789773027c0f34bb78a4e12925dac1bd03c92ece129856709ee092c07881f9044d2ec6276837c975f06540f181e1098205541144bad8252092a59dc09f16752eae0dd804509e615225d4c4ed0b050996132813b0a4a15ea5d3c08b015d2e265c4827c8a1314242f14ba587f607625d1c3c5174313b42994b9f89a609925cec15f07f21d6a5cdc125091e09325ccc4d304ca2e5e2538b958bce15d21afc195045205541af4b79810605045bc4b9386d22d9408c45df89da177a5c8c18d03592e3e0928b8d827614842df8364971706245c4c53b0b15142e2858368970f055408f4101820208a25c2c09105392e0e1f58394970301fc03e8024857f0cbc19682bf06a1177623380fd05f10fe6247812504a60d04268816306a616f42df85670a42179c126824b027204ec25384a50c2e01741e68429017e0f942ee85450aae172c0dc820108ca0fe42e64b6987e22da25b7c03d0101183e1328b6f015d149e293860e96ff06d40e54b7d820608a22b1c5250ac50f9e58883e6863b0c7420c4b7b81be04e25bcc24d036a07925bbc16116e12dd65b58b738af617141b44b7189ba09925b7c50d0af52db604b81e496d7137c1324b6981160a6a5afc5eb08352d66092813a8be315f42f84b4989ce160218ec5ef06d1049e093848d05660c722f7c5c50bdd) (ReplayFast.packedGroup 6 0x87e22f821e801f006c00780b70101097e0f5825f164e181249bc2dd05c629da0d2c239048206923f7c0bf0fdd24ae1db8190922f059c08b491182c205ac0b386aa85670acc19c8a72853b022c1f8829c8277058c09d490b885208023f7c03715f606223a7cba1031117de01c827d0b02155c05f820117922d1a280c5010b2917be01d827a8a7f0b9c29f45d797522cfa2e7c16f09be2cac1334137811604da2d7c58d0b5d16a62f7841883170e7c0c545a780960eec14245978b2e09fa147c3cb0b4e16a42cc8587051e000413f459b808a139a278c4f10b0d023e1ad835d06990236046808f09cd15f61f8808b1619128e5ca84a28a0b02445d2441b8bde106a277c50509dd15765af85788a9b2e54252454b839e064229fc437168914be1d185d6847708ec114451f84ee145e5d483c2884703442114513809606421f3c3d3052907060e081ca80f3017c03c43c5876a011c1424379876e2f0a132c3b50789092e2cd84ea848b11d45e241b7809201ac0d181b7139a24ec4ae81c3006e02fc4d582451282035a0c7c2010aae14c206bc0d70a6206241ba8371040214fc0c740d78a7a155c06b4245809224ec03589cd0346086c4ed82450496084c4ff424b8346070c4d581790392171c4fd8531079a151429e81b9000a06441dd89e4848b068c49d81c312e506de024806b034600ec1d581b7126e24ac05f824b048a24e2125c9a105c6084c4a7424584360624298853d0aae08041bc8193008a24420dbc1a3031a131c25c825b038626840db8959134e0b8c4ec82130392275c4da89d5084209920fdc3e7031106de4d08513036e25bc17185131442068c0c6825904b6084c4e281cf13be06ac10d87dc836f068c1db81fb048a25ac0db895b0496084c4bb424b875600ec13581a302f210a416b818912ce14c42e583c7079e2fe44b141b783460edc1d5803b04360624298853d0aae064c0038201085206da122c1a3076e0eac01d82dd12ee084c4ad821b031214c429e824b031d07ee05f82df05c606de1d5803b031214c42ab853d0a8a14ec13581a3076e05e426384b90392108412285170426288c4e483cd039e14bc0db81fb031d145e26384b90842068c0c6825b13c226dc132c1ab039e10543f342458346063412c822d043606ac0ff818f0fd61e843f78245039e058426e82648a27070c0d1818d098e12e412c895305c626cc10981c9135226bc4d889a5084206ac10d84150fdd1096062842488970eac4e8442588620aea127cc030b9d016602c81c08497073c4aa415789b2120413381118afa1802070c4d904cd012603589850222260c4c081570422084c4a8899f08520e9c01c826b125e242c0d181c90386266c4bd897d079a073c212860b0092162c13e4049817e068c12785170a96157402480e301c206dc100812502ba03dc1254425807217da125c4f70a3e04ea024c17900c2012400541578422084c4a882e3133d044649789810346086c116818d04b2096c0e1897b12fa06ac0e787dc81af063c1bc820080d710944bc842501ae263c21389ed125e261416b806b0a9a254412c82070176044422580390412260c0ab851301c6092c07041578b0e2c0a088c03905ae17da035c06b04162542035c0db071a01ac4bd81a3031a055c0a5825b0412260c4be81cf122e047c0d481110e9d27c629e819093db10944f683a7130927b62128979841a267a212c42507560ea44bc424b82ba092a4e8c03b03112646007801b0101175e13e8b0707c910964c8803b0416035c2128967041a175c4bb4425932200ec06b81890a7216245fa8bdd05b2083450d424b8886035c0fc8259046608d44348873024a0bc4198813b0a3e159c1258133084a11324c8c20b12ba00dc06b89ed031214dc2f285390a2a14c42d180c112f20b6c2138b01089a0aec18d833b13e226261b5834c80d7096c0354979841a27fa4b9c9ab1283073c4dd4933926600bc014893a9267247401a891087bb24cc1ee8940924b0ed41e1476383de07c43b1490d805e09f4596805488470b9c16541a38346108c1cf839d1309108e4fb83ab132d068e4bc81a3084624340c3853909fe279448e802d008e01544dd80a9039224ea486cbfb034510be1bf842e8a9b096406582068a37146c08b428783de2efc2a68604834726140d184e90b02280a0d1c423130a068c4cb890d141626241da825b142e254401c89d10b161404143899105be0f0c48b897d008e0154420c1f103de2102217c38907d90a1e21189850346265c4868a0b13120ed4143899f075a11641c68972850f285c4a889850346265c4868a0b13120ed41718a131306245c023828705e610bc11f8b28885f096412d81a5085e0e2c0878924942f26144cb8a0b142d2ca61b58318942f262410a899f142608444c14a1388fa2f9a505c5d90b12280e2fc891693a300e413e82d905c6263c4cf8437075a1162486c989121a245a4b9c3c3081e0fb2492c259168e02ec05f8207130124361da8047059e09ac304858109d20a1414c858309da162c280802f00aa0f0c051840f061a0aba217c2590c06090c4c141a39312265c12c825b08f22434120891703460694217802f002a005c1c4838b13022494167845504fa267c494c58708521794225492584b607044bd817d008e0ed413585f90b0213a4142828705320bcc14a82cb131a))) (q (ReplayFast.packedGroup 6 0x494247825307de13040998b9b03f2074458282270dd603c41ab845d1619114603486e6833b130411b8b3f02662e6c0fc81b5044a085c0e5819d08ae11441e8839480ab1bd402a40d58abe159c5e481cf1735015603483ef00aa1cd435e873d0d7e08cc37e851a80ab1bcc35e873d0d7e08cc39b80d50dfa015436246fd84662e444c746bf8dfa1afa3b6c76d03d61e1a37dc6790e2a1ca439d86fb0e0e059c1ac845f17c215cc10e467989b219e2420c08b0112215239cc8470e711d8e0f5884c8dcf1d8c373472f90821cbc45c483382ce057436246e38dc607ac432472f83d62162374c7110e5e07b4374473f87a20fb2163c16d14450b1616282c706311bce379871a8943179c25046fd8dfa07c439f47378e2e1cdc377482d89ae2e444f247c5905a22c23dac7c503d61ed23b8c0690ee120b60f588508dff219c0f588d08dfb20b443b46f58dea303445746f583e207ac42746e3919e07bc424451b861a146a35fc6f50dc61bf2358c6bf0d6208d411986f48d7f1c6435f822f0dfd20b60f7882c8a371bd438d87110a361b123b5c7190ebe15fc39c44d589b2135438b473f83d620ca371c1ed0dc51cde37981ed135e1b32389c84f03d622ba379c6f303da1cfa375c7370e261baa3b1c1ed0e191cd63b187348e6f1cdc0f781eb11811d8e3b181f10ed51cde42181f110b51cd65b387368e271c4c0f687348ed31e0c0f58768908f217c0f588c88ec7231c0f5885c8e7b1cf43b188cd03d6218a3b1ca51108d1cf64d4873c8d7b1af43b186b503da1aba3b5c1ef10891af63c286bd03d61daa5b3c6ed03da1c524d4ca510e311dc63b8876f801a2ffa3afc7390e820d04367468d8eea08c43b7462f8c6a08c43174679899a232a262c68d045e19e2206c4dd04c507765bf81dc87b32ecc2b9421d89b2098a034c069083a08721decbbd11e1033606680ee843b01a41e882a7081a0ef40d6419b81ee087209dc1ed10a101a61568a770ee206b40d98095009e066c0c6822d00d20aac4d44069845a12dc26384c5097a0efc0c684c7098a0a9c155840d07b2072c03980b702b604845c5806909aa2d9c5d0875f172604ec3a34b67915a25ac5e5887914161eda034c06912d62d9a5c5c1ed12e61da442f898f10612d9e0348b8b09b62d9c4688897024a282a4a8c3b512a12e26023861096cf07b44d7886692d705bc4b549a9971226a4444816916cd2226463898f11112d9e4b984d7179621da4d4cba1172626a24b5c16302d21d1a0a3c14712d50e061bf83808ee306b40d9823716cd1d7e3b881ed0ebd2e2e5c587c4974b07b441e4ba38f2207b43b24ba18f321e0c0f68768973f1e0c0ae87c0972b06040e54b8b8f6a07b43ed4381870210325b3c4c7097a131425b8b669713240c4b988cc87af0f5c14a4069920623240f6885e80cf01a4033815a96cf0efc0d3413b88be04ea5a3c0ff168e00925b2c45d16592d8e119851a96bf08d44d74b5d846a2d12505c341141617ba28dc4cd02ba037c224851a969b0d645f04b4b846608d443b413b82c604ea338c23310e118d631a82330ce1060e0c0817f03062f025a3c0e5023d2ca60b68368822305842fe8111165104e60ae813904c52d1606f8167068617f409cc5770af6146429281388a3703dc22f851a95df03dc577405582d20d4c22f80f704aa13541a083670b8216f428c856117c2173408b821f1792122406e802b0406011402a84ff0ab52cfe0bf8183044904e609c8116965b2f842478b2b8c0e1292589c02d1626304a594c4cd08921202593c33f01be0d945b2811496470b041934b21807a03ba58ac195047a06c221fc18304ea10fc1ca4aef82d2037c5b38aee95f706040bf895c94f711242524a77847e06ca537c2b1065d0926247824893072ec449244ef8482260a03dc4ef00f5146e28d84809447135c1b440a18036005c050410b821608aa50dc32f05ca0d4250bc0fd05ed284e5a5836694172c8c1b34501808e2fa42808054840f081c10b44b184aa119c2588bd492cf08d44b34a03846e06aa4fbc0f7043d13ae27e84ea93e30cb4193812f059527b626b89e582d22f2a09fc4db06d104ee1b385c10b7e15842908221027e04ea084c109034d2786023805493b30ed45d145e98bd224924ebc45f0466120a4e8c1cd034d27260168c13008e2c4a114c10b045126de4f885308a270eec28949b582c217f209cc13f027126ce5cd848f179926c617189a0935f0d042bf498f89b2059c4c748f7917225cc47b49a98f0a15fc3cc49a794de24dc53d49a588ae0eba4cfc45f01ee2c3230fc4d702d20da22a3c5470321164e2a085930c3d263e5e48bdf04c5260e25b84c108a612124c0c02b146925ee266897987f21d424b3c16712cd25de5b3836892e705bc4b3496b82aa02e22bfcb21163a15fa4b3c4df16e615fa2f4c5e900a9040e0ca81028a0f141c03c4963969a0da24aec09703c1256e0a2814f0171256621480bf0405145e28b827a8bc702fc485453f874a178a211c53f084525565ed8bb492a72cf45ec411382d2044a12fc16b04bd25461cc8c1c929f0ccc58a428787e60a1a296c39d0a5917be0b18bd286730e745b141278672049a11dc3ab0bdd040e081823a8eb705845cf460982c61d6a2f6c26b0c11171e0bd85ec82ef05dc2e3457f89be15fa4a0c39d0bf124e602e83cd0371) (q (ReplayFast.packedGroup 6 0x119611781ed0831118637081f110190e0e1c183ec827b07c42fa40b38ace0d04247812517362f8425386170bde11842328614815b02b409e80b28a0f095407b852a8873022c307441b873a24321c7cbcf044107be0f783f309b6106c36543878d0a1a0401243718c7a18e4012426782ce099a125c7ff0cda205a0f4c1e91729089e1ce863483d30e3c1c383ec839f06040f441b988da089a0dbcb4f0841061e125819080d710e40db821106e227ec4c283a50a0e10e40db806b139a26ac1e689bb039e068c4ed821b030e14c410a85450aae27fc0dc8009121510e628389ab06e227ec4dd81cf1272152427f80730346247449980450871141e4dd81c31276141c054891c8a0f070c49d825b00e227a41b889fb130a2c5c01985070a710dc64dd81a3038a26ac0e7891d008a072449d893306e226120e7c1a3039e26aa35dc16702d61aea2f4c4d70da1151e3e588df068223621b9c3731329109e05485e886e72ff44fa42bb884e0aea1b8c05d0de20dcc1b8854703711bc60c486f10a620ddc2a281b88de326dc0c446ef8682058c59742db8d962c7416d46ed86862edc22843cf84e60eb41e74497972e098a24ac495092e0e5209dc13b11d91bae01786e7874e1b9a372c35311b10046008802101dd16be10589ce80030d641aa8000879f0f4c1ca4291806a16bc372406586b20d5403283cf052116d614585b506890a361ac835706a60c3447940018b2213a42cc8581051a000413d46e586b20d5437246e985ba0d161aa835306891b9e16b827d16720f2e1aa8357084e0ada13fc35506ae0b5c21383cb04fd0d1624f834487972ce415b428b86b20d541e5828a85030d641ab82808dcb017c14646e386aa0d5c06082b88b6b16342da46df89d22fa2141c047050504a629d8c1280c7151403181bb0252139a22dc45b098208840c681e68dbb0fa45c1462595f2069a21ec3a917c910ee21e843b099111be23784c9087a0bfa21ac15d02be1ada219c4cd091e2e6c31284a483b710d421984c8812302440ed443f89be10fa368c57b0b8a2ca2234c46b08d20e52367c24103650b6e0f884d484cf03e422e84d904ce15dc28c85ad0bf6245c5e882db09011b2e26d8b288d8b08d458d46b38d661f9c36e81eb10111ae639786e88d671acc0f881ed0da11ace3f081ef0da91ac640586df03e220a20f4c17f03d119ae3358ac315a20b8c5314337866e112457346af897a12cc210443f82de10fa2f4c047082a0e642f446ab89b61344467467989ae19e2345c16510651a2611989f68cdf0fec5c2422988ea08a2336c1ed0fc509de58382768b6f2ae45fe8a808b0b16dc2c2466b8cd629a416e8a608cd70b8416f8ac88cd3025c05c440389b6100a20cc41909a904e606f81388cbf20643ff82310fd919763ff85cf102917d620c8b708be317d451b44198be210622faca3b146a289c51485f51465190607f8b508c6b0e9c55a46338eae206411a87fe8c6301945a4462f934228fa316c3a915a90ba656a82e314cd033617480cc8c572bdc1d483ab15911136213844c8487058c5c6422b8456090a30ec3a50c21184e01c82e315fd16a601b8a2c88af0e940c441f783ee115a2afc2350f1d15760b18b8e8a9f13742ae8b7688af25ac5cf41d188ae074228dca7305ae29b226ac4dd04cd131611882350ee5115e31782350c69106626e8418887f2dcc58d40cb819603ba18ec4db0639100e2d4836487b305bc26f8b748703033422041f792d6059c0b0874a83bb1df4117886e83a31314320419387021cfa089c7c50e4903c60908a6e80ab29dc02a40d587f21822053c8b303d6214a034c449067a2cba02ac06905520152025c04b032501a603480a70ed201a405380d500aa100c0e884c1115a05944208251046a07ac3d8883910aa049424783590bfa15ec2b9814301ee20c411b8bb2814f01540e88069081e135c4b580a70eda03c40f587470eea18cc3188b9c81e31d0c315862d12f21d82053c96b03a2135c3b8805500d2259c0538055081e25ac07883ef022608dc0d9411384ae135c1a981130f761edc247845f16322ca2089c19d105a19bc33683f910d103c63d6865d0cbe25ec41b40a786a6100c20083ff07de130445b88990f8e21240458b2904a6049408985bd11862c9427b80f101ee029c17f8237160a08a421f818d07d6077206ac8cb03d62182053c87903d620d2034c1d100aa100c03483ef0982029c38a86bb0dda1cec36587070e52244411a86fb024a123c1ac80910bfa08dc1ec40a783a2015420180690982135c4b580d50d6a1aac35786b30d821ae4048848f024a0d041a980a7135d035626b840f0e4e115c36286e503ee1c3c381819d0682095c2a78091024a123c2de86130aae2cbc2b380d501e6242c0994457846a26bc36341d180aa103c034873903a21ed437f860908ae07ac335866907f220f222bc6890d160fe444b41d180d21ce402a840309821bc439580910e161d0424786cf024a1c6426f875f12d60d4c3b580a786ce08b43588bb30b79015603486bd03a20154034873d0ee2303c37180a7115d11461a18b7a833b13343a840a7846e059430e84c1046a07ac3d9883b16ba21642fe85730ace04cc0ce81f901b62c1411386eb01e20d5c05341d180d21af402a86f300d220cc39e84d5046e114438b86cd0dde1c2411a85fd0a52) (ReplayFast.packedGroup 6 0x2b2a0a8c32502a1102e117823511050eae0a48b8681cb03940748010809f0d0c1d5404d809e01340ad432b85c616ec59b80bc85a70cac1698a7505ba29aa169c2d105a629c2195c51b14f10a4e14a829307b60caa047c08f0cd90fee047846e80cf023c03343f7811e10ea0edc08f03b50fd6047862481a3023c06843bf811e0efa1ebc08f0a850f0604784c882b7023c0ad43ab899a29ea1b9c235087d0d765888b0a83172fac0c5433b89da2492047c33b011e0dca1adc3a70b41074607c81d086770d6c1ae8335866623ac471833b0fa10cce19a87d706661f3a19ac33506822392094c1290bb50e562338a168727114c22782a0849309245f443918a062fba1c3c16d015d0e1607b80f906d90df6328817f03590dc626084b709090db62c9804a80b314f449584e7039a01620dbc6610a25004e00981b6869f004c24a4337802611a2080c01302010cbe00986dc8643004c320430780262d1a17fc01312a90bd6009895285b7004c59e42b380262e0207fc01301fd009600980248543004c1ca429b83be072a12fc037085210f20c7c0bf0852063a0a9c3fb04bd05460a8815282c7058c37a427589a6129a0b7c16f05b5089e1d5822684e705bc35d426989be1aaa008c013039a00445ad426584aa267a130cb4b1111073e0b18a12833b0574593418382ba11420c0c357096104f621b8422813f05740ce4083845e263a00ec4d106d10046331817f03022574331801d00220abc0bf81810c3100860b5813c803b027c20581ce8023198c0bf801d07ae198c5ed817f030207840a784bd0022198c57d8bdb02fe2ee40c081e1010613040c1830d029e12f41988020825b0494129815f06b2123c26784a70c1a181c2b881430b9a0bd414e40218d1e192433d86210ce60d64092815f00420c1434b40218cf6094c349839300420bcc07e82cb0a560cbc2d9812d0d3500461c9802102fe0cb41868315060a0b3400881ad0cb2195432b86290c86037c159406d80da2dba122c46b07810536269854d04c1049e1a8832881df207c2f786d8817b0e9c13e4099808e106a034c4e116c1004e32986cf0025008e0ca8a028027004c33e401f891612241be40138026192a00cc48f02de01a2009c391070a02f422c86a50046004c13a801f00320d3c353848f0d3a1a5414d8337024e03bc18386988033006424786a6803f1a9c1a18694803309941398275003e006425d836b064d007e139827509660db4193401984ca094c35280bd04e609d40a68bbb065e0cc425e801901321a9c34a8691099a11241ac8433094a06d42f38b6d0cca0fec1c385d1048a09a200cc125017a1a940118019003e004c35386950c461334224815f0dda0c541b8414d87220e1405e84590d4a007c00982a10102053435386950c460d0c22482b4829b09d40a682ff02a20d74198832109920fbc1c3c6a5017a1a9c34a8699099a11241ab8b6485430aac132c0bd04ca121c14dc0bd0d4a1a7c34a816300d21a9a144c4eb00ad04e626c8235027109a622f867484cb09cc13a8351064d09262ea826483a305a44bb4191880a108204cc273013104ae2d185f3089904660da81f9049102f618880bd061a1a7a071c235136902f637d86a7017a0e1c4d782350d4902f60118019003e004c1b886a5017a14642e0861e817b1a9c1508275017a0914095816909a20b3c13482750c361ab432680f90232045c06d802b05e20cc41b385c10b7a16b42fd859f17ae2f44071848109060ed402380c1088e2c0428884e90b46172c273858f05760a2404683f5053504ae11a8386817b07440b484d104ea04ac178833106ce17042fd80bd0c2e19d2095c0db022e03dc32240bd82d213441a9826904ea158405e80e30cea03dc22f868913ae2f2408b848102fa02fc1cd83b7008a036c0158b0105e21444198853d0aae172c1b3892b091a16f41fb8be081c710ac2228480817b15842d6816917a202f408b80f70ced02f60b484d106a60b3c13a80db00560bc419883670b7a17240c880bd01c604ac288448d88be1a242a48480825709a4323861b0c8a04ac2cd8bc8832300ac16786470d5a19145f084830d12141c5e481d7076602fc021819101c614542a042a18d4e110c17686850c9e192c1398275135e0d041508235090e1234193863e8c9f09cc13a864f06820a84243848d064e1aa233bc3030ced1ab613a845d08be1ab2127c3fb049d189e11a821c894312842df42a18dde2cbc0b48626827b0fc409e409981320a8237dc0230032007c009837082a7054c26442bd86ae0d5415e46f589a2282a36fc6df0b01012e1dd804a8de7070c5b643878046006400f8013070d1bc60398b588da305b418e46ad8c8a091432642f7891e18e215aca5b149e02a456840fb81f60ad417b45b182da02c41bfc1070b861b2a0dbc37f071606da093c48d024e133422485b1165518f631e88148d030d0c3e84529973614a44da43d587aa205a336c43b0599185630a86d68c7b1e944d7881a8c730d040b18b328c6b2a4c2128a988c2f03dc11981188c2b1ffc0f587e28c1f26bc36143d58ffe07c436b43d187a20f545b643d797720f5c33381e28beb1ab43aa81f10eb117be0f888028baf1c4c39145498852080a23ac39d076e145a202c40500a9079e04b81e6821711d408544278bae250214fc029084d01be037829f0525)))) (q (q (ReplayFast.packedGroup 6 0x52412782690a120da42df85e709420ac40d68237031a11dc1e0848702d221e44f688d0856307dc230414983ee0f841168973083206b411b818d029212a425682630aee16b4164897303ee17545cc8331177a0bc4158878f17a2238213ac2cf03ee028c1f0822d039a0f444ae8b6d072e06341f785cd046e0b2c0a481f30aa6154427f85890a6609f40c28a3513c22a5a0a4c973029225cc0fb84dd081a15dc2b985750af216b42f385eb082e111426484b704ea11c4450444586620bc41588445177a11ac3bc84718dfa21b2235c48f17c211ec25142cb889a0b2c18e8893091e164a18ec31d0a122ccc247889488c309a41b485bf0bce1424228c80d094e1fd221dca7708330f842e642c9909a07b4473428784260f841168287059208fc0d68241046e05d40c684190e6a1af421d873c8593169c28581f108c2146c403428785922fb410883e1045a19ac47b846b090a11c411f81ad048208dc0ba818d08a20a1c20c876710ae27b4417443f97fa2b02164c31102ea0c3c20c82c90e6a1acc35e873d035a08dc0c6843b93da1afa164c31107c208b416441e58f2e1b043c380210f39004600881e4883319a421d42cb887e106447342c983ee0b2c29e82c9087e0fcc42642c983ee0b2c164853c8bab113443083f312090b2e457883f0b6622b2164c9110831006e16482cb003627c21cfc22707520e7c575444d889a232c18e88ce889b10fc2ea40a1860a0a8c1c182cb01421132306c7a50686206a2c9c8cb116a21d44638593117d175620c890489c30fcc368444591160e544804153915a2134390815311a90f6e1ed86868027004c18b8013062a06c4009837d0baa13841f483eb088a197a270c5d50362138400946078ffe20543d28b57102117ce1b1868111d5138625a84e088ff135c4b184d708fd13865be865e888b11145be4233846621a2009c2a90025099e3ff88190eae0c14186881304ce20421ffc4490db10dde1568614866f0ddc408424581522912009c37d0be6138400983eb07d20cdc1be83ff048a0e4a009c5f306fa004a2fec8b3087e23aa2f9c5d5036218ca2f7c6db0d861b8417b86d28bab06c407445a78daa1b6c30786e0836f06dc2d345cd902a206c3d282f70fed157e456855f11d1171e0f582310fb902060ba806780ce0202069c0d3157116ee3178a30811f023c0ad43d7802a04c402640ed87ae2c82073c0ed01cd16ce1f9831c8b430bb41a8459b95c6268455644bb89761e3a2c7c4490945130e1cf83b70e9d0dde3ff87571026099c40c418b86ee062a242c4db099e23ea12fc25f0b1e26842454471900610fc40e43e593422982069c9a11501033e06780d285a70f9416982e108e1054626184b90909023e0a8808e8b27133c1f881808a87269c2c985428b1f18ac2c74593934e24dc16f8af289031204406458f84be268413e8a91125229fa192ca8f17fa2b1a0c7c62b15922a0c55b818f14c10b061608324870320340f687e88197032c1c0454d80be00ca232c84b11b622a443d84650f1515265488bfd1591142e3d4882b104a0bdc3fd43d187a20fb217fc50b05fd150e57582e115c514f63e988af11ce26bc477452b958a2ff4546451b8f460bdc3fa4517958a26845464383871a0e0a28acadb13422aa227ac5c709ea2fda232c16708c90cae01c832a85eb0df417a43bf831a0efa096c08b0259061e0bc818688cb0fcc232406382f6018a173c2e717e5144645888b3089222a212fcac9156e2a0c12f8a6082c7207441081630f4d093e46588c9099a093a284c8b306821efa127c1f70f0622fc42288c9112622d43e088cb08ba03e412b824e88e30b542388ae08a071efc17b888e82032cfc08040d381a6056a275c78f0eee1e542b7874880f301e42848b0a89bf23a44b988b0890312043ae44d98f1e12ec45644c98f361e0c3bc848f092d12ee47587d1168a236224bc4d3092d093e247824e896f222c37e89068947134c25185fc89431e1c3ba84d1094d11be1b1857e867b0cf44594401845a03a21f2cae708de2b7c169436386c60f921a6ca1b0699023e068808e87cb151c19e833f0fad05a6599863902d21d221d1c4d109420d9a199c33116460cca13bc2350afd093e092824e83170e8c13b83e4806700cc0c543ff87fe10041c98370877f068c1df418f831e062200dc01b07cd12ce45483d911b112c611a826688a3114445d401389c2004c25a8421090a0ffc1c94495904e0f64406448d902a0f643ff448b80722972205c3a50c590fde60583ab098a1e021d5c40b180d077e43f888510d615bc3dc41db83b60fda074c63d0ffd025604a8093075603a418341a983be06a206cc20904220362073c0e70049056646284a71121052e0a58159017112263ef87e90f3e0bdc3f24483816e02d40ad4481845e1fca239c48f111d11c616f82d288df0b4c1718ae681cb08fc0724381842a0e02235c6c90e221cb44d7873288d325cc39d445993da22b2229c1690d690fde1fb82f088a31f6447c89af11fd092623e8248889f0ed44c1444d81a20b2a205c40b0ce1111e1fb80d8888b11cc23882a084c30e4c10b41498f320984481411f9492272456c40e582920554072811e887b12e42638420866f0cdc242443b96760aba219c3b5085504a61cf8129124910ae1ce851688470efc0d34325869e0c9a138c26d04e2) (q (ReplayFast.packedGroup 6 0x2665598aa5013228e205cc0b9082a2b5c5238b89153502e6574811f1539024e25e86f2804b024c0d681cb0cd205cc0a3895b012a06fc0cc824102fe00fc1d7802505420b1406c4093835a08dc4ad81cb036a056c0b980b907ea024c1c481c082b70904116815b0146054c2fe85490a56137c22481e30b76011c308841b1505056e0d68241046e08b40c68095055a069426f84eb13da25cc4384095812a052c07fc073009301ac5fe8048812b02540e4807f00fa01cc1368a77062a0c440b882ad014602d41a8860702c60df430680ff06420c1c0de815b042a010440a812102ca090c20a87a8812b09b40b882ad017207a404a426d862a29dc200424f95862b8c20a8ae48463069412187bf04531f4c0f687ae83bf29045678b131515074e43d88dd046222a20b1c1630ff204943d3416582ca0e845568611149506f65268aaf15da27245784185864e0cd20c0c01b039505e61d384f082d30ea43084165949e2ac430e8af482a7102c5478399151904361598146810309cc04081650e2903be56389a1151d020613981530f05009e20782cf030e06f40088129054a06b40c68187087a08dc186830f06220c0c20782cf045a082426f81df036a072c4c8876f021a020401380ef0d0e2c7c1e383890636069c0e6816902f22a6c29f8ae882f326842978ab282d30b3c0c2824f05ca05a2077c311061a063400882a5045a0c3c26f81df0d5e12d421e84050782132c1d782cf06fa08a428a80ef0b360cd413a831b0142073427a40ef86220c34187817906060cc41728989069a110418d814f09ea0bd40f581d301de22ac0c08870845306d418784050d5e0f7c0c383af096a0c34188840f059e08a41388add030b09b40c2853f0a660cec56c4271885605a41d889d083bf13ac0ef86fd08b109b65498a97153e05f4214826d089d05a64d0827d0b16160c2aa84ed03ea24940b48aa7154a127c551424f934209f42c085830b4613b44928a95084a2a82114c40f059e0b944c4844106360a841d883c30ba617642ed85a30b1214ec13e81890c6906f628b85bb03c624942ec85db0b1214ec2f68c13150505ee56489a1152105d60ca8bb882ab22a419e88ac82a705b422940c184e226845188a8d14ba2a145438a8914fa00bc2f68047018205ec318413185260ca2094c30d080104264888746814322b43b18720802306f43678011037a006c0d94011837a06cc20e841f041208440de81c9038a0df40d6803f031a068c0508b41002206640a78155088e0cba050c1bd035a06340d18213047e0aa40ba841d083e0a9411b8211045a0fa41f5840f03920f841be80a1065e069c1fa8109002a005c0988319052a0b041468331045203be0a9857f08e622ca050c1ad031a07dc1df8487049e0d4413382bf01de0ad40508acf0cd6078c52081291515028611582e30141093e2438303051a0ac4114c24f116605a64b98168837b0b241f08229059207141f081bc84530a8c11441bd855e2cec35981bc85930aa420c42bf857e11a438d42bf9666125c38a42b184ea054a127c1f71666125c12742878f021e440f886b6844703dc111427592e61422133c36309b105e639086b70e4a27b437b400789fe001c02b40b389a202ca02cc17900b1091619983628457091452c42298ffe203c40b80210dad089e0ca8228837b20542f7850b09c21222012c1bd004907ce39388b303e223ba0f2c1f10f7d061e1cf8227153e0e6c54d408f85a60bf417d808e80bf017c0c341e3950a268456041e191ba1e2c45486fd10f5069616488ac83270f9452e415986b22f1a0a4c19302b22a0a09cc3590af904b62568402804b065c01240ef83ca298a050c0ef01520282077ca45134228da050ca551342296200dc149062a084c0a482ab038a052400d81ad045a082405086b304e902860f081e302aa1304189822a803702842178149045a006c0d286b304cd006e0a480a10422006c186836b0cd6204200dc0a10bea071459d838302920f8411682110d160c4c182830d0d6203bc1b5854305a6183400d84870272202436a87f5101a1e8c4008805082604b209cc1390b1e1eaa0f2ca2f0152294a050c14907c20794050830d06d60844335823708c902860f2818d0346052418686b906d60dbc050821105a507960c68149032a090410881e5061a0dac33588dd11521e2c041887a83cb07140ca818d029208b41208211060a0c341b58b3b03ca1e4c158828711622d143ea41e583ca07cc45480830f1507961c183e105a6006c24381e50f021efc4598b6310e10796488858f03ca020c44681f10e010ac648488d103e21d02143c731117607c447e42758626099a134c02f007228a20a4c1c5029107ce43986f903e2221a084c18d03460e2c08483fa832718443174149839205220acc90d1461052621d828702922fb410482110426256c1f0842f032622b40f982a707c2064c0fb822d04d20d8c1b285bf0bce128422881ad048208dc18c81a7002a0f9c13a894f1666056424382be84eb22f443c8aef0f8d07ce0fb80a3045a07345b683ef032609d4120831905e622b45128363056207cc2a88533030a17c4551850115590ac618e844c84eb22b4134836306ca16fc2f38450832708b423784ba82d312dc3cd414988760a1c1088a2503ee084c0a583e1061e0a9c18184e5070610bc14682750326) (ReplayFast.packedGroup 6 0x6640cd839303f2085c06d891680b3004c00c8033009a2db44ae805909de056c14d4059845e00cc156806f02ce098c2bb8561002625740c6819b03f200640cb8b6d080e102425e809701ee116c026809506fa01fc03e824109de098406880e701950136117816700660ab4037801304c615ec2b985c50ace01344ae81b500b2187c155806880b31f544788b9b113d0136117803301ee0ab4037816704c615dc2b085750bce15ec2928573031a020c11087d511e212bc3518013039a227c05982ab11d1010645889ed055622b2019c08f006601bc0f9806b00e20064009823f04820a1c02686f70e4a1c3407180830ae606345dc8040809b00cc00c8071047e0a1c0048241011e01ac046804d00f222ba026c01900e208fc14380f704aa090403781f3045a004c0f888b108be223c092848f0272229c59d8bb9036a06340b840418dee1c1439287230e3a117c0ac40338032004c01182a9008200cc1fb807506620024009840f06fa013433c8059066a098c00882a50ae62d8435785670136099c4d280a7029e0274052813106c2039c1618027040d029e00c801316820bd40da8667048a01a2052c14f05ce04c203ac2a90066103c026840f008201d400c8013014a1e3c37e802310fd0296020840f014e259c31b863b0eee03543ca40758012004c0e687810f7e19fc341888f0e1a22b40fa8253024a15741a984d706ce154c0e780750152029403b80dd09e603d405540a78e9209dc3df40a382be05843c080950e19028600c823d00e1024e5d781950352079a047c0190046004a046c87103e2220203cc6fd11d901c60d9801880d71f4c0f286c6809b1c9402688e880d322743e88b9b11d5010653b8019803201a43ff804108f218cc31e801905560f52034c09507a90066154804108f21ffc40a881b01d218cc3fb80190622204202cc509115901363ea889f11e21a8c3508b9c808320641898041012a1d5c3d2815d103620541a0830f1022182406f85bf0a422d4c3fb404187aa00ce0098025802201a2009c0410066004c01288ee808322cc019c01300e200cc0d2806b0f7e18242de85670a120162019c0130066013403c808d04522d741868040811b004c0938095174501e60098127054e00cc02684cd107e22bc45387bf07e60d64182830d11560104288845d06862cb44474071802601ac09383e10a060aac0d2406b8026049c04a8033009a01ac0d2807103da1e4411a853c80e31d945af87ae80d7004c1558126802701c41568079081e004c33f86830f020aa405080a70c3e01ac1fc888e80d70ab40474013855a01ac00882ad00f208d40098033025e25cc05040798066044a038ca77002501ae3b281eb0d6d01861568011096901663df888f0aba2fc45cd40498e4e0ab447740338d9e004e1bb824a801310d43458108800b023407f809300c2096c0098071036a012403580a3038a02e420a8005125e047c1ee40058092105412d8071034601ac1ce826b006a01e44c6844b006614fc298800500120f1c02c40b99296266c2a68a0e8027004c0c08093898e12e404940138346063412d81b10026052c359408d92fa2ff4035406184b6049a024c049042a2884024820b13aa27140d1818d04b2096c10881ab13be054410d80b90fe203ac3f587f3012a171c1ff404980d6265c22585310aae25bc024803500c226c45104061834627144cb890f031a0964221820d042627540d589df017e086c0ff80d704021e843f587f303aa10b409a825d1659010e1d08429005605945818613093a126c2c080430b05011e02383bb0a95003e172800e80870cac1ad815d0aae256409285e3085202fc0be82e3007209ac046824d079a172c021816907660992021c04300c2139a046c45f04aa03dc05f817d007209ac2b5856d0ad215842fd81430ba217dc4eb808d076610441e481d707f905c61c78b9a82d3141c30089d682cb05e405e4163947a2ae455d8abd0dbe2502064c36b0b41001e01b81770bfe001c29c40c796420324063899082b70ab41e840b386a602ca0abc2ab002105261a081478c120bdc2b785bf07c206d429086f1039504ee46783410f85034604b82f480df01bc26e84d311dd01be45784cf1165003e5fc831f071a01bc166800f01a1029e0538726825f138c0c841279812303c2eb40938126108208ec49103fa2eb208dc3150e91019e04a811d0236019a090c3a9005a062208fc3a506ba112a077c23903710366049801a815f0e641e185df1611020605783870101033e2c2827c818f031c24140c18bd21b12013c2ad004d02ee0b3845d046a055a05cc2590c0502661e681ba81270ab4008408f8f5e1b1c0f587be80ab03bc1748ac6809b04ec45840178422005a020c8a911b607b4425402583da214a00bc017055a006a00bc2ab004a02dc05a81ad02fe005c0cb82b301a2033c0e1809316da130422083af05b5005e0128241046e08b40e182ad09ca0a9c05b80b5035a05fc05183af030e02640208017009a067c1eb834f011e0b3c1818149024201cc1568055078211dc0ed83310461023e15684e5012a028c18c835104ce06f40b281df082a015404788f6813305fc05182b3034e108c05d80d109320f6c18d812f024e0b3c05c80990b7605ec0f180c1008e05a454140b9855a14f204cc1870172268404c84150a2a2aac55a828f0575))) (q (q (ReplayFast.packedGroup 6 0x6002891f00d6165427c85910b3200044fe84e90ba626f44a889f88003000421b8011137a071c4d6804700ca268c4f5817f052e0f4c1e78323009a0efa002c017073a00141404017806613a42c0823b133100162748581047617e448c40038006001400b895e800b006c37185a50ab2000c002401b8006000400b895f05aa03244f94017800616bc01585a50ab20016035891e8007000c16882d9000a005c0154005803601ac2748581128200444b880050002083c4e9401b8022245400289208007000c2c084e90065000e1aa8357002e0ae415b800306ea09f200bc5a50ab200ca008c06906d601bc008801b006a0d541a9801700da00f402c896080db016403689710022006c01a835506a600f200bc05912da01bc00d8a1d002e281a037c01b00de0b7c5038a1d0502165429d89211826264a037c05912c225c4036c01b073a004401a807504f501a603485a1000101a6008835300261f440348135138501a6009895700b30854000404d875a107c1f6403d826a0d1c2dc858704f100ce140806b124500ae21880c50579005e03a83388023004c49a400180fe00440348001002e00ac019803d127a27f44f982e112be261c0268531024101362c6806d051627aa01ec0330056000403482dd1326048429884e900d6281a019c02b000201a401983a7005e00f413e858b0a76048201ec01100d2264c02c899c8067005c000807f002201a449e89fd13e616d44f5803d0a6201b4019895e807b13a4015806b13cd00ae48f800100d200ac16e8920805700044908919002201a401d8059124d005e03c8017000201fc008802b127a27f44f9895f007a013403e806f13dd01f6034849f074204ac1e5406f812a0332026c001002e00ac03f893d12be02d405b8095059e0132015c09500fe01a4015807d05ba0b5c0378947142200f4066407d805e01a402c8a0700d62c3c05e4059874e0162015c01112ea004403f894d007a025401580cd143100ae3758068802f000403480db00f200ac00b806f011a01f40474017802e01a411682ad000200444fe89f305c226f44fc81b30125005e03c82ad00020044034808313fa27cc4ee82e1002e26f44fc809386ae0d4c20a8825103e0c04411408f80222832046c06b161e2c0a041c02b00d2036c03783a7002209f42c084e900d6283403ec069074e09f42c385b9068a281a03cc0131235016606783448003000400d403382ee261a000c0790002001601e82ef00b200ca000c07900d2020c373808d00d2020c373836b000201f4002896880fb0b8c581808f00fa1602000c06901061b9c1b583a700020b8c58186e50b020b9403ec4e900f9000648a8965000201aa046c36b002201a44b08a05141a0b8c047808d1401020e0178039122901e603f893d010624b403f803900d20b8c49f80791291023e1aa835305ca0c7c47a408d8b2e0a2a041c07f00222534498808d128a0dac04789430516167429d8082811f0bac18f834a811b00ec03f8011129a09fc034408380fe01a4090891280ff004403f89fd13ce27e448f829f137901fe041807f00d20e9c01a801106ae0234506892700f2092417189e3042225d2046c3a7052200d459885810b0e13a42dc8281140202343748a06811b0d541a9831f06d6238a041c0350022282450f892316622c3c035407f80d200d4373801114322cc42c084e9140a01f61408a148037004c4de40118026006c0084079817a01d65878280803701a4156897f003626f44dc89c708fa14b44df406f85ba0b8c4b6406b86b20d5c14140698026272a033c213002d003e1d281fa800b00140074059800a019a00bc005002d013600280ec8083001409e4033800a031a00cc30d0f95004e02c804d008200cc156806f002601a4035825300ea0574092801910e222144418b6b10fa123c071835708ba15ec2b9814317c2159c5bc4019809a00cc156804100d201ac03a815d00de00640098175032a079c1f780790ace15a42b9807d1162098c116809280fb094c31388b3114e22ac247835908ba174203cc033002600640ca81e7098225740da806b055a0104026806900ea049412381f9046e089203ac06f0032004c3e987bf0fae1ee43ea87cd02ce05d411a821d06ae11743e48bc70ae501ae0198019002601ac038c19512ba079c11b81a880d701044354069808201a400c801300e221aa034c079009a01a40208033055a01bc00c801300d61efc0b382630f7215cc0ca810b0ace04644ae406b80f201340348041006601ac03a4079808200640098071110901d60208019002621c4038c237044d01ae0928019002626d42bd85730b8a14942b38183173606d44ae8195110621ec04f830110fd01a600c8013045a089c1d5404d808200cc156806f012a006400987490f221e043b9879504a205d40ca80a10f1225743c9835907e206d43bb848f1736159c2b485730ba226d422e822d044e1e32020c033012a01043a480a30f2a1e04156806f00321ddc02686cf0f25013615680950f22086422f84c5009a15cc206404d8ace02540098b9b036a2cec5b6878907de2d32020c25500660ab40378013009a1efc4598059008222c40c6845f177225740f388a7036a0fbc1ac89b3111d01663678018809b004c02c81bf003200cc11782ad00de059c13185770ac2146402680f706fa09040d481e7031a) (ReplayFast.packedGroup 6 0x11fc0158411002e223a003c7ff000e20fc00e88b1162a016400f88ad115e136c0b683690b86041c00987ff0b920074458800d028202c4028808100b600a400d88ab0b8215842d685bd000e19fc341887108ce17741ca80c309e6150428982230862019c14c800a803b007c00d88ab01f222b402c88af09b605b41b485c3020e16f42cf85c10ac216b428c8007002611e45eb801d10e20eac4f68617043e07440228021036e014c05f8ba700be2da200ec7ff000e20fc0ba806680371ffc00f8007107e22b40338bb902ea063443889ed061222c2008c059115a05b400e88b2801b019c003883f053205d400f8309115603e402c88ad02da22bc09f85c10b5a16f428e850f0aca001c33f8683002621c41ca85dd08ce006c0db8087010a088c0628431061e00540058115015a0674018807a801722b445784db0cfe1a0c02c805309e6002c2ad85951166080c14283b9002d001e4578059115a19fc3418013001a007c1f9808904ae05b409f85b10b6607bc00385bd0b9201440298b25166a18141e6805d0022018c01c83908023006c0088379007e150201cc0890071003645783f300b20224456816d0cfe1a0c009810f027e16c42d981ef000e16f41cc8b250ace2cd430283b7008a003201cc12502460192006c3cd00ba00a402b828909f615142e5811d0131002603c86ae800f0dfc1c3400580da00ec01c4001802600341088209042608fc000803d0a2d00062a4807900aa00240a98001059e2fb4335400184be064c0028a8314fe00045184005832601cc03789a1035a28fc2988537156e00140c680070aae179405f84290fde2f24101860b0ac62d62006c00d06d608b41988046801b084c10880130cd604a400a4009801a0022040c00d010101fe006870880e3003438b4069801a1b32033c00d055d0166006870c8097095c59285ab01220db4025838517a2150400880c309e5013e1718000809b123c027403594ae2ae401a804c805f2b3c5618a41005e2b342198ac2809b2aec55e8433157100fe07980f509e500ae09683a2801b025415581f700b2023c03f800d007e00ac0264059807e0034047809500ce01643ae404d812a01a402688a512ce1dfa034c75300b3259c40c404d812a01643de89730682013424980711749016604a89670e8a25cc1a08059092601c40f68760807f223c4598095055607dc015808e801b003404a82ab03ee023c367880d0fea05243d1402b82920062006c00d011e00641a080130925003600686cf0f550036367802b045a023c03f82ab012a1d7432d84810ffa11b45aa882108aa12541c0800d00d203bc102820b056600fc1b882fe8057023c2bf833f10360904015407f811e0ab440b809b0d9e025415581f7055a024c03f809702920254156877b12ce228a04bc095055a1e744b389088127024c2bf8967012d026e04782ad012a0aac0fb88cf0f8604ec0a38894812f0aac1de4093812a0ab44b98784811f019c155881480cf019c0d9405f84de017a037c03b031100e601c8a5e804b01e40e5402188c60eec17c4015802a204411f8241046e078200ac811011e212c010801511b60184012835f03a50056454806f003e00542bd85c5062a236404a86cb0e3d008600988a900de007c04a871f02d6204403c802111b613542bb8561011e212c0d8818d032a21ec5ea81628043004c2078abd157e2ae40c58020811f2044037801f1152004c00a857b0ae61714592808f035e0a940c6809111a5023e18a88d9012a1c7c36588da802b004c291801480df22a4037816700260c4c46e823501c20c142bb857311ae14642b380f90176045c22180db042e006444d81f90266237a00ac31511b1003600680150342040203cc0d90366055c04640658c0a2eac0ec403d95a60194532403b807600f203bc15d01450016002818e80df004c259404780261972010c39d0a3d007e009801f0f1e023c3c0401f812e01e4009879500321e043ad85750bce15ec2b8850d055610d435b8047012e024c3c884cf0c6e18ec04d878900de0fc40108afd053a153c03b83e3097e0ed45a184fd08fa007c252409b86260c143c680130f2a00643c0875b0ae6025c0498791099e1e4c1fb845d02ea1d941f980170eed011e3ca80190686011a04bc3130032011c3ca879308920d0c0098781029a12ac088409385521e3c3c08013011f2e4c249408d80261232041c5f30a8d01fe3ed82350e9901f61e28ac480f30c4c319407588fa2762037c7810f221adc21c878880db00ec1344039807200dc4c0406b97c605da034c1050219013602c804c80cb0b8c56240598d1a08d4119404d83ba225a012c2ad0049011e186878a80870bb4013401980ca010c00987bf00321f4402687d302de0dcc02386c6809b1efc02180190fa2004c15686c7018201643a440198f7e046c021804d0f9a004c258801880cb1efc02182350e92016418a87d080b30c440098363092501360218013060a1f443df830b0e9208d42e7830304cd011e04a874880871efc02187d50026124c187836280871f4418987d4800f0e6c003403d805a16a2019c667168100ae00980d280030004021401b8002141a00bc00117c1004600084f6800b00142458a82800b00ec01b8a608007000407e82550b8216f42d684f701e20e52000c00113ce00045fe898a8003000c00080131381)) (q (ReplayFast.packedGroup 4 0x2a0c54283b5084e11f410a8a90802f0c4c1828315061a004c3198336802b2a2c4d88ac2801f127c01b806b06f6003a008ca4314562c0c51f4003800601fa006c00300e1002e0018068801310fc542400780060dac0338ac1053201f2001c2a9011a06cc0008003054a199c0124003881e004c00182a90012002c0068145029e009c181804300820614017400380260aa4003840f000600361a88083005d000e188830f0005002e1a6832d066a00ba001c00307b2157a003c40f0069000e00c88b3001622c4001800d002a0d0c18a801f01be223c003852700990036186800280170c4c0014007803201dc5a9888e80071ffc00380130d0619fc03c88ad00b205b415288a7011600442de85c10bf6170c0838ba715fa00a4001801f00a21b3c458800b107e008c41688708017135c2cf8b25081e1414048866f00ba0eec02589d7098602bc23a8a9c8007043c00382a5114e0164456867f0d06004c18883170616005445888ab09ae0b1c22e81370b8216f42e185ad164a041c5d38029000620fc282809100ba011407d828880070c5c458830b1156016445682c70622001c15288a70116103c0b68013001201840aa8103005e21c41a480e50066000a003c007062e22c418588ab08ba0c444568059115e136c0b683690b7a004c459851102aa) (ReplayFast.packedGroup 3 0x822d002d000600985b70012001c03c83250006000400282130a9100160278209000900060008a82800f000452e4005800229fa001ca310003002c0d98079001a00240008bfd0006004c56240038426001422b85390b12000c00980108007001422b85390b122504109800300261522001c00508ae14d42f080190a6213a400780030026001a001c3a500f2093c00a8b090456000a00cc01314c1005e0d9800a800708b4001400d80260c92005c0170119000e0058003009214a4006400980260844295801900122ff42db8a3f005a01d410a8548803308445188a810a56)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15391 : (runProg 6 (evenMask 217) (s15391,get4 s15391 0) p15391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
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
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s15391 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5260 u20 20) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1259 u26 26),(R Z6571 u99 99),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u127 Z2837 127),Z3864⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5622 u38 38) u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1786 u36 36),(R (R Z7203 u82 82) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z3094 u44 44),(R (R (R Z4518 u38 38) u96 96) u102 102)⟩,⟨⟨(R u79 Z543 79),(R Z5859 u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u108 Z2269 108),Z3359,(R Z4837 u126 126)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6182 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u113 Z2526 113),Z3632,(R (R (R Z5003 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5297 u20 20) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1366,(R Z6706 u116 116),Z1366,Z1366⟩,(R (R Z2907 u88 88) u116 116),(R (R Z4014 u38 38) u102 102)⟩,⟨⟨Z349,(R Z5703 u93 93),Z349,Z349⟩,⟨(R Z2029 u99 99),(R (R Z7259 u82 82) u99 99),(R Z2029 u99 99),(R Z2029 u99 99)⟩,Z3198,(R (R Z4613 u38 38) u102 102)⟩,⟨⟨Z618,(R Z6015 u68 68),Z618,Z618⟩,Z2331,Z3452,(R (R Z4872 u38 38) u102 102)⟩,⟨⟨Z960,(R Z6254 u98 98),Z960,Z960⟩,(R u49 Z2546 49),Z3686,(R (R Z5060 u20 20) u78 78)⟩⟩,⟨⟨⟨Z88,(R Z5457 u96 96),Z88,Z88⟩,⟨(R u90 Z1435 90),(R (R Z6802 u68 68) u88 88),(R u90 Z1435 90),(R u90 Z1435 90)⟩,Z2961,Z4116⟩,⟨⟨(R u1 Z415 1),(R Z5740 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z2115,(R (R (R Z7522 u88 88) u98 98) u99 99),Z2115,Z2115⟩,(R u127 Z3257 127),(R Z4750 u126 126)⟩,⟨⟨(R u15 Z732 15),Z6070,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2364,Z3505,(R Z4903 u126 126)⟩,⟨⟨(R Z1075 u93 93),(R Z6379 u88 88),(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R (R Z2645 u99 99) u116 116),Z3760,(R (R Z5144 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5505 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1628 u30 30),(R (R Z7085 u88 88) u98 98),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R u63 Z3031 63),(R Z4328 u96 96)⟩,⟨⟨(R Z483 u26 26),(R (R Z5803 u38 38) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z2155,(R Z7758 u98 98),Z2155,Z2155⟩,(R u127 Z3295 127),(R (R Z4783 u20 20) u126 126)⟩,⟨⟨(R u15 Z761 15),(R Z6135 u99 99),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u127 (R u79 Z2447 79) 127),Z3575,(R Z4954 u93 93)⟩,⟨⟨(R Z1176 u88 88),Z6486,(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2753,Z3813,(R (R Z5211 u20 20) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5265 u20 20) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z6591 u99 99) u116 116),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,(R u127 Z2850 127),Z3874⟩,⟨⟨(R u15 Z308 15),Z5647,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1891,(R (R Z7209 u82 82) u88 88),Z1891,Z1891⟩,(R u63 Z3125 63),(R Z4545 u96 96)⟩,⟨⟨(R u79 Z556 79),(R Z5872 u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u108 (R u100 Z2276 100) 108),Z3380,(R Z4846 u93 93)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z6198 u82 82) u99 99),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,(R u113 Z2530 113),Z3639,(R (R Z5021 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5310 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1392,(R (R Z6731 u68 68) u82 82),Z1392,Z1392⟩,(R u49 Z2921 49),(R Z4054 u20 20)⟩,⟨⟨Z365,(R (R (R Z5718 u38 38) u96 96) u102 102),Z365,Z365⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z7269 u82 82) u116 116),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u63 Z3234 63),Z4704⟩,⟨⟨(R u15 Z630 15),(R Z6026 u68 68),(R u15 Z630 15),(R u15 Z630 15)⟩,Z2343,Z3460,Z4879⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z6302,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,(R u49 Z2550 49),Z3703,(R (R Z5070 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5463 u96 96) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1469 u30 30),(R (R Z6846 u68 68) u98 98),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2977,(R (R (R Z4154 u38 38) u78 78) u102 102)⟩,⟨⟨(R u65 Z437 65),(R Z5748 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z2130,(R (R Z7530 u88 88) u98 98),Z2130,Z2130⟩,(R u127 Z3263 127),(R Z4761 u78 78)⟩,⟨⟨(R u79 Z744 79),(R Z6091 u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,(R (R Z2395 u102 102) u126 126),Z3524,(R (R (R Z4912 u38 38) u78 78) u102 102)⟩,⟨⟨(R u94 (R u86 Z1122 86) 94),(R Z6398 u88 88),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,(R u49 Z2701 49),Z3764,(R (R (R Z5157 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5587 u93 93) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1659,(R Z7094 u88 88),Z1659,Z1659⟩,(R u127 Z3045 127),Z4361⟩,⟨⟨(R u90 Z499 90),(R (R Z5812 u38 38) u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u108 Z2166 108),(R (R Z7766 u98 98) u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3318,Z4806⟩,⟨⟨(R u15 Z765 15),Z6147,(R u15 Z765 15),(R u15 Z765 15)⟩,(R (R Z2479 u40 40) u44 44),Z3591,Z4962⟩,⟨⟨Z1181,(R Z6538 u98 98),Z1181,Z1181⟩,(R u86 Z2783 86),Z3826,(R (R Z5221 u20 20) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5278 u20 20) u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6659,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,Z2860,Z3880⟩,⟨⟨(R u15 Z320 15),(R (R Z5658 u93 93) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1897,(R (R Z7214 u82 82) u88 88),Z1897,Z1897⟩,(R u63 Z3137 63),(R (R Z4592 u38 38) u102 102)⟩,⟨⟨Z579,(R Z5954 u68 68),Z579,Z579⟩,(R u108 (R u100 Z2283 100) 108),Z3412,(R Z4852 u96 96)⟩,⟨⟨(R Z940 u20 20),(R Z6218 u82 82),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u113 Z2537 113),Z3645,(R (R Z5026 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5439,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1401,(R (R (R Z6750 u68 68) u82 82) u88 88),Z1401,Z1401⟩,(R u49 Z2932 49),(R Z4077 u96 96)⟩,⟨⟨(R Z378 u40 40),(R (R (R Z5723 u38 38) u96 96) u102 102),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z2083,(R Z7289 u82 82),Z2083,Z2083⟩,(R u63 Z3247 63),Z4738⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z6035 u82 82),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,Z2348,Z3488,Z4887⟩,⟨⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z6342,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,Z2594,Z3733,(R Z5098 u78 78)⟩⟩,⟨⟨⟨Z146,(R (R Z5479 u38 38) u102 102),Z146,Z146⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6884 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u90 Z3001 90),(R (R (R Z4218 u20 20) u38 38) u102 102)⟩,⟨⟨(R u65 Z447 65),(R (R Z5752 u96 96) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z2141,(R Z7563 u88 88),Z2141,Z2141⟩,(R u63 Z3267 63),(R Z4769 u20 20)⟩,⟨⟨(R u79 Z749 79),(R Z6102 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,(R (R (R Z2400 u78 78) u102 102) u126 126),Z3546,(R Z4924 u20 20)⟩,⟨⟨Z1132,(R Z6414 u99 99),Z1132,Z1132⟩,(R u113 Z2727 113),Z3774,(R (R (R Z5161 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7136 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3057 127),(R Z4428 u96 96)⟩,⟨⟨Z512,(R (R (R Z5816 u38 38) u102 102) u126 126),Z512,Z512⟩,⟨(R Z2187 u98 98),(R Z7849 u116 116),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3324,Z4811⟩,⟨⟨(R u79 Z789 79),(R Z6159 u116 116),(R u79 Z789 79),(R u79 Z789 79)⟩,(R u49 Z2509 49),Z3613,(R Z4980 u96 96)⟩,⟨⟨Z1202,(R Z6554 u98 98),Z1202,Z1202⟩,(R u63 Z2814 63),Z3832,(R Z5245 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5283 u20 20) u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1341,Z6667,Z1341,Z1341⟩,(R Z2883 u40 40),Z3886⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5662 u93 93) u96 96) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1977,(R (R Z7251 u82 82) u98 98),Z1977,Z1977⟩,(R (R Z3175 u93 93) u126 126),(R (R Z4600 u38 38) u102 102)⟩,⟨⟨(R Z590 u44 44),(R (R Z5963 u68 68) u82 82),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u108 Z2291 108),Z3434,(R Z4857 u96 96)⟩,⟨⟨Z950,(R (R Z6223 u82 82) u116 116),Z950,Z950⟩,(R u49 Z2542 49),Z3665,Z5051⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5450 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1424 90),(R (R Z6762 u68 68) u82 82),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u113 Z2947 113),(R (R Z4086 u38 38) u102 102)⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z5735 u96 96),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z2105,(R (R Z7502 u88 88) u98 98),Z2105,Z2105⟩,(R u127 Z3252 127),Z4743⟩,⟨⟨(R Z694 u30 30),Z6054,(R Z694 u30 30),(R Z694 u30 30)⟩,Z2355,Z3495,Z4899⟩,⟨⟨(R Z1046 u22 22),(R Z6355 u88 88),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u49 Z2606 49),Z3746,(R (R (R Z5118 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨Z194,Z5491,Z194,Z194⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6997 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z3012 u126 126),(R Z4234 u20 20)⟩,⟨⟨Z455,(R (R Z5798 u38 38) u102 102),Z455,Z455⟩,⟨Z2145,(R (R Z7739 u98 98) u99 99),Z2145,Z2145⟩,(R u63 Z3271 63),(R Z4777 u20 20)⟩,⟨⟨(R u79 Z754 79),Z6118,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3555,(R Z4934 u20 20)⟩,⟨⟨Z1153,Z6446,Z1153,Z1153⟩,(R u113 Z2739 113),Z3799,(R Z5176 u78 78)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5607 u96 96) u126 126),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7169,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z3071,Z4464⟩,⟨⟨(R u15 Z519 15),Z5848,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z2214 u44 44),Z3328,Z4831⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6170 u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u49 Z2515 49),Z3617,(R Z4998 u93 93)⟩,⟨⟨Z1235,(R (R Z6559 u98 98) u116 116),Z1235,Z1235⟩,(R u63 Z2824 63),Z3854,(R (R Z5251 u20 20) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5261 u20 20) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1260 u26 26),(R Z6578 u99 99),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u127 Z2840 127),Z3866⟩,⟨⟨Z300,(R (R Z5623 u38 38) u102 102),Z300,Z300⟩,⟨(R Z1787 u36 36),(R (R (R Z7205 u82 82) u88 88) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z3096 u44 44),(R (R (R Z4519 u38 38) u96 96) u102 102)⟩,⟨⟨(R u79 Z544 79),Z5869,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u108 (R u100 Z2270 100) 108),Z3372,(R (R Z4838 u93 93) u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6186 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2527 113),Z3633,(R Z5008 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5300 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1367,Z6710,Z1367,Z1367⟩,Z2912,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨Z353,(R Z5705 u93 93),Z353,Z353⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z7261 u82 82) u99 99),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R Z3199 u30 30),(R (R Z4615 u38 38) u102 102)⟩,⟨⟨(R u15 Z619 15),(R (R Z6019 u68 68) u116 116),(R u15 Z619 15),(R u15 Z619 15)⟩,Z2338,Z3454,(R (R Z4873 u38 38) u102 102)⟩,⟨⟨Z964,(R Z6255 u98 98),Z964,Z964⟩,(R u49 Z2547 49),Z3697,(R (R (R Z5062 u20 20) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5458 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1445 u96 96),(R (R Z6805 u68 68) u88 88),(R Z1445 u96 96),(R Z1445 u96 96)⟩,Z2965,(R (R Z4122 u20 20) u78 78)⟩,⟨⟨(R u1 Z424 1),(R (R Z5742 u96 96) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z2116,(R (R Z7527 u88 88) u98 98),Z2116,Z2116⟩,(R u127 Z3259 127),(R (R Z4751 u20 20) u78 78)⟩,⟨⟨(R u15 Z741 15),Z6071,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2367,Z3506,(R Z4906 u78 78)⟩,⟨⟨(R u94 (R u86 Z1110 86) 94),(R Z6387 u88 88),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,(R (R Z2670 u20 20) u36 36),Z3761,(R (R Z5145 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5506,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1629 u30 30),(R Z7091 u88 88),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u63 Z3035 63),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨(R Z484 u26 26),(R (R Z5807 u38 38) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z2156,(R (R Z7763 u98 98) u116 116),Z2156,Z2156⟩,(R u127 Z3298 127),Z4800⟩,⟨⟨(R u15 Z762 15),Z6138,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2454,Z3578,(R Z4955 u96 96)⟩,⟨⟨(R Z1177 u88 88),Z6487,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2764,Z3817,(R (R (R Z5213 u20 20) u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5266 u20 20) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z6594 u99 99),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R u127 Z2852 127),Z3875⟩,⟨⟨(R u15 Z309 15),(R Z5649 u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1892 u38 38),(R (R Z7211 u82 82) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z3126 63),(R Z4547 u96 96)⟩,⟨⟨(R u79 Z557 79),(R Z5887 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u108 (R u100 Z2277 100) 108),Z3395,(R Z4847 u93 93)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z6199 u82 82) u99 99),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,(R u113 Z2531 113),Z3641,(R (R Z5022 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5311 u20 20) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1393,(R (R Z6734 u68 68) u88 88),Z1393,Z1393⟩,(R u49 Z2926 49),Z4061⟩,⟨⟨(R Z375 u40 40),(R (R (R Z5719 u38 38) u96 96) u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z7280 u82 82) u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u63 Z3237 63),(R Z4733 u78 78)⟩,⟨⟨(R u15 Z632 15),Z6030,(R u15 Z632 15),(R u15 Z632 15)⟩,Z2344,Z3463,Z4881⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z6310 u98 98),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,(R u49 Z2551 49),Z3716,(R (R (R Z5072 u20 20) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5474 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1470 u30 30),(R (R Z6878 u68 68) u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2989 u26 26),(R (R (R Z4156 u38 38) u78 78) u102 102)⟩,⟨⟨(R u65 Z440 65),(R (R Z5749 u96 96) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z2133,(R (R Z7533 u88 88) u99 99),Z2133,Z2133⟩,Z3264,(R Z4764 u78 78)⟩,⟨⟨(R u79 Z745 79),Z6094,(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R Z2396 u78 78) u102 102),Z3525,(R Z4917 u78 78)⟩,⟨⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z6399 u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,(R u49 Z2706 49),Z3765,(R (R (R Z5158 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5589 u38 38) u93 93) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7131 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3049 127),Z4363⟩,⟨⟨(R u90 Z501 90),(R (R (R Z5813 u38 38) u102 102) u126 126),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z2169,(R (R Z7767 u98 98) u116 116),Z2169,Z2169⟩,Z3319,Z4807⟩,⟨⟨(R u15 Z766 15),Z6154,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u108 (R u104 Z2491 104) 108),Z3593,Z4963⟩,⟨⟨Z1190,(R Z6539 u98 98),Z1190,Z1190⟩,(R u86 Z2792 86),Z3829,(R (R Z5236 u20 20) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5279 u20 20) u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z6662 u116 116),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,Z2866,Z3881⟩,⟨⟨(R u79 Z328 79),(R (R Z5659 u93 93) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1919 u102 102),(R (R Z7217 u82 82) u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u63 Z3140 63),(R (R Z4594 u38 38) u102 102)⟩,⟨⟨Z586,(R Z5955 u68 68),Z586,Z586⟩,(R u108 (R u100 Z2285 100) 108),Z3417,(R Z4853 u96 96)⟩,⟨⟨(R Z941 u20 20),(R Z6219 u82 82),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u113 Z2538 113),Z3649,(R (R Z5027 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5440,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1404,(R (R Z6751 u68 68) u82 82),Z1404,Z1404⟩,(R u113 Z2940 113),(R Z4079 u96 96)⟩,⟨⟨(R Z379 u40 40),(R (R (R (R Z5724 u38 38) u96 96) u102 102) u126 126),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z2084,(R (R Z7290 u82 82) u116 116),Z2084,Z2084⟩,(R u127 Z3248 127),(R Z4739 u93 93)⟩,⟨⟨Z676,Z6042,Z676,Z676⟩,Z2351,Z3489,(R Z4888 u126 126)⟩,⟨⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),Z6346,(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,(R u49 Z2595 49),Z3741,(R Z5099 u78 78)⟩⟩,⟨⟨⟨Z152,(R (R (R Z5480 u38 38) u102 102) u126 126),Z152,Z152⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6897,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u90 Z3006 90),(R (R (R Z4220 u20 20) u38 38) u102 102)⟩,⟨⟨(R u65 Z449 65),(R (R Z5789 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z2142,(R (R Z7565 u88 88) u116 116),Z2142,Z2142⟩,(R u63 Z3268 63),(R (R Z4772 u20 20) u93 93)⟩,⟨⟨(R u79 Z750 79),Z6110,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u63 (R u15 Z2411 15) 63),Z3550,(R (R Z4925 u20 20) u93 93)⟩,⟨⟨Z1133,Z6435,Z1133,Z1133⟩,(R u113 Z2732 113),Z3793,(R (R (R Z5162 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨Z247,(R Z5601 u96 96),Z247,Z247⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7159,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3062 127),(R (R Z4434 u38 38) u102 102)⟩,⟨⟨(R u15 Z513 15),Z5824,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z2189,(R Z7850 u116 116),Z2189,Z2189⟩,Z3325,(R Z4812 u126 126)⟩,⟨⟨(R u79 Z793 79),Z6162,(R u79 Z793 79),(R u79 Z793 79)⟩,(R u49 Z2510 49),Z3614,(R (R Z4982 u38 38) u102 102)⟩,⟨⟨(R (R Z1203 u20 20) u22 22),(R Z6555 u98 98),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R u63 Z2815 63),Z3842,(R (R Z5246 u20 20) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5284 u20 20) u38 38) u102 102) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1343,Z6670,Z1343,Z1343⟩,(R Z2884 u40 40),(R Z3902 u78 78)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5673 u38 38) u93 93) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z2001 u40 40),(R (R (R Z7254 u82 82) u98 98) u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3182,(R (R Z4602 u38 38) u102 102)⟩,⟨⟨(R u108 Z595 108),(R (R Z5975 u68 68) u88 88),(R u108 Z595 108),(R u108 Z595 108)⟩,Z2295,Z3437,(R (R Z4858 u96 96) u126 126)⟩,⟨⟨Z951,(R Z6226 u82 82),Z951,Z951⟩,(R u49 Z2543 49),Z3668,(R Z5053 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5451 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1428,(R (R Z6763 u68 68) u82 82),Z1428,Z1428⟩,(R u113 Z2952 113),(R (R Z4087 u38 38) u102 102)⟩,⟨⟨Z406,(R Z5736 u96 96),Z406,Z406⟩,⟨Z2108,(R (R Z7503 u88 88) u99 99),Z2108,Z2108⟩,(R u127 Z3253 127),Z4747⟩,⟨⟨(R Z695 u30 30),(R Z6062 u98 98),(R Z695 u30 30),(R Z695 u30 30)⟩,Z2358,Z3496,(R Z4900 u126 126)⟩,⟨⟨(R Z1048 u22 22),(R (R Z6362 u88 88) u98 98),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u49 Z2610 49),Z3756,(R (R (R Z5127 u78 78) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5496,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7033,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z3018,(R (R Z4250 u20 20) u126 126)⟩,⟨⟨Z459,(R (R Z5799 u38 38) u102 102),Z459,Z459⟩,⟨Z2146,(R (R Z7745 u98 98) u116 116),Z2146,Z2146⟩,(R u63 Z3272 63),(R Z4780 u20 20)⟩,⟨⟨(R u79 Z757 79),Z6122,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u127 (R u79 Z2437 79) 127),Z3560,(R Z4935 u20 20)⟩,⟨⟨Z1154,(R Z6454 u98 98),Z1154,Z1154⟩,(R u113 Z2743 113),Z3800,(R Z5190 u78 78)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5618 u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7171 u116 116),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z3073,(R (R (R Z4478 u38 38) u93 93) u102 102)⟩,⟨⟨(R u15 Z525 15),(R Z5849 u126 126),(R u15 Z525 15),(R u15 Z525 15)⟩,(R u108 Z2218 108),Z3351,Z4834⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6174 u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u49 Z2518 49),Z3618,(R Z4999 u93 93)⟩,⟨⟨Z1248,(R Z6562 u98 98),Z1248,Z1248⟩,(R u63 Z2826 63),Z3860,(R (R Z5255 u20 20) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5262 u20 20) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z1264 90),(R Z6579 u99 99),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u127 Z2841 127),Z3868⟩,⟨⟨(R u15 Z302 15),(R (R (R Z5624 u38 38) u102 102) u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1788 u36 36),(R (R (R Z7206 u82 82) u88 88) u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z3119 u116 116),(R (R (R Z4520 u38 38) u96 96) u102 102)⟩,⟨⟨(R u79 Z550 79),(R Z5870 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u108 (R u100 Z2273 100) 108),Z3375,(R (R (R Z4840 u38 38) u93 93) u102 102)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z6194 u82 82) u98 98),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,(R u113 Z2528 113),Z3635,(R Z5009 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5307 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1389,(R Z6713 u68 68),Z1389,Z1389⟩,(R u49 Z2917 49),Z4040⟩,⟨⟨Z356,(R (R Z5707 u93 93) u126 126),Z356,Z356⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z7263 u82 82) u99 99),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R Z3200 u30 30),(R (R Z4616 u38 38) u102 102)⟩,⟨⟨(R u15 Z621 15),(R Z6022 u68 68),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2340,Z3456,(R (R Z4874 u38 38) u102 102)⟩,⟨⟨Z965,(R Z6294 u88 88),Z965,Z965⟩,(R u49 Z2548 49),Z3699,(R (R (R (R Z5064 u20 20) u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5460 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1464,(R (R Z6844 u68 68) u98 98),Z1464,Z1464⟩,Z2966,(R Z4140 u78 78)⟩,⟨⟨(R u1 Z426 1),(R (R Z5746 u96 96) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z2119,(R (R (R Z7528 u88 88) u98 98) u116 116),Z2119,Z2119⟩,(R u127 Z3260 127),(R (R Z4757 u78 78) u96 96)⟩,⟨⟨(R u79 Z742 79),Z6079,(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2369 u38 38),Z3517,(R (R Z4909 u78 78) u93 93)⟩,⟨⟨(R u94 (R u86 Z1111 86) 94),(R (R Z6390 u88 88) u116 116),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,(R (R Z2671 u20 20) u36 36),Z3762,(R (R Z5146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5507 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1630 u30 30),(R (R Z7092 u88 88) u116 116),(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R u63 Z3036 63),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R u90 Z488 90),(R (R (R Z5810 u38 38) u102 102) u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u108 Z2163 108),(R Z7764 u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R (R Z3316 u96 96) u126 126),(R Z4802 u96 96)⟩,⟨⟨(R u15 Z763 15),Z6139,(R u15 Z763 15),(R u15 Z763 15)⟩,(R (R Z2476 u40 40) u44 44),Z3579,(R (R Z4957 u38 38) u102 102)⟩,⟨⟨(R Z1179 u88 88),(R (R Z6534 u98 98) u99 99),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R (R Z2776 u22 22) u38 38),Z3820,(R Z5218 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5267 u20 20) u96 96) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z6595 u99 99),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,Z2855,Z3878⟩,⟨⟨(R u15 Z315 15),(R Z5651 u126 126),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1893 u38 38),(R (R (R Z7212 u82 82) u88 88) u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3127 63),(R Z4548 u96 96)⟩,⟨⟨Z562,(R Z5915 u98 98),Z562,Z562⟩,(R u108 (R u100 Z2279 100) 108),Z3397,(R (R (R Z4850 u38 38) u96 96) u102 102)⟩,⟨⟨Z917,(R Z6202 u82 82),Z917,Z917⟩,(R u113 Z2534 113),Z3642,(R (R Z5023 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5432 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1394,(R (R Z6738 u68 68) u98 98),Z1394,Z1394⟩,(R u49 Z2927 49),Z4063⟩,⟨⟨(R Z376 u40 40),(R (R (R Z5721 u38 38) u96 96) u102 102),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z7287 u82 82) u116 116),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u63 Z3238 63),(R Z4734 u20 20)⟩,⟨⟨(R u15 Z634 15),Z6031,(R u15 Z634 15),(R u15 Z634 15)⟩,Z2345,Z3465,Z4885⟩,⟨⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z6311 u98 98),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,(R u113 Z2572 113),Z3719,(R (R Z5091 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5477 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1471 u30 30),(R Z6879 u68 68),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R Z2990 u26 26),(R Z4168 u78 78)⟩,⟨⟨(R u65 Z441 65),(R Z5750 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z2134,(R (R Z7535 u88 88) u99 99),Z2134,Z2134⟩,(R u63 Z3265 63),(R Z4765 u78 78)⟩,⟨⟨(R u79 Z747 79),Z6095,(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R (R Z2398 u78 78) u102 102) u126 126),Z3536,(R Z4918 u78 78)⟩,⟨⟨Z1129,(R Z6410 u98 98),Z1129,Z1129⟩,(R u49 Z2707 49),Z3767,(R (R (R Z5159 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5594 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7133 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3051 127),(R Z4425 u96 96)⟩,⟨⟨(R u90 Z505 90),(R (R Z5814 u38 38) u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u108 Z2174 108),(R Z7792 u99 99),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3320,Z4809⟩,⟨⟨(R u15 Z767 15),Z6155,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u108 Z2492 108),Z3595,(R Z4965 u126 126)⟩,⟨⟨Z1191,(R Z6546 u98 98),Z1191,Z1191⟩,(R (R Z2800 u102 102) u126 126),Z3830,(R (R (R Z5238 u20 20) u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5281 u20 20) u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z6663 u116 116),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,Z2872,Z3882⟩,⟨⟨(R u79 Z331 79),(R (R Z5660 u93 93) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1920 u102 102),(R (R Z7218 u82 82) u99 99),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3162 127),(R (R Z4596 u38 38) u102 102)⟩,⟨⟨(R Z587 u44 44),(R Z5959 u68 68),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u108 (R u100 Z2286 100) 108),Z3418,(R Z4855 u96 96)⟩,⟨⟨Z948,(R Z6220 u82 82),Z948,Z948⟩,(R u113 Z2540 113),Z3651,(R (R (R Z5028 u38 38) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5442 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1413,(R (R (R Z6754 u68 68) u82 82) u98 98),Z1413,Z1413⟩,(R u113 Z2943 113),(R Z4080 u96 96)⟩,⟨⟨(R u104 Z383 104),(R Z5728 u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z2087,(R (R Z7291 u82 82) u116 116),Z2087,Z2087⟩,(R u127 Z3249 127),(R Z4740 u96 96)⟩,⟨⟨Z689,(R Z6047 u88 88),Z689,Z689⟩,Z2352,Z3491,Z4891⟩,⟨⟨Z1023,(R Z6350 u88 88),Z1023,Z1023⟩,(R u49 Z2597 49),Z3742,(R Z5100 u78 78)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5484,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6913 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u90 Z3007 90),(R Z4226 u20 20)⟩,⟨⟨(R u65 Z450 65),(R (R Z5792 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z2143,(R Z7566 u88 88),Z2143,Z2143⟩,(R u63 Z3269 63),(R (R Z4773 u20 20) u96 96)⟩,⟨⟨(R u79 Z751 79),(R Z6114 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3551,(R (R Z4926 u20 20) u96 96)⟩,⟨⟨Z1136,(R Z6438 u116 116),Z1136,Z1136⟩,(R u113 Z2733 113),Z3794,(R (R (R Z5163 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨Z249,(R Z5604 u96 96),Z249,Z249⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7162,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3063 127),(R (R Z4436 u38 38) u102 102)⟩,⟨⟨(R u15 Z517 15),Z5843,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z2209,Z7851,Z2209,Z2209⟩,Z3326,(R Z4827 u96 96)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z6163,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R u49 Z2511 49),Z3615,(R (R Z4991 u93 93) u96 96)⟩,⟨⟨(R (R Z1204 u20 20) u22 22),(R Z6556 u98 98),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,(R u63 Z2820 63),Z3847,(R (R (R Z5247 u20 20) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5294 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1362,(R Z6691 u116 116),Z1362,Z1362⟩,(R u104 Z2888 104),Z3992⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5676 u38 38) u93 93) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z2002 u40 40),(R (R Z7255 u82 82) u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3188,(R (R Z4604 u38 38) u102 102)⟩,⟨⟨(R u108 Z604 108),(R (R Z5990 u68 68) u98 98),(R u108 Z604 108),(R u108 Z604 108)⟩,Z2318,Z3439,(R (R Z4868 u38 38) u102 102)⟩,⟨⟨Z952,(R Z6227 u82 82),Z952,Z952⟩,(R u49 Z2544 49),Z3670,(R Z5055 u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5452 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1429,(R (R Z6794 u68 68) u88 88),Z1429,Z1429⟩,(R u113 Z2955 113),(R (R Z4088 u38 38) u102 102)⟩,⟨⟨(R u1 Z411 1),(R (R Z5737 u96 96) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z2109,(R (R Z7509 u88 88) u116 116),Z2109,Z2109⟩,(R u127 Z3254 127),Z4748⟩,⟨⟨(R u15 Z728 15),(R Z6063 u98 98),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2360,Z3498,Z4901⟩,⟨⟨(R u86 Z1052 86),(R (R Z6363 u88 88) u98 98),(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R u113 Z2633 113),Z3758,(R (R Z5136 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5503,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1624,(R (R Z7039 u82 82) u88 88),Z1624,Z1624⟩,(R u63 Z3024 63),(R Z4325 u96 96)⟩,⟨⟨Z460,(R (R Z5800 u38 38) u102 102),Z460,Z460⟩,⟨Z2153,(R Z7746 u98 98),Z2153,Z2153⟩,(R u63 Z3273 63),(R Z4781 u20 20)⟩,⟨⟨(R u15 Z759 15),(R Z6130 u98 98),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u127 (R u79 Z2443 79) 127),Z3561,(R (R Z4936 u20 20) u126 126)⟩,⟨⟨Z1155,(R Z6455 u98 98),Z1155,Z1155⟩,(R u113 Z2745 113),Z3810,(R Z5209 u20 20)⟩⟩,⟨⟨⟨(R u86 Z276 86),(R (R Z5619 u38 38) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1736 u36 36),(R (R Z7188 u82 82) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z3086,(R (R (R Z4480 u38 38) u93 93) u102 102)⟩,⟨⟨(R u15 Z531 15),Z5850,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u108 Z2219 108),Z3352,Z4835⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6178 u82 82) u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u49 Z2524 49),Z3619,(R Z5000 u93 93)⟩,⟨⟨Z1254,(R Z6563 u98 98),Z1254,Z1254⟩,Z2829,Z3861,(R (R (R Z5257 u20 20) u93 93) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5264 u20 20) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1287 u93 93),(R Z6587 u99 99),(R Z1287 u93 93),(R Z1287 u93 93)⟩,(R u127 Z2847 127),Z3873⟩,⟨⟨(R u15 Z305 15),Z5635,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1789 u36 36),(R (R Z7207 u82 82) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3124,(R Z4544 u96 96)⟩,⟨⟨(R u79 Z555 79),(R Z5871 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u108 Z2275 108),Z3378,(R Z4845 u93 93)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z6195 u82 82) u98 98),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,(R u113 Z2529 113),Z3637,(R (R Z5011 u96 96) u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z5309 u20 20) u126 126),Z35,Z35⟩,⟨Z1390,(R (R Z6714 u68 68) u82 82),Z1390,Z1390⟩,(R u49 Z2920 49),(R Z4052 u78 78)⟩,⟨⟨Z359,(R (R (R Z5717 u38 38) u96 96) u102 102),Z359,Z359⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z7264 u82 82) u99 99),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,(R Z3201 u30 30),(R (R (R Z4620 u38 38) u102 102) u126 126)⟩,⟨⟨(R u15 Z622 15),(R Z6023 u68 68),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2342,Z3458,(R (R (R Z4875 u38 38) u102 102) u126 126)⟩,⟨⟨Z969,Z6298,Z969,Z969⟩,(R u49 Z2549 49),Z3701,(R (R Z5066 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5462 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1468 u30 30),(R (R (R Z6845 u68 68) u98 98) u116 116),(R Z1468 u30 30),(R Z1468 u30 30)⟩,Z2976,(R (R Z4144 u78 78) u93 93)⟩,⟨⟨(R u65 Z434 65),(R Z5747 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z2125,(R (R Z7529 u88 88) u98 98),Z2125,Z2125⟩,(R u127 Z3261 127),(R (R (R Z4759 u38 38) u78 78) u102 102)⟩,⟨⟨(R u79 Z743 79),Z6087,(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2370 u38 38),Z3519,(R (R Z4910 u78 78) u96 96)⟩,⟨⟨(R u86 Z1112 86),(R (R Z6391 u88 88) u116 116),(R u86 Z1112 86),(R u86 Z1112 86)⟩,Z2700,Z3763,(R (R (R Z5147 u78 78) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5508 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1631,(R Z7093 u88 88),Z1631,Z1631⟩,(R u63 Z3037 63),Z4360⟩,⟨⟨(R u90 Z495 90),(R (R Z5811 u38 38) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u108 Z2165 108),(R Z7765 u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3317,(R (R Z4804 u38 38) u102 102)⟩,⟨⟨(R u15 Z764 15),Z6146,(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2477 u44 44),Z3589,Z4959⟩,⟨⟨(R Z1180 u88 88),(R (R Z6535 u98 98) u99 99),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R (R Z2778 u22 22) u38 38),Z3823,(R Z5219 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5277 u20 20) u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1324 90),Z6622,(R u90 Z1324 90),(R u90 Z1324 90)⟩,Z2859,Z3879⟩,⟨⟨(R u15 Z318 15),(R (R (R (R Z5654 u38 38) u93 93) u96 96) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1896 u38 38),(R (R Z7213 u82 82) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3128 63),(R (R Z4590 u38 38) u102 102)⟩,⟨⟨Z565,(R Z5943 u116 116),Z565,Z565⟩,(R u108 (R u100 Z2282 100) 108),Z3399,(R Z4851 u96 96)⟩,⟨⟨(R Z939 u20 20),(R Z6210 u82 82),(R Z939 u20 20),(R Z939 u20 20)⟩,(R u113 Z2536 113),Z3644,(R (R Z5025 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5436,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1400,(R Z6744 u68 68),Z1400,Z1400⟩,(R u49 Z2930 49),Z4072⟩,⟨⟨(R Z377 u40 40),(R (R (R Z5722 u38 38) u96 96) u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z7288 u82 82),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u63 Z3241 63),Z4736⟩,⟨⟨(R u79 Z657 79),(R Z6034 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2347,Z3467,Z4886⟩,⟨⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R Z6338 u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,(R (R (R Z2593 u82 82) u98 98) u116 116),Z3722,(R (R (R Z5093 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5478 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1553,(R Z6880 u68 68),Z1553,Z1553⟩,(R u90 Z2995 90),(R Z4184 u78 78)⟩,⟨⟨(R u65 Z446 65),(R (R Z5751 u96 96) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z2136,(R (R Z7561 u88 88) u116 116),Z2136,Z2136⟩,(R u63 Z3266 63),(R Z4766 u78 78)⟩,⟨⟨(R u79 Z748 79),Z6098,(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R (R Z2399 u78 78) u102 102) u126 126),Z3545,(R Z4922 u20 20)⟩,⟨⟨Z1130,(R Z6411 u98 98),Z1130,Z1130⟩,(R u49 Z2719 49),Z3773,(R (R (R Z5160 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5596 u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7134 u98 98) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3056 127),(R Z4427 u96 96)⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5815 u38 38) u102 102) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u108 Z2175 108),Z7839,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3321,Z4810⟩,⟨⟨(R u15 Z768 15),(R Z6158 u116 116),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u108 (R u104 Z2498 104) 108),Z3596,(R Z4979 u93 93)⟩,⟨⟨Z1192,(R Z6547 u98 98),Z1192,Z1192⟩,Z2806,Z3831,(R Z5244 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5282 u20 20) u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6666,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,(R Z2880 u40 40),Z3885⟩,⟨⟨(R u79 Z334 79),(R (R Z5661 u93 93) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z7248 u82 82) u98 98) u99 99),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3164 127),(R (R Z4598 u38 38) u102 102)⟩,⟨⟨(R Z588 u44 44),(R (R Z5962 u68 68) u82 82),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u108 (R u100 Z2288 100) 108),Z3420,(R Z4856 u96 96)⟩,⟨⟨Z949,(R (R Z6222 u82 82) u116 116),Z949,Z949⟩,Z2541,Z3661,(R Z5035 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5443 u93 93) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1422 90),(R (R Z6760 u68 68) u82 82),(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R u113 Z2946 113),(R (R Z4085 u38 38) u102 102)⟩,⟨⟨(R u104 Z394 104),(R (R Z5731 u96 96) u126 126),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z2104,(R (R Z7491 u88 88) u98 98),Z2104,Z2104⟩,(R u127 Z3250 127),(R (R Z4742 u38 38) u102 102)⟩,⟨⟨(R Z692 u30 30),Z6050,(R Z692 u30 30),(R Z692 u30 30)⟩,Z2354,Z3493,Z4898⟩,⟨⟨(R Z1045 u22 22),(R Z6354 u88 88),(R Z1045 u22 22),(R Z1045 u22 22)⟩,(R u49 Z2598 49),Z3745,(R (R Z5116 u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5490,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6947 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u90 Z3011 90),(R Z4230 u20 20)⟩,⟨⟨(R u65 Z452 65),(R (R Z5796 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z2144,(R (R (R Z7738 u98 98) u99 99) u116 116),Z2144,Z2144⟩,(R u63 Z3270 63),(R (R (R Z4775 u20 20) u38 38) u102 102)⟩,⟨⟨(R u79 Z752 79),(R Z6115 u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3553,(R (R (R Z4928 u20 20) u38 38) u102 102)⟩,⟨⟨Z1148,Z6442,Z1148,Z1148⟩,(R u113 Z2738 113),Z3795,(R (R (R (R Z5164 u38 38) u78 78) u102 102) u126 126)⟩⟩,⟨⟨⟨Z258,(R Z5605 u96 96),Z258,Z258⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7167 u116 116),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z3068,Z4448⟩,⟨⟨(R u15 Z518 15),Z5847,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z2212 u44 44),Z3327,(R (R Z4829 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6166,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u49 Z2514 49),Z3616,(R (R (R Z4993 u38 38) u93 93) u102 102)⟩,⟨⟨(R (R Z1208 u20 20) u22 22),(R (R Z6558 u98 98) u116 116),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,(R u63 Z2821 63),Z3848,(R (R (R (R Z5249 u20 20) u38 38) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5295 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1364,(R Z6703 u116 116),Z1364,Z1364⟩,(R u104 Z2899 104),(R Z4008 u96 96)⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5678 u38 38) u93 93) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u104 Z2007 104),(R (R Z7256 u82 82) u98 98),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3194,(R (R Z4608 u38 38) u102 102)⟩,⟨⟨(R Z612 u68 68),(R (R Z5991 u68 68) u98 98),(R Z612 u68 68),(R Z612 u68 68)⟩,Z2326,Z3451,(R (R Z4869 u38 38) u102 102)⟩,⟨⟨Z953,(R Z6230 u82 82),Z953,Z953⟩,(R u49 Z2545 49),Z3680,(R (R Z5058 u20 20) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z5455 u38 38) u96 96) u102 102),(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨(R u90 Z1434 90),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u90 Z1434 90),(R u90 Z1434 90)⟩,(R u113 Z2958 113),Z4104⟩,⟨⟨(R u1 Z414 1),(R Z5739 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z2110,(R Z7510 u88 88),Z2110,Z2110⟩,(R u127 Z3256 127),Z4749⟩,⟨⟨(R u15 Z731 15),(R Z6067 u99 99),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2361,Z3500,(R Z4902 u126 126)⟩,⟨⟨(R u86 Z1053 86),(R (R Z6367 u88 88) u99 99),(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u113 Z2635 113),Z3759,(R (R (R (R Z5139 u38 38) u78 78) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5504,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1627 u30 30),(R (R Z7043 u82 82) u98 98),(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u63 Z3025 63),(R Z4327 u96 96)⟩,⟨⟨Z472,(R (R (R Z5801 u38 38) u102 102) u126 126),Z472,Z472⟩,⟨Z2154,(R Z7755 u98 98),Z2154,Z2154⟩,(R u63 Z3274 63),(R Z4782 u20 20)⟩,⟨⟨(R u15 Z760 15),(R Z6131 u98 98),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u127 (R u79 Z2446 79) 127),Z3572,Z4953⟩,⟨⟨Z1168,(R Z6482 u116 116),Z1168,Z1168⟩,Z2750,Z3811,(R (R Z5210 u20 20) u93 93)⟩⟩,⟨⟨⟨(R u86 Z285 86),(R (R Z5621 u38 38) u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1737 u38 38),(R (R Z7202 u82 82) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z3092 u44 44),(R (R (R Z4517 u38 38) u96 96) u102 102)⟩,⟨⟨(R u79 Z539 79),(R Z5852 u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z2241 u99 99),Z3357,Z4836⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6179 u82 82) u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u113 Z2525 113),Z3620,(R (R Z5001 u93 93) u126 126)⟩,⟨⟨(R Z1256 u26 26),(R Z6566 u98 98),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u127 Z2834 127),Z3863,(R (R (R (R Z5259 u20 20) u38 38) u96 96) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15391 ok15391)
