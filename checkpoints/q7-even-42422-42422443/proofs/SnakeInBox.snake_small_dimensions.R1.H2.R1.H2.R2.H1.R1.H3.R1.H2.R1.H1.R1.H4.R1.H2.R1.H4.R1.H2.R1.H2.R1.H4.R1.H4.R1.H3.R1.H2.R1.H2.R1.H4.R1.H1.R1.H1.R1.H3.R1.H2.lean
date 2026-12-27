import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s38345 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1056879) (lf 6051198663690790535176) (lf 57349)) (node (lf 86441664369572614215221262) (lf 774704900767768604) (lf 13288128572) (lf 86441664369572614215221262)) (node (lf 516155) (lf 954865381221548056) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 9298239979323086733370) (lf 1876163) (lf 1876163))) (node (node (lf 9740061028098951421958) (lf 3490065) (lf 97865930522636) (lf 9740061028098951421958)) (node (lf 127005875314855) (lf 927841589735833654) (lf 111056043720764) (lf 127005875314855)) (node (lf 120410416439435) (lf 7822257242551085383708) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638241449) (lf 122604673859592) (lf 15638241449) (lf 15638241449))) (node (node (lf 11745222791) (lf 3547567) (lf 8560199058696801173524) (lf 11745222791)) (node (lf 24741897609229) (lf 1135030264486920288) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158341) (lf 7822347321140702724136) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856946257) (lf 891817740586237988) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159239) (lf 3195253) (lf 11140726822) (lf 12282159239)) (node (lf 134152768077972) (lf 8855301925681393827856) (lf 134152768077972) (lf 134152768077972)) (node (lf 9224371956933029675162) (lf 7896026214343152943150) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023655) (lf 860288695843356722) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1335431) (lf 2056415) (lf 91268592222216) (lf 1335431)) (node (lf 2214830105) (lf 774711505823563816) (lf 13288210502) (lf 2214830105)) (node (lf 1153027620231119008) (lf 1080980466318344216) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258181) (lf 8265123235300205346880) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3522845) (lf 891789696731414540) (lf 13624254603)) (node (lf 57727112241161) (lf 1135009371618508858) (lf 7748542346939895201862) (lf 57727112241161)) (node (lf 44535523139599) (lf 8265096193911231774748) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943787) (lf 1004403881369075724) (lf 16040943787) (lf 16040943787))) (node (node (lf 720655664502898824) (lf 3359055) (lf 765702101975515172) (lf 720655664502898824)) (node (lf 129753983303844) (lf 6198808649475800924176) (lf 129753983303844) (lf 129753983303844)) (node (lf 134705007206549) (lf 8855419032465845207080) (lf 134705007206549) (lf 134705007206549)) (node (lf 140753663525096) (lf 1004400584578973734) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3959644179) (lf 3383707) (lf 1062940778772791334) (lf 3959644179)) (node (lf 135802102669479) (lf 9298239956233342550032) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890978005) (lf 8855364992568851546158) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153056760913526968) (lf 945857083193573432) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 2483200005) (lf 17249050865) (lf 134149546344456) (lf 2483200005)) (node (lf 1008911880453062800) (lf 837764099630121004) (lf 129757136912476) (lf 1008911880453062800)) (node (lf 1630279) (lf 7084306414808068325404) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 9298239990318203011150) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 3457321) (lf 97866467393556) (lf 95117487743115)) (node (lf 128105521160329) (lf 981897979403911246) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843434513) (lf 7895981175048344272936) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484331) (lf 828743701672427540) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161191059) (lf 3539291) (lf 828752495953510436) (lf 14161191059)) (node (lf 1071961176664260774) (lf 7822176171160722800656) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038389123694614) (lf 9297978762848117375020) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315699) (lf 1099000916034355242) (lf 16846315699) (lf 16846315699))) (node (node (lf 51129237069837) (lf 837759150552727568) (lf 129753781469226) (lf 51129237069837)) (node (lf 106115288719529) (lf 864783491727163416) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353181) (lf 8264979114614571089974) (lf 16980353181) (lf 16980353181)) (node (lf 16846315707) (lf 14965932100) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 6789068428839538032652) (lf 10134560903)) (node (lf 10773348923200854310916) (lf 864786790463569966) (lf 945857082321043512) (lf 10773348923200854310916)) (node (lf 15570878600) (lf 8855211860285916020764) (lf 15570878600) (lf 15570878600)) (node (lf 1908841) (lf 9298239994716249522262) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3424567) (lf 7748461254658811691028) (lf 1171471)) (node (lf 102816082665643) (lf 1135023667417153620) (lf 102816082665643) (lf 102816082665643)) (node (lf 133604958691475) (lf 7822239234749645635624) (lf 133604958691475) (lf 133604958691475)) (node (lf 7584210991) (lf 1099000914557960212) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108525670547) (lf 3309929) (lf 7748524313849688014884) (lf 117108525670547)) (node (lf 102816619585683) (lf 7822203192758487072784) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 9298086849239174463532) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980549861) (lf 1564752) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506840682645) (lf 102265520603160) (lf 11946033202) (lf 121506840682645)) (node (lf 855786745484361882) (lf 1080958476085461016) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709958095008) (lf 9298167919530025418806) (lf 123709958095008) (lf 123709958095008)) (node (lf 114852675792889672121417788) (lf 1099000917913403462) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 548869) (lf 1007711) (lf 666607516205088776) (lf 548869)) (node (lf 1564833) (lf 819744752848519196) (lf 14764703804) (lf 1564833)) (node (lf 1564859) (lf 954868679756480536) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 8265069192104676802624) (lf 1892547) (lf 1892547))) (node (node (lf 9731907717) (lf 3195157) (lf 111060070252556) (lf 9731907717)) (node (lf 127005875298439) (lf 1008906383028650038) (lf 129749620490300) (lf 127005875298439)) (node (lf 14832722061) (lf 7600923335263932383260) (lf 14832722061) (lf 14832722061)) (node (lf 1908905) (lf 105012487913480) (lf 1908905) (lf 1908905))) (node (node (lf 1187857) (lf 3260741) (lf 8560280123490093989908) (lf 1187857)) (node (lf 59926403964941) (lf 774698303697911824) (lf 59926403964941) (lf 59926403964941)) (node (lf 7852499029) (lf 8855364989270316662824) (lf 7852499029) (lf 7852499029)) (node (lf 111225898279995991999184976) (lf 122606553006116) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1677910025) (lf 3342709) (lf 134151559610406) (lf 1677910025)) (node (lf 1499191) (lf 8855364976076177129488) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 7822257252446690033710) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577880247) (lf 1004418177570586674) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597579) (lf 2023615) (lf 8707610875103090622472) (lf 1597579)) (node (lf 2214797329) (lf 864783498371137576) (lf 127556905664586) (lf 2214797329)) (node (lf 565315) (lf 1080981565829988376) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 9298239982621621616704) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3490079) (lf 90169885884436) (lf 7453250302387237781643)) (node (lf 57728185999369) (lf 954870336271843392) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 8265105201110486532124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 1062954524816015372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87970662154376) (lf 3244369) (lf 11006345252) (lf 87970662154376)) (node (lf 129753983254668) (lf 7084252365015470014480) (lf 129753983254668) (lf 129753983254668)) (node (lf 134154714497172) (lf 9298239969427482083368) (lf 134154714497172) (lf 134154714497172)) (node (lf 7852679219) (lf 1004413778718703654) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537361547) (lf 92369916026920) (lf 8707773021182350671910) (lf 10537361547)) (node (lf 9076653869361651826838) (lf 837755296490422296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 8265096203806836424750) (lf 14832853205) (lf 14832853205)) (node (lf 140753864818872) (lf 1099000916973879352) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 10000343173) (lf 2105569) (lf 7748461248061741924360) (lf 10000343173)) (node (lf 417827) (lf 954870334929666092) (lf 134156257230956) (lf 417827)) (node (lf 12027736550504384708614) (lf 8043537106642709839900) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 9298122900026426048596) (lf 7986798663) (lf 7986798663))) (node (node (lf 11610988683) (lf 3309867) (lf 111060607123476) (lf 11610988683)) (node (lf 8560118005452542083208) (lf 1135020366734786638) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1513271053890756624) (lf 9297933724652820332584) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980517101) (lf 81370236354580) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161240211) (lf 3375457) (lf 8707691955289546227748) (lf 14161240211)) (node (lf 1466419) (lf 8855193839290336739344) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 8264979109117012951084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329300565) (lf 14966784056) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 51131384569877) (lf 954870333050617872) (lf 828755793951522858) (lf 51131384569877)) (node (lf 1581241) (lf 981877083783626776) (lf 1581241) (lf 1581241)) (node (lf 778331) (lf 7896071254737473241142) (lf 778331) (lf 778331)) (node (lf 9298289549712696230074) (lf 122609640030276) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 6789140486433576091660) (lf 13355835527)) (node (lf 11611185285) (lf 954858784151855150) (lf 8707809059874974351416) (lf 11611185285)) (node (lf 1663051) (lf 7084333436405832597532) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 105013293342740) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5301739535) (lf 3359035) (lf 81368424349716) (lf 5301739535)) (node (lf 129205167038635) (lf 1080981569252753494) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929206034056162730178) (lf 7084387486198430908456) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194347) (lf 1004396186398179364) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295474325) (lf 3244397) (lf 8707854084876131860516) (lf 14295474325)) (node (lf 12416606373) (lf 8855220860888101011472) (lf 12416606373) (lf 12416606373)) (node (lf 50033349713947) (lf 8855392013067104190508) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007269) (lf 14966997074) (lf 2007269) (lf 2007269))) (node (node (lf 8117288054694580748428) (lf 116561319460888) (lf 134152364916786) (lf 8117288054694580748428)) (node (lf 9224227823600260169882) (lf 864786790262095896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 8855301948771138011194) (lf 876645) (lf 876645)) (node (lf 139105067180253) (lf 122609640030288) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457138689183988937637950) (lf 8707529810309797806088) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 927831143905607708) (lf 13288128580) (lf 1564827)) (node (lf 35738222010401) (lf 1080969471201902616) (lf 35738222010401) (lf 35738222010401)) (node (lf 1925283) (lf 8043735284817523802176) (lf 1925283) (lf 1925283))) (node (node (lf 1138699) (lf 3375385) (lf 129751768203276) (lf 1138699)) (node (lf 8486322021408760414342) (lf 878307492936286266) (lf 945864778902454340) (lf 8486322021408760414342)) (node (lf 14765605004) (lf 8855301932278463594524) (lf 14765605004) (lf 14765605004)) (node (lf 7449960523) (lf 860277698176778252) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361882121) (lf 3211591) (lf 747687702660694052) (lf 44531361882121)) (node (lf 59927477723149) (lf 864770297587499024) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852433429) (lf 8265096200508301541416) (lf 7852433429) (lf 7852433429)) (node (lf 13577380161132323209296) (lf 1004423674189283364) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3825410069) (lf 3187075) (lf 828753596270444582) (lf 3825410069)) (node (lf 65424633258023) (lf 8265096187314162008080) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 9297996778346138517550) (lf 51133398294557) (lf 51133398294557)) (node (lf 16577896681) (lf 122607895019576) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1089541) (lf 2105473) (lf 101164197019656) (lf 1089541)) (node (lf 6509830161) (lf 963877533915988008) (lf 15570108496) (lf 6509830161)) (node (lf 1630403) (lf 1135026961187029016) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 8855392031758801862734) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957921293) (lf 3227941) (lf 8117306064141126238228) (lf 24740957921293)) (node (lf 92919941079177) (lf 981891934036115520) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532684431) (lf 8855446047466539712540) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722662957) (lf 738671709124853780) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 3422724115) (lf 3424599) (lf 11006509092) (lf 3422724115)) (node (lf 11142112669538808283150) (lf 8855139796094808195088) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839151175) (lf 7822203208151649861676) (lf 5839151175) (lf 5839151175)) (node (lf 7718199347) (lf 12819185706) (lf 7718199347) (lf 7718199347))) (node (node (lf 14698111123) (lf 79167186206736) (lf 97867943788586) (lf 14698111123)) (node (lf 35737953558553) (lf 981870486713761816) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853149) (lf 8855401021365870575662) (lf 14832853149) (lf 14832853149)) (node (lf 8389615675) (lf 108856349286460) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074183301) (lf 17248821441) (lf 990866690986704904) (lf 11074183301)) (node (lf 1466531) (lf 1008900885470511148) (lf 891810587452342322) (lf 1466531)) (node (lf 15503909063) (lf 6420241642551826022428) (lf 15503909063) (lf 15503909063)) (node (lf 16577798375) (lf 8855446078252865290324) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 3457325) (lf 129752305074196) (lf 95118293082253)) (node (lf 32438747504683) (lf 1008922871206674467) (lf 32438747504683) (lf 32438747504683)) (node (lf 63227757748243) (lf 7895990182247599030312) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104127590573) (lf 909808494965243924) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15944596496403) (lf 3514795) (lf 945846087204700196) (lf 15944596496403)) (node (lf 11289920813158002606098) (lf 7084324422609508073488) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510272597) (lf 7822284272944942678060) (lf 6510272597) (lf 6510272597)) (node (lf 1675403390463279188) (lf 1826876) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 85837127663781805736280084) (lf 89620666875928) (lf 9002839863767970807850) (lf 85837127663781805736280084)) (node (lf 33539064487979) (lf 783720896249823256) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 8265069186607118663734) (lf 1827035) (lf 1827035)) (node (lf 68727732019261) (lf 129749620613188) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 7305658333200028598407) (lf 3178765) (lf 91268860657676) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 1008913530592428078) (lf 108856349327420) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 8264925057125391384604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145191) (lf 1004392885984198664) (lf 16175145191) (lf 16175145191))) (node (node (lf 5301723143) (lf 3522875) (lf 891794094777991188) (lf 5301723143)) (node (lf 129205167022219) (lf 1008926174237950042) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929206034056095482002) (lf 9297996775047603634216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040943823) (lf 1004400584444756004) (lf 16040943823) (lf 16040943823))) (node (node (lf 1677910035) (lf 3285391) (lf 765703200144965670) (lf 1677910035)) (node (lf 16443138213) (lf 8855256889685120040976) (lf 16443138213) (lf 16443138213)) (node (lf 121510733439179) (lf 9298122878036193493036) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023543) (lf 15570108511) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489035404) (lf 123158389325848) (lf 111063023042616) (lf 990879889489035404)) (node (lf 33539064438813) (lf 1080959575597105176) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 8265096210403906191418) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 1098993770618060882) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1335429) (lf 2105567) (lf 738665109706276872) (lf 1335429)) (node (lf 1564815) (lf 1008895937198424092) (lf 14764703812) (lf 1564815)) (node (lf 11806492703664705601568) (lf 1008919572671741976) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 8043744292016778559552) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033517067) (lf 3391773) (lf 828739301277106188) (lf 5033517067)) (node (lf 22542605918217) (lf 963877535123947578) (lf 1062964968028782660) (lf 22542605918217)) (node (lf 15839494284) (lf 8265069172313467502620) (lf 15839494284) (lf 15839494284)) (node (lf 16846266603) (lf 12818939916) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389081661512728584) (lf 3162443) (lf 8707610890496253411364) (lf 10035389081661512728584)) (node (lf 130303739125925) (lf 981863889643962384) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 8265105207707556298792) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 1062972118612672548) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 84626873552489231146975240) (lf 3416479) (lf 91264028999718) (lf 84626873552489231146975240)) (node (lf 93696104730989123407757334) (lf 8265123208911926280208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 8855301942174068244526) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248985273) (lf 1004411580903374904) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4630585349) (lf 8657969249) (lf 115457848393736) (lf 4630585349)) (node (lf 15100813469) (lf 1080956280485314600) (lf 127557442535506) (lf 15100813469)) (node (lf 1459212463387459588) (lf 6346436651858344083484) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15906676901) (lf 8265123242996786741326) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887652997286160605194) (lf 3162407) (lf 765693305077186580) (lf 9887652997286160605194)) (node (lf 128104447402121) (lf 1080971125838446656) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071978770998018190) (lf 6715389554328785485864) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13429788191944845590572) (lf 1004396185324437524) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 82814444134824463330082835) (lf 3359067) (lf 129753378816036) (lf 82814444134824463330082835)) (node (lf 96218744414351) (lf 6715371526736136437776) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839052823) (lf 9297942734051098345516) (lf 5839052823) (lf 5839052823)) (node (lf 16443662515) (lf 93464864194602) (lf 16443662515) (lf 16443662515))) (node (node (lf 8043618171440365453450) (lf 756694357259911184) (lf 111062083518506) (lf 8043618171440365453450)) (node (lf 1405158271937216536) (lf 774711497837576216) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 15101304989) (lf 8855446057362144362542) (lf 15101304989) (lf 15101304989)) (node (lf 16980599019) (lf 122609640030268) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 1062924286098538504) (lf 4764803079)) (node (lf 10773096719422698307588) (lf 819750800632234030) (lf 101159633649720) (lf 10773096719422698307588)) (node (lf 8486466157489704943750) (lf 7822194192156302082076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 8855419057754612645974) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246853) (lf 3162419) (lf 801722102901522452) (lf 10537246853)) (node (lf 58827831877675) (lf 1080980466318344227) (lf 58827831877675) (lf 58827831877675)) (node (lf 133605092925651) (lf 9297942731852075089960) (lf 133605092925651) (lf 133605092925651)) (node (lf 1957999) (lf 990873288258060308) (lf 1957999) (lf 1957999))) (node (node (lf 10182981044251920580612) (lf 3309923) (lf 1044925280483311652) (lf 10182981044251920580612)) (node (lf 16308953267) (lf 8855211853688846254096) (lf 16308953267) (lf 16308953267)) (node (lf 189122443133012) (lf 9298023798844391161900) (lf 189122443133012) (lf 189122443133012)) (node (lf 16443662549) (lf 13289119814) (lf 16443662549) (lf 16443662549))) (node (node (lf 86322065875085) (lf 107213926793240) (lf 8707854088174666743850) (lf 86322065875085)) (node (lf 94905178124558541550600218) (lf 927836086473162776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321745) (lf 8265105215404137693238) (lf 6510321745) (lf 6510321745)) (node (lf 68726792364093) (lf 1004413780866187334) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 22541666230281) (lf 3326221) (lf 6789167508031340363788) (lf 22541666230281)) (node (lf 88859811120682653817520134) (lf 1135002774548742190) (lf 108857020432444) (lf 88859811120682653817520134)) (node (lf 15772377291) (lf 7084369465202851627036) (lf 15772377291) (lf 15772377291)) (node (lf 15638257833) (lf 14966390792) (lf 15638257833) (lf 15638257833))) (node (node (lf 11745239183) (lf 3440961) (lf 990873288056537108) (lf 11745239183)) (node (lf 8633913990596238000266) (lf 1135026965952036954) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7852433491) (lf 8043645199630836695080) (lf 7852433491) (lf 7852433491)) (node (lf 16040714415) (lf 122606552842276) (lf 16040714415) (lf 16040714415))) (node (node (lf 3691175955) (lf 3482023) (lf 101166210285606) (lf 3691175955)) (node (lf 16443187349) (lf 7822284257551779889168) (lf 16443187349) (lf 16443187349)) (node (lf 120410684874907) (lf 8855446056262632734764) (lf 120410684874907) (lf 120410684874907)) (node (lf 7986798647) (lf 15839518828) (lf 7986798647) (lf 7986798647))) (node (node (lf 221199) (lf 138551552344088) (lf 127555697705016) (lf 221199)) (node (lf 68723839311917) (lf 963870381587218456) (lf 68723839311917) (lf 68723839311917)) (node (lf 106994141370981130044981282) (lf 8265123232001670463546) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606910172) (lf 6051162634893771505672) (lf 1153060609606910172) (lf 1153060609606910172)))))) (node (node (node (node (node (lf 90117) (lf 1056863) (lf 6272559592575707807752) (lf 90117)) (node (lf 1319067) (lf 774708756574732316) (lf 13556596796) (lf 1319067)) (node (lf 516151) (lf 1008908577555300376) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 7822347334334842257472) (lf 1876131) (lf 1876131))) (node (node (lf 9740061028098951421956) (lf 3522833) (lf 101164465455116) (lf 9740061028098951421956)) (node (lf 100617059360903) (lf 954870335600754742) (lf 945866977925742652) (lf 100617059360903)) (node (lf 129207314768011) (lf 8264979100320919928860) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974505) (lf 891817738707189768) (lf 1974505) (lf 1974505))) (node (node (lf 13892706439) (lf 3178821) (lf 990873288056635412) (lf 13892706439)) (node (lf 59926403964965) (lf 1135039058432458864) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734814781461) (lf 7896134297435675148328) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926084186217) (lf 1004411579561197604) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429642887) (lf 3228021) (lf 120957419880486) (lf 14429642887)) (node (lf 1098979476094877844) (lf 9298023783451228373008) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9224371956933029609626) (lf 8264961095818015064110) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023639) (lf 122607492431922) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597575) (lf 2056383) (lf 747672308961034248) (lf 1597575)) (node (lf 2214830097) (lf 783718705078321192) (lf 115462009143366) (lf 2214830097)) (node (lf 140750441922720) (lf 1135023662652096536) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047258149) (lf 8855419045659984740416) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3359007) (lf 945832893065166860) (lf 11476787339)) (node (lf 31338833158153) (lf 927847087293972544) (lf 990907372917112912) (lf 31338833158153)) (node (lf 61028197556295) (lf 8855392004271011168284) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250187) (lf 105012756250636) (lf 16846250187) (lf 16846250187))) (node (node (lf 79724123619464) (lf 3457359) (lf 8117333094534983532580) (lf 79724123619464)) (node (lf 1062944631225090188) (lf 6346382602065745772560) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134155184283858) (lf 9298140890235679752232) (lf 134155184283858) (lf 134155184283858)) (node (lf 1990771) (lf 91265840939046) (lf 1990771) (lf 1990771))) (node (node (lf 3959644171) (lf 3408255) (lf 1062940778772856870) (lf 3959644171)) (node (lf 7010591510958326464662) (lf 756690501989793816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 9298086850338686091310) (lf 15101305051) (lf 15101305051)) (node (lf 140753999134904) (lf 1062950674377728056) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 4630683653) (lf 17249050849) (lf 828737102253850632) (lf 4630683653)) (node (lf 303139) (lf 864785697394393132) (lf 134155183489116) (lf 303139)) (node (lf 47834057990151) (lf 7600815248872875294748) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986815079) (lf 8043744303011894837332) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731940491) (lf 3162411) (lf 101165002326036) (lf 9731940491)) (node (lf 828755251310133384) (lf 1008919577168183374) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62128917192721) (lf 8043555127638289121320) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127639725) (lf 81370236289044) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 3244381) (lf 828752496758816804) (lf 12013723795)) (node (lf 1071961176664260750) (lf 7895963147455695224848) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 7084387488397454164012) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 12819251250) (lf 16309182643) (lf 16309182643))) (node (node (lf 18143888187405) (lf 864780748316999696) (lf 134151828045866) (lf 18143888187405)) (node (lf 12953526455) (lf 927833887449874456) (lf 12953526455) (lf 12953526455)) (node (lf 9298167940976811344028) (lf 9297996782744185028662) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846250203) (lf 115454224400447) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 666609715228344332) (lf 11208302727)) (node (lf 11611218085) (lf 878307492130979886) (lf 990893079265837112) (lf 11611218085)) (node (lf 15570878600) (lf 9297933718055750565916) (lf 15570878600) (lf 15570878600)) (node (lf 62129454227497) (lf 8855446081551400173658) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1140973579) (lf 3473719) (lf 8560117993903508357140) (lf 1140973579)) (node (lf 96218878664843) (lf 981902379597906006) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361377491) (lf 8264961092519480180776) (lf 133605361377491) (lf 133605361377491)) (node (lf 7449927759) (lf 1004393987374891044) (lf 7449927759) (lf 7449927759))) (node (node (lf 14295408787) (lf 3342697) (lf 9002902910864219226148) (lf 14295408787)) (node (lf 133602945163411) (lf 7895990169053459496976) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978123) (lf 7896161321232462676012) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980549845) (lf 778320) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682637) (lf 105564055535640) (lf 120958225186866) (lf 121506840682637)) (node (lf 1126004372998078634) (lf 1135001672419213336) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1153045214564941984) (lf 7600923351756606799930) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852565098911132447113276) (lf 122609103142986) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 90119) (lf 1007679) (lf 666607517010395144) (lf 90119)) (node (lf 1826977) (lf 837759151358033948) (lf 15570108476) (lf 1826977)) (node (lf 1564855) (lf 963875879145439256) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 8855365002464456196160) (lf 1892515) (lf 1892515))) (node (node (lf 11342520453) (lf 3277077) (lf 9395896332) (lf 11342520453)) (node (lf 6715398561535624495238) (lf 1080963977066709046) (lf 1098993765584617532) (lf 6715398561535624495238)) (node (lf 15906463885) (lf 7822284264148849655836) (lf 15906463885) (lf 15906463885)) (node (lf 1925227) (lf 1004418174752014344) (lf 1925227) (lf 1925227))) (node (node (lf 9346855575561) (lf 3293509) (lf 9003056024455457079316) (lf 9346855575561)) (node (lf 33538124849165) (lf 783705503086870544) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241820693) (lf 9298086847040151207976) (lf 6241820693) (lf 6241820693)) (node (lf 13577380161132323242088) (lf 945860936114782244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3825410071) (lf 3252619) (lf 7453286337776762372134) (lf 3825410071)) (node (lf 31339772796967) (lf 9298086833846011674640) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 8043618181331607306286) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577781975) (lf 1062972119552196658) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335443) (lf 1958111) (lf 93467615510536) (lf 1335443)) (node (lf 4362346521) (lf 878307491728326696) (lf 134153975529546) (lf 4362346521)) (node (lf 581699) (lf 1135024762163740696) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 7896161339924160348238) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3522847) (lf 6789140490831622602772) (lf 1155085)) (node (lf 10920940896786378440740) (lf 963875884313002048) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 100949364644899552838074382) (lf 8855401011470265925660) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 1062972117002059788) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3162451) (lf 11006410788) (lf 1204243)) (node (lf 1433647) (lf 7600761199080276983824) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 6862972516317008347180) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986896979) (lf 1004418176765280294) (lf 7986896979) (lf 7986896979))) (node (node (lf 12550643867) (lf 95668450910254) (lf 9002920926362240368678) (lf 12550643867)) (node (lf 9076653868811560468630) (lf 864776894657298456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766869) (lf 8855392014166615818286) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056315) (lf 12818350140) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 2105537) (lf 8117396129536604045320) (lf 11074084997)) (node (lf 1351843) (lf 963864889196724268) (lf 828760191998033970) (lf 1351843)) (node (lf 14430101703) (lf 8264898035527627112476) (lf 14430101703) (lf 14430101703)) (node (lf 7986798631) (lf 8265123246295321624660) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 3326251) (lf 9932767252) (lf 86321394720901)) (node (lf 1044936279962468488) (lf 963886879429279828) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728595) (lf 6862972514117985091624) (lf 1728595) (lf 1728595)) (node (lf 139104396091565) (lf 122605479165972) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161436819) (lf 3408225) (lf 9002839860469435924516) (lf 14161436819)) (node (lf 32439284424723) (lf 9297915697060171284496) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553951382) (lf 8855274919476792344620) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724936101522781798484) (lf 516156) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 51131384569869) (lf 963877532305375248) (lf 828755794488393770) (lf 51131384569869)) (node (lf 1515689) (lf 1008898681950502936) (lf 1515689) (lf 1515689)) (node (lf 778327) (lf 8265006136212335362102) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 120952655151172) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208417415) (lf 3260681) (lf 738667308729532428) (lf 11208417415)) (node (lf 15369347237) (lf 963877534318641198) (lf 9002956965054864048184) (lf 15369347237)) (node (lf 12175256455500754599946) (lf 7822203199355556839452) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1621353597059760168) (lf 105015709261880) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 3154239499) (lf 3391803) (lf 891794094777925652) (lf 3154239499)) (node (lf 129204227498123) (lf 1080981571400237142) (lf 129204227498123) (lf 129204227498123)) (node (lf 8043744303020015894674) (lf 7822257249148155150376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194343) (lf 11006369828) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408773) (lf 3260781) (lf 8707908128071660404772) (lf 14295408773)) (node (lf 12416606357) (lf 9297942718657935556624) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608357357961290) (lf 9298113870836938735660) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2007253) (lf 14765514844) (lf 2007253) (lf 2007253))) (node (node (lf 990879889489084564) (lf 117658683621400) (lf 12348522552) (lf 990879889489084564)) (node (lf 35738222026797) (lf 954858784151683096) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 9298023806540972556346) (lf 942181) (lf 942181)) (node (lf 141304224719085) (lf 134155384815696) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1106053) (lf 2105595) (lf 6272631650169745866760) (lf 1106053)) (node (lf 1826971) (lf 954870333855924252) (lf 13556596804) (lf 1826971)) (node (lf 11806208975238779568160) (lf 1135012667535654936) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 8265096213702441074752) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3408153) (lf 134149814779916) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 927843788759089210) (lf 1098987168514752580) (lf 8486322024707295297670)) (node (lf 15839346828) (lf 9298023790048298139676) (lf 15839346828) (lf 15839346828)) (node (lf 8255266891) (lf 1004392886252634124) (lf 8255266891) (lf 8255266891))) (node (node (lf 10035172900632860393480) (lf 3227975) (lf 7453232293481722200100) (lf 10035172900632860393480)) (node (lf 11068532865973856059404) (lf 927820693310210064) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327672045637) (lf 8855392010868080934952) (lf 64327672045637) (lf 64327672045637)) (node (lf 13577380161132188991568) (lf 1044940127917113380) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 2214797321) (lf 3219847) (lf 8117396146029278461990) (lf 2214797321)) (node (lf 65424633258007) (lf 8855391997673941401616) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605853) (lf 7822284274044454305838) (lf 68725718605853) (lf 68725718605853)) (node (lf 16577896633) (lf 105015709040696) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 872488965) (lf 8658067569) (lf 9127297032) (lf 872488965)) (node (lf 6510092321) (lf 981877088682983464) (lf 15838576720) (lf 6510092321)) (node (lf 1663171) (lf 1080987063388209176) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 9298113889528636407886) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957888517) (lf 3260709) (lf 91269397528596) (lf 24740957888517)) (node (lf 128104447402149) (lf 1008911880586788928) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071978770998051014) (lf 9298167905236374257692) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727060930605) (lf 1004392886789505044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570207763) (lf 3211609) (lf 115459727441956) (lf 5570207763)) (node (lf 11142328850567594852390) (lf 9297861653864642740240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7986667603) (lf 7895990184446622285868) (lf 7986667603) (lf 7986667603)) (node (lf 16577896691) (lf 14966669354) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627467) (lf 79169333690384) (lf 101166478721066) (lf 12550627467)) (node (lf 31339772715033) (lf 1008892084880637976) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766813) (lf 8265123225404600696878) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255332443) (lf 122608834625596) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 738671712145571973) (lf 3162371) (lf 1062924286098374664) (lf 738671712145571973)) (node (lf 1351717) (lf 1008913530458210348) (lf 97861904072754) (lf 1351717)) (node (lf 14430036103) (lf 6715389547731715719196) (lf 14430036103) (lf 14430036103)) (node (lf 15638257863) (lf 9298167936022699835476) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537279629) (lf 3359023) (lf 134150351650836) (lf 10537279629)) (node (lf 25841543503883) (lf 1008922875703066708) (lf 25841543503883) (lf 25841543503883)) (node (lf 102158438002440724053245970) (lf 8043564134837543878696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 15906676909) (lf 1004413777510744084) (lf 15906676909) (lf 15906676909))) (node (node (lf 15944596496389) (lf 3539297) (lf 990882084149493796) (lf 15944596496389)) (node (lf 11289920815357025861650) (lf 7600833256674315042832) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5839167513) (lf 7896071249239915102252) (lf 5839167513) (lf 5839167513)) (node (lf 13724936101522781798484) (lf 1564740) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85837127663781805736280076) (lf 107212852920344) (lf 93463857561642) (lf 85837127663781805736280076)) (node (lf 32439015923739) (lf 819749693805658136) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 8855364996966898057270) (lf 1827031) (lf 1827031)) (node (lf 68727329366109) (lf 129757338239044) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1122313) (lf 3244301) (lf 6789149493632830849036) (lf 1122313)) (node (lf 56628003282983) (lf 1080959575597105187) (lf 115454224400444) (lf 56628003282983)) (node (lf 14698537163) (lf 8855220867485170778140) (lf 14698537163) (lf 14698537163)) (node (lf 16175145191) (lf 1004393985495842824) (lf 16175145191) (lf 16175145191))) (node (node (lf 5301985295) (lf 3350935) (lf 909808493555908628) (lf 5301985295)) (node (lf 6862972516324592599178) (lf 1008926176385433690) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1744981) (lf 7600923341861002149928) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 860288694903832612) (lf 16040943791) (lf 16040943791))) (node (node (lf 1677910023) (lf 3375473) (lf 7453250308979743342630) (lf 1677910023)) (node (lf 16443138197) (lf 7084387473004291375120) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139091) (lf 8265123224305089069100) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986896983) (lf 15571083368) (lf 7986896983) (lf 7986896983))) (node (node (lf 270363) (lf 131952334995480) (lf 12348686392) (lf 270363)) (node (lf 68723570860077) (lf 1135002771930857496) (lf 68723570860077) (lf 68723570860077)) (node (lf 942187) (lf 8855392020763685584954) (lf 942187) (lf 942187)) (node (lf 9445872513900345131228) (lf 1099000918718709842) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1597573) (lf 2105535) (lf 738665111048454152) (lf 1597573)) (node (lf 1826959) (lf 1008913529384468508) (lf 15570108484) (lf 1826959)) (node (lf 11806492703664705568800) (lf 1080977167783411736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 8265105220901695832128) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3440925) (lf 828739301813977100) (lf 9597722763)) (node (lf 57727112241189) (lf 981886984287633466) (lf 1098993765584617540) (lf 57727112241189)) (node (lf 1695823) (lf 8855364982673246896156) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 14966423564) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724190736521) (lf 3195211) (lf 93469494558756) (lf 79724190736521)) (node (lf 130303739125901) (lf 1008885487810838544) (lf 130303739125901) (lf 130303739125901)) (node (lf 134705007206611) (lf 8855401018067335692328) (lf 134705007206611) (lf 134705007206611)) (node (lf 132507124990184) (lf 1099000915631702052) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1269787) (lf 3506557) (lf 909818389160493094) (lf 1269787)) (node (lf 101717107957927) (lf 9298140877041540218896) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556701) (lf 9298023799943902789678) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443580601) (lf 909828286174543928) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1409392645) (lf 8657969217) (lf 120955406614536) (lf 1409392645)) (node (lf 12953329809) (lf 1134999476013858856) (lf 129756465823826) (lf 12953329809)) (node (lf 1459221259480481796) (lf 6420223628153316507676) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443547813) (lf 9298140911126400680014) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652997285959254020) (lf 3326247) (lf 7453250299084138692628) (lf 9887652997285959254020)) (node (lf 101716168319113) (lf 1135012670153392192) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092016033906830) (lf 7084324435803647606824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314358828) (lf 12819005460) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10134659219) (lf 3391835) (lf 134151425392676) (lf 10134659219)) (node (lf 131403384971431) (lf 6862945479326081286160) (lf 131403384971431) (lf 131403384971431)) (node (lf 7986667543) (lf 6863008545114027376684) (lf 7986667543) (lf 7986667543)) (node (lf 16577880275) (lf 105014769516586) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 774708755769425936) (lf 11409162282) (lf 1286173)) (node (lf 12953526455) (lf 783718697226534936) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218653) (lf 9298167915131978907694) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 120952655151164) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4764917767) (lf 3227907) (lf 9002956938666584981512) (lf 4764917767)) (node (lf 10773348923201055662114) (lf 837765199141748782) (lf 1044936275599523896) (lf 10773348923201055662114)) (node (lf 15637995657) (lf 7895981168451274506268) (lf 15637995657) (lf 15637995657)) (node (lf 16577781959) (lf 9298140915524447191126) (lf 16577781959) (lf 16577781959))) (node (node (lf 11610988677) (lf 3227955) (lf 8560090972305744085012) (lf 11610988677)) (node (lf 58827831894059) (lf 1080980469741125716) (lf 58827831894059) (lf 58827831894059)) (node (lf 118211795902611) (lf 6863008542915004121128) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584211051) (lf 1044916484390510612) (lf 7584211051) (lf 7584211051))) (node (node (lf 10182981046450943836164) (lf 3342691) (lf 1062939679261229092) (lf 10182981046450943836164)) (node (lf 12550824083) (lf 6862972500923845558288) (lf 12550824083) (lf 12550824083)) (node (lf 189121772027928) (lf 7822347323339725979692) (lf 189121772027928) (lf 189121772027928)) (node (lf 2007283) (lf 14966898758) (lf 2007283) (lf 2007283))) (node (node (lf 121506572230805) (lf 95668450738200) (lf 101167015591986) (lf 121506572230805)) (node (lf 102816351084699) (lf 954857684640038936) (lf 102816351084699) (lf 102816351084699)) (node (lf 8657838161) (lf 8855401025763917086774) (lf 8657838161) (lf 8657838161)) (node (lf 114852675792889672658419804) (lf 1004418178912763974) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9739988966106397196292) (lf 3375377) (lf 765688906493804556) (lf 9739988966106397196292)) (node (lf 100617059377319) (lf 837769597188259894) (lf 945864778902454332) (lf 100617059377319)) (node (lf 14698504331) (lf 7822239228152575868956) (lf 14698504331) (lf 14698504331)) (node (lf 16175145189) (lf 1004400582565707784) (lf 16175145189) (lf 16175145189))) (node (node (lf 13892722831) (lf 3473729) (lf 1044916484390289428) (lf 13892722831)) (node (lf 8633913991695749628042) (lf 1080987066810892384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933397) (lf 8265006128515753967656) (lf 5704933397) (lf 5704933397)) (node (lf 8855513644349823500462) (lf 105014366863396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838921751) (lf 3506545) (lf 11140562982) (lf 5838921751)) (node (lf 16443023509) (lf 7896071233846752313360) (lf 16443023509) (lf 16443023509)) (node (lf 138003407855771) (lf 9298167914032467279916) (lf 138003407855771) (lf 138003407855771)) (node (lf 7986667575) (lf 16376127604) (lf 7986667575) (lf 7986667575))) (node (node (lf 778267) (lf 756690501989851164) (lf 129754720993336) (lf 778267)) (node (lf 68723839311901) (lf 1008906378532012056) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 8855419042361449857082) (lf 1892581) (lf 1892581)) (node (lf 1139548161054703836) (lf 6272523563778688778248) (lf 1139548161054703836) (lf 1139548161054703836)))))) (node (node (node (node (node (lf 155653) (lf 1007735) (lf 81372987424776) (lf 155653)) (node (lf 1319063) (lf 774704902311346204) (lf 655420) (lf 1319063)) (node (lf 516143) (lf 1135009369000722456) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 7896134310629814681664) (lf 1925351) (lf 1925351))) (node (node (lf 9731907719) (lf 3391763) (lf 9395732492) (lf 9731907719)) (node (lf 127005875364007) (lf 963870386754863158) (lf 1062960569982206012) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 8855274910680699322396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175145129) (lf 1004411577682149384) (lf 16175145129) (lf 16175145129))) (node (node (lf 13892968591) (lf 3195205) (lf 8117513229723985657876) (lf 13892968591)) (node (lf 33538124898317) (lf 702640708586242064) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158293) (lf 8043708250025619996712) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129722695761) (lf 909832139095752740) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429905047) (lf 3277173) (lf 127554489745446) (lf 14429905047)) (node (lf 134152365310100) (lf 7822347307946563190800) (lf 134152365310100) (lf 134152365310100)) (node (lf 9224371956382669815962) (lf 8855256906177794457646) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023607) (lf 1004411580500721714) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1204363) (lf 2023663) (lf 747672310303211528) (lf 1204363)) (node (lf 4362346525) (lf 819747502097350696) (lf 129755660517446) (lf 4362346525)) (node (lf 1153027620231119008) (lf 981902372551442456) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 8855446067257749012544) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3408159) (lf 891789696731480076) (lf 11476885643)) (node (lf 57728185999397) (lf 927848738507571264) (lf 57728185999397) (lf 57728185999397)) (node (lf 43435743043599) (lf 9298113862040845713436) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250155) (lf 122604942295052) (lf 16846250155) (lf 16846250155))) (node (node (lf 87970662170764) (lf 3490127) (lf 97867541135396) (lf 87970662170764)) (node (lf 129753983303820) (lf 6420169578360718196752) (lf 129753983303820) (lf 129753983303820)) (node (lf 120960574963860) (lf 8855446054063609479208) (lf 120960574963860) (lf 120960574963860)) (node (lf 7986913395) (lf 122606687125542) (lf 7986913395) (lf 7986913395))) (node (node (lf 6107389979) (lf 3506559) (lf 7748542329347709157414) (lf 6107389979)) (node (lf 9076653869361651925158) (lf 774704900767711256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 7896161322331974303790) (lf 139103322218715) (lf 139103322218715)) (node (lf 135256306679992) (lf 1062972119954849848) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4630814725) (lf 17249050817) (lf 828737102790721544) (lf 4630814725)) (node (lf 319523) (lf 878307491996762156) (lf 129757942218856) (lf 319523)) (node (lf 12027736550504854511682) (lf 7822176177757792567324) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 8265105231896812109908) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 3244331) (lf 9932603412) (lf 95118293049483)) (node (lf 1044936279962468516) (lf 1008919579315667022) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1513262256791076880) (lf 8264916056523206393896) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 15906726061) (lf 122605479100436) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161207443) (lf 3342685) (lf 7748461263454904713252) (lf 14161207443)) (node (lf 1071961176664227982) (lf 8043537100045640073232) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 7600896322462261133356) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 14966734898) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 33537050976269) (lf 878307490117713936) (lf 6789203553321033809962) (lf 33537050976269)) (node (lf 12416639145) (lf 954855485616750616) (lf 12416639145) (lf 12416639145)) (node (lf 1826911) (lf 7600923349557583544374) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 115461539381316) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 6272631652368769122316) (lf 13355786375)) (node (lf 11342749829) (lf 954858784151683107) (lf 1062950674377506872) (lf 11342749829)) (node (lf 15570878600) (lf 6715398554930970476572) (lf 15570878600) (lf 15570878600)) (node (lf 1621357445551800420) (lf 9298167939321234718810) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1140973575) (lf 3178809) (lf 8707691946493453205524) (lf 1140973575)) (node (lf 129204361732267) (lf 1008923975214694486) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410953375891) (lf 8855256902879259574312) (lf 120410953375891) (lf 120410953375891)) (node (lf 7449927727) (lf 860280998322323492) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537312389) (lf 3178861) (lf 7748542328248197529636) (lf 10537312389)) (node (lf 133603213598867) (lf 8043564121643404345360) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398212635) (lf 8043735273822407524396) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072821) (lf 1826896) (lf 2072821) (lf 2072821))) (node (node (lf 121506572181645) (lf 107215269134360) (lf 127555295051826) (lf 121506572181645)) (node (lf 1126004372998078618) (lf 819750793317302296) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589668512) (lf 7822284280641524072506) (lf 140752589668512) (lf 140752589668512)) (node (lf 114852675792886373586534460) (lf 1004418179181199434) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 155655) (lf 974959) (lf 8117233999950018412552) (lf 155655)) (node (lf 1269911) (lf 864780749122306076) (lf 15838576700) (lf 1269911)) (node (lf 1564847) (lf 981890277923356696) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 9298086860234290741312) (lf 1990891) (lf 1990891))) (node (node (lf 11342585993) (lf 3293461) (lf 120955675049996) (lf 11342585993)) (node (lf 8486322024707362447522) (lf 1135007172595253302) (lf 1098999263142838332) (lf 8486322024707362447522)) (node (lf 15906611341) (lf 8043645193033766928412) (lf 15906611341) (lf 15906611341)) (node (lf 7315742795) (lf 1062954524547579912) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361898509) (lf 3342661) (lf 91270471270436) (lf 44531361898509)) (node (lf 59927477723173) (lf 819734300642705424) (lf 59927477723173) (lf 59927477723173)) (node (lf 7852433477) (lf 7896161319033439420456) (lf 7852433477) (lf 7852433477)) (node (lf 13577312605488510992464) (lf 1004418176631062564) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 31337759285257) (lf 3277175) (lf 828753594928267302) (lf 31337759285257)) (node (lf 65424767508519) (lf 7896161305839299887120) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555816989) (lf 8264979110216524578862) (lf 53332555816989) (lf 53332555816989)) (node (lf 16577781943) (lf 1099000916571226162) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 1958079) (lf 8707628889501600137224) (lf 1597587)) (node (lf 6509830169) (lf 927833893154439208) (lf 14093533264) (lf 6509830169)) (node (lf 614467) (lf 1008926169741606936) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 8043735292514105196622) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559947) (lf 3178789) (lf 7305649324896429572116) (lf 15944059559947)) (node (lf 10920940896786378440712) (lf 963877535526600768) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405532717255) (lf 8265123215508996046876) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930667) (lf 1099000914021089292) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1543675923) (lf 3277139) (lf 108862657576996) (lf 1543675923)) (node (lf 25841409253391) (lf 7822122127965194256400) (lf 25841409253391) (lf 25841409253391)) (node (lf 134155184283796) (lf 7084333445201925619756) (lf 134155184283796) (lf 134155184283796)) (node (lf 7986896947) (lf 1004423674323501094) (lf 7986896947) (lf 7986896947))) (node (node (lf 14698127515) (lf 107215269134371) (lf 9002956955159259398182) (lf 14698127515)) (node (lf 1515577) (lf 927827290380009496) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 9298113871936450363438) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615731) (lf 6375899196) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 10000375941) (lf 17248952545) (lf 8707691939896383438856) (lf 10000375941)) (node (lf 1368227) (lf 963877534184423468) (lf 8707691962986127622194) (lf 1368227)) (node (lf 15503843527) (lf 8855193845887406506012) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 8855419056655101018196) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 3375405) (lf 120956211920916) (lf 95117487743109)) (node (lf 1044936279962452104) (lf 963886881576763476) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 50033618231379) (lf 7600842277067709333544) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177901) (lf 891794096455729172) (lf 16175177901) (lf 16175177901))) (node (node (lf 7748434236364146507923) (lf 3473761) (lf 90164517371940) (lf 7748434236364146507923)) (node (lf 63225878470707) (lf 6420241635954756255760) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553853078) (lf 9297996777246626889772) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1675407238955417700) (lf 1564732) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 85835946946058649289785356) (lf 1008895936393117712) (lf 7748461266753439596586) (lf 85835946946058649289785356)) (node (lf 12953526441) (lf 1080956277062172696) (lf 12953526441) (lf 12953526441)) (node (lf 778319) (lf 8855301946572114755638) (lf 778319) (lf 778319)) (node (lf 68727732084845) (lf 127550328922180) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13355901063) (lf 3293449) (lf 7305649320498383061004) (lf 13355901063)) (node (lf 8412490009117514285188) (lf 981880387217866798) (lf 9003056044246666379320) (lf 8412490009117514285188)) (node (lf 12175328513094792527882) (lf 7895990175650529263644) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1621357445551800360) (lf 1004384089891045384) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 5301723147) (lf 3473723) (lf 945837291111677972) (lf 5301723147)) (node (lf 102816082649227) (lf 1135024764781297750) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929188018558074372242) (lf 8264979106917989695528) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194319) (lf 12819136548) (lf 16175194319) (lf 16175194319))) (node (node (lf 954848892909928580) (lf 3309933) (lf 9003074047650059616292) (lf 954848892909928580)) (node (lf 16443187379) (lf 7084369458605781860368) (lf 16443187379) (lf 16443187379)) (node (lf 104576584825608357357961242) (lf 8265105209906579554348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549845) (lf 14967079004) (lf 16980549845) (lf 16980549845))) (node (node (lf 990879889489084556) (lf 117660831105048) (lf 12348588088) (lf 990879889489084556)) (node (lf 35738222026781) (lf 981880382318559256) (lf 35738222026781) (lf 35738222026781)) (node (lf 827459) (lf 8265069188806141919290) (lf 827459) (lf 827459)) (node (lf 141304224719069) (lf 1062972121699680338) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1138821) (lf 2105591) (lf 90169080578056) (lf 1138821)) (node (lf 1237135) (lf 963877533110681628) (lf 655428) (lf 1237135)) (node (lf 11806492703664705601592) (lf 954876376337989656) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 8855392024062220468288) (lf 1990819) (lf 1990819))) (node (node (lf 5033271307) (lf 3424537) (lf 6789203536828359393292) (lf 5033271307)) (node (lf 1384489) (lf 954865386523361338) (lf 945866977925742660) (lf 1384489)) (node (lf 129757137682572) (lf 7822347314543632957468) (lf 129757137682572) (lf 129757137682572)) (node (lf 7181262891) (lf 860280996711710732) (lf 7181262891) (lf 7181262891))) (node (node (lf 82209907356971112272592904) (lf 3260743) (lf 747687703466000420) (lf 82209907356971112272592904)) (node (lf 11068532865973856010252) (lf 954842291477086224) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 51132995510293) (lf 9298113868637915480104) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107241) (lf 1062954526426628132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825475609) (lf 3375485) (lf 8707691956389057855526) (lf 3825475609)) (node (lf 65424633159703) (lf 9298113855443775946768) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057749) (lf 7896071250339426730030) (lf 68725987057749) (lf 68725987057749)) (node (lf 16577798329) (lf 101161445654584) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1409359877) (lf 8658067553) (lf 9127362568) (lf 1409359877)) (node (lf 10805813393) (lf 1008898681950502947) (lf 16375513168) (lf 10805813393)) (node (lf 1728707) (lf 1135030259721961496) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 8265105228598277226574) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887580933094851559428) (lf 3309861) (lf 747678906567671828) (lf 9887580933094851559428)) (node (lf 101716168335497) (lf 1008913531800387648) (lf 101716168335497) (lf 101716168335497)) (node (lf 999912930287337614) (lf 9298239962830412316700) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13429734148749317144620) (lf 1004393986301149204) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5570256915) (lf 3227993) (lf 120957285662756) (lf 5570256915)) (node (lf 11142328850567594852366) (lf 6346436645261274316816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5839151127) (lf 8043564137036567134252) (lf 5839151127) (lf 5839151127)) (node (lf 16846332147) (lf 860288695306485802) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698111115) (lf 107212047581200) (lf 11408998442) (lf 14698111115)) (node (lf 35737953443865) (lf 1080949679992307736) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305045) (lf 8855419035764380090414) (lf 15101305045) (lf 15101305045)) (node (lf 8255135803) (lf 122609103093820) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1105927) (lf 3187075) (lf 74772159954952) (lf 1105927)) (node (lf 24741763391493) (lf 1080958479508570156) (lf 945853783786094642) (lf 24741763391493)) (node (lf 15503777927) (lf 7084324429206577840156) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 9298239993616737894484) (lf 15638257831) (lf 15638257831))) (node (node (lf 11611021453) (lf 3408175) (lf 801722102096216084) (lf 11611021453)) (node (lf 58827026571307) (lf 1008922871206674499) (lf 58827026571307) (lf 58827026571307)) (node (lf 102158438020455122562727954) (lf 8264925063722461151272) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980484269) (lf 945837291984273428) (lf 16980484269) (lf 16980484269))) (node (node (lf 46731190542357) (lf 3162467) (lf 891802890871013412) (lf 46731190542357)) (node (lf 12550856883) (lf 7822194185559232315408) (lf 12550856883) (lf 12550856883)) (node (lf 6510272537) (lf 8265006130714777223212) (lf 6510272537) (lf 6510272537)) (node (lf 1675407238955302996) (lf 778308) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 85837127663780156267462668) (lf 92369915805720) (lf 990885382684377130) (lf 85837127663780156267462668)) (node (lf 67623924949035) (lf 837764092583575576) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 8265096208204882935862) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 134153237332036) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13745036271623) (lf 3260685) (lf 747674507984289804) (lf 13745036271623)) (node (lf 30239321546759) (lf 1080959579020197934) (lf 134148203774012) (lf 30239321546759)) (node (lf 15772278987) (lf 9297942725255005323292) (lf 15772278987) (lf 15772278987)) (node (lf 1908967) (lf 860280996443275272) (lf 1908967) (lf 1908967))) (node (node (lf 9731956875) (lf 3375425) (lf 81369229721620) (lf 9731956875)) (node (lf 8633913991695816810658) (lf 1080983768276009050) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 6241820755) (lf 7822284270745919422504) (lf 6241820755) (lf 6241820755)) (node (lf 16040911055) (lf 1004403882979688484) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691192343) (lf 3408241) (lf 8707628905994274553894) (lf 3691192343)) (node (lf 12416491669) (lf 9297996761853464100880) (lf 12416491669) (lf 12416491669)) (node (lf 121510733439131) (lf 8855419034664868462636) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986896951) (lf 15839256684) (lf 7986896951) (lf 7986896951))) (node (node (lf 270351) (lf 131954482479128) (lf 115461069619256) (lf 270351)) (node (lf 68723570860061) (lf 837769590141796376) (lf 68723570860061) (lf 68723570860061)) (node (lf 876611) (lf 9298113878533520130106) (lf 876611) (lf 876611)) (node (lf 1153060609606975724) (lf 1099008066416705644) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 1138823) (lf 2056439) (lf 8117306057544056471560) (lf 1138823)) (node (lf 8191210140627507527822) (lf 1080953531236483100) (lf 15838576708) (lf 8191210140627507527822)) (node (lf 106115624272032) (lf 981901273039798296) (lf 106115624272032) (lf 106115624272032)) (node (lf 7315726437) (lf 8855401031261475225664) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403029131) (lf 3473693) (lf 8707691942095406694412) (lf 10403029131)) (node (lf 31338833174537) (lf 1008908582051905594) (lf 1062977062656868420) (lf 31338833174537)) (node (lf 44535523139655) (lf 7896161312436369653788) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726059) (lf 1004400582834143244) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417976457) (lf 3244363) (lf 6789167521225479897124) (lf 88520417976457)) (node (lf 130303739076749) (lf 1080943082922508304) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785941) (lf 9298122875837170237480) (lf 121510330785941) (lf 121510330785941)) (node (lf 140753663541484) (lf 12819152934) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3959660571) (lf 3539325) (lf 91264834306086) (lf 3959660571)) (node (lf 101717107957911) (lf 8855446040869469945872) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839366271999406669852) (lf 7822347324439237607470) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17248886969) (lf 1004413779926663224) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 2483134469) (lf 8657838145) (lf 127552476479496) (lf 2483134469)) (node (lf 15100813457) (lf 783720904101576748) (lf 134154512400466) (lf 15100813457)) (node (lf 11953940565910645915652) (lf 6715371533333206204444) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008067021611172) (lf 8855446074954330406990) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 9887652997286160605188) (lf 3375401) (lf 765693305882492948) (lf 9887652997286160605188)) (node (lf 128105521160357) (lf 1135014321366990912) (lf 128105521160357) (lf 128105521160357)) (node (lf 62128917192783) (lf 7600833269868454576168) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177963) (lf 14966489108) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403094675) (lf 3473755) (lf 6789203550022498926628) (lf 10403094675)) (node (lf 131403384971407) (lf 7084306408210998558736) (lf 131403384971407) (lf 131403384971407)) (node (lf 47834326425623) (lf 7084369473998944649260) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880243) (lf 945860936517435434) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944730714125) (lf 783715955024183312) (lf 120957688315946) (lf 15944730714125)) (node (lf 12416639145) (lf 819747494782369816) (lf 12416639145) (lf 12416639145)) (node (lf 16980353237) (lf 9298239972726016966702) (lf 16980353237) (lf 16980353237)) (node (lf 16980598971) (lf 134155384815676) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4765048839) (lf 3260675) (lf 9003074032256896827400) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 864786790262095907) (lf 1062950674377441336) (lf 88255274378863047984037892)) (node (lf 1900742) (lf 8043555121041219354652) (lf 1900742) (lf 1900742)) (node (lf 16577781927) (lf 8855446079352376918102) (lf 16577781927) (lf 16577781927))) (node (node (lf 11611119757) (lf 3277107) (lf 828743699860488212) (lf 11611119757)) (node (lf 90068884478223274941366282) (lf 1080980466318344259) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361361107) (lf 7084369471799921393704) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584211047) (lf 1062930883168428052) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182981046451145187332) (lf 3178857) (lf 1098968476817063972) (lf 10182981046451145187332)) (node (lf 16308986035) (lf 7084333429808762830864) (lf 16308986035) (lf 16308986035)) (node (lf 189122443116568) (lf 8265069181109560524844) (lf 189122443116568) (lf 189122443116568)) (node (lf 16980549875) (lf 13557555274) (lf 16980549875) (lf 16980549875))) (node (node (lf 121506572230797) (lf 107214061027352) (lf 11945869362) (lf 121506572230797)) (node (lf 138001260109979) (lf 963864884028997656) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095471648) (lf 8265123229802647207990) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852675792889672658419772) (lf 1004423676470984774) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9740061023700435124228) (lf 3440913) (lf 7305676342096147333132) (lf 9740061023700435124228)) (node (lf 127005338443943) (lf 864791194952532022) (lf 1062958370958917692) (lf 127005338443943)) (node (lf 15772246155) (lf 8264961085922410414108) (lf 15772246155) (lf 15772246155)) (node (lf 16175145189) (lf 860288693024784392) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745222795) (lf 3506497) (lf 1062930883168206868) (lf 11745222795)) (node (lf 1417261) (lf 1080987068958376032) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 8855301938875533361192) (lf 51132995625029) (lf 51132995625029)) (node (lf 1974385) (lf 90166329376804) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 3539313) (lf 11140628518) (lf 12282159251)) (node (lf 101167016476820) (lf 8043645186436697161744) (lf 101167016476820) (lf 101167016476820)) (node (lf 9224371956933029675210) (lf 9298239971626505338924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13798700558169410289718) (lf 16375513183) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 188431) (lf 756694358065217564) (lf 134152767569976) (lf 188431)) (node (lf 68723570745373) (lf 1135007169977434136) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 9298140900131284402234) (lf 1925349) (lf 1925349)) (node (lf 1153060609204256988) (lf 76974940848136) (lf 1153060609204256988) (lf 1153060609204256988)))))) (node (node (node (node (node (lf 286725) (lf 1007727) (lf 666607515668217864) (lf 286725)) (node (lf 1319055) (lf 783715955829489692) (lf 14093533244) (lf 1319055)) (node (lf 1581247) (lf 927847081589604376) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 8043708263219759530048) (lf 1990887) (lf 1990887))) (node (node (lf 11342520455) (lf 3178773) (lf 9395798028) (lf 11342520455)) (node (lf 127005338427527) (lf 981884785264377910) (lf 115454224498748) (lf 127005338427527)) (node (lf 15906611403) (lf 9297996768450533867548) (lf 15906611403) (lf 15906611403)) (node (lf 16175145129) (lf 909832137216704520) (lf 16175145129) (lf 16175145129))) (node (node (lf 7600842263877932630150) (lf 3227973) (lf 8707809040083765051412) (lf 7600842263877932630150)) (node (lf 59927477723179) (lf 756683904919994384) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241820741) (lf 8265069178910537269288) (lf 6241820741) (lf 6241820741)) (node (lf 70926084186193) (lf 1004413778584485924) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1677910037) (lf 3309941) (lf 129753513033766) (lf 1677910037)) (node (lf 134152767963284) (lf 7896134284241535614992) (lf 134152767963284) (lf 134152767963284)) (node (lf 1810525) (lf 7084387489496965791790) (lf 1810525) (lf 1810525)) (node (lf 16577880279) (lf 1004413779524010034) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1335435) (lf 2023647) (lf 8117315064743311228936) (lf 1335435)) (node (lf 6509830173) (lf 837761900606865448) (lf 13556645962) (lf 6509830173)) (node (lf 1597507) (lf 1008923970718318616) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 9298167925027583557696) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3473695) (lf 945832893065232396) (lf 13624500363)) (node (lf 57727112224777) (lf 954868685058244672) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 8043744272225569259548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 1004411577950584844) (lf 15772246187) (lf 15772246187))) (node (node (lf 87970662170760) (lf 3211601) (lf 101166076067876) (lf 87970662170760)) (node (lf 1062944631225090188) (lf 6862891436130552741904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269653364884) (lf 9298167911833444024360) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852679251) (lf 1004411579695415334) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537361555) (lf 3539327) (lf 8117477210822571278374) (lf 10537361555)) (node (lf 9076653869361651925142) (lf 783712100156669976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977949) (lf 8043735274921919152174) (lf 123709890977949) (lf 123709890977949)) (node (lf 140753999036600) (lf 1098983324787834936) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 9463472261) (lf 2105585) (lf 828737103596027912) (lf 9463472261)) (node (lf 352291) (lf 927836092177694764) (lf 134155988795496) (lf 352291)) (node (lf 12027736546106338197510) (lf 7895963154052764991516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274535) (lf 8855401042256591503444) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537246859) (lf 3260715) (lf 9932668948) (lf 10537246859)) (node (lf 1044928033423917192) (lf 1080977171206242382) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1513271052884099088) (lf 8855211866882985787432) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507057823917) (lf 105013293121556) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013756563) (lf 3318163) (lf 8117396144929766834212) (lf 12013756563)) (node (lf 8781505959233624260750) (lf 8264898028930557345808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 7822257251347178405932) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 12819300408) (lf 2007157) (lf 2007157))) (node (node (lf 51129237020685) (lf 927831143100301328) (lf 801734196187250730) (lf 51129237020685)) (node (lf 12953526441) (lf 963862685005709336) (lf 12953526441) (lf 12953526441)) (node (lf 794719) (lf 7822284278442500816950) (lf 794719) (lf 794719)) (node (lf 16846119099) (lf 115455096930372) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 90169349013516) (lf 11208351879)) (node (lf 15369314469) (lf 954858789453594670) (lf 1098979471933341752) (lf 15369314469)) (node (lf 1900680) (lf 6862972507520915324956) (lf 1900680) (lf 1900680)) (node (lf 13282160193960349040680) (lf 9298240000213807661152) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3154255887) (lf 3309881) (lf 9002839851673342902292) (lf 3154255887)) (node (lf 102815948431499) (lf 1008923977362178134) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361344659) (lf 9297978760649094119464) (lf 133605361344659) (lf 133605361344659)) (node (lf 7449731119) (lf 765702102982148132) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108525670533) (lf 3195245) (lf 9002956954059747770404) (lf 117108525670533)) (node (lf 8929061901273685835922) (lf 8264925050528321617936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694859) (lf 8265096202707324796972) (lf 67626072694859) (lf 67626072694859)) (node (lf 16443547861) (lf 14094426194) (lf 16443547861) (lf 16443547861))) (node (node (lf 720662262378037388) (lf 113262784528408) (lf 129754318340146) (lf 720662262378037388)) (node (lf 1126004372998013082) (lf 837765192095219736) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843877) (lf 8265006138411358617658) (lf 843877) (lf 843877)) (node (lf 139105067245805) (lf 1099000918181838922) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 155659) (lf 974943) (lf 8559955857719852957704) (lf 155659)) (node (lf 1269903) (lf 878307490923020316) (lf 16375513148) (lf 1269903)) (node (lf 1581121) (lf 1008911876090232856) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 7896161332227578953792) (lf 1925315) (lf 1925315))) (node (node (lf 756683911430455428) (lf 3326229) (lf 127552744914956) (lf 756683911430455428)) (node (lf 8486285992611741450374) (lf 864793393975787578) (lf 909835981346619460) (lf 8486285992611741450374)) (node (lf 15839494346) (lf 8265006121918684200988) (lf 15839494346) (lf 15839494346)) (node (lf 7315742763) (lf 1099000913752653832) (lf 7315742763) (lf 7315742763))) (node (node (lf 18143082815497) (lf 3162439) (lf 747687702123823140) (lf 18143082815497)) (node (lf 59926403915789) (lf 837748699420622864) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704818709) (lf 8043735271623384268840) (lf 5704818709) (lf 5704818709)) (node (lf 13577380161132323242064) (lf 990882084351082532) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1677893641) (lf 3449251) (lf 828753595465138214) (lf 1677893641)) (node (lf 30239992635415) (lf 8043735258429244735504) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 8855274920576303972398) (lf 68725718605909) (lf 68725718605909)) (node (lf 16577650871) (lf 101161445589048) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 7158066364012550996100) (lf 9445859000902036996286) (lf 97865662087176) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 963862690173468712) (lf 14764703824) (lf 4362346513)) (node (lf 680003) (lf 1080983764853276696) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 8265096221399022469198) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559941) (lf 3195173) (lf 7748371182666264117268) (lf 15944059559941)) (node (lf 10920940896786378424328) (lf 981890282822516800) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 113813078204559) (lf 9298140883638609985564) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930661) (lf 860277698713649172) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1812111379) (lf 3408215) (lf 111061680865316) (lf 1812111379)) (node (lf 61026049810471) (lf 8264843985735028801552) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 7600842279266732589100) (lf 1761367) (lf 1761367)) (node (lf 8255332403) (lf 1099000915765919782) (lf 8255332403) (lf 8255332403))) (node (node (lf 12550627475) (lf 123158389325859) (lf 8707854085975643488294) (lf 12550627475)) (node (lf 35737953558569) (lf 954848888546885656) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353243) (lf 8265105211006091182126) (lf 16980353243) (lf 16980353243)) (node (lf 8389615707) (lf 14965833788) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11074117765) (lf 17248952513) (lf 9002839845076273135624) (lf 11074117765)) (node (lf 1400995) (lf 981879287706239020) (lf 97861098766386) (lf 1400995)) (node (lf 13893165191) (lf 9297915703657241051164) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 9298140914424935563348) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731940485) (lf 3391789) (lf 127553281785876) (lf 9731940485)) (node (lf 1400875) (lf 981901280086278228) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 7822203205952626606120) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980484325) (lf 1004411578487455764) (lf 16980484325) (lf 16980484325))) (node (node (lf 1220629) (lf 3490145) (lf 891802890870947876) (lf 1220629)) (node (lf 11289668611578869858322) (lf 6715389541134645952528) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9076798001593970114710) (lf 7600923344060025405484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1675407238955417684) (lf 778300) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 85837127537679366701088780) (lf 1080953530431176720) (lf 8707691958588081111082) (lf 85837127537679366701088780)) (node (lf 1531963) (lf 1134999473395925016) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 9298023804341949300790) (lf 1843423) (lf 1843423)) (node (lf 68727732084797) (lf 129755190755396) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13356032135) (lf 3326217) (lf 7748371178268217606156) (lf 13356032135)) (node (lf 1368103) (lf 1008901984982138926) (lf 9003074058645175894072) (lf 1368103)) (node (lf 12175328519691862294538) (lf 8043564128240474112028) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1621357445551783976) (lf 860277697908342792) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 3154239495) (lf 3506491) (lf 1098959680723976212) (lf 3154239495)) (node (lf 129205167055019) (lf 1135024766928781398) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206032956583854226) (lf 8855274917277769089064) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194287) (lf 14966620196) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 3342701) (lf 93469628776486) (lf 1237015)) (node (lf 12013838485) (lf 7822239221555506102288) (lf 12013838485) (lf 12013838485)) (node (lf 104576584825608357357895706) (lf 8855401020266358947884) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16443547861) (lf 15570821224) (lf 16443547861) (lf 16443547861))) (node (node (lf 990878240020267148) (lf 123156241842200) (lf 108863999754296) (lf 990878240020267148)) (node (lf 68723839311931) (lf 1008901980485435416) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 8043735281518988918842) (lf 876647) (lf 876647)) (node (lf 141304224653533) (lf 1098993765584617535) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1204357) (lf 2105583) (lf 6789140484234552836104) (lf 1204357)) (node (lf 1564823) (lf 981874339434151964) (lf 14093533252) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 981897974504865816) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1597603) (lf 9298113881832055013440) (lf 1597603) (lf 1597603))) (node (node (lf 2885902347) (lf 3375389) (lf 801717703512834060) (lf 2885902347)) (node (lf 31338833174565) (lf 954870335869190202) (lf 120952453726276) (lf 31338833174565)) (node (lf 129757137682572) (lf 8043708243428550230044) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040960235) (lf 1004396184787566604) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389081661512728588) (lf 3293511) (lf 8117315080136474017828) (lf 10035389081661512728588)) (node (lf 95119232770189) (lf 963849490866044944) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327672045589) (lf 8043744278822639026216) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731837160) (lf 1062939679261450276) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3825410057) (lf 3391869) (lf 9002839861568947552294) (lf 3825410057)) (node (lf 93696104730989123407855638) (lf 8855401004873196158992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767837) (lf 8265006131814288850990) (lf 53332555767837) (lf 53332555767837)) (node (lf 17248985321) (lf 122607895085112) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2483101701) (lf 8658067521) (lf 9127460872) (lf 2483101701)) (node (lf 12953329821) (lf 1008898686447255592) (lf 120960372670546) (lf 12953329821)) (node (lf 1459221260487139394) (lf 1135039055815114776) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16443613413) (lf 8855401038958056620110) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652990688889487364) (lf 3326245) (lf 93468420816916) (lf 9887652990688889487364)) (node (lf 128105521160359) (lf 1080969474624847936) (lf 128105521160359) (lf 128105521160359)) (node (lf 1071978770998050958) (lf 6420241649148895789096) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13429788193594314407980) (lf 860280997248581652) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5570453523) (lf 3277145) (lf 127554355527716) (lf 5570453523)) (node (lf 11142328850567594819598) (lf 6420223621556246741008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7986667591) (lf 8264925065921484406828) (lf 7986667591) (lf 7986667591)) (node (lf 16443662547) (lf 1004403883382341674) (lf 16443662547) (lf 16443662547))) (node (node (lf 14698373275) (lf 734172510832263184) (lf 11409063978) (lf 14698373275)) (node (lf 1405154423445192728) (lf 1134992876326060056) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 16980386013) (lf 9298140893534214635566) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 14965932092) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2617319431) (lf 3195139) (lf 1062924286098440200) (lf 2617319431)) (node (lf 55528357437477) (lf 1135001675037114412) (lf 990889780730888242) (lf 55528357437477)) (node (lf 127008023109831) (lf 7600833263271384809500) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 8265123247394833252438) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 3457327) (lf 7453286327881157722132) (lf 95118293049477)) (node (lf 32438613270539) (lf 1008922877850550356) (lf 32438613270539) (lf 32438613270539)) (node (lf 120410953392339) (lf 8855220874082240544808) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298240007368016167084) (lf 1004418175557320724) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10182981046451145187346) (lf 3195235) (lf 945846087204765732) (lf 10182981046451145187346)) (node (lf 12282388627) (lf 8264916043329066860560) (lf 12282388627) (lf 12282388627)) (node (lf 6510256153) (lf 8855301941074556616748) (lf 6510256153) (lf 6510256153)) (node (lf 16980549875) (lf 1826884) (lf 16980549875) (lf 16980549875))) (node (node (lf 85837127663781805736230924) (lf 94568939094040) (lf 1062942977796046890) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665754) (lf 864785690750451736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 8855392018564662329398) (lf 1843297) (lf 1843297)) (node (lf 68727329235005) (lf 134155384815684) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13745036271621) (lf 3293453) (lf 93467883945996) (lf 13745036271621)) (node (lf 56628540153895) (lf 1080959575597277230) (lf 909835981346619452) (lf 56628540153895)) (node (lf 13893197963) (lf 6863008536317934354460) (lf 13893197963) (lf 13893197963)) (node (lf 15638257833) (lf 12818907144) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731956871) (lf 3408193) (lf 945837291111743508) (lf 9731956871)) (node (lf 8633859947400709554314) (lf 1135026963804553306) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704933445) (lf 7896071247040891846696) (lf 5704933445) (lf 5704933445)) (node (lf 16040911023) (lf 90166329311268) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838675991) (lf 3457393) (lf 97867675353126) (lf 5838675991)) (node (lf 16443187365) (lf 7600923328666862616592) (lf 16443187365) (lf 16443187365)) (node (lf 138003542139083) (lf 9298140892434703007788) (lf 138003542139083) (lf 138003542139083)) (node (lf 7986798679) (lf 15838576735) (lf 7986798679) (lf 7986798679))) (node (node (lf 778273) (lf 138549404860440) (lf 120958627840056) (lf 778273)) (node (lf 35738221912093) (lf 954863182198259736) (lf 35738221912093) (lf 35738221912093)) (node (lf 876579) (lf 8265105217603160948794) (lf 876579) (lf 876579)) (node (lf 1153060609606975708) (lf 5460866824533992112136) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1204359) (lf 2056431) (lf 8707601867903835865096) (lf 1204359)) (node (lf 1318945) (lf 1134996726765027356) (lf 16375513156) (lf 1318945)) (node (lf 140750441922744) (lf 1008922871206674456) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852597349) (lf 9298122889031309770816) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 3490077) (lf 9002839847275296391180) (lf 11476770955)) (node (lf 57728185999399) (lf 1080966176089964602) (lf 1099008059235991620) (lf 57728185999399)) (node (lf 61028331806795) (lf 8043735265026314502172) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943819) (lf 828739303625916428) (lf 16040943819) (lf 16040943819))) (node (node (lf 720655664502898824) (lf 3293515) (lf 765702100633337892) (lf 720655664502898824)) (node (lf 95119165653132) (lf 1134986279256260624) (lf 95119165653132) (lf 95119165653132)) (node (lf 134704470319253) (lf 8265123222106065813544) (lf 134704470319253) (lf 134704470319253)) (node (lf 140753663541480) (lf 14966636582) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 6107144219) (lf 3359103) (lf 990883183661121574) (lf 6107144219)) (node (lf 101717107859607) (lf 9298167898639304491024) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492372788973043740) (lf 8265069182209072152622) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 140753999134952) (lf 945860937456959544) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 4630618117) (lf 2105597) (lf 129751499767816) (lf 4630618117)) (node (lf 15101075617) (lf 819749701120606252) (lf 127558113624156) (lf 15101075617)) (node (lf 11953940565910645915652) (lf 6862945485923151052828) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 9298167932724164952142) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720907) (lf 3424553) (lf 8560054943508725055508) (lf 86321394720907)) (node (lf 128104447385737) (lf 963883583041880142) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412305) (lf 7822194198753371848744) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057873069) (lf 1004400583371014164) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013707411) (lf 3490139) (lf 828752495416639524) (lf 12013707411)) (node (lf 855780147877691534) (lf 7600815242275805528080) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426780905495) (lf 8855256905078282829868) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846315731) (lf 1062972119015325738) (lf 16846315731) (lf 16846315731))) (node (node (lf 33537051025421) (lf 819744752043212816) (lf 127554758180906) (lf 33537051025421)) (node (lf 1515703) (lf 837761893560287256) (lf 1515703) (lf 1515703)) (node (lf 14832803997) (lf 7084387493895012302902) (lf 14832803997) (lf 14832803997)) (node (lf 16846315739) (lf 122608834625604) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 81373255860236) (lf 9597689991)) (node (lf 10773348921001831055364) (lf 864786796906020910) (lf 101160439021624) (lf 10773348921001831055364)) (node (lf 1622152) (lf 8264916049926136627228) (lf 1622152) (lf 1622152)) (node (lf 15503777959) (lf 9298167937122211463254) (lf 15503777959) (lf 15503777959))) (node (node (lf 6346382602072256233604) (lf 3359031) (lf 828743700665794580) (lf 6346382602072256233604)) (node (lf 90068884532266470469812234) (lf 1080980471888609364) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410819158163) (lf 7600878305864728363048) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584211023) (lf 1062972117538930708) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537312403) (lf 3211625) (lf 7453376408669798318116) (lf 10537312403)) (node (lf 16308920467) (lf 7600842263873569800208) (lf 16308920467) (lf 16308920467)) (node (lf 1794139) (lf 8855364991469339918380) (lf 1794139) (lf 1794139)) (node (lf 16443662549) (lf 14966931530) (lf 16443662549) (lf 16443662549))) (node (node (lf 88521223348365) (lf 100066497314840) (lf 11945934898) (lf 88521223348365)) (node (lf 138001260044443) (lf 1008900880973791256) (lf 138001260044443) (lf 138001260044443)) (node (lf 140752589668572) (lf 8855446061760190873654) (lf 140752589668572) (lf 140752589668572)) (node (lf 114852675792889672658288700) (lf 1062958370959122502) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9740061028098481635332) (lf 3457297) (lf 7748398199865981878284) (lf 9740061028098481635332)) (node (lf 100616656707719) (lf 878307492667850806) (lf 1098987168514752572) (lf 100616656707719)) (node (lf 129207314800843) (lf 7084387479601361141788) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908965) (lf 1004403881100640264) (lf 1908965) (lf 1908965))) (node (node (lf 13892706443) (lf 3522881) (lf 909808493958610964) (lf 13892706443)) (node (lf 33538124898341) (lf 1135030262339436640) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045651) (lf 9298023796645367906344) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129856946281) (lf 122606552907812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642899) (lf 3178869) (lf 111061815083046) (lf 14429642899)) (node (lf 134152768077988) (lf 8265006115321614434320) (lf 134152768077988) (lf 134152768077988)) (node (lf 8191345281055680184474) (lf 7822239238048180518958) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023667) (lf 16376389748) (lf 2023667) (lf 2023667))) (node (node (lf 778255) (lf 756690503801831452) (lf 557116) (lf 778255)) (node (lf 532543) (lf 864793387331960856) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 9298167921729048674362) (lf 1990885) (lf 1990885)) (node (lf 1056891) (lf 6789032397843495747592) (lf 1056891) (lf 1056891)))))))
set_option maxRecDepth 524288 in
private def p38345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f9aa05c237084550264468986a80f019c07e828e8f53018c3d4540580de197c22c540384a21ef43db836681fb040407e802e887b10a421e540180361804136508da19a48240e2908ca56706cc95953ff89f2144428690f689db10d427650b58a22143485a53fd8bf609b29fdc24b0caa4dbc0098290a7f308941f693f7833a07429fac22712a64fce0e888a1920222829f8c1d10622073a9f7c7bd07c54fb637586e90c314fae0318049011d4fa640a881d0fe54f9e214804302b24e5421e44ed8e8613b29f2c4350a514f8e42086cb0fe94f862e9878b08a2153291ed21f21a6140c91e44ed829613b29efc4330d4e18629eec04f063a09b29edc60900460a421f2c40907c9256e0258063011d232e34780930bf20b744ad88f311954f660a084eea7af006c011808ea7ab4f249e653d3809205b49e8c01f011d4f3e0d983e6a79b018c14853cb8ba2174c27453c98cba1964417435184920d429e3c31120cd4f1621a814109d94f0e3de83e4a7831a3c1238307262d4cce42093328843211421053bf886a13b29dec64500b219ac03f93bb92c221b64a3886ca773093432a828ca5cf039c20186e11072130c99f871111a74b9c469486581ce0cda325c64b0e5a0e442fc827910ca256a9dbc2350b824eca1f3c40907cd4ed620487bd07cd4ece0d581eca7631a9c05382f8a75f08d40688124868b10341a253ad880e08dc20e53aba0ee42141839090a753188433553a786824e9637b86f30c314e8e298855a887310a421c53a1848e024c16f45e5909a1792830c197031e41829cfd0c3031e40c29cec81d10261e9a9cdc8330fbd4b66216869525b24e5a9ccc03f087d4e5e123809905bd10fe313843e9217251c485488d928e22329cac90d111f23cc44752c58c0a181c3e448518cbe4b12143c823103e0a1c1a341f1880e21440f85393908a1fe29c8c6e1080a039c19a538f932e26644ba538d81f204929c5c8450845106641a83ff04660fe420c5389906e105a9c3c5c71072130c2ee53858476108a9c1c4290c4e10ea970c62525c14e0697188aca6ff4d4441f882ea6fb10c42ea85d308b14d3611e934c847f214411f537b832e063c86e53798f2a1e744175377831e14440ac48d981320b72094c99111b1048e094820702454a7e0c790c6847f173c11f85e4a31f03ec0905111a31e0a8c14e9110a31f463c14c9140a2bb45743168629253d45768ad862522b94dd6895829922f94dce0a584f0872f100c1cb537190d224129b7c63504d94cde1ff9336a6db00e421d536b886201a40828458a6d30e6c96253678aa215546114363805e4b241b183a6a6cb18d49b1c31726c3013c136535f87fe20e499c933f26bb23d49adc9a111a54d66104821902414d5e2e385dd039e4d564a58899933222629a9c8390b8e1b7c254871125ce24829a8c7b90f6e18629a7c23b269b03e4093534ba262460414c903684db092c136428f849a0a3a962c24d25891096203884b078610929a4c40708494d1e0fc8116a68b1eec2d987f8a687067c2b753418dc21c4299fc6e104e20cda25bc5d5020a12da99ec5c704664cdc2ee933b91fa253e4a8894ea673100c1d793378466106a99ac7b5034a0f5a999c6e9105d4cc62e884090f8e20ba997c6750f3d4cb63b187f683e308fc21241ef83de080c0f853178bf24c5c35c532b8a3204c40ad53298c46097a993c64d00ba1122992c25d00fa4c8e4578869932621a238ec6ef0e394c8618682608f5301bc23147a58f5220543d2531f92d222c298ec2a704b94c6e42a8902a63317e498bc96513222552981c243007a4c0a98ac70526271a3435a531184860bfc130530f8d1e0c2435a530d81be07640ef821ca61710ec984c6b9260f241c4b4c98b12d14c163ea875290bf217c4c28752a6070c3c13053018f1e06141d349199232264448152ff8c56010c28c843ea5fb1414099815aa5f71e3c0c2854aa5f322cc445c97111154bde100893b1332229297ac919132221c2979c7910f2e20ba978c6ed0e394bbe34e861900520be2976c7bb0b011c8604f80de8d77173c2f246b78d7617a435b471b8e36205c39052eb8d1a1ae2969c7c507c5001e003800525a504ee09e813b04394ba646c899112fd12de37c84b6a5b710341a151238baa1be425d47fd860e448a3fdc7fb10261ff2004c00900064b6a969c72906a122ee2ea84b690cb219445d4917928e245a461d2d311854b9e4d08972921f264448c485590aa243a96ec007000a4b72972c90f13222572971c9911185246e488891aa5c31f5435c492d90be24b24afc66b10b321644af52df8cd617c43a552dd87a21ca41a948dd90be2372488c85912214b6e346846ca5b311b443188c8a5af1ae496ac91925a726444b2491f90661c4219fc40d067d218e431891e9173264445c52d191b623164c588c4a59f191c33552cd929a21fe4bc887ea59705fc0c1802ea59306040be802e8847101c21152c781ce0462962c06f05214b0e2e88473096d4b0647489a113294afe1ff8418a57b41dc18791c0a577419c89c92b98612446a95bc205041a07b295ac81b1032076c0f0821c84bb090c12e52b39036204c17383e6a563479c38291e4a55f019c035821ca20b13dc2839104a55b10a42878438a5570c441839076a55318543098087011600ba953c307061a446a952c233082d) (ReplayFast.packedGroup 6 0x52d60db8582a967226445246878d9a1a1c38d54b18fc252be450899ca95b023409154ab834a1ed41ec54a9834a15baa53c063051d5296a1a85dca68f4d1c0e954a38caa0a3aa50d479257d16ee11c85bb0bc5527e0d68582a93b1b7c253549b841e0482a4cc19f0b26525e3d7856ea92b23cc4cd549388e6160aa48d31f0d7151be113946ea8f7034c11a947aa91f11cc25b545392e64d6c4749453066952360698124a85708e4a15548b88e652260db87c70b05521e22584b4a90b05540e85483889612e4412854c8e270b3c96d470d8e2620043865481844e1772a3fc22528fb20ec95f547b81f60492a3cc88111f951de07c92daa8eb4afc18a947391a223eaa38c83d257d51be9c3935503a551b636492f0a8d720f495f9469a6761772a33c0e9094d501607d9404a8cb25dc3885463a81e10daa30d40f0ea9517e47f897ca8bb214c481545b847a178a449c8991125516628691eca8af0ed42095455a0821f4c81f545383f20f62a28c19f0f5e513e266856ca89b1774a25c94f12f55126490887aa88f1be496d54458dce0cdaa21c9210951510632a93cca47b4ffc91e543fa06a1434820543d8232220c388543b90fe2272a1cc92d121150de3d7856ca86b1f844b8894aa8674e1c9668118a8630a8489b542fa2761c9c899542d81a607a2a15c5b90bc5508611b9348a833017c030821ca80f004445353d5840225529e3c1170e1e220e441897ca74f1bb425c5389808e037c9bbc01d011d4db63159412a6af112c2a653538f5e263a9a1c0e902314cf6895862b22754ce60219412a6671bbc1a0532f91e2254a996c8e907ad4cae3ef86250fc14c36026930c9197091c465436388160d8a985c42926154b7e30f92de868709341a15329849a5082325c2450c954c4620693a6a5df09349ea52d9844e4d5a956c24d280d4a9601a9376934f093c97749a587fe4cf24d1c4bd26a526862049418933f1ee4999499981324b624cbc30d278d2196202886493270ffc9c4443f885210fa4c8c42926d9236634a88d8931f17249a1498d8c5a4c42121c2432651262e41e9338930b010c99549798f024cba4a8c83f26590d3e124834e84b3090c12c441b87fe106a19ac40506690b7e12382de85bb091c16e4471885a11c24a3c22f258d17762e385dc888b10ac2224449885611221ccc403073109e61228278866f101419b4331880a0cc2236c42d08d90cce202833284bf090c12f425b8486096a130c24304c10d4e1248352927f0ffc952441787fe105a20ac3ff0829104e1ff8412887710a421d490180864ab221bc429086d134e21784d2888f10ac223456f8b9215ba253c5cd094d15ae2e4856a910b240444248ff920223fa478c90111e1220e480888284032544100489f92a2227a492c951124923ce4a8893e9103254444048b791e622da43cc8f310f121be479886e8023251c0084877928e21da4bbc97912ed248e4bc892291af25e446b48d192f22342460c979118124c64c789308273266409c49719332265a49dc999127523ae4cc88ea919f266446748ab934222aa430c9a110c124e64d089389243268449048e9934223a246fc9a111bd1df64b8877c92b325c44c2493792e224da4a1c98b128524a64c58928923b262c48e4873931621ca499c9931265249e4c989269153264445448539322214a495c991125520464d3881092af268c4084955934a2042455c99f10211df64c6877c8bf3255c2fc48a992aa17e2453c9590bf1080645482009147229c100488591560802430c8a3040104e6442813880232184008485d90ba004242dc85b0021215e42b801090a7214c00853218486189499043d788020f5a1ecc40107b115b62e4856c8a83172c2a044ab8b9a12aa254c5cd095111ae216846a88df10b423744d5885e1352882c50f22094fee15993faa7df10249f752ed8ba24bb22f2c5cf0bc9256e158895a8843101c21053cd849a4f329efc24f27bd4f0e20493c2a76f034c9db53d9886a4f629b4c65f26d14e1e1189386a66f20f499b53978d2a4e5a9c6c23b27190a1e0808286a6e71d0c9b952ff88524bfa981c62926054cd62009334a64f10ac99352d388124b4a1a0c40d06810d1e20683468977175425d42f3849e0bca17bc24f05ed0bd612782f48afb17442be44858866121225ac5d5096912ce2ea84b28973175425c43a588160e921d4c40b07510eae20583aa89d310d427443e988120fa21f1c40907c50f8620483e085230934148428d849a0a32149c24d05250be612782f889e310d427844eb886a13aa145c24d0515153e2e9854e8a9b174c2a6454b8ba6152a1d1c40b07450e9e20583a686cf09441b342fb849e0bea22cc43108b113be21a84ee8a8f174c2a345498ba6152220fc407083d1076203841ca80b1bb496145858ba216122c0c5d10b0115fe2e8857e8b0717442c145e18b9e17822efc5cf0bbd178e2e785e2a7bb10c4a0253db8c724f729e5c43527954ec612793b08c2f185c9ed5429846e4e2a97dc5d325f54c062059300a84f44ec28c912aa84b1bbc38f5423824e019c1474895931e22521a1c28b052219641a1542190a20a4432a8462a83f0cfc08080f9011d22964528200a83b056ca0dd395087922fe4c788be91c3263c470541985c20f82a0bc079206150560d581e6a8271d44a08c43d281f242c4c3540d8262)) (q (ReplayFast.packedGroup 6 0x5916205840d2c87018c14556418dc21c3ab1fc4010f6222aaaccc207041e5662b1ec8df11e958ee41d94c1845e5302b1cc045086e58dea6c825cac6b093c1268340ac67211c34287188e7b1d0439e56318f621f82ab6c02f01fa55b2b17c04104b158b6426945aac574b6c1a282e504fa1862b14c8170d75589e10388baac4b1aac249551781e6545ab11c0d3046a07b2b10c07f2c3f4c8c12f561d836e1f1c2c0561b907e1d8c3d1561990921e8ab0bc0f501ee00bab0ac8492c1951e6a3c841aac270674b08c7b107ad583e41a858b0bb9115622a867508b9583611c85e2ac1708f435d5529846212fca9456098ef605ec1cc5607847657761e6841ca9fb0ff416894fca71b08ec07c938d2bba4d3ab02c59903a5580e3a38384ac0312f45ec55ff8b323452afec2a3226d57ee317843cabf30f2420e54b187ea52c2afad03123f20a9c893538d847610949c654cda59200bc1ab83a6a71b53349c6809f049e03e411d84231026205c1a28617269e011c03193cd005e1814afa82f9035e57de1ad83e4abeb03549c655f3a09a063c87255f18b26164472955efa11e0c3c89b55eda1060c3c89355ebabd635dc2c68c62abd7162c2cc8c5cabd31acc3f255e7830a153aaf2c58b176d578e3d794a4abc305240a2821cabbf135c2a34dfb8f621ebc6fd55dda5b60cfc40b86f726920f1c1dd93ccabb71ebc2c7939aabb310240d5821cabaf06ac1f355d5835a11e42c1559d8b7e53a4ace802eaba720e435987af0b161f82aa1c2f70de2550aae8c0d30245573e37c8105097157361808eecab9703640b281eeab9344a48428301236956360bd958ca9570fac16894aaab8f0f64ae192beab8b0f64ae1c8eb11ed570604f95beaaaf555c21d55bf8d3a0bda466c6e107d60b4418988cd11a24d6c47d833503ea51f2a38c23328e152a63da94a890030b441f58313119a23449ad88fb066a200495f55bd81ba56ee1318328ab7306ac9e155b7845e4e4441d935b11ea106aadad587036e52d41f353478446220444f9346ab6703a411184bf2b63540cad7d2cd022d4f1e41c8231278d56b608082830689228e4518116ab57011c06f55a989ae152aad3c05704f1563e37c958eab4b0cfc10a83aaab471ebc3f05577aaee0742ad0c9231299567e06e93b2ab3b069c0b081e8ab3705dc100559981ba079aacbc1850a9956561679446a94b20d4a52559381fa0d1223dc47b09ae20742c05591886a10cc2bf558f820a0d12ac6c77b072d11ee26b857f0a9611ec965558b896e4ec4a23558992921772ac3c47b036a160aac2c5b50bc156062399580ab0705ec3bd93d4a893512408c55819026205cabfc5832afb083c45d543b823250ec0e8557ba95e074aabcc5a9291555de44f88eea96306743d894b103a555d6310843aaae701343905571a95e1f7aab7c04d01bd55b617192daaad71004474886107ae05bc1a483a6aad3067c2b65567841e160a2fcc8590bf1559613d8341067e2094ab248638952129c322886308dd559610a83a8aac7135c97d556185c2511e0829446aabf02dcaaec87912192326486843a80230044464555b900e1f82aacc6472aaf19acaaac8591209554e069918eaaa3112c25c554f8f8a0ba41f3541980925064017554d889612caaa5c0492a9350640475547841e049aaa2c3f72a59550e35388baaa8323cc0cf87af040214d42b6553f889e12d2a9ec89903a554ee42884648b4f06b42d381eca8d708cca355539836e0f92a5ac2f705e61a9ca5a553788961172a9ac155039d54ce49d894aaa6313342b5552f80f20462a96d2bf03a654ae44f88fcaa5303a408b5527a9b210f29e3c6df01d24f1aa7fd233061a44c2a5dd4bb05c2108c101820729fd4e164279384aa4b05cc0b8835111ba2172a7dc19d29f506a60d381a9005d53ee1fa94faa71708ec9c55523835a07b2a90c56d09f21f6a451c87f11454ed60d593b4aa271b840738949129a4d6c43f89772722544c08b551f902a20743fc551d90f225baa8dc83707de5302a8cc2d12369545e37384a68e7b1cf441755158dce0cd2a89c3090e1d544633588a790b222ba431c863114d543e01f80baaa1b1f141f3550b859e1aac192550981ce1b849e35507833a0fb40e9550587f620dc95f46e587ea1b92a81c599106a1772a5dc2e11026205c1f3820f297554064a6897710fe25249ad80e70dc24d0443282a1023153fea5d881f07cd53f60ce94fb8f620f62a7cc69d05e953de426942aa9eb20dca79d2bf29e31f84a77c97111ed51b6420946ca9db0b441ec54eb829e06622ddc8430b75524e0d69492a9d303640b381e8a86b20e4a1a9386a9cf11a425354e5908616dca2d54e3867e0d1437982f8a9c344c4a6fc62f29bb0114a6dc43704be536645b890ca9af4d6c43d54d585ca1aa2a69d2c9075151be2cc946ea9a31f1c2c254cf84de0e62a66c08d269d51be11384c301624e1ca37894d03f221fc08b54cb8d8e1862066c0cd018200ba372c7b1033a10042cc8835044e171c4a4894b11d222644b883d907ae07440e987e10fbe4cac049868f0e5204c435a896525c604a445482dd06a21de437288aaa993130ca3554c792fe039442954678dbe519aa62c4690929530e07394c1a57e51e408b54bf8f8206bc1b283e8a9731b84a5c54bd81f252ee17092daa97351fca5bd45f0e1d) (q (ReplayFast.packedGroup 6 0x2432b70c0f32a295b56b6a85dcadbf174c2e8858b0b2a390ab6ec5d30ba239242c48e5aadb724cc48256d990761b7c11784c128cb519420d56d79072130c9c396d5a8961c42b69c83b08295196a3288faada353bc3ef56cf828213c2b66c5d30ba25b22b65c73727955b260a084eaad8f223c0ad56c5886a4dcab61c38906a15b0641a87e4ad7f329464fc58b193d5af63e381b707cd5aee1fd83f517fd5a9e315897f130e04a44858007087953ce41b87af29e55a9634696598c4e5962397c72f0f620d4aaf2c24d04960b125d8cbb12bca2ecab4ec8470f4d19a6aaa8668ad371884b39c29f0cd5526e101949aace32124a2d56578c3e59cab2ac3cf05f1579e32a940690eb056c4458874aa5b0c2c13055278f7615f2a8dc095016d536e0d68584a8230254346846ca8133e040e28987111a4bf29d0c68f06124e82a03c39b05214c7e32395a6a5af19143354ff1911e05627eac78f2bcd3f3e22c806508cd3f1604a868d25ae11b27d5c2e703660f8279dc13706a63cec1304f9380820f4409882df118e4b8c46e88ad06a617ac1304f3d808a57ea79dc129115909de122827504ee501a79ad50510c223d278ac2252a593c06317804504c13aa63178ea3808a549a74acf4d1dda3c0475180450c5e59c417e82ff061a3a54b2e8ea89e033bb47808f529e27063c03f4f0b801e0d4a780c0450c5e3c0445a890b1e0b18bc022843a9e03098417e82ff2cbe3cc277dc68f0d7137f66fe8dff0b1a321a6a6c3fb1a993b9635583209d8f50443a94eb7845e546a748c18d177926262f88350910f26244438eec9ceb536c4b686b8910f39d4443836f1d2259a47a98ebb1ece3d347c094db130d39d61b88f7a910f0dc47bd8f53110e3dd25f2c3172cbd221e7488e992d521d1cb34881b10524f6c1b78369110e3adc79e8f35008614640998ec702b206345f28e749d8f222c48492fe910f3d1c18e93db08521d1c40d88291d763d9c02185190e4e04cc4438be5857e1e82443cebb1d060914205840d1cee015c0c681592cc2221ca04885317a60b4c5f24eaf831a4f9a748ce910c563d4a748c9892cd210242058ec71ef61ce41b3837106e604ac7858eaf0a06010c31086270bda3a0c122836d06e23c4c7488f151de64c7c77296bd110e122c782809910a6015c02e8e6f08b63c02763cefb06e23f524c4d6691d062624317862d0c523a8c7e28fd51f9e0db41b9931f1f263eac7638f3b052e01047f882ff2c5e22d44468f9f89f65af24c4cf5313123aecb348f9f0a324bfc48489592caa1d427cfc0450a1e10f448688b72cae011412f8f9f1d05596621e93070d69595e1b68f7aacab1c9c7b3562180ae0a64b105637808a59627f8c12b1fe1536e48592fea60b1a3c35c83f5272d3e062828727260926267a9836b1d0601147c08989116e097c7cfc2971e8d3e06b3483731f3e01147418f81052e536a7cfcf7b0a023d9a7c0c36b2d4a1c8c1a48f810ea20dacb3483491f0214047cf531f8812103434e969a9e3b0c3c12e4e8d84b64c7c35a4e8980fa4eec3344e8790aa111a741ce831d0e3a6478e82fd2cfe5a741808f309d0f5afcb4e96a70c460984b5f969d2d4e188c45a890b08763d4a741cf531d065afcb4e96a70c463a1c15396372d753a1e74196bf2d3a5a9c3118f1d1d0e097414a96451ced3a1eb4e96a70c465952741d6bf1e3a3d4c7419645052a5a74b5386232cad3a0eb5f8f531e3a0bf4b3f969d2d4e188cb42843b1206243cb608e831cea0c0c746848b1d0e3a2404c8695093a11b2b60c90d116e5afcb4e96a7054e090ab5fd69d008a3d4ab5ec19102b15aeeb4e80370875598e1e89662ad6f1914334491b923611b2b53d6b71edd5a7678e969d2d4e3bb2b4ecf1d2d6e5a142304fa790da5a725a7c3b1169d3e067d383731f015ae6204840d2d5d5ade7a996b90c5e102c78e840d27720acc15c96b7052a5962b5cc40b1e3a10349dc82b31dd95ade02280391cdd5ad639b8618ad67183417d4ff182661024205966906ce1ce47f856b1a6e210f2b57c329063e1a7417d56adacaa0972b55c86f00fd4ff6205840d0516004c205840d27fa0a32b3fc4090816103417a967f05e55aa618c965cad4f0ac4b2256a58812102c09f8366ad47242439489590ea15a8628c940cad3f016403f565baaba596ab4ec18d00fd5a6e04f82faad33024c05b56978c0a0a4ab4ac6a7014e0bea2fcc5f90cd55a4e4538668ad231a5423656878c3e5a1a496c92d12295446311951104855a3e991807ead1b4c8c12e568b903620a4b4449118b9a03cc10048579222215ab44c76b0f3d5a1e3949672ad0b102c20696838cbe01bc14956818d061e7ab3fc605003a0a4ab3ec62f008a59c2b3dc19700fd59be04a966eacf3188c02284f72a4f549c13056778e0a1ad2b3ac0990d2a11bab39c5110ea159c6b2a8260acdf22d443b80baacdb22ccb35c9590e9959a6204840b2ccf052c3a18366accb25a435c487384b221cc05b56638006001416f92d106a55986204840d080e2ffc5f482d117ad597e204840d2ca55976204840d29f150261d8815928121d42b2dc093017521ce43988b0acb3595412f56578486595645a890b0875594e04f82f2aca3191402c8448a5f301040ac92f904bd593e398813709a5593613087512c97256445956498e521d42b23c73727b1) (ReplayFast.packedGroup 6 0x24462028910abe31634af854e98b7e53a2a37c3fd28dd532611894c8a8a31644a2854578452515a99fc405267d5d36184974c84ff060413f531d806e4c7298fc2a1263d584e1fa9612abab16c4aea5505844a54122d3c2390b4d540e1139502a92716c4a49539988524e6246cc24711b124fe41e893eae7f012cb9f55c186365702b23c51f2c8d5d4e101820f02495d46ba8975315420fb450f575387de0fec5055751951e2aec1fa8a0cae9f18844c8574d81260b7634782dcae9718ac21e5749a9c60bcaba3c47701fe12d2acbc78f2b2d5d163278651105d50d62cc9434ae8316b4ba05743813e026c96d55a18bba5684254574189ae5cf2b9fc2bf26dd5cf60d68580ae771a5c3188618ae7316fc2d884eeae6f01a410e427f84fe0ea2afec2a92bf95cd611a80f704395cce1df83cb05195cc674182991ced27b62ea80fb043927ae4f589ed0c315cbe112822f04562c12b96c6f10c315cae2d184732b02178c10182070b06207c45d55af81ce130cad79386aa8b089c41e9544934b20f44d2572981d2130436f84a8ae4f027c17c5725902e207c3f95723907e1e7ab90c23d0249554e11a9552ae3f32fc03c8b54ae3b1dac3d2571b8dbe5b5ab83c19f2e0d2e1e5c384bd172d5c6611381d0ae2708c425f960eae0f089c0e95507844a541a7a0cfe72dd63d02b82c72906a15c06298964e901715b44058860ad9f1cdc2784e9786063a5ab65c5cf0baa5b0e6808d11097a344ab5fd6bf19413c4662184bd18953be678881c91df15a4e7188e51097e2e4ab2acf270882504e330845ca797143c27993cb2d9613ec7e453cb8a1e14447eb537d8cc211929b9c18f27cd3f6e2e985d127953e7e2e985d52e0915962e985d50ac93c9e7938f5a9e5b5a4c12f4f278baa174c9ee8f1e9e4b04cc7cf4e858252092445483530d165952444c6450c8e1984b8e88892d9e3c947428f27134e5c1a793c5e70be2504a742c5e70be24ce2444d71d2e36191432385e70be218fc2e985d11e5a3f6c21a93732e261cdcb808f2509e2010c095801f087a4f9c9be8903031e3c9c7428f8502525b0a434c86911115b0eb6197189e5b1dac792971d2e36179cb908f2d2e3e179c2f885cf0266010c9f3843d12062434495888f09a613540ad85550eca57c2b90c5cf0ba25c7c0998043087a2434447815b03761d942e1571f86f23af2b8ec6450c8e13ccb8f96cf2d965c747ed571f8c8a191c27c85090a223f6c79697091d795c7627b8f24ae37209c33088190f4d3f6e2e985d51e564f747ed5413808a504ab8cc2b5279939ce14d82a71ce55c1e2e985d52e0d5c5e04f82f6ae2b38b42ca8e3aae27147cb6656779dae5b1475f4fcf9f9e1172799c855264d269eb7e8ebc821f043c79989a70ba2175434d84850122121cb758f731eae55d448688792e2602ec7a881cb1ed93cce7998ebc9fa7146cb654f339fa63ccc0878f732dfa5bac774868f0612187477f803f0876241c4b496771e1120464508810adfb209c1bd88190f3d3f4e7998f731dbe3c647e9861f28853f4eb7e803f1fa55bf67b98f331dbe3c647e996fd1fda0dec7fa87270a02504ab7ed6cd1fba3f4c279851f0e46188401f94131fe95a962668e2ea877243443c96989e7f0c3c1808f3e9e67043cb75943b06023ccaa1dc03d1ee6188ca1d890d08763d5aa1dcf73116e5bf2087c10f007a3dcc3118f570876243445b8f5106165bf2087c10f134f00fc7ab410f821e3de4a1d87472de23af4b8496a51dde0bf44108213104e014431c826d06de0f943a289a72e273d441828f32934f20ac10d869d05ea269c13e8344ad4b5bc475e943b1eae5c247b9861f2d495be624e805cad4b3d7c7b48eef012a140421e8903121a2424094887912b202ec7a8872706de3d143a9813707ea0d4aa1dd43b1d79510e1bd8ff4821f3af4087943b9dde0dec7bf410fade2043ca218f5f0e8e1a34a1d887912de4b847a8543b812a206435588210b9e174405d81bb0fea170a087d43b021e510e1888f50a8771a347af4569adf22412087cf5f2de23af42798f730c3a5c242c380951eae10ecb52943b1206243448387050dfe01cc487887912d23da4a08846f2a3602ec970856901d2043c23181d10882510c44b543b812a187421d96a5120624344838705121e21e44b48f69282211bca8d80bb25c215a4074822328755c460dd970f8f96170a9e0c7270faa4f0298ec62326395c36311825cae171a7417c57098a3a5b32b83c6470c8a5c1677193dd1e055c0e43c80baae03174c2ea86470c8a3ad49ee8ece9f7f24942534f258ba6175432386450acb3c949ee8fbe8ac715942b193d4ad9f174c2ea8f2f27ba3f827eec5d30ba25b3a796c5d30baa191c3228f2d27ba3f72464c03f017621e446456ff8d3a1b5ab7ec623007a0982b7dc2a504855be642c8664ad8f10e4b63890cadef17cc2374e2b8aae38aa02ec05d0c9a111ab7ac5c103d54f2e27593cb003e181c9be485b90b62474a0856658d1e59944c156f390be2422b78c0ab09215bbe30684f0addb173c2e88ca51c9e1634729530b8c4e4c2ab75c5d10baa5ba605386a70909128e25284a327a903c600e80de81db03b407888529d8f140476356e792e21f72b72d4ef0fb930c62e985d12d892ec65d896e5185a166461856e58b1a164c61a56e38c564f9a7f8c9011fe2)))) (q (q (ReplayFast.packedGroup 6 0xc2490652ab860a4aac8e05847b10e611ac5ad1b5241a0c0c89458b39bce0fc46aa58b1833a3c52c57c8ed11ae5b82c23d84f308d62b6af084eab11b623463083eb190962ae16896e0b15308ccc53c22b13dd62960cf858d2e31628e0b68386b1431a241635825903e2094c12589f9076106ac4ec83b0e1d512ea25870cb13704fc0b648e38732238c1995899844254d26a4cd4919060fac62f589790761c2ac4ac7650f45624e23984b4b12320ec385988fa8be51f2c46c3f707da352a6a4c3f707da3522c0bd3ef302e4f0ac45c3f707da2f52c44c43108bd621ec27822b044a2ecac42d88507de0fec64158859bfe0fb4659588381aa124ac40c14b0a5161fe3d8819d295d61f6055831eb0f71ebc0cf85930ad961e60cd81cca95f52bc3f0572181aa5c82997d503265e53eabd3c6572f4d61de5938b829f7f3efc47e58458d9a6112c3ac24f30e7092c18f587187360b32c37c16903dd52160b4980696e7166ca424b27964e2ca41fa8b72a5834b04a7d4963911e258a471c8d711c52c9e1f783fb164d61b61158221165132362c58c8cb0d71b4430c4115822a1772c34c14b09dd60f61aa983d07c95e8ebd186baa59b18bc96658678b6a123ac32c2030bc55a36b46807eb0c716a42788528affb2094bfe972cb0c30504291585f82be079abe5c81f104a5f2ac2ec3551f555dee0d5977b07c9616e41d8416b0b3323c6f383f51c4d615e0a0816cb0ab03ec25a585387a22662992c03726496146035983e89b7136c2a5584f8466089c1168baab09b09fca66411f840a047ac25c51b09dd61267148c9107ea37a2bebd7e92fad60461029810b08f303c1108c8eb0731ce4c1c5845849e092c191584381aa048ac1fc82d103e20ac40b983e813b027404d821cb0831a8417b583fa7920a4ac1ec20d074d60ee21a8522b0735f9c2945837830a5f9c1d55835804a05b2aa3c2032a8d60ce10783e8b06316a42be5815840a6052960d2c12c6160be0b783aab05b067c100582b8912048a080c01d0202538ac14c81f102e1fd424687f6b04f0d74bba58258eba1d12ad2c24f049a0944ad25823902e2094b4058218c0e183437d581f840a152ac0ec739278554e61ae9538b0374d84136804b024560661d383a503020a3ac0bc1b305ed605610a8124b0271dac3d15811842a049a976c20d25d9603e2258546b01b1374239857cb0171a5c36b580986aa0f92c03c5bf03dd601612682510749600e40f88170b7a1fdac00d63f0f620fd44ca87de92af172ca2887af1276255abffc59b2aef584c1fa819d2aed5ff622597d2ae5b1bd4b9657f9902e2094bfc57fb902e5ecabfcc6890f3d5fde1ae83e4afeb3184883c3fb1af943f688384f721f935061d88d40afe720b4415813b02d95fb61de97ecafe30f1c0f857ed84f65fb2bf7c04d02d95fb61ac83a4afd7205c41283cb0eb61e82bf4c4350862151abf3c251086a1d0c30c57e58d121e9abf1c3c726915f861e3841e93b3275c4ec861894a729445298618afbf0d641d357dd902e20943ad83bf0f455f6e1379608afb31d0c2945773849e0934bb957d7a5961532beac3490e895f4e26c8546afa306b427757cf8b5e160abd8c54d2f62151abe6c0a305ed5f2e2c2820d0a9d5f263d7819f0fbe52bea5781d0af8f09bc16257c587f6317aa11d4a728455e0e1e59782af8706b42d885828b6716cca4f57c191d253f2449c89303315efe1aa9300af7b06141d557bb902e20943cf53f5a7ea1772bdcc4c3097a2d4aa46c23529195ede2d185deaf6b080c2c057b38b6a177abd8c17f09dd5ebe13d83bd05895eb61aa93c2af5708341d557a98b0615f40d893bea8d320f4a34893eaf03155472356b780b25e04b5b57a788961bea3e6c7cd11555e960db81af09dd5ab60c283a884bf011412f52cd808a5ab208ad2cd02295e8e102854caf430894bcfc3fb13255e7649d88f6af3712f4662561f833e55ecad141d7806e015c03ed61f00f907560ea81f303ad20462e388112c094d562cc950326aa075a952c13125495e6628c8ea8a6d74f749b5833e967f2d2459f9797897a2d1abcac06b05215e4e5e68cfd07623392bc8cbcd1a26155c692578f8b5e1fcabc6c1b707d15e2e037828eaf13382c25f8e249bb705dc0ba8ddaaf0f16a426b852281e3004c078578590a2117abc1c817104a1da434087a0a6171a3c985411f842a047abc0d3bb00f95dfe11d9348aefb00fc32395569983009406f40bd998a2ee42aa8cc0817302f400180b8aef70dac0f35779897e357abbbd37113215dd60d583e49a9f355425e8d4eaee703e419f4709929a25dc384577186761beabb7c235024d5db611a81e6aed7010cbb4c5192ecf1ca49b657659a520fe467e46698cd210eabb1ccff07fa3102bb0c15b001e02eab82c1312e095d7e6648c3907f632eaaabc6212aad3a363148e8c9e771cc479d4eaf8c423abaab6d6352ad958ae9d2962a91970c2446543638c260d8abaec61f0ea15d6e31094dcaeb300fc21d54098c4a5022af1c58b2bc558e63179638abdf57bc92255e9906657a29e3c4c1278d58161139604ab6b1f1cada54b9907652e2a61c22f29854bbeb2292eeaeaf1434ba5573b8c9e5ceaad7c2312b5d5c1e2c697069e3b00f478e57558082097ab4dc6472d355b7e01f843cadbb5b7cb6e52eb8c4e4baa98ac61d2629) (q (ReplayFast.packedGroup 6 0x490c283921eb2236444c9582a5053e4432cb1c69b0909658632d882eb2bf58d401780fd00c60d12caec24d068d656e2198496ad9f14b4b678524b2b308bc95f54a1845e528408959578866183c30086d7091d65562dc9614b22f645c90c92430a324332ca9c5fb0c0a1b5aca8c4c12c7564468fc9911224d48e691c921b0a06433aca7c6d50ff5653611183fd0162587aca5c207041e0344bb6985f02ca585aca4c6990dad651e1e4841e8e33207c4098718b28b1db42de87fab28703740f7594184e245eaae3c813103a1e7a475c7650ff523561f582d110761b8446a833503ea07e4ae348d591aa4d6c47588f507b207cca3e593facaa3dcac9ec8490d7552de41d94b708294be634288470e3d0576317850302664be20abc15d000a055ac9dc69926f14c3606e80d326195b5641c82272da930fe1f78c3eb273071c0e590c4abef029cb4a95f7005d2fee1da83af17f5378e6448de307ea3832674cc4119fe0fd4674588587de32d2c2cd88530b164de41c88351c5164d66938593189564ce18091beb2631884bac4f818c4a3e02a04c03b28114f3e17393cea39f1a848e7516b8c5e45aac6dc1e531b562f635598bcb0db08a4c36592d908a5f82befc7892fbd5fb63c497ecaa731f1ca9c57d38f0e5f4ababc0392ead3c763148f1cac172124b0558278f82609a2d9c7bb0b655ab63c796acaf17197cbc555d58f8657522b1c5c90ac555062e49540a60b0c1c982447bab2211eaa92c1752a4964ae8c28297226d644614d91788df71becc6158838866620aa6cd1fb23da420c893862732225364981511d861e4472c88c43b1e0a00fc8345907a60e10dac74c03f264550ee01f943b0875637e0259918a57b1d949f146fb8eca207c40b87f50d921bea95dd2bb320e4af41809090b1bb0a6c8c34d6397b6359c2aa8d62b18b6374286850f21a52f762a8855717b9294e30c89d914a6155452546fb903e205c37d99330f361fd283dc2ad20d722fc47c5065a0d60c44183830d20c941ae95c906b060641ea95cc30f257160dec1b92fa8df74e2cc748089318a64ac37d58cba262600e7549214a9c708acc8253c38896565a37dc6d50d2e64cc32798e908b664c424398550fe20224c0185c1319616bc24686610b0e64b435583ad0df6205cb0598e9308e116c318864f0cc21a5c35583ad0db22094ba99815278615341b597e706ba48f4b9d8a1315522b7cc6f99108df7615437d88172c1663a4c01808929c5637ec6f9780a9c703e4c2386d9104a538cc0a80250a9a05b4275923d2f02637cc82944d1c255e06bc08e50b26720947fd575b85365d6ac98c817103e1d943fb58dfb20a637ac97c55713e564b6c748817318a207c41583bf25dd64ae36a9918b253071463d57f380925fcab25d64b0ea9649e10685809287250c4834c7b98f609c46354917922e261a799cf33120558de3179636af375e6c66359259b12364c1f68c6ab24718ac21b59218c56010c28c9322b23f00fcbb3591da11e0a6c838591bb226482ac8cc63904d9645ec8b90d30a26431ac8bc5170a2a487ac8ad13124620a6c8c05913a2520a6c8bd48e385a2238ac88c2253139643e079933e8cb319641465905b20a627abc0d781184264362a88c28af03155cbc0590b9b960ecc607544d9072513438759098d420c9266dccdb07da30f2c4ed89d313d633e2a98d188e1320e438485dcaee3633c67e51cf8cb25dc28cad03123f20a848bc5029a05245248e7901ea05346548e782972051465682682992329473e151829d223142768a4909d0602473ac83d2bb06064af2c59d245202740fc15391389ff33fe4184830f20255e6ebcd8cbc91c709c44714d499a9262cac82d45f312d640e67d8c4b07ee3312c01c76d30056406a3e989da8be6272b48c0992d2163f601f98fcb1ff62346ab58fd8a1a4db26a3cd5118b20fb46a358e9b1d2048ac7dc51326d9518611d8420a32f0a8c14c9196a647518421d50e79ad2359c25e8d5a945f093c125832084b34c8c12c49d593aa28bc2aa8a36a1c30efcbc250dda1ba439c28090e0b1f30a8c810545d849204c404c945cb1ef3aa481a58f5870e626c1bf58f3870e0e6c1c258f18c5a4922c77c29d221963b600f8290a2d7189c310916ab1d7188c314862f253963a63b29828b1cf0a6ca8858e580724db299ed33d0c5a18bc90f58e38a8a1612c70d8e10a32140c93558e1a4ce141493041d78532075ac6fce13097a380ac6ed21f0a22431ac6dc04d0a3a615ac6ad431207a635480a5431b1b650c488658db854e0a648c258d9a07a0a9480a58d78a0a146490b58d5854e0a6c81058d38e4e1d4ac68c91908d9633e67783ed189901f6153807cb19b46fc90582ff226d632e015825102da0e12c58c3ed3161632667d8c4b07da33b28c8c8392da944568c89025a22a409480d5115853a0a8c88a5191a322450c14c9046a04b0a5c8124ffb8eca5c8a7fccffb06063fe2c63c33b3081631640b882507966252c61c817104a625203ec03700f9416e27b850d20b56306021851926d952461879490b0d31d0cc34487381260c04439500980824022c5fc579091d62f6313915cb16762cc64758bba2620c3c84558b5904a5fa4c5d8546a3834704c5a58bb89c64e92c5cd137237e0c0c92252a7a36e0c0c89551c1a54e470417f9138b16f1a8437d5887a36a) (ReplayFast.packedGroup 6 0x13b47aa8fcd26f20dfa273d8c50901138e26f843500063df465384811d9212dc7aa8fcd122617142e585c708be559c25984b50aea20944168207042a03fc9ab8ae51b5e5cb427392a928325f7468c944133c2376226fcf7d194e1204764800333be3df465384811d92000ccec85871daa053c48985cb0b8e10c4225844d15ca674c25794db1952138cced44818006329c2e585c70902137c22584831c89138e2e585c715ca07dca6888bb1bee2094b9697d52aed137e24080030b96171ccf18e450906329a240c003194e244c2e285cb0b8e10d4768845f09c62b9472284df09ba5cb425984b9090215e42b88207043250642964ed1886a000c65389130b96171c225844d15ca3914ce984dd2e5a186423f88bb041e16a42c144e389c6135c56999c68e9306c401740038b8e17346538f7d0e9238bc0018ec98a1a142427c8fcb0ae23f1a001c5cd0b8e329c3a48e2f318a17342e38ac50006117c23386531586244c2e58e35194e3b24272874933a63b4400a81b50b0616c40b64ed1829e17342e38ac50006117c23386531586244c2e58e35194e3b24271861909ca114c3a48e2f101207ec0fb8803005e01347688e3f02ca32642cd84930d561b14a5783fd1ab93b462e585c70b9a38d46538ec915862b14001845f08ce194c48984e333ce1862766c6891a0d3b262e685c71226329c001846708be194c2e58e3515862b14ce98585041a3a7e3c1854a8e93171c2e685cb2f0e38d2001c5cd0b8e172c71a8ca72f0e000a241c5a90a45000e7be89131eaa329c2e685c7158a2b0c2e58e350b8a38bc7e6845b1d92000c2a485471daa0834102821702fe19442c284832831000e2e585c70b9a38d46538e2f1efa244c56185c52b2e11746e88ec90006022c02480471832341ca208509216a0ecc76c82710ae2367ccf6840d316a38fc3a493791f363e54cdc8e9e8007244c65385cd0b8e117476485cb1c6a138c5628ac333d6083496580030b06120c33a86189d9317342e38ac5158619d4ce940038b96171c2e68e351c5e67ac7be8ca708ba565c272857133da38fc3a486750d125e542d885cd0b8e30647178f7d0b9632640b68155216a3b247688ecd00064c9acf6c5af194d67ae2e585c70b9a659c71a59e788f216bc360848eb06311e4c1859c7ae5a12cc25c847f042a3776cd28618895f083c2578584994f17342e485cb0b8e37746538e571c72671ccf1c5490a8e085441284b89c5b08d48c74ca78b92172ccf48e2d194e396ac0fd93d0f06607a716c7831c5953c6a7884169c5b37742a58205327938662da8e2c9bbb17242e58ddd33c63864cf48e5a9c333774cf18ca79092309611f85cb0b923864a158ca707f6309444c88f72a0930962e485cb184a07ec0fb8b732f66390acf1cddd047e17342e481fb03ee678c22585431c0e679c71699eb1c7664f442496190472177c60b83ad192e161c0aa83fb331d67ae6ee99e9908616dc2ef59e79bba679642497b2b3c764f41029966ae8f113437a84b89f9b14347e64ddd8b8e172457885cd1c72172c72b84351226671c6ee8e4b2ffa12e410a87869bbb244c7be84f30b8e17242e68e39338e573c6d985cb1cae565c6ee8af1086a5d1c3c38215028a4b2c0c184b909de60fc22f92a90092347ccf0c27121691e1ecd29357104a1e1c25999dd88ea186276ad9dd1f8e146476a59dd8a0267722a7c4b3096a209410a854eb3bf12cc25a881f041e1612ceec5051d91676e2d78e5eaacf12cc25a881f2acd67662be857f103e55f2a68c1b729a1675e2d7857cb3ab16a456957cbaf9612cace9c7bf0f861862ce8c6ed1175673e07d84b8b39b0064015816cb06b0054c1a46518ca21e1c30c40038b9a172400159bf8b5e13aa7aacf7d0c3e66fc7aa59cb8d321a6c2be4ed98a223b62ce4c69b0c3166e601f99b9123210eace3c5cd0b92172c2e38e57089638e2ce2c8473301670e00f816cb383112c22f49139eaa244c7be491d85fa3c02489c61b337d000e4898855123a240c2358003087566fe2e585c70a1a10dcb6d8558b37317342e499b8b37b019422e59bb8136028445d59b9812a11aacdbc141005d068642685de812f4b8c04b82df0342214acdac73106a166ce2e0994e908b211420f59b18d1a11bacd7c4bd2da966b62cc83fb299166ae41c85dca8d308cca3459a988161e1441754cb8d7e532a957d2af0525669e9c08260b34b1e2c2a659a3874220bab26c62d2c991cee39f873b105d132626499a19252241a399c7350e6620baccfc22307fa02c40e9580d8f7e6032ccec22f33370fe495f59998d061c5accbc15f02ca03f2ccace5f07de37daa22c0f32889664e1fd98a4b3231b9c1388864b31f0744cc6c89911ee104acc5c7810efe1862cc4c8070fb9661e1318386b0d71b0cc3559858d120f2c13182cca817212ca0559838dbe13043875975845e65d2a1ec22f01d220ec36f84c1287966063c1879eb2ff1e0ccbec44b26ae085425c597b8d065a7297ad51b25ea5042cbcc79b0f3a19841d693790fea1b643559904b2ef08bc03c9975a8f20462cb9c84d0e3d5dfe425977eb2df19d4cb759718f761edc40e97230ec61d84bd8845126a165be33f9350b2db20fc3f9596b8896573acb4c7572e45659e3c1854c8107139c2c240818106000404049438a2e4bfc2cfc9430b3d659642485deb257))) (q (ReplayFast.packedGroup 6 0x16dc0ff45c5982e08e464b87871c3115fecb281fe8a9f07fc258c8492f6d07fe22b80030b9a172c2e38e35096207fc2bf84510e92171460c85cd0b8e38bc64c8ac51586172471c8747101207ec0fb88030f36153c39b861912261d9471f454f8b96171c2e68e3525f637442a78f9509ee3e822e2c5cd0b8e30643af85c70b9a2b0c56286190b9638d42e48e3909ae4bec6e899d30a9e135c2e287830f3656a4735820d25e61a7c2c247498962115c2e685c90b8e38e45628ac30b9638d42bf845133a6000c3c1874909ae1d64ad48619041a11e42c2474980061d6c2e685c708ae38bc2e58e350f0615fc22881ff193212c45628ac30b9238e40018747101217140fd81f71006186460c81550e9239a476d89131c7e4dfc4cf86971c7a1c1476e491392260ff41fa8d5d1bda0ba4b5e4749983238bc64c87470eca0de471f87a71226212c1fd8e08836b06d43a4454f875a0ec42a78e090f06212c3d3457f8962115c2e685c90b8e38e45628ac303fe117433a99d308be172c71a95971ba2000c60c854f0f0617342e38c191932172c71a85c91c7217142a695df040a085410b8e2f02aa1e6c97997f31d81153e1d98ecc83ff115c2e685c90b8e38e42d881ff0006115c2e685c90b8e38e424c854f1bda07bc3e381ad06e60f922a7c5cb0b8e173422b8e351586000c2e48e391bee12c456295d50c321e2c35581ad101217140f68209046e38242a78e3f0fd61eec36486d5105e38f46ae93a511aa367a2a7c0030e8e20240fb880307de0a1e23f87dc83ff000c22b85cd0b8e12c406e8d5d03fe1aac247828706060c342a793b11e71153e2e585c70b9a38d45628ac3018e036496585c91c7257542e287c72c3a5d042728e2f0a9e3eec7d685151d850a1e2e585c70b9a38d456185c91c7237dc56295d50c321e2c06380d9259603740d685c5050e1f1cb0e974109ca38bc2a7857f0e370dc41f2457f9e1e3bf428a8eb08a9f102406c80dd018e4c3407e97cd2bad0a1e2e685c71aba37b49d882871dce0c1c77b42878b9a171c6ae85c91c7206b41bd837103d60ddc1d382371ba2306470483b107d63e3a0ffc5cb0b8e173422b8e351586000c2e48e391bee12c456281ad2baa18643c580c701b24b2c06e8d5d03fe0a1c1bd837103d60ddc1d382371ba2306470483b11f463e3c24583eb291237b2143c5cd0b8e03746ae80d9018e172471c95d5035a2b1456185cb1c6a3c5c245949f0afe52242728ded05f200bc773828705a2367a0ffc0ab0006115c2e685c90b8e38e46fb81ad09622b1456185cb1c6a07dc0ff95d5018e037406c86191aba153c245949f0afe52242728ded05f200bca0582871c1220046cf454f88ae3f4431f85cb0b8e173471a8f0508a2240c7ef8855088912c600186371eee000c3198e5b08ae000c31b86330b9a171c38d8e3c895f55ec3ef445788ae137c25884af08ae204c0018747101207ec0fb88030b96171cac094930fda16a46548e5f1c8a212c70d8787184d12c6b9584af88ae12bc2e485cb0b8e212472b44af89be115a23fd4ef257d115e0018ae508ae1cdc23f844b0a9d11fe00184571db212c42e485c708e61d7c725445795ca000c22b86332a6d115e5728ed108fe377476c84b10b8a171ccea845688ff10d421984312f95115eb968457338e674c30c847f11760864257882e9da337745728ed90962000c2e485c71daa392a6eecae50896172425885c71db23df47258ae52fa63b645728f7d0b92171c7688f5515e22bccb9684b9042a11d46ee4ed19da2000a7aaced90b8e17247be8af115e62b940018f551f36153c25987372e593e6e2258ae49eab3d540014f7d95ca3dc6239844b2acd3d5631b848e9e4711ccabf4ae59e4612c476c85c70b9639145728ae70b92395c0018f71301a11cc24786372e5a55f47aa4f718b92171c2e58e5708e617242e385cb1cae1134ab34f55b3a6186423f85829e473b642e585c7096239142e485a91cad3b662ef85b51db212c42e485cb2e56390a76cc6bb040a081ca414ed58a36329a764c473091d37de39a87372e7930960db87c707c912c661285cb0962171c61384b1184a37dc0014e5b8e0a3dc26fbc5cb0b8e37dc6548ae515ce172472b87690eb65cb45728ae708e6524c259844d33a537de2e585c715ca2b9c2e48e570e8e20240fd81f710061da43b2875b1cbe5cb448983f507fa37dc6b68ec92d79309625885c90b96177cb958c250b6e396a764c2e933164cc23c3c3fb1225138e3c19356896312c42718215000617242e38ec915e62bc422587871da318cc22e4ec989c6150e10386ba895f20742a184ae896312c4239954c8963138c10a882509621532489c59b2ae22dca271c00309c655444898737194f112ccf14913904a13cc22597b08af310cccee44e7886618dcce444e3a586207c271820d08e6638c25a44e3904a4d5a26fc817102a65f222bc6070c16115cce340038006212400197b7194d1206341871e8007329c7aa89131efa172c2e3800309023f3476484df086a138c225844d15ca674c27388bb2e5a112c40b88251d9212dc3d186892f16172c2e386ed1cba36bc3448d19105a17140fb97dd0792376470d953904e265e4cca8f2289cf139c00180ff0b96171c271844b15ca137c21a844f028200bc02884b10b8a086424084f31226329c22699d31efa) (q (ReplayFast.packedGroup 6 0x2a944e294130e3a2ad425f823101d2161cc4486c9157a20d42ee894d10fe4be48b45a0186aa0dfa8b4c9c522d20462cccc231106a17744a58899086610d41fe999f329a52940cd8ab10f561612c44d4133077211cccc471d938a2134b89871d20c716dc55e85a315621ebca7b8a0f033e16d45548587005a006c35586cd091a29141fe80b1333e225c44f8939133615b43f1816d0a0a14048315713a9ee00a400d8433091e124436680dea827504c0399888a8272ae4a09883910662ad4cf48abca82747645528ab90dbe271426080e9086260ec55e9713156a683408c888112f6504c388583b938a2ae48ec8aa50dbe1304074843330762ad4d0685b7023222044bd9a010e1d60eeceb8ab1098203a4118811910fe25349c385870b122aa43b1983ab4271e0cbf45a1187ea58c2d07d9d7156168361119955141d675e21984350f76675a8ecc6f923b1682e54887af29a22ac2b89c0e9098208c408c887f129a4e1cb8995030b0e68265589a05141d47662188433020a12ea8b4c9c513ca01e451547fda3b21ff48b451d985fe0c348ec5a078dda12cad02c1ad2b21655ea7b80dd32ad680e2aa9a030f062b32cfcc431086a05d40bb99f8b4071554bf48acca24704148915a018d56123acffc0d333f567f61aa8df68e9318ac3a459fb88661242cfcca831faa2b32212c3c30f0a0e9c1028424b38b1a0cce259f7846e07aacfac8512b1d5efe1df97beb3e71fbc3f4882eb3e3121c45d59ef845a08cc60859ed8ed21e92cf5c73b09dd679e1f79630a94b166411394a48f9315cc3e459e18c6e1e7a23dc5a908f55ad621884512d6a3a7acefc6970d3220bac1bc78f306d677636986c50c31676e1fb8b32b3b34e9430c869d25b56756c4298d1090e1492ce8c1a9046a087409280bf2591672641f87a6b10b121c29658498d2e1a74a3b4e3b8ed218f2700c4b71c753216c249885190a0fec700588587da6212ce3c1e52c295de65ac97791af166e6ac58e3ab36f342425f8d24b36b052c97d5995840e205c96d59898aae3972cbec50f29bd65e639b84ee89b71e0c26d595d904a205c3d3516bb1d645668b5915b0c3a45623abc7570ec21862768c84b1da143becae90e90a1a43bacaec50f0a2249d2930d26109f2499aca8c2f705e61a941f2594b8cb61e0c22c5947b20e1adac9cc7d5324149b62de852ca2171e141d550e3a4da143488583770a1e438a885c50f221549b61ba837b24d95ef634e97bcad4318acb5053118c1a4c42c7cc04b04c6023a936c50d24d9638e158826c8cd318843238668b0c7618c29658e181aa4d82c68c73709cd62d60629834b05b0ca404f8320b01b0c5cb8b57f786565e2abf9c2b127b55f7602181310a1e06447f84c099eaa3022beac815104a1c7abe5c6cb06413c2e1e88f0b05bd5ef6b8582f501460d12b9ec48d03d55c86ba1995ea83b5e2c428944726024f7228ac0430a2a507260dc4bf18355b7e91a850d24295a7e07c8344acf703ecce855c58f66153aac0c2270b1a1772abec69d06365c9aabdc8470d065092ab8c1fb33014e3e9c7870aaad31ca4489541ba836055a955d2ab2755265e4cb913906164242aafc78f2f79557622599cea6230b94988555186ee0dc4980554d8c8e59caa99c1972d3d54b602b952c89a30164217885510a61344b284e3b9c764f72a96c29d2cf5512e28d944aa9cf4eec33554db8c7609b2a5bc32b2e9919ee33d998aa9070a449dc806725b504e609c88a4a8ff1c9cb26544b8e6e15c4277544181d208941ff85cd313e5b6447e982d2881512607485cd11f223f444a8881040206640dec1bd0225510647d897711fa2494440883b045e660c36f80e90c3a129c08b868d016202b435c92d533614ebe1f6947e91870c1c35c88c3272d4d5e0ce83f503a54cc62c9961ea61b0c04b3e52a98a265b7a94cc30b1d5143f62b89646a1bb2f9474a50b591fa249426086df01d2539c07484c111fa23ec4408977022e660c05586ab09293f7e07c948c9fa31cf41b34fcd91320732465c4c132011de607c97208eeb23a42cc87b1033a53ec1fa963f2c624cacb0287750ef2232a7e5c62d2a593f1e31796de9f770124cdb4fad880605d44424fa3841a0f927d0c837033e164c78a4f9b81d265427cac0e928925ca27c7c5dd2a6615ba7bec3ed28fe0674ae24f7790965f827aac84b328d213e427841e9e731f04bfb4f17847657e2787c44b30a93bf604698429def130ca2593869dcf17043fd4edd84e2039c370886529ae046276dc297053240c276cd8f922f13b563b287a49da30f0c766c7850f4d3b0ec7090dc9d8304dccda4eb18c46096a735c6770d02186205ad55d016939a624899630931396ec34964706fd395e24e875e9c7b093ccae4e3ba5f6214270cd5972f165ab26fbc785074d37b61ab83a29bbb207c1f24dd18076071405d4ca9a1fa143c27d9298984f08ac1178b1a982f61ac3fa4ae5875e09c48bc499fb272417c0e490849227191c1c5829f0cd6257445c812904f200341a8480980a24dba401c2470126214a3c3d55f13211d7ec688f048e931404b6f940f31a5171641b86b3331252da2bfc7632e45153e2c8956888af08149a441ff8f06151a0fdc7670eb218620fbd94b275d000e0ff823f08ae000c3a388090b9a17240fd81f71006153c703857f0e9238ec2e2993c8e93) (ReplayFast.packedGroup 6 0x14e44054a458546537a515d5c32c25283e11f81f293cb02c478a49c583224f9a4d6c213105d097e317825e92eb1e141d24137826e0f441a992d1272d246624e975912325042491c1ab07c10026313868d0d6a25944b6890f1216002421d47ed80460bda3edc355074a0e8c40e8fa28f6718bc12e4779aeee01fa343c81d10261e8a30bc83f3129134640e87f483e7185c55a85c709a207cc55e802314c6101421986ef154a03cc3bc87db0fda283c11398830f66123c2498aad0b7a02ac3438aa9296627923f6d9d7005217040698e688fb707cc55e802909a21bbcceb8ab10c2e2ad42c3858d12ea39a23d9c617156a15544f2477983e62af4ceb8ab109a2066c0cf8a0f0b82588a377c43108666152343c431086a3f543ed461789a207cca728abc89a307cc55e8029003610cc26886870c2e1bbc06f46178c2e2ad40f985bb1579185e0f98abd0d0e4a8c55884d10156008c30b8ab914c6271407380290c1e08c494495af022e163443d8a0f26b603749c882f7148a0b443bc468789a202ac30b8ab9138a008c53185870d0e56bc55a44d183e62af42688ab50b6e67ea343c1f30b6e2af2268c617157227140118a630d0e161cad781f3157a13442d78ab089a32714011861715724a241188a630dc2161ca2684d110724e1ca8981f32dae18747e2894926b6219432393910d1e24e455e89ad084e170498b8a0f0f66263a3bcd3b515211a1e30b8ab903e62af421a92a332b62ac435590630b122aa43b1852289a3271494482310c2e2ae441c802314c61b8407381f3157a26b42138587289a4e1cb6b95a112922534a89861d0c8a4d6c490893910fe4e44a4e811901261a5401993170d7217042d785bd12ca283c5588aa909a2571230bc1f3157a10cc3648493138a07cc55e801b00521fb42db8ab52512170450782230c2e2aa40118a6301ce02ac06f852b154a1a1c515811710f64d6ccc88a7f0f0a1de23f6c1f3157a1b24491461783e62af436484330fd907ce0f992851fbe2ad430b8a0f0b0e162c97c41f383e61aac7ef8ab508664a2493e89c4a513130c25f8ab90a562a92942cfdf156a20d40118a63250a271407382310bba253443f92890156045a944c1f30d5654d2942c1f30d5610cc93ec4930c2e25d60698a0e8ef31544bf48aac83e707cc55c871d88621c3e341845c83e73f7c55a927d0b0e418c3bc802314c61b8441a8617141e1c742d885bf15622aa4387944d12f625d40f988f312e2548293ecfdf156a185c5079a051562162c831861733fe283a3bcc431086612f43bc50638046298c37089c50462130ca264fdf8c2e283c3e584330b72655c24849238866123a3edca7f02ea279238ec433086a1ec4d0546178fb6008c53184050c2e2ad42e38835044e1664d098aad0e3a2ac40cf87af2a8225ec4918aa50dce2554299853b25ee15b2491c4310866615422e84b3138a198434186d91572130c38847db8046298c218843301ce03cc4e28779b0aa2a9238ec71d086a16a4c6b471d9552185c55a855134262ab230bc6171572684c556877915521f6c558871d2c1627123edc8490b466194ac847798b6a666238ec5930f5e067c2e482230046298c07386e1106610142188433086a51442668957127a24ec3ed88a511ae248c1fa853f27225ca495083fd1331185e0118a63080a10c421984350a562a944f285cd01e60884b0589c52e26161c2d190630b6a2ac42498aa9033e02ac0aa81cf112e24e4430945102ea1c72295c4310866681a011c0230a563f7c9c68abd297a2a443d88a0f0c2e55ec55c91d9154a49f43bc80d5156a12f4997950b294949f6011852b271a2af430b957b1572476455286010c1e10c42198a450dae1acc93e9285093a4a22a5ec617004614ac7ef938d157a55ec55c8833141e18043078433086a53445588593297a291436b86b3092602acb0f822113c952f62958fdf00464e3430b8abd2af62ae450791d9154a10d421994d115620b843bc80d5156a0c9411384bd0d56578a30bc52b1fbe008c9c68abd141e03e41fa83fd15222914a5e82e1067e207c1f183550c2e098ca09c0d5063d008e295938b341e3f7c5079413156a1634113802323b22a94c41c6ab0d922ae436f97ad897a5132a09d4e50a55008e29594e50866008c55487ed8b7a123a011d53501562ad47ef8a0f0b2e13ccc41822723b22a94219848f0b5e2ac401197071132252cabd8ab9097a66aa011c52b01f2504c5228fdf141e103421883f115221bec1a2845f0df600b4011860900360234a00829102da5eb4c79835504261fb4cd1837cb107620c2954fdf9fbe14aad0dc84b083d6866114952e87430e841485a1781564d5ad0ac55534262afaa9ac433092552cea599534b41b1accb185a0984064d22210c237084114ae7aa852ab33310d4c6bc76b0a456226409842295f31b7ca2685990b1a2be2a93c55513a5504e014860f103e1ef417c92daa54710cc21a95268dcb1b94a8146ef8daa123a295c52b0dde504a94bc86700fd45a617083248fb710d44a08939114226540e898d727351c7653f8fd5155914aea0989c523b22a94219871d156a12fc8b4848f046210d435586cd0d92291455e88353112252c4b89999141e6814558858b0f5e1f6c3a392972546140455481690a5566662cc9998b113540cb079a08a5f368145585169a3b2))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc0df81c30ed600a421a852906ea1e940a785870c261804307860913d61a243418a3115d62aa4113856d076a0fec251985a8adb20e4113802303e619245358f17097a272ca8095028387070c50a45378a6a684c09cc5d70c2618043078609084e04e456645358a6a16d42df8a1b0b522bcc29b8b0134262b9c2c389f10ada2b1455c893a8bd3157429cd6db087114de2de853581da109cd098ae689ab143490b40298e3a10c401484d508b900a6076802915fa15544fa453390761c4226ac0ed09aa14d453884050cc200a42188433092607f4c2a8ac501e614dc4bd85328a6f161c21389f1088616f42d482211602550457945338d5614cc3858833160216f4213453581da135401484330046124c35585330cc2109c4f885bd088608ac58083fb312114ce36f86e1158a476453844d58cc200a42c3843309aa14ccb128ef68a6715544da44d58cc200a42aa80ed0b0e10cc37784930d56109c4f38443044e11c2252c6231e7500a6d09802888e312f436f8708805300a457380edac1607f2014c029159a184c300860f0c1204e2014c5bf142a00a42c380ed03e62aa41a48470894754ac548447187f610d43b5852906fe053c1d68a912a565e82076cf1703f900a6d09802901da2854235c5bf159a184c300860f0c1227ac2ab85b915cd03b601480ed084e110e2df81c3aa4e286a0dfc1690ed64f92076c5b513a6154c2dc8a128053684c01481c301da16d456640ed81da110c50740ed886a03b40df9273249e43a427c837324e9110e1fd85b715dd070e01481bb0386110c11f81f3044a0fb41fd83f708e207cc1fd81bb005a006c0b6838708d61d945704471805a006c0b681f3075a0efc2358a9714922b844f48a830f7a1d949f199f90ef60e5c56f88df11ea627a235c4350aa648f43b289f8888716d401441c38052202c2da872b037e161c2db85a315c22b3c3d781c303761cac0df8535005a006cc5183ad07920efc0f98a832f421decb1e839683871cac0df8ae1086a110c0e1846b0a624544754960b01622722235c431229e4944754836d061e07c4a7a81f2888710c421a84430a6249441b990ea888749541b990ec837f10d42214029b42600a421381be888703b427b850d24aa43b41b9928a884f109c56b9a0313d1109e2a8855313e106fe30986010c1e18245668ae70273155c4f540ed886a13ec28792728053684c2c38433086a03b40148ae715c6089ca6885ab15322bbc3d89613106a0fd4abb88e9029e26549f287470fbd00a607684f3135e04e440580290c1e10d40df853120de429c75482fd07ee0bfc01182f720fd06fe014860f086242948368ea905fe0bf41fb87ed20f904e62798431086610d409a8139037e4a6494a8531251d06fe2188433086a457c2989164827307142798431027214c40df8521215a4a6487841bf8a6213cc21881bf22aa4a4c185803d28fd06fe04a8431007e10e4481890f08de17a42f9936d22c60c2c751413989e610c421a84d50a4204e48b09299252104e604a81c5037e089c2e584350a6e14e409c883507fa109c01f8ea90872459c481936d121e5bda213c095086a455c7e1929b007a1f3c7e5964d115a17cc48784a308e104e621a813922ae4a6c01e862d2c963f2a09cc0950b96109c21a803f0872240c484890f12b211bc23585e90be617dc22184a50e96214c7f7813889ab071421a90f7253242ba09ac4f3086210d455a80950e5600fc21c89031212243c495895908de11ac2f485f30d221a4c09a927b093a4a1a09ac2270b9613cc2c385310a6613547d88133026a074487588970a4222ac93f88350e951cae21884350e5526be2d48af28e5749cc298927081db03b4395856d158924562188433122a61544e54915a99214ac575472bb42603b4395480b886210d48508531214514d621884350a6a14e493d477d87fe550455e472b8c921554387c56d13cd192655f856d8dde07f6218845f08ba1a249eb40ed833e17242799a130b0e184c300860f0c1216f4076822703fa008c0f9870f10162bbc53587af106a583c20286e701e627ac4a489532b4224e443088ab1f5a15b402d86490e561df448a8448901715543878227033e3c5c4da80e913f227743d788350dce3e3c40595a08e1f12f425f849f0aaa26d49c289f4893f2bac9c289ca83fb10c40fe8aef093e159e25e870f15d5127e1fd883d044e067c9fa85dd029e252c9f289710e8e298a0fec83d07fe089c0cf85c9086210d42aa89af156a07f4405927b0a6a159c430849f2b11202e405849d2b1107f655a8431086a07f4252856724f526be1fd89f883fb07f441e83ff044e067c2e4849f28d503b60cf842708622b9c4d78b010f5e24ec1ff822507f62ad455e889f11e655040e881d30ada129401d8133229e49c407689031f8d2af647e950495730fec55a8837044a0ffc3d7819f0b9205dc24f8ab90402229447e8899132606440e84ab98862129493c449f956a10c421a849d093e128493d82010a66255249dc7af033e1724218802314e2101437380f313e205dc1108911114a24ec2b6853312aa20cc22e868315f92ad62188433086a49dc298928293a716e44e94ab18f0a1e8a556c299205d2aa62de8aee954b452c8e88301213d2a46219843527f229fc54c94d115c529fe112819f03a1298e3d788370fbd202e49c85cb0a62) (ReplayFast.packedGroup 6 0x29c60749974938f26f412b8a0714e2271c4e64a71937a095c50384c309822b0a537c9bb09862942536c9c313820fb44db4a6ba99251ac4e3c4bd138d299e2cc946a94bf625ca2f96d294b708ccbd64a5987de2902526ca4d14060fb45204a4d87d60fdc5054a4994862aec1f98a8e947b291c1f58a929463295455b83eb153d288e128824f07c20f8c107881f1c79286e839906905323ffa50ac22f0045284e1f79958941f0ed4cbb4a07820a1be471e49bd84ae58d4126824f067e081cb144951a1160c0489844218b7e05a4296425784ae108451e824b049e267c4a891c0933f092c12795c892a3095c2108603004e184400c8a0f14ea1b5c3e5848d241248144cf8a0712a2037a4cfc0d30b7626f42618a6e84af108451e825714be0fac1fc8a5b133e29e2507ca0f140e092c12794f701a6122c53789bd240a46d4894920323fe12fc04c86950ebd283e2108027003206ec06f848d0d9258b453c8a6f0b324822210c24b049e17dc21049f98496093c190831f0d5602ac99849f58b0e177a4cec0dd308910864ce842113ea66cc50349f58842267c52d899d04ae297c53a883b04a2092c112819d07da0e141bf814f075a105c47e889f13e927763dd87f6884329e412b8a5f0842281c1fd8225133a094412589dd2f3e23f444f8385029e27e452d864914da164c53f49f984ae297c1fd8225033a27d60e689f1815661d24f4c5870a5927764ce825104962772210c99d04a2092c21089dd875a0dfa210c42114f1276e06e98748843277452d87b104ae297c1f7899d14ea20ec128824b08420e140b489db14ce08ac4c988f712e21f842ca858f14de29b406e85a6933b095c52f89af14f226741fd83ef140e277452d499d94ea26bc53c874704ae297c41d824b049e27a450389dd14b610843d887dd133a23fc4f88993045e26f4068831e93e3095c52f8251049a0eb44ed83b112ea29624f4c9af14f21d1c12b8a5f13d229b44f889e693d3095c52f8a75135e29e43a3883b0c92296c3d889e90fbe27c64ce89eb91fe54124f4c59b0ed6299a4f3c59314c52776128824f1245274e36a832685b30344c3a425784ae28f416c8a79135f092c12789ab8daa0c8216cc2d913a51086125824f0d56037419342d9935e296c3d88257147a1084125824f13960c8411f89bd0d5629bca1a86cd14e9095e12b8a2305fa0b6452c842104a2009c126801910960f34b0389bd2842281c06f80b120ea42641c5909684af276c16c8a59084226bc52d89ab07660f2412b43a584a247721a5c24d22f5095e128824b049a093c89f924b2392095c8c642d98776094412682d7874a0e8c40a845684ef20cc35987dc84af0b6416b834d0696095c12a827688430f244d78a5b04a2092c1bf837d084229e41fa89d3a816281a210c76d084267324e5c24b049e504a4e4c22900f206624dac8333419224e1108893022926be128824f07c2080cc4483e28a4f16d42934649836e19224a8ca79135e299c3b694e514de163453687bb0b0e25443fb49af8b2e5394537499f84a2093c9f74951907e29e23ffc83d32e91f9641b84148fc71f943ff87e292770b4437094530e1524561108599032255da465c81d102a68241f241f7803607da405c65505724f323f6c01b0ec62074cb797228f9f0f941f086a52e2d1de611984bd0dbe183a27dc4fb22651d2e3238623053619aa395c62f0c4244da38ec8372da21052240c84709011c3e284850709ea4a6a377c5910b36165c7324693933e4232348c227044a088c5bf464984a2093c3e383e88c2716643f0460f90765192304c4c32a11180642396808bef1b34190456d908e1a143d045678d120b2a29bcedb1db114d648796908a57251ca6b88648a03207c3fb44a38f0a127e42497e488d70ffc0cf8f34888708d406993b2886b1ef4219c5bd12a10ea63c283a8886300e43bc4427a48648dc280921883fb20743fb41f38456627a0e1d2e525ad06fe8d99127060647ea09cd1b3224e0c04841411587ea4fda076c20307cd00b60d599f68037684c00d40238dbe232a00dc02301da045457396150046666408a8a150c1e1824300861313d6008c016801b086a2b340b68155220a43e427a90f6822b008cccc9965084d03b601199990271008e38e9a13004614d42aa89f501da07f437781150dbe12f421385870862110c22e86612da904565629a1513cd00a61fd8fa08047008c25181c315cd008e2358a1509462b9c11381bf03e600a4218843315de04e40118109093e03542d49855149a2afc35984bd15f1008e0df84a315ce04e4577883508d62854113802314d600a405585870c26180430786091396039cad785a915d614ac5718abf033e12fc4f592d9031e0452251ca0f037f11ac0df8aef094616dc57344a3837e2bbc0e1c5bd027106fe50a860f0c12180430989eb045600a40558587086210d41fd81bf15ce04e448a876b157e14a40a7856726a906fe50a83fb106e183c30486010c2627ac1158587005a006c21a85b5159a05b40aa93ff2f92168c5714137a4c2143427b926a826b1cc409b4029b42614dc29a85d70052161c21a81bf0ed614a41ba87a50cc2070c11384a30aaa1a24341940113ea0bf42b689f90bee0feccd6872b156a202ca35803f026a12f497a94f28bef008c4ee870f0dce66ba2b6c5bd0a6d128e29a85d73426)) (q (ReplayFast.packedGroup 6 0x2a9c419972b154603cc29f897326b612ac99f89bc895705ec07988330dc21014255821f2b0914fecc19671138512ae2e689212c7e218429f84aa85b7164c2cd819d0d5605ec112950511fa23d447d88e912ee53ec4d4832f0c960b6cb958af49353092c126910f1d524662325c925106e05ec128824d04e20cbc19682db15162b1caaf85cd122212ac574853f2c7d0b6e41b824b049a644c385405b82f626a45148a27147220dc11295050f6206743708f7d131a23f447a88f705b6164c492935b11d225c451996132e5628bc51686ab0b9a03cc48884ab288a62443ee963f00b6187c32549f58496093c517848d063d27ce4198a6a93e326ac0dd975113e22a3c513950511fa23cc4fa89f326a6168c54d49f5909a166cbd98a9493e321344d589f513f227c44fb859b2f662a9a4fbca2913ee27ca4fcc9ab0442278a4f9c24b049a467c8a9962d053227cc82849f7833a4d5c44b8939292e168c55749f5909a27d44c6d50511ee25c441b819d0496093ccf38a231e2917864d588c703765d4452b8aa10bc2092c12783212412121c90145e1833a26ac55d822502f609441268587131a2a34aaf8aed0bc22bfc2c6947115ee23f44fc8ac9122205dc4fb49f988e6176494045e184a209342f08205075620542ef498d947605ec1269940918f26ac128824f0c920f8c1f08a6d0f56204c0cd82030356263455d8a3b151a2bdc50f83af044a231c4fc856f0b0e16342f18afe93f3250447f9337313e2bfc2f28b02918f263451d8a6d151a0f3c0bd827113562aec128824b049a093c57288c722f52636128824f07c206ac101819b07c6204c53683cf135605ec125824d13f227f45048271150e283455a8a8115ca231e886916f22ee4e5c34a80991f26231c97190b311ba22b41bc898d23112a060bd8649142e09c41268ab91502122454c4a818c920f3c30a82510056092c126824f2352444c8b9918b0fb21f54314868f234e46ac540984b23492ae6245917e956b094412783e103562a1cc398a029533178c50c858b13165e74a4b498da5ba2632543c17b1356094412783e1035627e44fe8a6d141209c4324824b07f6290c5578593150e0c7c1268a99091a460a54cc3cf04960934127911922ea46bc24491a9272e4b8c4568f0123452a1e4d583fb14862a0e127824b1dc92a0639896631e75282653e83fb141127f651483fb13f927e64d5817b15062a0413889f914412a0e128824f07c206ac1f187ab14da19241258a7d147e2a1c50482250b262a62540c24d0496443c128824f22e20f840d583e30f5619241e789ab15022a0c4fcc251049e0f840d58649145228cc4fe8837044a27e254ccfa1144653d2541c9ab079e1924128824f07c60f840d5824d22e2080c0cd881302f62a0c5068a17106e0ebc20a88fd11ea23cc9ad944515322664a4b4a998b0e162c2f18a1895070934125910f049e45c41e78a8323422a648cf8487233646649cb93811e012aae11294f49533094412783e104060f8c40986490b0e16642c985e315e12a0e126824b13560f3c3248251049e0f8c3d583e1035645c48878ee51503290c5108a4f14060ebc2c982251f421c74a79803d0c5a669c9d04a6d84a2093412783e307c22074bd546098496093c8e043c18d56182216bc251049a0f0416b4a6ba71e568a518c2372a45288e35580ab064d281e50580b1138127ce0108019011d273e010824b049a0064894917b011e273614c90328bef092c12785f6938f037c4cf49bd94fa557c55549aba816094412583c906fa0dfc3b599cc84af0efc128824d12e905ee12b89bd02f65dcc4e38abf097e2a644e7417b937a2a0c12b817b04a2093412797732c6a4ccc19f89b9104a1b6440b881f139e038410782072b4a0fa4bf189c11072092c12789c3046626ac4dd83eb237644c418199009357270c11989c1137e171c4d5840304a20934127925323a62ad48ce49ab93b629b2211c589154d05ee0bd8a8304ae09341279635067e205c103893f084628a249fc3cb0d1257920bdc9bd046204242e38257140e0934127883d139a05ec49f8a6b28e2288cb1a833f104a1b6407095a515722a0249fc9cd0ac7094412791e107a246ea0bdc3cf081e092c1278abf153205ec1f78a3113562c0a0bdc0e9046209341279635067e209436c881f041e0854ad28a8b02f60ec44f9417b907a0ffc49f946911fa161c49284a9094e1104234854d0b062ba457a877b02f6158a4e6c257137a2734128824d049e58d4999833f103e60cc54f4abf940e09341279333158d273641e8231140e09444e6946b28e2288c5498649158216342c58a112b722b22511c58721692736503824b049e288c54989cd148261d419080ab0d564f1a4e6c24b049e27349e38307061a44824e6c24b049e0c141859120937b26f412b8a0715862a0c51b8a9915f61b7c2e68251049a093cbb99635067e27344e38825102e207c070820f040e56941f48a89153a2ae4bf18ab29573100c128824d049e20ec11791e12376460455ac3d315530f541c7839127a92a66126824f26652a0e12b824d049e4ccc5414a978ee20eaa548c83733392a0e12b8a072ee62a4454189c7139e12fc5634a838496093412b824f052a00645414a9184ae5dcc14a89bd04960934127801915f6271c541d41f269529e655989e30aaa2aaa53ac6d90c1d) (q (ReplayFast.packedGroup 6 0x7542c3839101a2016c0bd84ab2c5a08f430482d11416166cac28a948c13180c308805b05fa1b5c16d8391069603444d5824f23ae1acc54f8a1d156e53ecae1950489570b6c0ea839101a2016c0bd84ab1416166454e456f849e46d216dc17b00b60b6c255c2d1049e0d2c8da42db80b626ac1c88a8f01a220dc0ea858706960bf430186110c121b5ca7b8a9d0fc206b4b1189c1133e05ec05585d92985075602d824b049e27444d5839105b62a3c0ea834b01a248242dc85b1153a2a6c11994f285b70d2c02d817b049e26320eac3910696016c0bd824f03aa546450541d589560e441a580d100b626ac0bd81d5151e0b440ce94fd11de23b4474889f11ae2654ccf89b513862adca0296e11545075625583910696034402d817b0496541447e88f511ee227c9ad88e9119e53f432482db06120c0c0ea91530b522a54287914c85b7016c0bd80d12a0a23d49ad88f7119e23a4a7e864912e223f444f856f0696034402d824b22a60c0416d464989560e441a5805b05fa05ec3018611049e4754b708a930c92475c18986d7280a281a324c39101a2016c17e824b004e093c00c86b320ca2a7c06f84892cf512ae1c8834b01a2016c4d5817b0496093c25588111356016c068834b072212ac0bd824f0c922a3c4c6c2d123aa15be4c6848d0c1112ae0bd8a0d142e282c3d782d12956069446a88ef11da23a450e88f311ae23d42b796e1095611a4b3d8a1090232abc54d883705a24b04c58830f223d19260cf834b01a2016c125824f106e089478a92b929e50e464db8251049e0f8c40983e10356192406883910b0e516c4cd859910210e46128824f07c206ac02d898d01560e44068883703360f8c3d5834b04963c544e589d18d5647024e5d4f5045627424dbc05b04a2093c1f081ab06960bf40138019138d266e50b858b143120462c98af0872326341c886098c12016a1c8c251049e0f840d580ab135628340688649155e164c5368a7d0406066c1f188130f560d2c0bd8405049a12342f1925723aa467c5598391065e20d4408498d8696267c02d434b81a2016c17e89ab04a2093c1fc83fd1492248c50640d180b626ac128824f157603441f583f71542248c50f40d180b605ec12780d114760d2c1388a8d14da546455040d187960944127817b00b603441688aa107c206ac015824b00320df41bf876b02d90346128824d049e45c48e391c90716034454648c791ea4d6c47e840501ce08bc4328395040112ae41b99592a0a26da1c9c24b22510b6e128824b03aa12ac3f1405b927e016a068c251049a0ef44ba405b93560084125824f0032231c02d82db1452290c547987507265d44068864b131a0f4488d8299011e40aa4c6c2510042092c00c9125011e2ab2325c251049a093c8b783d122ed0e4e4d5864b14510b6e4cd89cb0726231c4d586150496180c308824d0c16295c52082db106e45ec7a79129052e105447e88f5131a08ac4ec499b8726016c46389ab13ae295c52089bb05b620dc11799591e9e266a4ebc9ab30ea192c06e97508c97092c127824d22f644a48da991b05321a5404c903308b648148ff8e5724010e4e463817b080a0944126824f14762884513864b106e272c4dc917b1e9e46d48ee80e7045e284c19783d311fa23d4100963f02de0e4c3b883ab144926f62aa8aec935362a4559822d13c50b6e52c8a4280b7231c02d89ab05b6092c12798750642122c901405b80b6231c4d5817b04a209345218a571442290441b83ef069609c451f955f1496172cb0589bb045e266ccac405b918e26ac02d8a4314ae28845208a51106e0fbc2e3823328e2266e47e88f5131b05ec2028251049a093c8bd91b523ba09c4197832d07a628fcb1f82010bc31dc4c17405b918e178402d47e19542162c54d464b94760fbc51345e193560b6e4ed975080b7016c4d582db13b6283216dc05b05b6276c50f42db80b6231c41b85e111fa23dc440897105b661d406e80ab0b0e05ec5058a190b16285c06a89b701ce3adca9484c31422287423986cd091d178695f9471314d0b6e41b805b118e092c12782db1dca1f8229fc0dd14150b6e125824f0f62282c06e831e80b7231c4d5817b03765d442f0805b05b614fc0fc819d151e289c54e95050b3223f447a88f7113e4d6c4b8864b100e0cdc138825714f5192e41b82510496093c55587df0d561d1c19380ab0c96075229fc9ab118e06ecba885e100b60b6c125824f0a7e23f44cd950514522a3c55987b1106a166430986ab064e05ec126825714fa09c48cd8489233d192e0a783848a7f227c4d588c703765d442f0805b05b6092c127853f156661f4b02453f913e0b6c128824b049e541447b89710a7e2a742cc96052e3202ac0a783270d56580cb60453faa0a23dc4b887b1106e26342cc8a370a7e2a0c3ee453f931a16642cd874702f60944125837f135209c41df8a8885b709441258a431482294441b95050f6206742cc88fd11ee227c4b8853f2e31016e2f089ab118e06ecba8805b148629041129505033a23f447a88e905b653ea29fc7df0957053cb0142db944209348bd817b080a09441268271065a28fcaaf8a4b13ae172cacd405b8bc226ac46381bb2ea227c44fa805b145e1aac904859305b62a6c5478a9f2e56089454980232ce2270216dc19d0d5605ec128824d0b36164c16d8ab7155e) (ReplayFast.packedGroup 6 0x6c0fd49f78036305a4fac01b33a5194600d8650836b006c0da49f18036657a0d4c01b0351279e00d996e93c7006ccb849e18036662a4efc01b332d276e00d94d293b3006ca6549d780365ff24e9c01b3099274600d972c939f006cb9d49cb803655b24e3c01b2c2d270e00d962a9383006ca6649bf803656724dec01b274926ee00d9418819b006c06649b980364ab24dbc01b27d926d600d937e935f006c9a849ad80364b224d5c01b259500be00d802e8c33006c30c49a987f65e844cfd4ef0fc52676ba980a89337006c04497210249263e8df829b22dd26364de8afe92a30104394964c91a7234c9a0493f908e4bc248cc3af11df277c5428555151123b62df849881a3034424945818b0239a2451c211135921ce128824d22150d8e2ff8362908308bc20d4811906e284a3ffc3fb13cd1ff61f989b48fcb0fe43f247e1906e679a299c6e10a651ece31389188d9703eccf84615807e10e216ac61505a9192e02287b28c930efccfe4609ae623bb22fbc7bb2f9d15be01e8fca8ac718ac95444ab8466309a1eac22f313d06c60be8dec810706c404143d38efe65a21d2c83d326d000e0018f6281fb006c195817b01f90e4e1fa987e871f089c9fa43638c0e60e216dc5932f910926124952485b300f443942d784422dca16ac78906c5069e0d3985e85a7511c9b540d1893216c4242405b8a6e4434893829d2029009e4a891ba8047143ca0d401982f6093c00c80232a320b4c011801901a2016c0bd840504a209342e0899d0d921824324951f0b92069401389bb01ce08c416a80ab05ae291c37384bf2a52228c43d816f26b623a41d58865266a0e3c51f42d785a651b402d42d580b603442e082d30d921262013c05b05a6210406886c9268a1704013861128f6034c242849485a724fc16a80d105b2006c16b82d305aa185412886030c2209343058a3f2abe582c52942d785a600640bd824d05ae650451042d781a20b6416ac0d100b650a4125824f05ae00641d282d3004605ec2028251049a093c4dd8a551486039c370822f107651f48da917b1e9e23d41e983d510c22aa4455816f152e28fa169c023003205ec127951880470064128824f00b64fbc0bd824b0ac6270416d8a4109562a7c4d58a8f072647044cf91b5045e1aac24582d505a6008c8ff875f240512ae128824f00b64fbc255456381a20944127805b27de092c069856313a629022b1c0d101a6267c00cc0d10032034c00c80d100b61704ba99622884703ec45d4019803215bc2b1842307d617dc49f8a208c13016c42080d1133a1b249a28a4e884726ac02d8019108203442118aaf0d924d12211c9ab003217dc52186091566034402d824b049e1b242e087fb0ffa1db42114609a9ee03422b1c9ab0ade05ec2b186090c9629f2304c251049a557c2b189ab01a2016c2dd8a788ac71b2c30485630add182630484bf00b6006442080d104a2093c9f7899d0d924bc451e464b84e2192a365c0190ade0fac324c0d1133a53dc5284609935615bc02d80190496093c4e183eb2f9626ea2f0c271204115be128824f00b64fbc00c84ab849612ac52086c9238114fe83b82ff20cd12ae06881bb04a2093c02d93ef04961b2c29f8326878301e4089401981a2016ca14801886971e0c2bf40198ade0d2c25580210496093400c83c10bc228a404798d487830f042f0c3cb2bc90f06068805b0b76094412793ef0782095c2f043c184a2093c02d93ef02f60f0454e89c1144e039c9af43c1907605ec125824f07d6192c1388a37137228841199875064202ac1e045e182f6092c1268a8914f626fc512864b01ce130c14f94310ffd15be068805b0b76094412793ef02f62a7c2b78a390c9609c412b8a8a8adf016c128824b07960dfc3b6856e8697016c2558251049e4fbc1a58a9f04a2093c8f283d1237d0d2e25580d100b616ec4d48251049e4fbc12591e5237e63341e88257151e29ec4f083b1069512ae0688251049e016c9f7817b049619843b2838506fe05a41d683cb077e16ec4d484ab0ade178455989c314524b9c53e45e187d60d2a2b7cafb325e2b6a1a5c17b0496093c37099050c1e1aac1a544ab82f62a744e08a27153e4b9c53d434b864229ba068c05b33d2034216bc3210daa016a0ead47126ba0cda068c0d100b61b5451780d181a20944127805b27de05ec126834b1482280c528819d044e15bc1d2917b07aa0cbc19681d5147e12ac521938b05ae273c51041d582f60cb419785c7080a09c45548a21107a07522b7c251049e016c9f78a4d1356290a255c5c702f61014128824d107a51c447e88f50402178445543918b1a263a1a5c0d104a2093c02d93ef02f60b4454e8251049e016c9f7817b05a2282c16982d50496009c00c834b07ee0bfc1828a8f2716037c833434b849e092c8e0825100b64fbc4cf839309161b2490191ff153e481425e875e83ab64b452140d180b6009c00c81d501a24e2c16d80df1406016c015824f003246d483b81cb038a46f485b85bd02d903460ea8251049e016c9f782db01a2290a16dc9af00b50756128824f00b64fbc16d834b03aa2a3a1a5c2fd04a2093c02d93ef004e00641a580df140e41da16dc24f05b60fc48da434ba716016a16dc56f07d626ac50641d585fa0944127805b27de034652691b480b7009c00c805b05fa0d2c16d89c705b6)))) (q (q (ReplayFast.packedGroup 6 0x63c3094bad9fae1ca47c145d595f2173c41385d5192e35b47658ea5031e07145d58bb3175a18043bc8bb49adb4db47c68b031d5a358e0988c9f838a149264bce8126da3a3a613cf5726da3dfa60bc30f25992f767b98ac111123af4a738a1e9737018c5b9c2b72bcd2c0e7708fa906ea3c6a580c2ef07cd2bfe78685311f3d2bf60c696e295f32be402180391cd92be676580351d012bde1818efa95eb0644579c0431fe124b6329845889fb14c4575892d2c9d056e0ad84fd1032209cc094af1ae8600ba577d6ef09092bb60618ae2958703749b049e98b1631223b6c0432835149602196c682b713f44f484f30b0e174c2e88aed2d9e04ac2928eb31dfe010c480890d111e3be40ad452595da174c27e85870ba25b3c012812b0a4a30c4561882104261db41f28f5709fa13cc78280451d52243417e888f15de056c762830d05fe3b7cb858eb895df13f42798ea90b0e082c10981eb1ea2173c2e883f107fa37f2576c37915852bae298932695d33b8c78c8f031dfe3a4c78693990a623cca567c03d2c991e1e0888786958727a427e858715861c8c7bf8eef159e3d5a573c62d29b92b8e0b1802e95c31a3c98b4adb8e4e1ca456d8f0c9163174c2e88f8b2d8a3fb212dc30d04b622cc458895912d22b7e3a985f325c12b6e6188ef0958f2b1c7a249e986ea0ddc4f484fc959b0a6c77746798cf21862554c01333851fce5548e2e8b3f09bc73982a11ce113f627e87650b3d145e3ae861889fb167c2c388211032174c2e885d50fe6145ccb1802509d62b7c5668ff309fa3f5a566c4ff1599167e2cf8ae115b65bb2570c5cf0ba21bbc57085890b1e32ca570c5d10b9e1bbc65785951959145e2cf8adf15c2145c5738ae30b222ba228bcfe709fe145a574c5cf0ba2175464b85971c712b9e24e84f515cd145e7f296cd0a2d2b9e2848ff31fb63f82571c5cf0ba2175464c8589192d2b865708fe92d9a3fac28bc5171d792b8627f8fea95bf167c2c3882110322b6c3fb96ec95b7167c2e785d115b6327c6504adb8b9e17442cc85931c952b5e02098e6959f0114c7d4acd8a263f222cfc5870416084c2e881ed01ba167c5678acd15ae35ac2c58d6495af16542c48d76959b167c56796dd0aa2084c2c3820b03d6167c5668acf2dba3edc56b858b26cd2b5e41088190426174472783f907e6384456d8dee959f2b341098587041607b406e8acf15be2b5c7db4adf8b9e174c2e88d6d1ae613346b34ad78b3e2b3c56b85870416084c0f588210b9e0fe41f98adf0ac2163c5708df12dd6575a56fc8211032173c10985d11c4237e456dd42106d60f92567cacd0b0e082c10981eb2d9a3fa2566c59f0b0e082c10981eb2d9a07b406e96231032173c5678adb1f722b346b38e5307f21f5c7098adf1fe52b6e10985872c46167c56785cf0ba617442ea8adb1c725a9471a4adb8b3e084c2c39623159e2b5c10581ed0b9e174427a8e4b172215845548adb15c3173c1098587041607b406e8d6703d620647da87d707f23f9c7098adf86f2508256dc82b091660ea56bc5cf0ba6174472f8e65099a394a567c5d5159e16242c58e33097e2e52567c5d10baa2aec25f971495772e3c2ca8b9a8b3f161c105821303d65b340f696230376208440c87cb0ff21fdc24586c906f6161c2cf85d9157613d4566c5071f912aee40c85cf0baa394455d8ac9898238ba2cfcfe31f823fa4784862f008a141c2b0859f08792b1eb628f68958b08ccc804ac38a5a3f742914ac180ae01647934abf8e8a186255dcb912c1a2cb255cc5bd0ec64fa255bc4ef0e6e1edc3fb4ab581d25452559c825102e1bd437888cb95461e8a309d6bb17520fbc5d541b1af5e09ecbf6826504ce06c44de8a0a88af20cc1fe86b30c250eee1dd88cb307a0e9c4098456955f1b0436789e0955b155425e8e2a955700549bb4aa9897e13047284aa7808e5522551c7690eb61862550c7290c4a1f54347875312fe4b8c0948f0a953f257496b4a9d8266140c2694a9b8c5e01147634a998c56144c3e996f3087d2a5e21b8a95921224144ac885925bd0cd619a880729d9231e99588c6952702c4ad84a8f80062182463d41125aa4c4a407c80f118d2a363c187a2951716d42964a8988e6125208bc231022d2a1e41c8710947f164c51f4a859092150c45d4a838ec61fca540c899333d29f616898af29f929ee9b78382949716c40d68a4a94df18c436b4a6d9ac62f745ef85531ad929ae036973694b319fc33a861894af164cca64a5590725202529c1b70f8e6022528c4dd0a45293e0d481e8949b029c35382f6949708d4a164a4984de4f2432a993e948f040c0174a4381ae03144d545ab89ae56a42d592ec9483067c1fd9437147e25040c893f2947b28f4b0d4a3f833e50dcbce97a0947b15fc3b19379139e5c9251dc4c3046250ca519c4c12f2d0006000800d02b1182e02282a32d1e097a038c60b0caa194c038802e945f27d41ef81b894531eec3fa4a278c564ce2512c825102e1e82511c51d278928862d085e3040a56a2337c0c3024119b632a824d0c661e5c97987330d4a18622f3c66f0bce19b250fc0351e25287632b99608037006cafb4a1780366762509c01b33a11d5e00d87569423006ccee4a0d803661aa505c01b2b2519ee00d867a9413006c9884a07803655c24fec01b1f7527e600d8e6a83f7) (q (ReplayFast.packedGroup 6 0x5be478f8f651eae04d402295fb1206243c42a849d042604a415c82591056086c43592db04b2202c1c48063049a011c04f802f025604fc1a88f448573017475e413580ba3d5c12c81350c42189c3158f7305723acc5ee8ede8573096415c82bf27b6510a15cc15b1eda123478c4135958e01747b28f5702b63db409a8f731d7a269c44497091e0e10dc481885505723c9c24e8aff08890ae67ab81351ee601744d38437120a21644848959175a222475e96731dea0de478d87270ea104d612c845b158e011c02e8f651eae20ac09a880b10d60e2415c8f031e0e3acc5d68437093a240c094890f1d825a447788ee9027e027c4f842b984b221ac15c882b04364d9496d413584b2116c02e8503026a3b3c1a98f028a07017475a8ee306a70dec1a94135958e017412c864d0a065cfc15f93db26ca0bf409a85d106a63b8476f8eb91d8a2a8457c45d180ba056c7b68fd306f63b5a09ac2592e7e0bf415f9365158e01742e8837106f63afc7698eb9026a3b122e8c259057e4d949ed805d1eae10a41a98edf1d723b849e08ec48a073d947ab8f07086e4c6cb7c43539032209c105c3750f4501767ab815b1eda174428183532dd6121c563805d1d523cfc74b8eaa80bb082c7ab85d10a06010c1a9843912064b8c563815b1eda121cb7584cb04b2017422d8ee915d23c64749974d065621aa105c20b1eae1744281804306a610e4481892b02661494563825900ba116c1b885d5038a3a74b808ea68bab082c1bb85d102663d5c2818af51f21082e7ab80430ba204cc28183530872243445b887912062b1c2348ac100ba10a412c8f4104163ab418493031006024c05b8f1b00aa0424c7c973e86a72b0412c805d08b60d4c7f385d51fc10d4e7ab85d10a06096402e845b008610e4481890d10aa24ac44783531fb23c9457597011f3a3ca45cd8f8686a73d5c02185d10266140c21c890d111e22dc48181290a4a096402e845b1e4a17547cc83771e063c041b68fb306a63e122eacf570ba2140c0218439120624ac48788551eca14c424e8213153917465608f7f02b63db47e98f68842717cc2f8846d0016111a02ec05d1eae010c0ad8f6d1ee61884aba890d1212241c447895912d2084c23496eb090e2b1cc9f829f053619943a385190ba21752332cf570c423d9441088b10cca3fd47d283771e3122c67498ea106ee3ab2410cf411e6e0ddc77446658e0a4c3a2eac15b1eda084c2438f651eae010c7b99575120a216431088890cca289c38287291161084e1098f651eae010c7b99575120a216431088891ef2173e382866484273d5c0218f732aea243443c805d052a09647af821327b6637c74d82fd012a37447a842139ee60174566993e8417056c7b68ff5090e3f9a02ec05d12023d5a02ec90510b23d5c6138ac1121a223c481885516063d5c021815b1eda017478d8fd30f363c347928ef480bb096422d814f0c6a0afc341805d0eca1dac105405d9eca173c0ad8f6d1042206410988271fc21e8c9e58369077e0f24b658fbd07ca17542df977131923cbc25e805c95833d5c3a3851900862b02613cf7311124ea25eec2bf27b52c0eb1b8f568ba33d5c28c8043029e056c7b685cf0ba2132c97e98d30a525c42580c03f26d92a6ebad8f5690d7018c15c94a28bab0964137880b327d167e1fd94688acb130c68342599cf2209c2cf83ad103209643d145218e4e2a6a12cc2590baa167c0ad8f6d1fa60a8c01b96371f9215944358eca84b317542cf83ad054600dc0ad8f6d0b9e209c2e885210c2e170c0f296371d4a15947d7830b04b11596a9695330ac92b6e6048c2307de3002563c15b09123db22eac5d51ddd167e2cf8e7886a70fc439883528b3f167c7a445d3831e5a822cfc5d5104220641098827077e0f2c2cf874716061e7c2f5872315b61ca43938675158e2be40c788670ba63e247958251280e5ccc52c801f16020d9a2e9c5d30ba230c427898ed1e412be62e985d12ced2b1e0ad8f6d2e120dac7c4459f8baa2b1c2cf8ebd06f22be22cfcac7079617540c7859f0f362be657c8f1a8b3f175440c88271ee61e7cb2a876b0b3e2f12563cbdd06f22b1a5eed3cb1d792eb60ad8f6d1e1a5c247594b038e8e175456398e51dfe2be601b8ac0958f056c7b693cb158e3f5c77084f72e123fca563d3cb02b63db428684f91d965c247e44ac3806e5442560c5d30ba23dfc61387290e4e2b1a433c0372c41175641385d51032219c3d149638e520e2cb8292e92eb9082e0ad8f6d0b9e082c10985d10b862b0c0f348678ed6219c7b9863b02b63db42e7820b042617441bd87650b86079c06e868926c1219e2ea8661134e5bf44b18f970cc2269cb2a8af905422b0401a815b1eda3f4c0c6807f10ce22e498f838b16060dc47c44b03acaa0a8433089a7031a2b0401a807f10d721ac4458f2495f3175433089a72dfa3a044b1d65502b63db47e989630c4219841508bdc92c7010c73f8e8b2d36258c79245d586ee175415e8819104e1e7a2eac4671042084c1b483e506ee19841ba83ad04a6082c1e48af91606079c7a898c50ba92c0e31a815b1eda208440c85cf0ba24f6c9b087f5160613cc06e85c2960720ac9b293db02b63db441084890d52092c52c8723184d175657c85d50bd62eb421e890912b2325c7c68b031d1e04c49b94c978bd61ca43aa8ebf1cf6) (ReplayFast.packedGroup 6 0x3f2e8d991fb060e47aa7e4d08323f60c448f54fc7a556621c9d54fc5a54e48727e1d12924160a9c8194fc19e623dd41818eec990f0fac1fc8c869f7b184c5db4fbba10e0c148db43f187ee0ff41f88dea9f733cc41838f749f6f423c188924495af191c56b4fb59e620bfc77647338e661cf41c2453fab9214fc185830522353ece89494dd23fd3ec617e965d1f51265e4cb9129210a0c3c9064fafa24e58dc8f64fa99e62573474c4fa5a36647ec18490829f47010c8544fa18c5263c27cfd13129ba48527cec22107253e6634d88ba9e271e241d34f039e263c0a7cbc5192dc53e4e5e0855519ed3e463e287c114b13e3667687b11a4d3e2e31a93609f1318ac31798bd22d93e1e399873b0a5105760c6815c937f03d44df4c318d6630c27c2c825102e1e8a7c1c78f13a53dfe3e087c513f13de6cda93009ee727843cf4c8d8b3232327b6ca130dad3da63e3978c9ecb124c24c84790b853d8e55595be8c23184430186d69ebf1ba40fd98229eb711dc45d4f579096209a7a8c06b05153d3e7a782c683d308d40f44f4fad061182417d67f040e20ba7a4d7a909d13d161de82cc905f5f34302882e9e830efc55187a09d73019c14840cb81963ae2011c04300453cfe55197ba9e772a8c3cf4f378f0a0efcce44f35907e209a799c3b119cd3cbe1138223168d2dbe5bc8b1507622dba795c81d33c23caa794cf291c4d3cae34c87c10c313ca660985551c3d096612c8f279812383c2aa8e1284b309642ab85531c352aee55d85890b162e52790c22d16213c7e3e2861887d352fc1f487c709d13c6e5c284bd17213c660cb819120213c4e83081911fed34363068d0c9e1b124c2d896e89e1315c4b744f078cca4efa781d0611ffd1e3670a8c210762375a3c4c78d0f12186277fc9f5036b06d42c14ef9865605ec37b86f303f65eea77ac6a306a53bc63c9879906a50d06bde83409ddf1a7430c4ee9865605ec206869d06763b1a772d80d0bfa4d82771c3fd18253b8600c89af1d7d3b7e37d980a9db7284c36b86fb1d8d37a664883f11bd13b664f087a09daf343417c4ed39d7e2074ce44ecf813e1f3c1794ecb8032083c10389df03cd3ab631c96fe874319741d04ea79d5a3a9a763ce9d0dad3b1623a93dc9d7f1d9475ec83f0fe93ae614881a9135a087275bc20f040e07aa75ac81d10261e82759c1e303ba0872755ceab07f20fdc6524ead87f2676a755ce1707fa322a040c18f12024dc40404ea796520ff45c14ea5aec60fdc1fc8c4e9d47176428384c5334210e2453c8a70bcd3a86bab8d6d12090d961b286189d3b27842364e9b8fd61cca54ac50d152a5d5a1cdc39b2d053a2602b86471d113a5ec1089ce9d272a8c5124e8fad3a1e9431b89e09d1704fc0174e818fa61f6490744af833e1ebc2574e7f93ea12121b0c09d005d0bc61b082f1005d39eec5d92329cf339b445a4e73a262422c18592049ce3278437d846c8433082410c81248afb27d42be4e6d8076223443b97609cd70104b264e578c5a5d5271ed5ed23f538d6061802e90eb20a440d87a2885f10ac2179222842707ec10940b9838a00ec43a80b8890b1a8c242457b8af6228a461c68f118538ae83d841a9bfb27d42c143df87be0bea6f7c68d085a18943939319262537b61b483289aef06cc6b9c1af005d35b642c85e68ca31944beb43bb86aa0eea686d3df0d3a124a64bc4d7306130c60cf883307fa164cad19495286d01ae03580670439309e25e8b1a978f0a9ca6f4bad807e5da23c3c0390f0d2e6e30f92ce9607187cab44aff8c5e503257cc51929bd2bc602594da930b14644c293952e952bae0ec821c95d35e2cb4183c526012b36052821c958f0f2c3d24ac1a276491c153904093a70ef44e94aa78f061e9a535ca6b032e063c8554a6ba02e0644800405d80ba29aa54ec05d2a912a6e02e8aa68cdb01743364a1d80ba287251ec05d1479284e02e99de93770174cf549b580ba67ca4d3c05d142522c602e8fd091130174c56409d80ba027239dc05d0e751cce02e8732905f0174957482b80ba64ea413c05d3351208602e973490330174ba2473d80ba1cf2401c05d2bb1199602e95e08bab01744dd45d180ba552a298c05d25dd140e02e937888db01744da444580ba4bca09dc05d02750d4e02e882e843b017410e42b9abfa636212ccc0f0aa2302a10dc21b04b234442aa8d0c84b3155cc67421b978a2f1c2a88bca842727843d1415b896e550a09ac8493301043e526948880bb056c7b682591eae3d9402e8135015600fc087845b04360ae435583531d663c0cb8487b304264e0c7838ae912065bac43592e3296e3ba215cc21b1032209c15c84451e320dd41bd87a2888b086c12c805d026a043c22d8f571eca00fc0ad8f6d090e0d4c1098f03175a3c1c21c8531012a12744818855121e11142f7846c86a70d4c15c421b80ba3af47ab813504363aa41858f508437056c7b697091eae18bc09a803f0876243445b8f01061613dc7dc4135826a0ae40ad8f6d2e123d5c27b8f68842701747ab84f7175904d674d82131ee604d454d993e8427084c12c845b1eb5084e09a8f57008a57ec481812910aa056c7b68ac705725c241098fe504362bac794421b82b63db4b848ac71fca0964023882b049a018c405886b07123b047c3813f15e1084e09a8f57008a57ec48188551eca))) (q (ReplayFast.packedGroup 6 0x59f21a2c71f23625bfc30d9953077e4f3455595bf2b1e184434e8aa32e1659741e498df00e6019422c808f2f763cec297803100920d1440998c501c2081cbbd8f9f322a3ecc5a991a322c12d4e8a091630876242449b85590bb228ec25e8ea716a53e7e2b28f9ea3631c7cca983bf279a46bec6f845d229b0194047908f0062012429f9175229a1cac856843b20ce446c854890d01260714b81518da31a481264dcc9b241545be180916ea35744ec8e19093261a487a273c4e70921423e84791373266458283bc027234904e609c91549937423c86781c5243647949238985219d2cfe64d8b31097e32c2519d077216e46c46b191b68acb2cfc2b299b6816b071405a4565967e28cc2b251a993a212e28d3c9bd0689467e8cf803ba10e00ec863519facfa467a8d2d1312cfa48528d1d08f226e0c2c905519f807e419a8cec30b3239466e6bc919997c215546b74bada10a431490791dd175a47fa8c6d08b219607148b8518ba25258dc8ff44a5a10e44ac01e84a4a2eb44a4b3e91fea2e7256ca0f5113a22659f43119087218e48640e38e78a227419c854912b226a071c8895171a42a478491a898521954596878967d2422484c8be9215093a46da8b1d17d053644aa8b0d21b2cfa44da8afd1ed210647e48d9862128750d0eb2280632c8603e41a14285850a18628abd9bd31f11e263c489daa2ab47b4b3e9126a2a7142c8635151802e4f427d9d91b1f65453e39491249fe713cc7f944a5a256477c2529216a28345042b4914da2fa44ac56b90c6a28317c43238ff08ad318842b4843ca25f00fcc7d50ad931e59f27afc20503cd0bc612782f095870a9c56141b1877a06c2235c22508d5285e00c8a169dbf1bac7af482f867220ba74bc71f1dbd1c5638a8e96930b010c4c24af78c522bda337c0f50cdd282eb1a8a0a941317f450449e393ce278a1b1c60d06c5270e00c89c29fd342b47a34ee58f823fa264bc3171dc91f0e3e18c969d5b0c6475647bf8982519a1eec74107b9136e0bf84da81071efc041408b8116021c890c019005d447e00c8618949309bc524511d8452512288cc3b5331d296e2e595828efb164c3be45c9ad6a659a2e2c4c1288111ae2e4846a848f0fe42e24097848e025a4f2c6df14b520ae1fb89e48d2f1a5c41549c1b00a270273cd1132256421c73c8260a2273aa429281312249444625b978a931f3f54b1b991d0602263a0eec1e303ba2a6a887c0ab070e0dfc0ef81d9110e2a6a885d3d3070935c698082852fcd354e6b88d52820f041c10e4ae1aca6293440181e3091d0d960d78364885f0e04276842f22f247bc8fe91fb23ea46cc8f582450c9a18943ea872715c1441629483812cce5af4b6247b3a10647cc8f691ef23f61ecc8f850f98c1a618a87bd66705d25f9a878d12d225e4434898849d2235254690f91df225625448634f138b5212624e3c3a7300a26b21d1cf13049a0e8a4cec02f138e2672876c585144637f24edd80513b543ae1d88dd4a1d33a743ab887485d70bac19150af8eae1e8a1b2c01906ca0f9a0a3c14704393cce1da86131e6542b6741829d1ced3fa61ae83e28037006c24948cb9fd22f1233dd51b2a3a4c4a338c671108e19ec4654bf7876a0ebc5fb5097908e1e82674d17b053e482a61fcce9187d26fe4df8c129e670ed484b8c0499e33ccc5e74ce999d20fec1f68cf0987f313c61f8c40a1570d6c1f050a7906e53c2852c375306a5aba851ce531be20fbc70950a1906e5b944c9436585d20d941f2509fad2a3ce49ef49ab9356152a84ed03b23060a6489a509b8cca26ea84bc3ed1f7942561a4961297ab2f545eb508d8aae32fa4e6d129139a45ea839d0731aa941fec779014a0fb27847b987e706a541eebc5845ea0f344a475491fea0eb197c22e4581b06a615c2c04e7d80322a8a5e9c3b5075e2f4a38fc019108e1a0c73e871e9a870fd46a14d4d87da35325eacbe307de2f52839d7c51af535c662d83fb1ae1408e0af8165005d406680c82a3053a443a80cd019052e408a837c479091d39f637486eb1e7d39be7418e7d053a0a5c7374ef38c4e641c35a4e7d9d0639f414c8ef2a0db4444822506586ba1862831ccbb17720ec465c4e938dd21bac7495061ac3a13b47b4505184de0a34524ce83149140b614c917aa00346d4902917b240212749014ff7abfe3112054c20d015226b205ac03f016a18527fac3f707fa3ca27f9c4ed24793fb63c98fec87bb0f740a383669e83426489f830123913cee22e994b14263cea6e7c78514263d024dfccff0766373a410c0d3046a4d6408f949b024220844df4ff1a16645f4c6091889fdf307460f858b18453fb65098aa29fd72f2c67d83b119c53fa667a83b119c13f9e7c98cfa9fcb09c4a224fe38b2e165462742b9857257d27f0d095060247127efd1cb21360c048a04fdda2624854865997d1fb744c48c0829723e53f669ba90349faf46cc8f9917923e212748f74fd5a10e44ac18091b69fa72e8c5e78bc100522f22657c589195d0bfe17f902c9d13092c5514c938276199429444c989925d6248dc623006e246a643c2a11d11246e15396b685ff0bfc829469588a600ba24ec6950132127448d96f898ff40fc186903287e30fc46438c7f07e6324a7e8d1eb224e0c348fd430f9d323dd41878eec86074274181830922390c0e834830320f1) (q (ReplayFast.packedGroup 6 0x149448181c507da4b8c9cb90888ca34324c2990c089d747fc90790c52ed64772252c63904961b0c41f907c85b304e404483bf016a0bf416c86310cea202c3ca879d04325d4c509801903ee18643918f390e6613ccc6290a506d6615cb4f881f0e890e86c2c8aad15b50b6605a82fd22c25eec09c8089010a582c08483bf302a1174428969f05b2093c34e81f70ca20dac1d0873309e6615cc1a84a5079e0bea1d0c36b016a0bf48ba824f03ee1a74b4f91a522c20f2438f88ef05ce029cc1a842309221b5428e8c3f190a616427583a1097a0fbc6f148ef849e0bec4fe83cf09d5194617e9175049e0efc22e8851234a45841e4919f070a63148a087330e4619442948e9f1e4e086c50883a1089a0fec4774651849e052cb3382e7005d129625284eb2cfa1ccc286913a89d72b242524139955600641df80b50e3e01cc09c845b10161e543cd84eb04a6012cc7c837506d20c645d6941f2fae017c36a879b318a28cc8c6866100320f241df83ad0d5617443918ee51fe2194456d865732aa30fcc928c8530da0cbc13899051b8d195e10d8f272f020abc255906b313d1946355852d15161084c428587190a616425a8ef7097a2c9c5c545d18cea2842275c1390f3a1e6c33a8aab003202d417e84eb13ce2834b5c87f70e461ccc27998c527a607840ed85d089d71c7c09c863108b602d417e91a50f3a1e6c3ca83bf101619d4330915115560064355831f22ea1a7452c87230cae01241b586510e6613cc9e998272d5e282c40f874509d616c44d3d92b0a13143428492188e671ccc833913b160244aa399d67d210e2b3c90f4657ad720f241d68385318a1cccbf3835d06c62b6c36c85472d5e563c32b9955190a61b4c828e0309822de232bd6931e4e12acc824139816a1b5409c845c89f713ec8544435988a328c4779914827302d438f89e51d5a2aacb5c84350c0a17ec3039151077e0bf40328851089a195c228808f22c200c402489a70f321dac1b68ef1277e2d4c640912b027245f2640d67d0a1e42a25a9d17522c2469431f86070bf600648898b5332aa1aec2d18207258a469c1e784a52cfa555c833910d325242a25a9d1610aca5e0475386632cfa419c85481c51cf1269e8b08019267a3dcc1c298c530c6212427689a71f3e3a9c564d67d285d28966408ca507de322a4f2c45d077e02d4032885131f2453221ac43508b9269e8cf89a6886b006421a869d15461c7c75683bf279a02d417e8065011e45840188049318a284439189a79fe204e489d936d225510d605a91570869263e6508c9d0aaa2eba477cca1155a2eba3a6d071216642b40e28e6d130d13f68c0922123c213f4916471589862b22298c20903cd10d618f80b48273191c14d8ad72a2200f482f40b5886a1c7c05a863108b619d438a960b302a3a5cbbf996702721d9441f86170d0e209c298877f0d8229640bd8a7913aa2b944774139b1be1b5cb7f869b309204e4a53874c8e2b02d421a863108b6637c00c87150f961d9441f86173186279c99e88270a62278434d869d22ca43c48d58fd5008a14349914715816a10d438f863108b6637c36b96ff3292602c34d81390e2a1d368b290f11faa58dc14b916f20e11c56b2293eb088a0e1a21ac71f016a18c43ce87950cea10d410c80191db510d638f98df016a116c1df880b131e1e6c00c8aab0e2a1a74b858a59086a0d74c13910a8e2b637c38a8eed1ea63ea4b3e47158e3e02d4318845b31be1e6c8d583bf1016263c00c89e70cea1f2c99e879d0f2a1a5c2368a590e461d344c3890b134e023ca0f805f0e2a12d424387f6934f46ac99e8031009210ecc62908722563f54567498f8c621b5cb7f869b0d2e3ea48b243458bfe1b5a05ac71f016a21242ef86bb040e67a4ca98345090e2a9ccae88bb1f9d0d1642486bb0412081c00c85df32a6121c7f6845d2f761e7c03281259176652a05ac0b50eca1e9405a883f0eca04941a28219010a1becb4f898f049e5ef452687bd08460d4c3c08f3a931f02d43b281251b9e0d1605a8765024a1f2cc6f871f068a3d8cac783a10aca39cc8d243a1a67a3a9cc8d8b5320ce44ecbac9921121242a44ac836b229e1d321a2c0b50eca46bc092c83f00c60e843cf40b5b1be1aac38f861132a60d1410c9815010a022405a971d2efe269cc88898f0d3a2a8c51281252315263e1d498df0e57644409c908f20c63f544c7872b20ce4434aac9758934f637c9e6828f1bee612407c83571546269c0b698f2816b0d1438f99530c22637c35583bf07924f3483b869d154602d48c597bb024b5a7c52697cd084612440928587046a3a9465d8cc5197a279466340b5877e4f3404298df1d4e1a7455197530432042479f969f2f7a56fc526809108463cec40983e532360dac5a998c520ce02d485450ada1664624b439176a0ef1c7cca983bf279a0d146e7c10931be0b668478dcf210e44ac8db916305b1373e39590ad20ce446c01f9759121a21e429f9698868b1c7cca9861131be2aac8a883452e3a373cc8890770d3a56fc5518387144a01244f85077b1be1c7c83b856508ba112c10d4dcf95561c7cca9861131be4facb228063279a0a3c6e7808f0f0a204c018919d307a5c2a8ced44720ee04e48478565054a419c88d912b2152024c395843b121a21e429f8dd122510d161a2845c9d4f458c90d4b53a33a) (ReplayFast.packedGroup 6 0xd0e3c297df08fa2702068d60b2e3a1e94cf6845d06861d6c24993df257651dc536978b1c321caa032d1fb23e61c148fc405f9196020c555915101a2194427d804b04d663e44ad89f100ca018402f8455075212e424986a30f660cbcc62875b27be0c923d9c36f10e60c923a6c25904362fec1da83af0aa22fe2351c4931e265ba4192465185fa00648fd8f47210647b48aa803f0c4e4e0c13598f91212019402f845512b211743d984b91cfe111433191fd0eaa1f548f544fb81060ca4068d1511556006446580830e3e262c4f294d90932124c068874d109264f42d185b5040a081c10493d314a226ec19784fb195263143ad8a8b0ca211143518a5895171c1415297928e9b1c7c0418aab1316279446594d901a20064120874d15164f4c19798c50eca1d6c3b48f6514b218641a1845c9517020c4c5849322a22aac00c88cb0e3e1dacb8e8f1310ea116c54584b908ea083c52c85d506c60e0a545d6e90aca4aec542cbd31a7a0ecc5eb474d8106124c24c898b22a2006446587850c2e1d341c3875b0ed63d9452c8a848e9b2aac02493eb13b5034624c89e532aa23b42d889970e9a29b43c1997f01a25de430687052f62116c8b04a858f4a1174a25834325f62a8c23a8fce94a321243c283a90f4e5864435866d25b5262e025973f123366f404748ef91de643461948ef8aa66622465c083131629441ba83771bda0bf4c6284eb11de232c31287d51232261c3aa48cba122487486888cb23cd29e64a88ea9087a44ecb51912494a3020c194898a94674914868913915ae461a4c5c98b2c16020c528973f0f36655499e899722ea1d3451999e527a529464c5960b0792020c38f995508ba019404780490096265c328916b13ca45d43a687051466355c6308765220d262e00c83c901061c7c4c5845b2e7e19d433f87950f36265c4f28ee1267a45d43a68a3300922944042981532ce29b4279816309261ccc017872308fb11f452c4a5180922aacbeb8a6d02d2466c8398d53098615545844a33b18a467c48c8733116a25b42f9826125c244ea4c5c3c9077e0eb4041871f00e6262c0258af106ea0da4136861b08ba13ac8c683c901061c7c032808f318a5d4c477976d2b8e3afc1f283f131fe246495889872c91262e4cb865113ca1d343828d3f1af2331c6ab8be133de262c0ba88f9112a06642ab814f08ba35a48cf88510ed64502506c70531ba44e24f2ce7b234926766b384c31ad121ce43996949233242c21b9087218e244e0e28e6c91df424c86991e91ac6487a465c1c5130921ce61296e88e9b44e4b3e921c8e63124c78484988ca357bc8b045d1841e4b6a2e4cbc319be0ec46794581977e0fbc5e7432f91962fdc6e383b3181102e667a8d1507f6311205ac6210e62244a041c0b93436020c197960b017202d417e8219302a160422e99670cea1e443cb8a131546092c2ef91548b030cbcc0a975301061dac3b286372c16042405c80b505fa116c9ce858104960c641b8871b03ee457ca0e86c50b92086c6748f3304b116063b5960b0686006409cc75b1421020e1978089010a582c05c80b50e3e1e943438f850cc218c422d8675339e5d4cc0a99670106092c18c81f707ce51dc43583a90ba21c8c306877f21d2194409c89a70b021d343498a248ca31c8c32898470632092c35584a5220a0dbc3a2851d0e9a3214c2c88731e6630fa439c9bf1bc63234238474da3fe483c842912f2411194684191fd23da198c58045d184962842041c0b90f4a18c422d832f302a659c33a8f850112582c05a82fd22aa17442ef90e903ee2964391873309e663144d3816d0b86121c04145df94f221cc48c89d48ba31a6c34e984909c321ac8b2432f81720064197875b09c21744424845d0d761e4452c820914251746424806508b665743d385df3296121c54244e1865e1d6c00c80b50ba21174197876b0eb6006405c80b500ca63e4508834388a2197cc88821a865f006405c80b50f4a19d419796190efe2842197c0b91f0a1e9433a871f0c62116c3308019016a01cc1a1886b065e138412998f900c2017c1d4996709721944c6293d30d8a27843d192b5134d198ea2c91fc8ca3195c5b7878d1e4e2fdca1e8d0089c302d405c87a50c6219d47c28343155600641bf831f2d5e1a74832432f81721e9405a845b0cea3e141a1886b10ea1a1c8a88aab003213cc197831931f201841d49967220a0dbc0b483e3048217540dc84a58b5229445084435a10647f48f6991f23b50cbe33a832e86874544555834313e20cbc02498c48687012c18c9172865f006417e87330e46284216cce25214e399a09cc5c3090e020c4ce40b9877e02d417e871f0272582c05c879b0eb61dac1bb8379003228440fb981527c2086c8ba916108ba214422691632cfa320483390a9038a10d205cc3bf027202d416c831906860224a0f836906ea092c042960b07920eb4355871f318a13ac51980b90cc2116c3ca879d04325d4cc0a81f70a9a284c1f0984714b21c8c7f884a5324a0cbc36a8c85320a3c9a252c52d0a521384243899c81730b641df8139016a0c641a18089283e0214b05871f2f760da41ba8c9b09d6631418c824b07920efc17e82192ea607dc8c683e1094a1d346428c3f30b2198c25e80b9090e14b43498c7a817328cc0848423133a378c095865111de02e484348ef886e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8424484b522ca0e1c1df83a107ba608439e43dd94b20ba41b343a185fa469c39183a1227644ac51390a887433aa48638e6b243d078e29681e303bb67947aa82408373006c0a180d5003602d40a180c108b6011c8a8808f153a0154030806332ce077463d93d307422f741ba831706de1a1c1f181b90b5262fc29143a18cea19fc17e83a10c1a1dfc1ee831b145e111c1ed97e7090606e2223d33d09e61d1428e84dd091e2bbc24d84471d5210dc896910d120619347434447a42245f490f91df0c9a111c48b964887bb0bf4190848b22c90e8633a867f14b2284419082e927be06e42d4848e83bb077405a845b0036011c047806132ce018c54e91510b9264f433a867f02860304341866100e663141d082532bf2199432b43a1b18a659cc9e82fd159e03741b083dd2bf223bc3a0835906ba0cbc0dc91553126140c8ba982907410f7650891a731ea0c841df84fa83bb02d422d801b008e023c0309967153a45440a180c105fa13cc296852903ba15d427896c503720d8418b8ee486c325444dd8ea91f45085e36a99448183030455540cd9516130c60d4085810a03320a1c0b50036116c7c58361042e00640a142178412085c741965f327a659c5368f611eb23cc47e0849d09163d720a1c361016a19d433f801b1f16116c0238143040a081c08e99671556023cad5806332aa0f743cb879115461d6c3c98a13234e2b82332c3ad07520cba1eec01b0286047455595ab32aa31ec05a8f8b0d06116c102996706c219d433f83870f2a1e741ee86651a1a4f7cc1393b087bb284c7b698291d8d051e0448fd682871e6404280b507ba1e6c00d85c9028e050c09d8c8c8f3302d41ee87970f22006c2e4993d06c219d47c5845b008e2aac04795ab153a5f5c03181ab2e921e4e5518a131a190f761ee80850036172405a8f8b008e030c017813b1bd90f7600d85c9327a011c555808f2b562a74030806310065d2405a845b0036011c047806132ce2aacad581dd18f63e2c34183610cfe0e148878d0d0f2a1e741df8f6d07ba1fda1b0c0b50cea116c00d8361040a082408e996700322aac8a895ab18f60774b67852d2baa07ea1b0c76b06c1199655595ab03ba123a1b0c01b016a02ac7c584f30cca00641b046659ea6221c77680451ef65d9c7a143618036199408d8085008e0d82332c01b15561084ad545c9841e046c54d4361992638d205ac919016a006c08e95f8816b246400d80d50036246408d811d008e32041b0971d0b9205b4c4d985702763d9c7418f531ede3d0c05a8f468b930d8448c960b00361c7c4cd971d08ba67b49b099111fba086cb56844b2d862e147f59793097a17221b0cc8106c20dd400d89190236047404280470cca05b4c2b813b1ece597c7a98f6f1e9a3ed4b3c8eec8ccb006457643619902246400d811b023a02144cd80470f262bc41b484eb27b6092cb05845d2f76571cc62969f1d7e325c1f183f11a922f546a385552d1614a46a986650a8a0d823c9c01b01563a5464089192c16046c08e871f133638043cc87930ed21d6c3b5876514663c1c7b6916b14a2283491c4a519f663aac5364a338f3200641b6845d01563a542288fed154628cc52892d3195247048d291750e0a63fa700c01b01563a5448c811b023a021402380c3003200bc6f6c1430709320664089189bd31c148684de38ed614b26e7c6f31e7d283610d8a0d11dd358e3b584209a1b47045364cf1877e0ea24cdc01b008e018c04780d5133533a6700978a9337006c0238063011e117408d811d00c6591402388512f1633a41cf817d32ba266a674d78b049a027410e802f035e0524cdc4cdf9742399c25f8e40828f011c71a41438286051a506ca0d322932a6c5c9160993b151422e4c9bb11a37a4c7f4c8d87022bc41be4c8181a6006a63dc04703b2077c54e4c27a18a47fc907898523b92ff6a7092149233006c023891897f321247664bf78aaa36920f4c1ad0b5a07a25e9c63714261f9c36b48ef91de5e025dfcd150aae2f3a2bdc57b21352eb6894963923fd2e1e90a96df1d512e168f6850f21852dbe36c99048d3f1a7c77a4b5599462cb42618ca089cb139474f4b539a22344c2618b40807700ec56bc043007e417a567d215226248d4bcc90ca95931b0474e446d803211b2556c13f31012a2e58e8c2716252a162aa8b8694f31e1442583c3084a27943d1873914b1294635286a11de126764ce8b5493e3130c5c249e588161e1450949bba67a29e24c5c6d11db1232e40394f490e7487428790d08f6720fc3fb474d876a0ebc5fe472ba3da449c3318ea88d4767d4ae74651ad8a14a2327d8c50a5a1a4c0f78c588bbf33c44df44fb87b65acc1b3428585ca0a12270c785138111f6542906288ab355c5f083b5198d034630285fd1a1902263a6832e81075f64c31401b8036022432788cb01060064068973f1f0a642455140d18112116c00c801b0c9e232c0418f8515461a8434f86f325761382044c01b1196657200dc01b1196686a02fc26b213d006e465808300be02240429753302a0344125801b2e7e19d433f849306864f34b4f909f0649006e068824b00be6054ba980850112232c04187a508ba4e7457883711bee0c94428969f0035034604183290106232ca6c805f2c166054042808901a2116c33a99670bbe124c1a193cd2d3e293495d8a850179) (ReplayFast.packedGroup 6 0x47e0408069023e062ebc88bcd0ed615543438f8510ea346c3c1861706a634a4425979319fa5d94bdf9563260210646778dfb1a420d2447a81a52659047e33f811f144a185a08fc66100d2047c0c58bcf0d66117c20a84411786268c25e86df01c207d4384976f0b322e8a0c5c11f0cfe19840348081045a15542ab81970322062c10d8bbf33821acc68096c320b211c4ca48a6f0b0e162c2cc869b1a1e527c622418b8cea1dac1238f8508be176451399c114a2108c4ea8d1d33aa1acc808411f8cc201a4040811f03162f3c359946f1dee2e8c2ca8d631789062e2618197206d01a60408bcb032e064403487a50ed61d9410d8d270f061e9c4258feb19f601b698083f906e6401a034c66101022f2c0c88197032a28dc034811f00da086c3c186171a4e062c559997e831734942b28d072686220c401406d8cea19fc6928a370ed6108412386871f0a21d462585650316347c03684438d6620cc52b418b8b523c8a034c6750cfe19840408bcb032a349403487833382185c6838d270dbe1acc419870b12fa23fcccd977f19f501a651b821b0ed63e1443a806900db349c30b89171d3901a610d876b0842312c43a845f1796062c0ca86b310660ff42218d0708b21b7c034806d31221c2c67d897b04764e3410e8cd503362442221c76b1f0a117c51b8bcb14a2108ccea8f18848f402c82a816b2c6e4dbc80d408181021e94cae87470ed61d9410d97910f061e9c4258247177e24645e0855719e9091ebc8821b179634446938cfb0d6608acc4f83f911ee42844b88f8d048e1f8c2c3859b32fe312c221856483d30fe4506411f95722d1a040ca9b0102006433f8a6b179a130c823925f155607a401c850f15e6243400696aa81032a6c33a867f0cc22ae408f8bcd082a2f0c25e904724be0204555441588be6704aa98a5104362e8c3b58de30b7a16a42948bcf1792132c61841e9a4be2404555411f88be2ae411685550aae10540a7818f208e41142ec96371202412c80b890504da4d844938013002a047c78184c72d861164ca581e90ed6289c2de85a91d3e1e8c6268d291a42132c4258a3f19f9131e2ed849b3382554c8c784c70436311c11d85bd038a3e4c5068d1c882b155c2aa822d155617642ed86cb2d861dac2108875144e28e468d8c4d0f060f74bc387a31a52348442583fd314a33f4a958414944f1dac43a8421097a28b46818c430f060f74bc387a31a16341442586b307fa53cc67946cb88be670452889d51a36086c6f18ab30b7a1b2c5138d1c94a367044ea8a509557497cb1b8aaa95732d24583822d0aaa155c5a18b410f061dac21086170f465e1c5908b4b10962d141fe85990d6653cc59e4a9b953628dc5e58a6ba062117c084867f031e47b4b1b8aab0aca0444559844f0896086c55c8a6b26c23c0a55cc16b02c64dbc01799bb20d12aae8a190df153b01441364a9b968e19fcc0d8fae94a32accce08423089e086c23b8a3382d62b8a517ccc52f36130cce78b34944f1acc8724a258f06275410d891713c1283699b88fb12ee23dc4b886b3100664142ec955a93e3465c8a549bb93a2108a4cdc6b32051254640396e692334cdc47b897107f2091c2ec95e8922f1b0455c48c190a25e54cb3465d8d66641440390a68a934bec42885470a921974bca48bda0960a648c948038d661c32146ce1905165e2c146818333491e6607c97cc8f2708cc36f98908e83405c821830b1ffd1cf64e884b28ccb328470983ed1be1195e3778595195d19367c883e28b9361746b983e08aef1d94ae38ebe80c33fbc2aa806083d307a42df8e68890b1264249857709090d16306834489f713ec5128e1707ea37922bac5bd093113ee51283fb07da37d2275c6230536191c796449db0b232142618b268907337c2418b9f098238fa241c4bd09862e2a0dcd0a303725a4a223ce5f0aa630d2217cdf12952392a1eec7830df620fc4f18352874335a46ad8d510ef2359a1b0c6310cea3b1a0f1c8ef320a09620eecb8d1722155458a41b9897a27c20a3c50d09f249ca0a1ceab1ad635441fd8c58827709641fc811d9ca64d9c72440c1896e116205ac5551c85023e41c88331ca50216226857880c339242c58e42808f08347af401b8036050c06a8061008e006c7a9814305fa03749e984f30ed63aa443a83751dd9018605a804708b6006c05588871ea6050c74a83171d063d847ac8f431e623aec7a68131093a143c29281c91eba12247b540478032050c00d804700c2047408d813b010901860dc8047003631ec3b593d2808f006c0a180d50036011c047806300c202d40dc879b0752116ccb387910f2e19d48a881431eaa2a8c3b587650eb6282434f80c10406077418b837107c240040a38fd704720cbc61f8f33137e184c2a983b31b91077617e916507ba0df2060c1431eaa006c023808f00c601841d480b508b6659c8a880c1327a2a740a3936509f60df20dcc01b037204740f181df03ba4f4a0f1c01b008e06e408e808f00c602d422d820532ce081c101821f0cea19fc0a182fd0d06198403998c503c60d841298bdd062e3b847aa941f0cca195c217823932ca0efc1b4848909d60f8425a8c85187e649415788bd11824d6c47d989f1b8e380ccc88b7886c302d40a182fd0036011c0dc811d08b6454404798c500c6081c33f86831eaa0374120884932ca)) (q (ReplayFast.packedGroup 6 0x148c0c584f10446611ca448b1b271a300c5f787b11275023e08f819300d23fa433f8675011e0ed40ca819703220ecc0cd813b05fe40141bd8373260223046f0899b1bbd0bfe3c186871f0a1e8c20a884b1c4a372c359930106aa379c1f9905282770ecc0cb83b508e2096478c940b306a04ec1bd901f20520bfcc63866c82771a1c7c2813a833765241a28a6f3016111420a813b0f061e8c4258e131b964c041ab835525f60d246f397ff09de5754647413b84b2212c413819a811f4e7c09d808f06f63f4209dc13b273d11c647786b31ca6154c72f413b811e047c0c9813b0a5e11c43318e5088e3198c72985590d660c0e49b8909098d04ee4778303023a04ec359884b209a49bc93287a331ca1dfc39393c524d10c0e2a98e5f0d6649bc28692648277047409d86b324b9023e33f819300d23fa4ca4980b088a023a0c9c617103a3afc0c989ef05b3185c3bf86c114b1078e00b826c811f4e7c33f81932dfe29bc1a286ab023e023c7288e6711de1e0c3d1884b1c4a04dc0a093d92baa32c4c2b97ef0b3626a402882d8811f29bc33f980b2dfe0d143558661011e1e0ccbf87a31096078c09b814127b25754c2b97ef00a22a9416cc50d1fbd078e7178e130dbe538a047c14f0d361aac9e28137011e04740f195d5339653444c785871f3a37c20f1c11d011e392c3d781e32816263c11095f107fa067ca5741e384b204ec1158a5f03c61b8425b8da883c709640f1847107f2201c36f90a71c5e163c71c4193823e01a430b87830f0a064c1d9819b9baa154c6ec41938c2e207475f86170f061dfc08f8069273e1aac3b287cb0cfe19849e2813715a6296434d8193209e412482285210e92405c9b08ffe83272b4c477819300f22e44a3089bb03c61b7c717411f8ed63e143438069023e084c0cd83b5076638947ab8dde8337358c6588e670ed621d47c2819b05b2378c29485a90996398c51f8e2510961e8c7c3878303e90b666b18cb107fa08843b58f850d0e053c0b1816b26de0b642c385a91cc6067c0e8889b1132225447088f72a0a389442587a3104e1e0c6ef8ddb1cba58244e48271173a4e346dc42d995f6123c291845f093202840178453089e0c0c57784dd14b1066e7338d6319620ff411086750cfe1dac355834514de5bfc34d845f0336378c0fa85870b521e0c73187a30f5e212c16c419b88821dac0b1816b26de066c246851d154a3f7c674862b222a286c05884c88337053c1fe822115f63e1434385230922132c05584db1c4a212c3d188270ee21e0c6ed8e5d09e21504876892f03363f3226dc14f07fa2bec3f28a3f11fa398c44f978730f243b208fc213023d10ce3aa85eb0e9d084e3b586870865047e33f876b10ea3e14279866100d2358c08f852f0f06136cbc385590f4624dc499884b12122604cbf8213076a389c7048c8f1c421acc36f83fd0b2627ca109c4f30426131cb7f8695006205ac21c937b20891a56537869b0c2213cc9b786a7091a117c2ed86948d4f3f7cc918aa48bb7148c24885450186090404e44c7a09a49bcbab926488e3389c71f86df3209084e35986b10eaa10dc933411f8ed63e143438069023e1acc10983b5076610567138f571bc1084e034811f0d661ac4355939f1ac632cc1108e5f02ee263433a867f0ed6053c0b1816b26de117c2208415060629644f0821310963ca47fa989f11f223f4498889f08e2161c2d48a7f1cc911c6291849909961d0c0508541138e1dec6f043038c1a11e435384f106061224291441588be053c11084f30926123c05598db0b0e16a46748e6520da067c21b81cf1212226c4ac88950eaa27c40cc431588be44547628254823f358c3b58f850d0e047c1da8195032e06441d98315191e3d5c63e43158ed613cc18a905720ba18ac21b890912b21d541fe9052862b0ecc1da86750cfe1dac308834514de5bfc0fa869b02d64dbc22f84151c4e0c546f0441582d6058c3b583fd082a14746749018882b0ff47c286870a46124427880ab21da3bfca44819b041a083c03781cd068e0ea444b8d832f82370218ac84b13c9095622f9115048f44449ee411f9ac619d433f876b1f0a1a1c279811f1432091c826926f24ca063cc7290e50e461ca43938619249a49a4b62851d20dd091e65984f30cc20d1453796ff03ea1a6c0b1816b26de117c123848d0a3a3f7c5528ce9143600fc9b68727228a0c048e642479066286429184f121da3bfca44820f00de320c1a383f30f6224ec638411f8ed613cc08f904d24de4994bab862b121225643aa83fd24b9047e6b186750cfe1dac34384f30c220d1453796ff0d3607d40b1816b023e4dbc72f817708be091c246851d1fbe2a94674862b31d2286a123ce5f1f0a1a1c29184f121da3bfca44957f041a083c0378dff1c7e0ea41a386df1bc236ec3bd88e283eb618c00b8aad14f5047e1fe82210cc2058c0b5936f023e117c0c5848d1e81062e0a783fd1066148c24884f10156561c8768eff2ade066c0378109039a41b444e88d112ee0c543858255100e1b7c75194ae823f0884386897b113e047c28e845f19d2445208fc14f07fa148c27890ed03365bc40e64081a7b60e1a036c86902ad01a604080690316047c3d287470ed61d9410d8bbf0f061acc3d3884b00da2f145e0859508320fe44cf406d8eca1dac5df8557032e0644197806d19e9) (q (ReplayFast.packedGroup 6 0x10568989037054647ca17fc76b0cea01bc22c978b10a2511cac5878505da0bfc1c343438cea1a0c00a87830c2e0d0ccb3959703fe0654102805b2bf233146638cc9072632ec23e876b09ae3e146618a2f0b1626921a1c67f0cea1a0c22582f9049a5a1414688c10a924c047bc8d710de605acc3489f5088a11e4aea84932fde0e1a0b5c7830ed61e8c42585490cea23047bc81852d0a09342298d63070e05ac28e83430bb600ba17cc01500b633145dc979b0726155c3b5838305f10e965ef8be117b25c6c5844393998a42345dc43838f065ab43d18359909611f217fc16b13810be68a18ea924bd07a60c58f85049e1a741b041bf8df204141a3411f8caa520a060c383011314a429685a92d89005600a80c1023e1dac0df969d0f061e144278088837f1a0c00a40c1802a3d1c0df80c103c6119c42380190f2219c4509819b1f4906fe00a811f0ed606fcb4e87830572086a0dfc0150032047c7a388470f2219c4509819b037d047e00a80c18d061e92047c3f907d63012034c1970322047c7818311200d005623380c100d200547c581e905f21d6c319808f003200547c580691fd2195430c819b23810be600a8f8b018201a40f480151f160dfc1c3813f009a006404791c1013e00bc037845e826f4d9c6154015811e03040348fe90032265c9b78809002a005c0188fc7052e0bfc09b9a1b06063f1c1c098c505f20d5419780830a5e0c5629c855a860748748ff8311210d0be6ba482f9042a18341d4836685ff3f1c9b78015101218d432a93fb318e1e143368687070260f41ac8ed6852f065c0c8900483d314dc83f41378f2e1d6c09b844510321a845514137849e1a9452c40edb0324ee2047c0c1011e01a409b8f8b0c623fa40c586871f0a00641c3837f06c2013409f86750d3603b4246845f03d25e2c674806f096e3bfc01784591cb6031c2ed41e9a04a17640f4901d052e409a0f4c2a3053a445a09bc63100321aac33080c1011e01a47f4818b0cea1a1c7c28ec70d3a1a6c17f936f1012005c1c080ed060604dc18a98c5074a30241978c2118460d541fc8c0103d21ec449d84b717d50c56404936f0062183427981f50a5e156c49b890908723eec8ff4137832e064409b8f0286073e14343846d1e6a1e0c882808885ff00640348fe905fd03b634e884b2692279407688b080f700e403d42ff9f0a3b1c34e853e83d3302461087931829078e31d93608183119c0348fe90182078c0f48f8b1f4a0b660cd82558eb6084e00c8a5883d33f440f1c0c100d23fa40c5c6330f221e5c3b28f6c8183062c1c38f8b0182430c84191eb23da2e148fe81c50c561db20d9ca5903371a843528444832b565c460418b8316119a09dc13b0f49062e404818b1fa1064e75f881d0c2d062e318808f00d23fa40c5834532a65bfcca4980b088a0dfc09f853f009a12340ca845f1372285cbc5418b80320b62060d39f018201449b78466818301a415c8fd1273e18c4330808f0aae01a47f4818b14de0d14ca496ff30161a6c22280c1027e064c0cd8367104e20c442581b325f661a4aea97ef09f63d020d9c5570aaa08b408e88ef03d2383a0cdd6bd07ce575c277820d2fde3a7c7a0811d07fa263a0c9c069011e5bfc060813f301665241a286111ac605ac0c98367104e212c1f891ea83275af41f3820d036600bc0c9845332cd064e10784f10a4612343a0949b1176095403c8a848183654c2ab8193091a117c0ca88512f1601bc98080c0832b44542ec88bd228d064e55286a71fbe18ac48489592c923f8489e418b8c62185c3c087833186023c2ab855500d23fa41098acb1591051e067805282770dec15c4137a0060c14803411f9e3257ca047c467028e023c09b8c1f023e064c61a8c330d6601a44398c1f18661acc0a7813b02ca4dbc0ca413b8d6619845d983fd0b3604ec0c58c030776414cbc2829d2341065681f82a32271051e0478137183e064c0348fe90c626524c058445318a18c4ca4980b088a29bc34d8c1f186a30cc3598661028e502caea8c0f185a269c1fc858f29e6123409184aa828f053c1a28c1f186a30cc3598bb307fa166c09d884b1eda1e0c9e2818b180653442e181472519062e1fe88330d661ec449d839317de088c9c68b1a8277303cc2388cb312104de09b876b023e064c0478c35186604ec2948de30996358c2d48bb3186230b209dc4f30aba24dc4848c330d6601a40b5936f207e0a8c8b6975722b504de3b58f850d0e13cc08f8193011e30d461986b30cc201a4318834514de5bfcca98d630aba2ecc49a83fd125204ec5d983fd0d3618c441986b313de19840fa816302d64dbc09b852309e243b477f94892b0e083c60187b112762fbc1a3828317f6303c9c6956f092104de1fe86b30b0e16a418a8c2d088627cc36f84c4823f064c0478c3518661acc0348fe9023e47ec61a8c330d6619843189949068a29bcc058445026e1e0ccbf8a131832212c36f8c0f07f2297a09bc631183e04dc7618ff3277e078c1c14137a78a04da08fc193011e30d461986b30ed6047c27983030ab9047e3b58f850d0e13cc0c9808f186a30cc359866114de358c2ae8bb3126e0ff4484811f02771f0ccbf8c2d1762306436f89f2823f30d45d983fd14de1a6cca986312dfe0d142798c3310661acc4f7866100d207d40b1816b26de1a9c246845f062a) (ReplayFast.packedGroup 6 0x40d494f886684834a7c81a41e1a276462414c90408147028c06e8f550146006418d831d0daa119c17e86c5091a1e6c1e58a59077e117c77288510372469461f98590bb24272051c3c9014507763aa8b7e837344a4819902d1135028e091892708ce1e743cd89170daa0eb436280a306ea0c641b481e103765214acc994312460cfc2439171318a309c4018b5315b606e403c88bb096a5e9c0ee41e18d56611c0edc0190cc229643268723318a00ec47181db187e32140b584fb0ff201e47c38b6f30ed076e907936d23fd028e36a891708ce1e6c49386c50482521418f801905fa296439188890e66143427c8509318a50fc7a99375242e117c0b2815f03c2076c10d854501450906120831f00321e543ce879b05fa2964391892908120d747c88f392a720b843a2820d041e15ec27987329253006452c87230f3645d439998590aae05aa493c3bf122e5e1248cc4270e65245e344846692234b3477648edb0c214b2471cf5326da3dea036c06d00fd23467f18694918323045c848cbad42421a460cb9f0b1e2e6245ed0cb2116327c90a48b1847216e4acf489d86d6309244dd1ff241e14345d642a7a256486c1539034911344ecb3e921e90e7031406b802e873f13ec83c410780d60e7c083486997de01e466a484f84f60b1a401d005206a40bc4c290408ff33ff481a8b0120811f96107820703cd13d627a92168f9344c491882a7206d03f607e92da8f2744d491f82a720751d5625e84c316ed12eebc5828b0cb2019c25d474f8b32164c7318e211c7228545cc474d898238223a4ca8b18321304619407187c2083403847418dc22552358c62b0d611cfe07f8a468a03205c28041fd902a07f2327c64f16411cee25e8b2a8e1f416c27b850d0e1d1cae2618e528e1f46b414c91668e1b1fa439f87c88e172de45ca83fb16591c26316966d04c11b2e00c86d10d6b26bc3fb46b181261e1a353c4c11c19109e38784268d3f38bc6d484730bd51a567fb8d108ce35af4c3483e307c21cfcbd246639966163c656457b911215ecbd399668c9f2d2c1fa8b3a8c2700fcb2d4611967e2cbc2608c98837f573c42881be8bd706fc42891228bbf287430c4551898615442ab8b16888b111435a45db994202c45c8458593ea16122dbc59b1895160616580148ab741cc2ad8e2707fa323a2adc3f907ee32ca2acc231152515264d787f48147017410e80a3005d01c67d583e1041e01c22a0c0a3159914e600b8cc085a712641698492813b0274ab744dd8a7213745d5453987ee3b8a29bcdad05a237d2290c647158513c65f18d411ab113be5d283b118a5136e26d8b08850f20dc14344dd87f22eda1d7c3af076a0ecc6df43af97fe0ebc5fa44db969e2d42264d20f241a1f4c90444c7a2f60a7481944c5a06e44c49188bc7242911f690a9637226110d621a8cc488e324244ac8f8088db2cf459083fb169511563479658888b4c1c21d40a9842a02a221ac4bf19790fce78684988753037447643a58462089c58243a1a4c658dc8a343838b3227a2047c08f18260fcc5ff435984d618f21a1c58117810be639d84e880a7036c02942d388e6170a0b5c6131f7a304c1f68c0480b70144c8c401588ce00540f8805b33ca64f4cb2845f040a168c0b5847d1bee0ea4324986933725e2a0b5c05b02d601a45c28bda82d720248aa405b88ce005400c868300b618c4c9e845f040e08240b599190316004cb0c8f8532963e644f0416b80321a0cc9e820902d614fc14bc48d32c9078e4df874d0bbd016e02d846680d30a5c9cf405b802a64f410486832c160be433a867f0bae117c02d8fc7132e0c0c54e8ad700d217a4c62819b1d11016e00a993d0412081ccb2995503e20be40558f8b03c603c48e082d30b46122404f829702b63f4cca5805b2c32473c33642ff82d20e1a0f1c8430b6e1fe43fd87b90f7a078cb9391c085f33f448f591fb1f160c4484142d3a38255cc4cb41f5ac7249620b5c6310d3a5bfc4f0883f0f462f4c40c875681072e1c89840318f0a60f200ac467010618c400a981b02d50056041816b323200c4009868310124f6c3188661002a117c16981f50f06112c17c861727fa5e2cc058ead03164b6c3278ecb0b0e0d6414b834283eb05ac22f80833232004c00c8683101219d400a80bd14da11647f4876b15660d8430681f485f314bcb56847d07410b4e3188407108a212c9a4818b301629bc3d182070d3604920f4d8f7202905ae00c8683070619d4041801508be0be4b42978b031607a4a2382d30e5611540b591a507260bfc1da8d4e85f3117c00a805b017a112c17c43838d06020c3188015080e29e4422884b03d2602c7b6811f0f06016c05e435997be2f8c5d2859907490bfe5ef960117c1020e00a838314da0bfc04193fb0f0a4dbc00994a30ed61a1c33a845f08b260f4ac5408385fe00541c180bd1fd229b43b58f8509e64dbc00b88091f1607d40418f8712ea0d6421a438385fe20247c5867f0d06198400a838327f655449e18f853036193c2c38343052e0e921c1c2ff002a11141c98fe907050e868f6939f170a0c521c1c7830d06198400a845f089611b41c187a31096198c1d0446d9f16092c33a879715461a7c249444585fe202433f86830cc200543b58de31f0a0e0c2c38343802a606ccbf939f07490bfe1a1801514da02f402d82ff08bd)))) (q (q (ReplayFast.packedGroup 6 0x20744098bd291db18b499247cd9f42456237fcee50c31142637f87cc895712ac284474d89561d341148b7e91a3487492491e7130a434245ed21d29be44e2444c215029a1cfa435c5930b32347a3a7d209248649048f1892f23790eae435907a820f00644d6810707551d362558509181d1cce50c8c3e8da740ac8199041125e40ba366ce8d25391b1e78996e909250d961b292148d7f255429f46b19f6a3d3213dc27b2b1d1a4e225873c83bb0774bc484c30e99177e1e582448a3b233c189450984623c82252c3f929e90cfe90c94df226909161cf833f0d0603f400c879b0f2a1e7412289e70cea18c41df845f10a212941ba836b0f6616f436099e9130212342d786192d921c8c22585092dbe15944c68fd90a1a0c2a284c7330fe639ca252c33f00321e6c3ca879d048a279c3fb833f0f360efc22f8851003218c43ce8795048a279c3e5851d0bbe1c8c7f898c5091a00ec252933d0e6614249b6830a894b03f419f86830f361e543ce82450f961474246926d33d2631422f801906d212944d7918c8cf317043d942458d0618c407e8a6f068a3db4b7f869b13ca10247418f53048a10a47bd8e771e623d74286862b00ae5d5c01c809912062424429895902560d9cb248f428bbf284c2ef45b7873e119a28ecf531ef6648475d44a586d218e43f48a1d142626d430c9825323218e400b99bf0e75127681a8111210d0ebeb978baa86cb143c865435fa46244c415291f2863323442db8d268527292414940a98f0a02a209cc02506ca0bea07ec0fd003204e405183af06be0064362860706310d7e1af80fc875f03f4131835f80321b143ad8a59067f006c23343198cf241d416240a38d9a028a0e5c22f28f2044a09fd0c50eda47fa08fc3e11f5635ca07ec019023e1b5407e411f8d8e1afc4f0860081fb03f400c811f0c621a2433a86c5094a28444f080a31f0a1a1c09f801b27b6006422f81cb06c60e020e5c05106de058c3a289a90a3a1364734801d125904fe08f868900360bf407e811f0cea028c00c8a110e46129422f813f0636072c24883870a3a0cfa0e5c019090e029cb74852d089e28ca09fc2fd01fa047c31886750d8a028c00c9a1b1f0a2784b0c84a50d560c7c24680db01ba23b429189a92fce19341af91a4823f028c3d240fd8d9a028c36a811f01fa0e1ccc393db003607bcc6280690d262eba07ec11f343627dc3d28f850cea04fc028831927b60dbc07e82fd134e0cbc0e5413f823e65947c2801914360bf41bf813f075e01344d398cb0fe61d54cdd8250875f0dfc08f87a50cea18c417e831f0d3a2754bf38723123103f63c29819138e009407e435f8906184424e874f2411047e00c8a1b0d8a1b4c24689e12c321e9433a8a59023e0e1c1c082692fce0d7c7c2923d13521fcc902922d219604cc45e411f8032286c36287a514b21a2436989e12c32121c2469a1b05fa2224028831906de3b940548f850d0e047c3a281411352006c358832f03c650fcb6f8565098e0ebc14e83ef13e641c2444c01914b21c8c33a82fd06fe5f9c19fc889067e1cca50dc6c70d7e1a0c4f09096943305ac03c89288d871b0c74e4a1790921e9a506cbfb3215282622691a893ef1a243d249f3822207724c5c6c30fde262a12dc7d504b526e62c989b893e30a7c5cd44e1877e13821f4c4ed07d106c600c81b0925f0c1c550478b820654fa386c78b125d1a6634c870c93df212455344e5906e666a0bfc17f09c90c3e7d8830e905f083c41749e9803228224eec21f30850cf6350833c84a3094474549d5849e3bba3bac8350ee9032e11a80ca938b089488c49c190263caa257c593095d26fe2878af49377143c4e2425b8c4a096a4dcc22b14811df62018a5a8dbb08943be4663803227da1f4c14907d1195eb5f86570cc51b6e36d86dd115126be22587f3ad261fcc78d46798c6219e24d4c5450eab113c3aa499f883e665420e499b883e107440b9626931b5de4bdc8b57098235722b1c46110a263520e5d1eb210647dc0e585628e771404c054611967e18442618b3f0e7618424c0c6c10d9e1fa455f47f389861fca0f6d0d323d204c48698525243d059e0d481ec82c3059c0b0802e92fb1a6c53746b1a3da420c8d9903123fa1ac48f940a981520e9a4bdc61f0a1a2a5a4aac69d302e53e2185d13b241e0c2c84943a5845a0e922d2c8430b4a277219ec33d2f9924eea3983128c2756b4141882513b5158e8fb91b3210647f48f686130ac524d600d82b883eb07d489f493385020b12498d7a70a8d24be2288546925361dc5938b7507da2cca493cc37176a0fec60845c9889a1bd425944bb90a2448c25d42899dca1724144861891c71cfc460c9d11175226e0c78ffc80db063c0364867957623023fcc2c100351d5639f84b88af760d4c2b89aa8a8b00bc39f8f5a89ab487c754913a8147028c1cfc3cb003507760ee8b8085cf0b9c1ad808a867f13e426a4297a4364b3489b421f811a006a0dcd0a91d52431a051c1b932aa028a0dcd84308ce1e6c05182970371076e2048609187d06e623380a30daa08fc33a884900321aac0dc86c514225eccc9e821f04060cfc18c83750d120eb41b481da867f0bf479c839f2d5e60d4c6241b988ce028c36a8545047e1a2442482fd2f6664f4103833f06320b840dc8c3f09f63f6428688888a8b1a248704509a256) (q (ReplayFast.packedGroup 6 0x1ad641f821f08be006431885bd0ca61ad243dc6df097a2b12420c84b07862ac2416c0ab065115262a48ed2904b19cc2bb415d85460572285c50b0392055a16ac3bf1bed0a16125826b04d20b8c16a82848047063c01147178f620fd4a52470d8c4e1c14ca346f5812a4baca8e950e8de70ac419446f18032290c02346ebb05a022a340c2630035152600c883f0cee1a042a446e998422c545f595af183d134640a84d08d33006454b467d81fa0ca2298c2110a6119ce00c89e71d7d191e32380dd33660dec52846478daa180606e8328822708bc08945cd80ae0a6452d425d858a006a01ec03d2cde09722bcc2951269151e376844b08ba12ccbe9867d0ce615e2291c1f9021a074a148c2912b1d13be1668014888b1c1422241c39506070a240c0c713590d2e4d4898c8663285ccf689e083f7067ca27417995e2005208bc7470f4901de03b8ba4820b0b3c137833080ef041408b83c500ee317c2ab89f70ed6316208bc07718be0d2c63081fb1646130c0bc8a030902315427789a50b0e2794af58555022d12067bb810483f70234082c07718be05e45018c39020a31541da8481134a155c2aa85872bd6045e62c8c5b09ae1f0c3868522820b30e41a58c6100ee317c0bc8c63106a08b408b81fb0b9a2c8c26180790a8e315c08288bb258611a462e95eb0f5e3e3c0fc8a3a8a8f01dc62f834b18c2130c0bc822d01d21b7c9a18a3b0aaa155c43d95eb18b6316449084d70f0612a422085468b9b07ec11d854381f22a720fdcc51187207ec330854316463b44629827100ee317c240823b080e155462d8a492301162623484928a870d2c630807718be08b426180791dba3b4462941fb8696318462886e1187201dc62f822d03f62c8c2618079150e220c2a141fb8696318403b8c5f18a21b8461c811709022a1c2aa897318b64d6c0fd955d18a6643c62b44818696318403b8c5f022e12f45568c568697045c2404179869630e40bc807718be045c501855518b620fc3f68783104e0d4c629840d1d0609c4628434b82f201dc62f855518b61a241a5417980ee05e462f4543a58e3142122c3b5083506864fb80978036005203bc07718b6154ccf28c5880ef08fc0d08c611406045c424878300ee10341a989e318c620ccb058b230386315c26080e918aa283c61c83cb093d01de0d08c612c162c8c08b81c318ae130436f80e90b9a08a43c18a0518a2101411f8c551076283c61c849f075a0f1442095b714e25b64c4e8c5311fa01d403b861d0d1e05d449282012e52025c54f41fb878638620d0ca03022e1e0c424997b0d061794ce281a10e2e607c10282091de21a649f089c08387112c26f85430971045e4128a03022e1ba43758aa30c01045e63081fb174a070c62d8aa52ff6045a0e1c52f174a045cb058b23048a315c0748c61098208a44128a17075a1b642c4864718720f3462a883b07aa6274cba88fd0c3a249425481c32ca1191e07484c1075a686443f88fb03e6245a2c4cba5022e091462b8825142e0eb4b058b2318c25b644d141fb974a045c0fd8c57048b2a0c55d41fb974a1a2461c81172c162c8c03c8661287a268a08bcc5f157e31843238b230986045c37886f50aae316440b8a030aaa316c503867f13ad045e630855718b21b6450186471646155462d81170dee1bcc77c81fb0cc21a247c297872dae09142c4411798c2155c62c86471646155462d882d103e20945018c513042045c9c38587147a57ac3e184d71261045e41c822d0db228145008949129a254c55c935b10fe25dc38881172c812afe62f855718b2280c76f4abb98b62aec55f8c5e8c8f155c3234abf8aaa2e9255dcc5b102e2e94bd98aa58aa63162541c44b1505268e11f8c54922f0f2462a464798b21c7c6308a030c8e12f462b86f50de207ecbdd867f13ae2a92323c08d045a2a9410f871f18c21b6400a83ad08ce670422f866118ae110430789a318aa03cc9a78c50811b023448b41798aae316208bc61d098608b42e3840501ce21949c881170232015c323868f0066024c335895d1172214c04b95a702f2221255cc94d10fe01e4a80934318a21be462b4a83902e2094bd1458998ba207c40b85870b1257ac5418c58955b317c38f8c6109862c8caae8aa517492aae4fb8014954b155462d4aa1a95a2a6a54ec01b024d2a6e00d8122952f279c75e42df8d1e0b7a549c69714dd2a2eb8094391e7928ae5159504950b623c2994a7b907e2abc36090ae8d2b19fc503431986321a5253cca791896349c68c84d710d529e653c85990b1a347426b8d2294f3311c62784d7070529ae23487be94430ad400d45e38b42135c51085e3103a5ed212ec03d04b9296e01b968c94a317040f74889841e2222524c8511ea20834cb346a58d4a0bda523c0192e46571c5578ebc947328e45364a419d9e06acb294a398f065c8a51bd7f51aad28be2fb99531bf928b63eb8e812491289e92087d5248517d66a18d588bdb17d42f686b8944b191c13c498b8c52524478e48438f7a210c3fa48a38cea62dc28143df8fe2262a052c0a511461a941ef49e593ca165c2ca8c62935f26bc7094a1b9f1245724f9c24d00de00ba4f2cd7b0b36317a4dad7eb2f0627424d7ce03097a3852369c6d3207d1bfe96986fe930b189473a407b80f600e4b5849818b1a5512291c1fb0a45255631596f29233) (ReplayFast.packedGroup 6 0x1f5435c896710b20da450185f10e52173c86c4a038c4a1ae44c1d66b12d524be346910121fe1c1438f8d7c91871ca4860470d857a4d922f6d0b70faa18943478efb12ca4b8c09485ef0bda435a2f7c7291e1517b646183d121810286c838efa800b0dd41b490c106ee12241ba99170d560ddc24487fb000a02841ba90d313c21f5430d8d6b125e280c18b90b90e1a42f2002c0a106ee0dd486989e10faa186c312836909e612245028a0b0e5224bc3a9897f130625a435b85ed0d721c142f790bd2206001487a4a0ba1aa1c3486c4a0586ea0da48608a0386ee0dd486989e10faa186c3128729125e1d4c4bf898312d217b435c85ef1406442485f90fb000b2a6418b80051d09280e15e9365216d280615d801a93c30dd4862461b86ea431417e89e106ee0dd4869831120be3e2c9b0861b219d27861bb837521a61f541b482bd0576430480290cf0e52278486347cf83561f3a4f2d0c5060e42da4f0c6252e9e59ac48447e58c6a119a3a5c6e1066d187e10f8014855b0ecc13882ac8c37431c30d850d28c6431c286861f0c722784868461fa18e14343a38661215218f479e890510b21d2c85987e50c3e42a40228747318a3cf448688b72df62884861461f8e8e0ac410f98c50c3e278486880fd31bd187e30f946293c310cc3ea90c493ab098c61f47558d063a3a38bc543284515263b2854884af095c38b407181f601c2122c22b048907ee2c881fa8a8f00642a3402180421d524e0c21f33811d3635294b482f30ddc0bc41af835e42aa255c74d0bae12aa337c21f0cdd1dd602680df03be082c575424d8b8e1dd2065c24d0195158e14a856280c3175c03043618d060d820edc40703b515eece6857a901f2034407475580261d520b3c01902cd1b2e36587fa8c9b0064326405f80be29322b5c7af0b1615aa4cfc4730845220e1df8e1890cf1d8ccb6431b8e3e0ca418d831e8a930f2c2a447178f0a274a191c5992a061c5c997894b0d560b3c44c9a170645215e34283cb1d2520a6234949e8a8302aca6242f78a820bda40dc22104460894588431b843e1f9418d89dd2dfe291c4ee965d2dfe1a7412787d68fcb18c4233465b843e4d3228bc48d15410c6e10f865b0fd61f9c18d86370d3a093c36a85168cb718dc4ee96fe8a2f597440c8516863718dc18d96ff049e196c09195c12afa551cc0e89bc8cb70c6c31b96ff0fd61f9cb2e8e9b06a6275432d846486370c6c09147d78cea39c23b3c29500351d3e03b89e51ad616646b347338232220c54346d38ece19fc3d246a99ab61acc71946179252616451d8c848a6f3adc24687e48a6b18dc07e86d68a431fcc24185950b1e219c71c84c11cc513f6aa693bb2a5913d615481972779109e2818014874f126c29a428f857e006a0b0c05910ae5942081c50f1d75027610a83a71d7101c600c820b040e085404d810302c20272035c07106ea01ac1bd89f727120052080d8352add01ae0ec807106de04043e78ecf06ea07941bd806b0ff605a49d689a7099237d470b8d6b07d60a3a035c37509ea01349ed815f03be076400c820b084e0b2c035841c89eb0dd40ec807106de013424593db0c72057c0b481df03ca0dec00c820b05661a0c4d384d1068a031c51799c727b2238c01787f300ba13f2268c1fd0c2d13262648a2d144d0a3e8da91ff241e4824289853684cf17ec133828e884f07640af81df0032082c06385d4883f077424183f91319023e0478bd48203006403881df041607640af836f009a040420ec0c7005d040603581011bba282a038c26300e10e2628384f4851345ec8198057206648348ff811f8c4e10c2038c389009a006418b837504d60dbc038828901ba047c00d91eb2062107c3994389809a006418b837504d60dbc038828901ba047c00d837b063a0e2420e841f02d630fc50c83b5205e40ac1e88dea883f0c741bd837506de01c402684d10192271a20ec0dd05fa107402698b51552138220ed20f241a18948ee8729236a13ccb3287528713013400c831706ea09ac1b780710512037408f838906f60c743e58785138e60d427983e309e64774906920f0c4a5924b5391fe87c7006c2904289a5a60a243ed411f883e10743028205074501c67aa826b063a0dec18b837506de03740c9801b009a01c40f191eb206247f48d991fb23b624bc279816d027a42ac3994071803600640268427023e1bfc1f1801f00e23ad2213c019084e1224c6d87a51f0a1a1c35489e10e8a2962213c04d0da613ccc2b84268da7006c369874f1d021ccc9064521987e2864369441f883e267c1b788153031082e05587d71dda082c2448be5110e3d4c290848d1e9a3dec7a18f311eea3d7431583d10faa230a3ebc2530c1258dc7a9420b9ea6148410587d71dda3dec7b5851315cd1f5e7b580ab110e1484411881b06ea1fdc7a38be51d0610242058f7b1e863cc47a6838b07a21f5c6e1420b8a42206c414820b0c130a5400d86088b07160c9ec452186f614824d6ce830812102c2038f431e9a0e2c66d8cdc8a4327044d68e8300363bb47b785211ced27064d6840b06e63a0c3cd89c11cde3d1c7a18e770716065c5de49c1803626b634483792f8e3a0a4d1d69705f525ce4ee80fc929b1f544bd45158392145249ac84d284924c62878507219924860278386867b12cc19e84b48d6b1ad448bc21f08cd))) (q (ReplayFast.packedGroup 6 0x3e408f968300fa0bf402780f704ce09b4159811b08c9047e17e807d009e046c00287e50ace09b203ed1c100fa047c08d871f01f203ec17e80f50d4a075c01d88a30029075e08d98a0823f03e410791c105fa03d4ca882f30f3203dc41780cf05e101f617e91c10f32181407c811b01ea081c107807d226244e489b87050c3a654408f871730e220ba08fc11b202a44dc07b80f50212443464380cf006a0944854407db1d6046c63f82fd23821e64302811b040e047c0eb807d00ae079c8c3407d80fa047a0ebc2fd0236042410481ed03ae4602104c30d006e0bf43cc860501f203d4103820f02121c14643891b32a248048bd871707360b320f6c7990c0a081c0f3c7171e8a20ba08fd245061a482a03ec10900f9040e216809510b503b640d986d075d00f618d867c80773a0c20482090422102c2038f530076047c7a38103110e3a6474a8f43041600f41c58ebb1e62079c0768f7b1e9a0f446df82631a763ee41fb83f918ee370c3f881ea83cf006c0818e9904163aec741811f1e8e221c7a1838b00760a7c330826f08160b2c7488e76820707b40818f7b06f63a0c08f8f4703da040c7bd8371048602ac01d829f041208440f3821904c626b2081c1ed1ea600fc08f8f47007618847418b0313e23d0c4b0836f1216040c21e4243848607b4055811f1e8e3a0c20482090422102c203837106f63d0c0f38f4d060e0e2c63c83eb18ed090e08f8874843302ac104821106d107b67a9803f015600ec741811f1e8e0a7c776830f03da5c3208fcf530076001408f8e991d063bb414d8045048607b645a890b3261047e0558e94822306ec464403d8156437201dc03b1ea63a0c20482090422102c2068f6f1e9a3cc4b4a8f5d022253e4b2f82f505e63dd474c868b0c1a0094313831106ce3d0c08f838b1e8e0da41888409080e0dd43048eed007a262c1fd8d42823f0c44204840b080e34ec69e83ed07de1bd2088c40d08125a547ae8f4d1ea63a0c17e811104163a6401f8095023e06ec05d887110f221dc094890f12de22d40f6836f000a5aa47a18f471eea0e2c34699b125c23b042af8f7b2c8e3d9a0f6cf530c1207b208fc1110416047c1ba81db81460ca208fcf4d0222082c7a3811f1fd2076c1b796a92b7626b20edce8304de0b0c19486d503b5047e7a3811100360a5417e8f5312220dbc15f89ac8223044410c82bd1e8e3aec73b8fe9031a047a15ec005014620b474a411f9d0639dc02b8f4d1ea61024203816b0daa047c7ba42199d760bf47a988c300363aa415f8eec82230374298403b8076044410c8f6f1eea0c1418e82bc860b3d3475d80051e8e208c20484072e7e39dc0c69661011e622c208831f060a01dc3b28678860b3a0c1968f751e9a10241048211060a200474c973d17510c7e204840d17a20fac5f3421982220b3c10482111d2a1ac405581e7063e0d3a088c2cf1ea6044430486b11221044601d836f04163a0c204840b1e9a3a647a18f75000a086418283d11e8e0e2c07e8d3a80770b3c355803b04163f1c088837b06de3d347bd85ef1e85044601d820b0c123d4c0888eec80771aac1678209042200ec1908e95238202ac1b4c1e7069f01dc183c5ed1d7500ee0028ebb1e9a3d1c01d8f432cd2221c1b88f6728123dea01dc2cf0d563d347dc8f530c4e3a0c204840b07a20e2c0988d3b069e145419288db1ed62314244803b1eb90af610c80fc83db192c7764111982e3a62076c51912c501b601a806c81c7195407640a790321e9a015c02b003e057c52740a5a1220444919405f8e3e2f32002c0051402119a01dc30707a2026416f40058d0618d415e8a01000a63840914005857a18d44658653077e0ddc1b485cf0f2a1e74002824b26c603442498619007612b435180a500bd00ee24980a70e6212143a2400581c60af431a88cb0ca61e74a15836904961bfc2e7867307922804002837706ea07b47c5803a83db037419240e386d2092c31a88cb0ca61bfc15e85cf0ce60f24500800506ee0dd4c6283e30e1900eec62870d03da13ec1f88c3f125214b401d8a190b0e038c30b41edb18a06ec21088d1100607b456d9939253d1c364898752807700ecc62870d0482244c21c890d10f2374444d4913831e40ca465ca0108bd1c363a9870d038a244c0f688d112da261c3ea862515bd230e2878f528ea7483c8ee96a123fd1c3684988cb2101186e39489552e9517b60e28f4c800b0dd400290d10b9f0f2c2ef93db153500161bb837521a627843ea85ed0c3600142e786250ea6503c9cc400586ea001482f461b86ea431a2f6c37706ea434c1b488c28b9f14348694005800a0ddc1ba90d313c2186c1b485cf0e1a17b22e7c005009e0ddc1ba90d313c21f5430d86250d56173c773892f0bde259c88090fb217e4bac18b872112da087c4858991201d259e1bb837521a6186c4f08005125e1ca43ea862512ce43cc87a89832629259e1bb837521a6186c4f08005125e17bc35585cf1dce013c4b390bb062e245c39049678e521f54312898325d524be1bb837521a627843ea861b06d2436c86a850d1415173e1bb837521a6278430d83690b9e0c5c85b90c10bdf1f54312868f1df6259497181290bdd173e002837706ea434c4f087d50c3618941b483ad125e1ae44b589590b9e436c87d872921c61d4a2e7c61b06ee0dd4869862513c2) (q (ReplayFast.packedGroup 6 0x29fcc3d87af0ffe11ac0a884cf2656531c3a841c180c22d849a3995518d504865f58da502ee172c0308b6104526554cb28c6b0b0e148c430819f024106265f58da917ee2fac0308b611b5208a405f841311fa249444088f502f61e0c07c946b03123674271844b042a4e9c6d581c11b5a20fc4f18ffb065a198453a41c18b16624c6d341898b0e20f42e383ff00c22d845f5822901d254a49a18a0f0312333c4308689014e0f2c0e08dad2d3a4e74635858b1b56369c41487be81f301845b084c3097e36ac6ce86ed32fd032e0308b61098612fc6d5893f1b3902fe05f8d3107f20fdc1f58dad18d636243b287bd0cf102fe05f8da900c203f420780f9109205eccaa86bb18d6080c1fd8f392a9e36b452c8576817f032c6d5883b017e23ec4bb88fd129e01845b08beb0452130c9c3858701fa23ac6d683ef2c1e1f646c48da73306522c6ce40cb97d601845b08347019636a407e893f1b3a03a425f9975141e01cccc28cce8197103c07c8275019636b21a3c40f107a20dc6d48dad04ea03e205fc40f00c22d845f5822903e6106c99b8dab106e36a46d680bf01f234c413ac7bd257908f6232978b0485050e82882428243168c6d340f99b263624c9283ef0b7636b205fc3f907ee02fa065c3fb29ee31aa05fcdad0b7631aa05ac661048501864ee808d081605ec2088061199e02fc05a8d1501960fdc1f58c45276e33aa065c71f1a262f14688822b28fa23f44a7821f11f625dc05a8d15107603e4a468c4501963404b6186df10f6560454386ab0436343c330883f13c628a400a83d30ec226f41c240cbb2d6086a05acd11178a08ac38f8d130f960fe427286b310f602d468040bf811a018432d8cce80c31044205808d02f60484b05827500c236a460f8e53076a07cc35988f711f6233c4bb80bf1c5e1b7cc4b866101961bdc6e740cb81f2394c1fc80cb01562a6a065c713062502fe60f83b503e623dc4678e530d660fe407c821f2b9e12dc37c844d089e11a40a18ca11c5a02ac05f80cb06260b3c1a34143983e0ed40f988fd11e6394ca4c899f1c95018613a840b08220484b05821f083201841fb8143016a2facc0884e317ed02d647b897132d60474ae9948f016a30720a1c40b024201842088275083223ec4bb88f712e223f44a7821f0286540c6118e33076a08f20a1c21f097a1aa47198457100e051cc4b406184ea102c20881212c16050c21380f9072e0182213cdad1b3a0fe4359887a8287087c07d81432ede31aa0a1d60b32d6050a20cc83b048a10646114143849a263a030c0f9084e10b40a1996b023a0fe4a35899f00c1050e0a1887b049a3252216c0f90db21be41cb8143158a109e359948d1949050e207824d02850e5e25e948d192909d648b808d043e05ec4f386fb05e1093610f95d0847b1de40a3c66108cd049e03e81268243087c38f840b081e36ac07c8147047a048405594e5291a0c140bfc5a32ce1051e38f88ef0e3e05ec04684271ca2087c00a842d08a60efc10f808d002a1c7c72a8dab01f2523465185990822102c1fc8c21076a4cdc47e889f028e4fe4cc98df31c9a22748624147843e023400a840b000a1c7c6108dd702ea36ac07c948d1946166420883f9076a4cdc47b897111fa227c47a822b15ba2b640bd814f031e054c0a8814702fe02440618275100a2034853824d1ff20bb46f94275a66e23dc4b888f911c220f41cc839704ea214c42e897f11ba1cbc38e932b2c91051e10f814682ff1e0c01789ab02fe132c4dc8e4c885b087c22f44278e3e10861d788ee8823102c0468d31082232fc210823d0a85108638f8bdb076a03e42078d67084252340a1874f28d229b4cb590e688431c7c2108d671ad2356c3bc866114711086cb58a6c88231c7c6b4883b17b632fc12288f712e20ed407c840f0e8e1d946b5960b1ace52340a1874f14c651a46b2948f21cd10368758c1e881705ec78b8d9301f21c7c70a8c092c16384c12c822d32d60ebc70189af1c2e1b7ca468c8b0b32102c359944c881727746a84409833a0f5a053c3cb339100ee01d80a6880f00ec3eb43f180762a4a083c03b020d0f8e01d86c285f300ec17c43dd80763aca0c5c03b0315066e01d819a87a300ec7b643af80760f721cdc03b12310d8601d8360819700ec065438580763bc21c0c03b14390da601d8a1286cf00ec34b4353807627b21a7c03b10310cf601d85d4867700ec281432d80760d4a10ec03b04390c7e0cf8980863756a426b992680bb00ec0ec902303be0172187c1ab0e350c1e16c8466860b393472a8e150052328a16cc03b05b1093e01d833b0cd906ce01d824f03650bfe32b95f10dde393c2cc8e4a85f70d243a382f7829e084217ac3f100ee35342fa42f3a26e0c3492242f18076109a161c23f2c1603b215ec74704210a6e2cc859e84db1e0cad4426784c6079e1e581e684871d9c121424b810a2302121d8d50496090c154829d2309092ec6a9021207a0a7c121c0052329086601d86310f2e1e4433b8a130eae3db2108c385000a0e02105d5cf149a0cf209cc0190c320bec3e0813884132a8407e41ed8ed60bfa0f3c0190f0a1f6cd00983d05021da43ad8f1e83af00ec17b411f809a126208dcc4d0162331a07ac4050e8101f617e807d023e03e4125804f01ee046c07d80f504ce09b415981d705023e0c22c846083af) (ReplayFast.packedGroup 6 0x5b7c31894df26da020c2468fdb0e46009c32a8eee8a07087cc6d812288fb00ec8989215008a5b7c91992351e7a243445b847c807744c401d8503242900eeb23857306f21cdc34187970f22062c00c803b1421140e87e922724661a34b23855f1e0a240c487846f012a636c84544ad90124f6c104447da64248121afc37102b204c48f043519e7a485213cc00523e509d61af847c84bf0dbc8f04001a42a097c86594df226200148f98275246a0dc48f081311d5e40dc00d85010002460212fd2150c4210f4a6f8909226225641b7837b23c248d4394975c8003478409882950716000481b8035031a015c25692968003478414a850322620e2c098814f242a097c45688b5117204a444683510be209e41b281910001140e15f923123c20e2c14a850303220edc47288e7117222340008a248a07053c1b24501843e256a23cc75d0d9e1b0400c89d10c321e043f3847889ff0a8c81944d7aa9a55541a343e38bbe2a8406a871f07e2245a1d1c0190fde1fa41d1834f14f5049609283a380321fbc3f886c10d9e3b62142c611131a0fdc0ee41258fde1fa41a7863100321fc43448f8521d20494413869d0d362aac9e6845b1fad0a0e1418284870b012cc714369a3d607248fb40cd819a1d220f8c17b25b505e62d08384821f16c47b4959f021d05260a497d0824b1b447c283e280c713fc2ef84d70f4a655427f80fd09ae018c2c081252faa21343d3412580c6135c12e84ff33d203f40f886372dfe14d41bd837125a60bd48f590c523fe5f748ee4063b3d2018c27f80fd09ae05e4158846680c713fc07e84d709de018c1b4884909fe14d434d80fd0c6e602c26b86bb07a2081c092845c86d318dc00c84d72faa65cc2f2884d126a0da44db983f040a1ce41d144d789ae13fe28b967089af177c07e8689012d133e752975e895b22e409489892b4d12961188732890b618c9df448187f6299a180c0930c5e0c043c344798fd60cb21ccc27110ca20341cc4461852a006c1e4801488b31ca4c7e4457ab76098cc1680d713a50cd65068fea85a306741688334837b01e411088f911fa22544408169037a27220d4d53d0351114e2fd85fd0d2910b67bf939c884f1acc2524425ae7e005220ec0fd064d01060208e572a2222cc2f889592cad10661ae8210882324c48a942eb81920baa205c03720110fae23c857c87bb027cad5439d8d420cb21b0d30715ed0d2e966913882f70cac0bd89bc852742a4868830d218903d616282cd00c60a4a001c00301e90d0600185088617000c7d6421d80066002100c0032c7d07f6001956a8353000c452416980060802083c0031109036600188aa81031d9404040a7814e3e8c89540a7808a010486340818b82020204dc251138d020604081fd0032029c4f387b28103191c04b80191dce1b5404083670b8214041b0408181363b9c36a8169000a02042dd81070d920362083ce7314710366002809b02ca006c773824d0b82140404086d506d656e40b4815f0b7603648d186bf0a7e0c2c1a0958b27621fcc2b285b30d9e1e4c774883f09fe18fc55b9133158640e206cc0190695026e52880818b8202043fd824d0bbd0206040824d013601ac0f2815f06fe500c3d9409b870e4f6c773408180320204107820701b2041cb7a809b03ca408c0fe806713b5041e06c80810136081c107824d003206a40f2815f06d6277c0fe873f020d06a60408207041e5bd2040c39d01020134490408180320fac1ce81a909020f7410e87fb03be02021cec3eb00320e740639022873b0fac108839d06ae0f74ae5801908390fae126801d03020f743fd93db0bbe0e1c06e877487bf13dc90343d38a3e615a1cbc23930ad0e0631b87eb0d820e0430c43858bc62054409831a868f188421e42758c565d2c9b689050be2257a0c4c849151903e614a841527b648ca065c3df0eca07f4ce440bf819603e46c98beb017e0ed43448cce819703e46c981891b5620ec05f8beb076235fc065806116c208a479b8dad068e34c41fc8a910d6609d447b99010e8e25421a3cbeb017e03e46c983b11afe1e141da8ccf075a0d1c24f8da8868f2fac05f80f91b260ec46bf8f371b5a06246d583b5199e099c6c487b1107601845b0881111ee25c41f782750e8e1f7c2c388fd129e0eb43c2827f019608a40bd85992c1e31ac6d39943273a561c8114275817e0eb43d24189817e2fac07c8d93076235fc3c283b5199e0eb40bd86850ada215c3ad81891a6258cc131893313b1062607c8d9317d602fc1d88d7f076a333c3428f371b5a20dc423817b10ae209c3d583ad0f0a15b43a3806116c20fe454888f712e21f74355871881f302fc1d68845109602fc1d694211b5a0eb45f58c6b1eee333c1d98d7f077636240f88da9122a0d2421240cb875a2fac0308b610196364c1d883b51afe333c3c2849f1b52130c38f8daa819701845b0817b047e36a426180cb1b561af43aa40bf97d606246d480bf01f22fda05fc0bf1b260f248f941c1879221120c4c0bf047e364a090c4cb30f502fe0c4806116c22fac11480bf082623f4479995518d60484cb2981f0b46132ccf48da730f636b2090c18900c22d845f58229017e104c47b897111fa227c47a83ff1b4a04840e0858732c907065f5817732aa31ac479889f14ca29a40308b61038202b405799e91b5a659441b85a31b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d12017c21701fa0ea4113823f0272312c0cf8f2f168e1bf42b280191a4e20cc3d7802f07ea33b4a5d83bb19aa338c20286e101ce1df468c844b33c6132cc3d893d128223cc46b80da805f08fc69388330f5e0ea4625833d10d6067c0178469293224f44a0893911e6235c45088f1132a07441db939b029e1d1c1088349266a33b4a5d83bb19aa338c20280db80061d2c1ca8106805f0ea4625833d10d6067c24984b70f1602ac06480db005e28cc0e984af19da225c3a388e9212a084209cc6fd044e08fc2b280fd0752130c5908217169604e4249846908ea52644a0893911e62284478899516961ebc590858d1072073c3278b3b314a4e6c17d9612839f0064a5d83bb166e2ce400187710ef62d0cc0784e309b2296464e413981fa0ea4590858d042e2d2c0cf823f1e5e20e400c80ab0192036c1c8864f297600bc23484892932250445081cf029e378a017c78b0b9200bc5198d77035e0d6caa781390ede08421c8c7af033e12bcb028747112e24e41c8987b08d2132c3c58a330a51089e1c98217044d0e4e07e83a9098610d42349867091e33ec62585a90726347a21ac4c301fa0ea437e99e50aca33ec625833d1a3e0fac10b8d2687d75414bce94988727124c24780ab0b7a00a4693433d8b523b22113c0fd0752089ccf28469167a2c8411286fd0aca11cc5a28b3d16422d2c2369499128223fca3e4227967a03f41d48b210926123c05585bd0b522d2c0148b4483bf11cc78741d983b2077c2d48cbe83b307641c941df998a155c5dc41d98b7a330c03b8cc90b8602f466282270b0e076459a871f198e331410f84671382198465e979b0dbe46420ecc1d901ce03a465b996b1979076666281d92a064e1c21a8547198d07660cf8cc5044e25244a9893930f6132c97d8cb906162ee20b0c0e9151e076436f84c12e521c449a1853d02c1076639386251bde4c4c371896501b224ac3bb84d2818f00641f5405d82be00640ec81df018e017419e845e888b1944108442b88ee124a212cd2b1a720fbc696441d8072011480a4415807210f2175c60308a500ae36282ea8027004c3094017802e00aa1c5c5fb0715062e341818a80970014025440b808a102a122c0050849008641d8244803f007c01044078cfe101a0b0c42b02c10f8e3108444877329e418c43418e060d021dbc2230a450a0e00282828717181c5044389868a654c27343659176207ca4f435f8ab2540c0fc8a8112950d462618000868f00148c5432d8b6a1252168d50507f654ac16b4187929e540c479889f044262940cf9499030e12840b441278e8e20cc33082d10681048e0938122862701cc08942d18ee21e7a147c7830b5509e61fb80b10625099631084d680970994025801484eb0e2491b84f724310416344841d020a0b2212fc22f045230420d9c759036500f60268051007908263f685bd10cd071641f8aaf0659056624884930746170a0abc83f155e28a2094d35b11d20b4207cc2fd2cf9037ecf29869303d020e117806c80ff1a24166406d906e11fc5314027af16196425c40078e7a12d439b87391111000600390cb004e01b4000819100360b048f94001a42a01fc898800706ca000491a90cb01060db457f91e0810701fc8988001246a01b4013800721964854021836523e6020c44581591e4a04c491691e1240a142c917851b09da116cacb94df10163f6a041c9091e7901fe036828f004d01b600390cb242a010c1b28001246a48c41a3890d111e01b400291f303220d7a036c027000e0d9490a913100771d9ca6f4027800248d4013803b06e2478201dc02704f2485400397dd2195009e00390cb206e063c1b29215000248d48988aff23c20db452291f28003001c86587470a220004898862d242a009c01d806d206e13149a5818f00462b3cb5093e703760bf48f0800d16e601ec009801d1ce6042406f406d8ece00ee00390cb000214445fe4027800e00043a383868003485400390cb000240dc01a800523e60644288862b2eae1db4c908afd121a0034437807f240a1f540e280f92115000600085012301000600390cb0002010c90a4001804e40dc1378001051e090a000c007219600148f98191240a009c81b85110076055c0e2908b242a00049188bdd327248ca01dc0072196222c48492ff2429009e00390cb000a47cc0c8851100ae0a74902802711ce261c1dc843307f601b2013c007219600d40028fa723e5001e0039233007648d43128083206e009c90a96df2eae24244ac964904bd020e013837b043e48d4035836f242a422c22c91e0800f009c01d923501060dd48f984ad052a0acc15f9181206e065c1b791e107160edc47288e7025221b4003952c810700ec91a80270c7248c41b7800523c247cc5819181010608241c2846681075fcc233403b86f6009e01d92152262009ca6f829500361f2201dd6df004e0de413a4027804e48b401d84f7242900ee013922d226200ec91a87270c5a1d444c3890b06a100ee898803b23e6009c916837323c248545459221148a116c81b403ba2620de491a862d004e48b439387f9206e1d444c3890b2eae4852013c027245e00ec2839214807744c401d920529fe600a01dc03b06f205041f180810bbe087c09186b52fdd00ee013922f2262485428394df052a006c20a4027807611f428185df246a44c400c9215008a) (ReplayFast.packedGroup 6 0xed4bd0807907fe44740b7817502ee375c723878f03f9044e1da8b93045e06f4089887f11f65414209841b1caa0fb44188df30eca1ef442181850249044e5c9822f030602fc03c811301d238c4ae780e1037a0a5400c838b089e65942c3993d040a072c6f983ed2a0e54aca2b41cb8c920a420dec079076a394441e81cb01ce03a405f8e3132d623ba0b8cb9300f238541da82951caa0ffc56c8add016202bc0568d690daa67a47289337000204340de817102e6214c4b286b7003640fa0ffcb931c621fcc9a141fd8a96132c51f8e4d0b4612620c1c0e70781041607380e9017e09ec71840cb9726098c14a82fd00323ddc0658e151caa08bc0fe8105106e37cc20d83ef11ea496c89f8eb10c4622bc42c86670c861904100410583fa00640658e5504c60a5417e810519460fec1ca410583fa2e4c11780190196395441b841b11ea4d6c47e8881017e039c13181ab2a9e03f419883131c6223bc553844b32ce290c0ff92b303061bc44fe8104872b496c89f88a71d6107f65c980bf01ce103c1178019075a0e5465180cb1caa0feca82878d11ea1e141338df30f6206740fe40cb81963b4a189c0e7156a5114167826f064e0b240558312875308bc3d8881103fa23d20d8c019075a0ed402f81b12aca5fb417289f8872b0eb49d68e1500321e3461083b500be1e144b9845687275c7c5ed439187d661ec2b094f286cf3f0c8c541d78d3a075a1afcb21168e16645a5428f8f721edc4fc8eb485170b3cb5e423789824d0a033c9731049009e1458067004d07060c29a1a8313273ccae40d79262104490c4071800a0052016c237005a01749d9405f80be31345e680711a26155ccaa8d24818b035c06284e080bf017c0c483fb051d06260388189047e5e420c4cbcd00e2344c0aa90c500be33f40c48cef05a2067c6908a53113a5e4c8f5418980be2f340388d1319fa0674168405f80e25e446948765179a01c4689805f0312154c68d405f9a521d940408c4d00e2344c2d28d210b220eb402f87bd00c63afa02fc1c119fa2f340388d131a520204626815500be2d241148cef2ee266349fc41c1838234a2038c071051f3d5467e407180e20824694805f33ca3494147856501fa0ea419e8c4d1a420fec55e833b913e23ccb839499065b02ac2c4428f80e20a3c62682f18b7e0374c37428f841234a4cf284811a4901c6104812100be2d24cf28d251a5201c408d8d631899046e2cc835e80e30a3c09099e51a4a0824694883500be2d2411880190aca0cf469087af1ac6313408d83fd0052067cb8384af19fa225c3a38939108261eca4c8ce5099611a429484930f1612dc038804d0a72151466b94870db2039c3be8d1a851f04841048d2900be2d24cf28d2504621aac14782f11a42162c19694f319fa212c11b818526910cb6a05976485e31aac14782092baa1b5c0c286d2851f0484cf28d25041234a441a805f169208c4626811b0b32295cad994b11a423424abc8cee841300643b1883f041225e40c28a7a80bf017c78b8cfc84a3054c995867a830f067c168405f93ba025c1288d1b075a582c692933711fa5e444e08d092c163494051801b07fe017c00c88210412245c6268d290f360fecbc381871a41094602f960b0aaa3492125c5ff0c0e20fc770822587461b2a0e7c77f0e89062e7588f012c5e43ea0c2c0a30bbd033e1ef91fe8147245c067801906ce101c067871f01460fc2067caa113ba033c061818503160e1c1bf8251043e005422f806f3141062e34493da830b27740c5412197c204846b781850aaa35e20c2d9e91afa655411f996500ee28dc6ab85a31aea20dc5f08221257e23dc4b888fd11e6227c0908d6f033e164c3ff855330f607443a38d690996053c2934179849646a2090cbe1030a1a2400d81850d1204840bc8d790f06073c19d8014839f08943448cc70cfe355c1da81cf049a331c6ab83b516b201e400d8081206235f41e8879b28a908963448813102e006c1784185844a06146b442258f065a243c1857f1afa05e46bc81211026212cba08d571aea162c0e783ad2e3906160bc85571af105e6caa812180ee08841478d7d0722355c51b950511fa227c0908d3f076208946bc81791ad2166c03b815514fe12c46ba4179844a35e40c28178844b16640e74185aa0a23f447980290b2653cca4c80ab039e1aac234832d1af104861478d7d00ee0e446ab950511fa23cc0c2822504da0482112c28f1afa01dc1c88d572a0a23dc4b888f511d223f444f8d692f7e08920bcc1791ae9048697d81211ae90e4611f8d790aae35a43c1876b10960f243d1428f80ee0a3c0e08d56851f1d9441f99e91af2155c6b4828f151a35d41d6858d039d0cee1e68461198d089e1e284a2844b01dc6be859b1aae20dc51b82251a961ec408a961305f61f7a0f5c6892e39073e8cc8be10aae35a42eb8233107a103c00c841b134a23f40f58d7d039e358c51b41eb8f06278c41f961b075e15fc19d82eb13ae26320e7c76b17c20ffc0e7821f003220844e080772f0e357c0c38d74839f1dac2eb8b59131a65fcbfc81ce824b1fd409287f6839f331c5f0801b00f2155c1da9031000a07a209cc1390d3603f4537845c827312cc07e80190bbe04e44e7845c827317fc1a283a30e75036e11b81ad146201740f5402f8dfa03f4113823f0aca0cf40178d1f0986)) (q (ReplayFast.packedGroup 6 0x344457280be8197176c6b380ab194200846f88f551c26005c9d788f511d20254729950b29f502ce65093af11ea23a472994fb059e584c47b8971033a08bc1e583bf000a0e7c0598d111baa307c72582ff138a01e41a687ff02a6593480e40b5845e0ffc6ea840d02ea2a3c0858198816723d49ad88fd110223e447083ad07960efc6888dd5183e05d403c8399046e1a7a04acf551c26005c0108df1172232849d788f511d223f444f819d0cca20ec00c8765012a359c2ed882b1f36161c71780b332da1aac0e288cd0df202fa059c0170f5623547be9595017d02563b2819d0daa653c75f85870f564fe406983d680433d5401080951ca61d943de8ebf0f6606141d1409599422e4470980172a0a23dc46780951ace1acc22182790516392a04acca12a0a23ec4bb88f712e223d49ad88fd124a23cc440889f07f61f2c1e7883b045e0ffc56882fd016a5af472582ff0b86067c1f5987b00520e443ff87af23aa29fc04c8133015e05844cc4021983e3d545c88e130032005c0d598270102394c04a83f91ace03f4aa78a59004223d49ad80b501ba575c4918327103a204c00283710f4100860f98021081a099c68840959eaa2e44709822f002e51f40598e2f01d23d545c88e13045e005ca3e88fb12ee23f449288810376307c41d80b30fe638bc50794c102321b7c50a9729094e344404a80330e221aac30e92d70796064c4b08e5310ee1acc05d40b391ea4d6c5c880190166359c07e80dd016a575c0d78327103e09a44d440b5859e0b849c880be816723d49ad88f911c208bc17e80b3059e082c9c8844d0896113c05f8e4505da0bbc8118aa304220d241aa8dd5081a5632059d3b52bae06bc72987ab103e26a421385872b95028e7c8939c802f005c7aa8e14802f005c051805f016a3082051c0b31946005c5c980cb024202c40518849079603dc3448ed52f6e0c1207bd7f101470f2c0518e550166328c00b8b93019604840588e5101ee385418f8e4d00321d943448157339103de08280a39ca202cc65180171726032c090811b014603da082d92d1ca9032e0658f771c29032e08783ad081e02cc651801717260064610878d020a1e140d88267019637cc33b83ed033a0ea472a883f0eca092c1478662821f0f2c00c810f107e1d941478124821f02cc0898e471946005c00c8e55021e5e8472888f911c21a245fc83310196375cbed89e882271e0c0898e55107e0f2cce485490eca19dc11241138166328c3e597a1021e23dc728897110921a2409a87470ffe5edc726410f9caa02cc65180a305350426073952e8167000400b80b31c2a65547288c21016a044c02f40f79c2a02ce00b80f72fe2577405987f281ef08fc02f80171726308403c801b0fe603bc81883c31bae1a8c05f80270bc103be1d69a1a8167081c05940d386920bda059c689003226d4cbf88bb11de0f2c34484750661028e00b85d70fe6006461088ef016a65fc02f8689136901861db86dc802f05dc0308e5500ce005a030c0171c2a308477e805f076a385400b810918420bf40308e4d106e08ac20d88fd113e23cc47b89710166028c65140b38f5e20dc115819f07f6164c1f58029072209440e840a3803207da030c17f01dd005e07b808101ee08d406980b30b62292c03081211842385411580191caa139447a935b014637ccc55801702ca38c439f847306c9028e11a85b100c20cac087961d014613b207bc0b30242308470a822b00c20cac65180f71caa139447a88e929fa37cc0948a4d2912168c0774129816601840908ca301ee395470a8c210456139447a88e929fa5af46f940f79c2a048465183f701660184a7287bb0b5e3944ac3947111ea4d6c08f8e31315637cc05180f6823f1bec4cf40ef814623ba059c019049a02cca72842081673934651819f1c2a04841fb8061184208ac2028ad91caa0c1427283eb0b2602cc47e88f529e6227c9ad830927e25b840a8810302e603bc0b440f780c20cac07b874d20c103de2d188ee814705dc094821f014660ac08f40a380c2028c0908e15025211a40ef8e3101e61b9c00c858701ee59c46518e5107ee17647df9470814704a405180d5302a12642b88e9e825301840ef8e3101e61b9c19580a3043e05dc70a81291ad23bf406a805f293612542fb85b10b4639546518e5107f6220c0ea82711bad04a661081771c2a08ac03081df1c6204a42d885af1946395453e84e51be623d49ad828b2dc104a617e81771c2a01840ef8e3101e6006407b96712912328c64d8e511be651c409488f482ef08ec051821f024627746b4411f803203dc7b88e3102ee38546108ca30442018407986e70146087c00c96711ca220f43c183af1caa0fec0e581bd023e15ea0e5ce150322063c20b904b11ea0f2c1df935b00be3f946eb41bd9c2a40340cb90c30796001402f90b1053207520bbc01901ee328c7b88e31014605dc72a80610656277409095b514fa37ca0bbc7bb272503de11a948d149619bc07b902282e31a24cf641138bae23bc00c8113049a1fca089c689136a65fa05acb9300f20ed411781131ca24cdc47c88fd117e22040ff8b9300f223bccbf84e3278665acc288dd7017e02d41564113b2aa328c08980ab076a2e4c117840f016205c46b4883707f65e8447e88f711e625c44b981771c625cac72683eb0b261ebc463839082ef) (q (ReplayFast.packedGroup 6 0x26c2145c027166909ee0138b3684f3009c5904277804e2cf2139c027161109b60138b5084cf009c5874261804e2d92128c0271649093e0138b4c849b009c5b5424b804e2d7211dc02716cd08d60138b5e844b009c5c44221804e2c4a10fc02716ed07fe0138b1e83fb009c5a041f9804e2e520fbc027171d07ce0138b7883e3009c5cb41ef804e2e020efc027168d076e0138b0683b3009c5b141d5804e2c2a0e9c027163507360138b16838f009c58641c5804e2d2a0dec02716d9056e0138b28828f009c5984123804e2c1208fc027165d044e0138b70820b009c5d040fb804e2da207bc0271621036e0138b7a81ab009c5bf40c3804e2e0a05ec027168902760138b18811b2df4013c24d004d01f62d680da804f02341e58aa101aa01f404e808d077e00140c2821f004e1a642b1409d811a0efc10f879b2a76090a013cf552c1601f404e855b05ea02341df8005030a000410f80bd048662cc5608851004e1f5407b8705097a0bcc6b040bd843e551c79c8019011a1e743ca8f9114b20e741f3409d811a0efc002821f2f0a273203ecaa12c16035403e823b024501f6000960b0e3e017c55080d500fa5e6c04e834701190276c8184bd038d01f655080d5011a0014061960b030a03ec03e81d90912056c8e0407d813a01f408f808d000a582c0c280bd01ae0de43fd40bd9a22343c622858d067d027603e808d030a651203ed60b1542035405e871f00be02ac04681850002349c6278cc919fe12f403e831f1a16348cc4981bd0896027205ecaa101aa582c0a398470f9602f418c84f3020a1c7c02f8833154202ac0468185075a000410f8005099e06f4bcd8f110d66166467d81131a0e51d416786df14be40cc5e38fc4828f582c11d89dd0247051c24d8122837b02340c2833c828f08ec04681850002087c0e240bd9542582c04681850002087c38f8147013e02f411d934f13ba2934c208423037902f655080d5017a1c7c02f8001011a0eb4b058aa10156051c16798470f96133c08984bd0e0a073205ec71f00be000404683ad2c162a840558147059e611c3e584cf022612f404f8833030a02f46208cbb19e64cc403e815b08e633e205ecaa10156582c04683ad266e23dc28e80bc82271f2c67d8cc5022624ec4c94147954203540a3823b0e3e017c00081d3097a048e0468185043e6044aa3812306a632f20e9c21f0476582c0468185024633120a3caa10156582c04683ad308e051c67d8c4b07f6264c47e889f2a0e074c676819f2d7a347a0a3c71f1542017c00080d5097a087c0a381cd8f96133cb0598470e3e017c04683ad017a19747f389c119e506c6234856a811b02340d84105820a348c1c18d1e839747b489582a32069071e78883f719e5071638f81bd82465e6a0dad20b055240ca0d8c9dd0c3d05a65d188b106850476200811c81c743148bd920b23d647fc287804304c9024e3468903120e243c4b4846f25d6157cb874045808a1f4c2898168806700cc32a8092806700cc07141ad929229520d1c05d0201064e1da9416830748743ea921e82ff0fbc86240bd8e3e0004bcd89c1017905e61f383e106e23ad20bbd137221a44e489587050cd105ce0c68f9682d30d8421f4161803206d4a4f80f082af2a543598ea0826f0acc00d4135835a09b423d820529d104ce00c87e70fd60d3c3ab41298d7a00640c28754824b14843f981dd019a01b414385570f6237e2013d5cf004d04760ce816882375ab42768974823300148fd4113998a1acc693410f87965c72085c263066904162af993507061634627409d823a111c2ab813681271e443ad824f013a07c2008c09300225d3207ec9730dd503de38f8121196a0fdc71440d388160982065c4c3094902ee00c8178816f08bc1198b56816b006c22f40b38c1a11d434940a98ff2117a04ac00503b5002e00580b680a308a40c140338f0a4ee2010c02101020142010c051037600846f880171eaa384c41d8b91045e394c85187b1102223f447b8881124a25c460f80a903f206940d18e4b016616c406580b50e8e09dc14387df0d56167404a89452c76046443c80330175032e0c283cb012a686468840b58d0e5f0ca4984690f7e38ba059c81111ee25c43d8883b015602cc7cd94a10e8e38bc03c8d110d12524c1e58eb481533d547098b91004237c4729881111ee25c447a88e90f62428c02880172c220d2405480b30e8e017410840b384ee03746b340a9804237c47298f552146384c5c8881111ea23a4b08834911f2225402880170152053c0598c1f256e0b546ea840d016a05d484c89c907963442059cdf10f62204447a88e907b20b3cb0888f712e24d6c47e88f3107608bc5688ad50b0e109cb18939b2656359c35586ad0e521d442d8832712fe10bc13192e30db622a468888d904e62192054ce131722204447a88e92c220d2447b89710f62005c0f78587057a4e6a04aca890e2901467aa8e13002e00846f88b9119424ebc47a88e911fa227c0ce8665045e006404a8e532c260d240288f9b0052074c0e68e2f1c96161c0a7847304221da43ad89d12afe559c22689f480a332840108df11eaa384c00b8b91275e23d447480951ca6584c1a494fb059e1ec447b89710cca08bc00c80ab0bb6359c06587e1142a0a1c2c382ff038e38bc3a380b3218a11cc1bf80510152098c6ea85eb0976) (ReplayFast.packedGroup 6 0x126c1c58017018e13ecc589203133246d2011c06b3189002e90e800b207e008c0139249004a13dc283923b24821cdc0a080492e720f4a013c50d004b009489c800b007640fa012c02300d6424490e803f06f64924013862b0049009e90e80230a1a0222012d74b1212256401a400b801604640058027075a008c1bd87a4801701cc013800b059a47ec89c98eb006e491401184fd09ea13bc8c3922500de2144bc5995d0f0a0092005c039132e008c1bc92490072424489c8037004e01ccc599245263a22d443b80a5001623b201cc02700e662cc011804d0345009e011805900d644e490e8039004e13cc21c890d116e3c04026c05d009a01ac17e82ed2381016690e8039004e13cc21c890d116e424402c921d004e13cc0428a452271021690e8039004e13cc21c890912b2008c042808986f64922042c0230c5600d6b24836f23cd009e90e8039004600d492084990a0e01ac21c9139121a22dc48e8026806b487404280350149021690e8023006a424424981f70c2a0af44868197116e01668fd80050f36483489c856f249100d6011806b03ca44e407c8100804700d402c9245000a44e43cd9249243a4344bcc8997006a016492280052272086481f90d1243a1e6c9248af90532461cbcc82fd1436063c01196a10376479c0788b7280b3487402c91390432404cb1b4059800a00d610c903f21a247ec01a8059230e54b4437890d041d016602c922523f6434410c903f031a052c0008661243a5f748f3850f00de00d418a85e90a5e17644969241032a02241b186330a36021491d824702ba0acc89c41958e3e0af477b8016829708642334059a1a2086481f91fb031a01640a591390c1648720a5c4410432434481f91fb031a08cc922921d041e143c0eb97dd12120a5414e91e7126e461c32a8195274648ec3a1814b06e21212119c44126fa0866868921d0a1e4344021801b052a08648fd997d22720ac415f918704ca491210cc01b052a280445e420f920248720fbc50d09ee492487e923a83af487401c81d7249218ac21d890d10de0164218818f2a66143486891fb06ea22f20ebc05900721e6c8fd81972a6610c4437862f121a44e4480837b21a10076002801c8383039c50741b5a27244a43ea913a831312248dc4161852a0aec14b4159829e2e120a4c01b206504e6aa78e7c826711047ca40ad81ba125a008c599270e252c4b88899129223a44a984c3106a1004d089613033a4d5c3d8932f015a1f7c39482490136004454741298eca20fcbc7401181ca0042092c76500c63af418495c6822f21a411d40ff836a47aa00ec1c10651004e00e8012809709a402540e380b60b4a067c9d505e902ce28c876c80c7018c02dc0b300b606140f540b3830a25cc04b405b92e604a400080b306ca070402d8081068a101c07185b101fe63149ec80ce81ff04a42d889730102101c1c886ab0e8e18dc1cd96ff2bae0f5c09240e3825202041a2995304ea269c06b814907360d0c2c1405b800204a4059836512e6016c245848d076e09d44d380d732f20e6c026816080b7000409480b303820e0c1a38973050a077419f8365030a1aac071863101fe161c1d183912dfe139447b89710fc61d1c34498c500b614fa07fc1290922269c34d813312f9038e000812903820e0c1a38973050a077419f845d01c609d44d3839b0e6e0e041c440e382520614355858707460e4427288f712e2045c3f140c783e6130c70940b3838200044b981290d5602cc0718275002e00841e784c303e608cc07f87470c6e11e41ef995303f2031c1fc82870f5e07da07fc129030a04e2071c973025206141d18487068a062425980e308161e92071c487030a25cc09483a3068a062445d80ff041e1e2cca9848d0c6e0ebc0ac83f10a6d02ce0e08129030a02cc1d18487068a12dc0c484b332fe22ec51184e9277e13b410382150b6237dc0eb81a1012e5a0c1f4821905ea038a059c129030a02cc09cc7a509a204e4205c45b155502ce0948637073611e41ef87370d3602cc7a443398672433a202cf392a9e447a1a5d8f32771041e39a87c5223d026e20280e7020d009601e89cb004a026a19ccde90001090619c89c2826b6314b1c813483470d2c90e4135a06a45f412085cc804f009c0d14019803204d2092c027024905860138160816f009c05b40b3803202ca0c4c019031100860138020814700640514393804e0e4a1afc02706bd0e2600c83888273009c09c402f804e00ba203c027083d001e00c800687fb00642164285804e0a121eec02707b90406013810087ef0064439438180320e0210cc019043103b601380ec87e30064811406b804e01aa1efc0270a690f6601386e88663006419843d7804e12aa0eec02703b90f4600c89a8879f009c4ce43cd8032238a1e2c0190e7d033601380cc8787009c2a843c1803228ca1ddc0270e150ede0138538874b009c1d24085803202121d7c0190b090ea6013846c873b009c26d40f1804e03c21cac02712510e4601384828717009c5aa4383804e18421b2c0270fe50d8600c878886a7009c2b2434f80322aca1a6c01914850d1e013869086870064c68433f804e263218fc019140d0c4e00c89fc861300644f34305804e2c9a17bc01913ad0bce00c97d685db009c39042bd804e2c52156c02716390a8e0138b5a8523009c4d9428f804e)))) (q (q (ReplayFast.packedGroup 6 0x28c0058125007e0a4c91e80a70466005c35981f9016244a4895913308e210fa035c06b00e3013401a406b8146002c092803f052601ac11980170d6607e410898690abe023c0588071225502c6005830d23fe537c14a80790291028e005803f241e0c3489d4071a25201c489a408f83f2005c2d1872b000101c60e4894280d700fc149800b21de0c34a13404f82ee000201fc03f00d600d201fc04f007e00148fe90c323da47ac03199390015013e01f82fd000a0dc40318fc91f96013c17681bb2186476c09891ed170a149201fc06300e20eb401f87a480e300fc005837100e2431490591dd0c3a04c44dd91fe80e303bc01a82fd075a002c038863b070a04941b8808f01460f7417e8a4132aa563c0f28000814706444f2408f824a0bf404784dd01460c3a038c2fd075a00fc01a804f29b604941b8863b00d216040778071011e137413e87ce80e30bf404784dd020e0c3a01fc2fd016100d601a822505fa018c038801b2e7e14045008295007e420c8f691f92efa45e201fc30302ae4214907920b22f600fc286826482af002c1888fb7129a424a038c22505fa01c4058c689048901c611282fd00e20a54031800b006a02c47fe903d206a4104a1f861512f624143598d6c8163018c18180b100c63edc90540b1806a018c005829502ae424c188920e806b089401a837b20be018c0058311218900d611280350322018c0028fc8806b00d412f814f024a02c4031800b300e09a201ac24904be04941888035046509a65db86b301f5097e0318997000a0bf40d080630016421c4cb80052106189c1b89081048f04c44dd40b1824a02c4123824980c6002a123c1ff0d660622119cc230d66005a112c063132d088e1fe93ce8027004c062832506520b94171828304d609a41b040ad8b7e02b210cc0410d4e030a107c121049e130c69b41f7a082401497f903483e3001c19241ef84260cc20d1c1a30001005e38f801680431c7c010405f8e3e017a090c71f0241079638f840683c31c7c12f41dd8e3e07720ebc71f124d033638f80cc835f1c7c1c841a98e3e0d4a0d1c71f067d065638f88ee83131c7c15641738e3e36620aec71f17e1053638f8e0a82971c7c6e941478e3e36820a0c71f044904de38f8db0825f1c7c71b412d8e3e07c208fc71f03dd046e38f814682331c7c64841138e3e3732082c71f1c49040638f8c2881f71c7c5da40f98e3e388a06bc71f022502e638f8104814b1c7c07d40a18e3e363a049c71f1b71022638f8c72810b1c7c617407b8e3e3612039c71f14ed01be38f8a7280bb1c7c60840598e3e387202ac71f1955010e38f8c3680831c7c714403b8e3e398201cc71f1b7900ce38f8e58804f1c7c6da4025854a0102011c7050015003e0f08fd9087a003c48485f310bd00361908007801a085c003400d804a003418e800b000e13cc18b806b05fa008c86987d50065008e012800d063a002c00384f3062e0bf401180272386487c313804308aa10fc481890725c6243c4b480dd091216d4000922b2d2212f42609305023d003e313800e804f1c7c17e831d062e001c012800d0046002c3ea8027236e1a3c24485b525c200049098965074e0e42013c31d0016009400687d505fa0c5c0038023130a1a3c3468188804701ac296400fa61210fa006c31d0016001c18b806b05fa431490791b50d1e008c90591ff001a13244c2400d800a47ac8da806b218a13cc006845b026e1224800400d8b0e47fc7a580ab20660634312841502e602cc481800f001a04b409792e305ba01ec07382230351008e18e800b062e46d4347806b218a0bf48ff8043004500963b58007824a009418b8027000e000406e85c32d7a3d5438f8c8530b2130c1ca4007800e01ac86280358a1e47fa013c00700d6035a011c3e30001001e012831d0016008c003802701ba122438f837100d600041b2838b08e60bfc90c90cd23c6189c002813113760da2013c71f000e009c012831d00160c5c03582fd0f9602042448001071600cc0e49219237a010c9854033a18e42dc31380a0800f1c7c00b8025063a002c011863b062e013c03582fd015600041b28705288e001c06e848f0b0e00cc19c91bf2452486c04c8043012610fa019c71f000a116c03483d8804f1c7c18e800b062e46d4347806b218a009417e91ff0c4e010c21f80dd1206241c48789690d721f2c013920905fe157cb3a920308e60d9400040278b8612242af967524050096012823f004618ec18b812506e20374013867109f6001413191eb065e046c0198bf8804f6594011812506e22124012823f063a002c18b804f00d6032424486bb040608141f0814d09f6448486291ff236a477490180550852189c21b804328b900960118681004a01ac002863b062e0c741b882630eca01a45c2823f00662124326942b02d6131c14440258d02119a011c0dd1eaa008c18e8125004a13240fc8c2304c6385c00d8d15000a064a012c587063a0c5c01181250016013c03582fd01561224012823f0b46001438f8001002e0bf401384fb077610640d7826b04c613041e6801b0172380c0c98c14804f1c7c00b8707240643148ff920f236a026497f80432ed6240c48691dd25c6243c447986905be5a44b3a9207034a130497e8f1503e5009638f80170016000438385870b860d94b5e8025000a266a012c71f06ca) (q (ReplayFast.packedGroup 6 0x234077833527860242046c047000600d46aa8c8f011a02466b18258811b138c1a68094808f000c01a8d55191e041406a8c0f0452020403c81dd1c124d0c7ca887d088222546b182592b2e659c19a816f29d61bc2020c17d03020fdc02340038006679400b99e9008212c407c811f03c20174caa993d023208140cf855300b2070cc0f80df029a132c074987b12820c2c16a81128007024404681c30006036c2a9801c800702c404681c32e56024441999e9013e030c60687af0b1e2124caa993d05862eac1018207033e07ec2219747128224e44798bd71142265400d80e1000613cc37c82f908ce48f433f814f080a05ac0e8400397d2026c29d800281c31d1c09c816b2bb5030e04f85530121027e040808d03860244605993d00f2081c04f801b287d02460618081012201e4046972b016267a4caa99e5327a322c7088203040e110c04f801b1aa2018c070867f06b103866a89747080a13ec819409f8eb61da405d4091b3ca3022046c091011a381404f99e51c05027e2a98c06811b00040489955016220cc36f84c102b6036c061859b09620234c9e87af033e07ec04f80ed003a08144a081bd02aa2284324830503a1030ecf281f2812312c4caa80b133d20204cb299e5327a1e0cc0f80df0b0e03b410182050a9a132c22080c30002024407084c11912301c0cf987b1282228416a98991b8a043418540e182b6087c00e819f186261ec136893d1282235c45082d505ae06f41ca8fe51342092a061c08d1c0e303426080791f2902c604099e90186304c114807933ca64f470b82050162154c70f40b1b3d2030c0e199671c1a0864099409d800e4d8204cc67f042605eca6a4011833a20cc26185990021020602f827701020d4467d408180be020467a8277178200042608cf30386154c67b40818102679467d408180be0d4413b401d81320384cf481ff1eaa03dc00e80b101020274091819f286e27ac4a0409981c2026415e8081013a132c266981f0399038604c8f5501ee020404e801d0246038409281fe81c3016c3e583eb0052170c2a040999eaa03dc040809d003a048c04c81ff33ca016c1f5832d005102c6040809d003a048c2c6859303a667a40ff4099806a085c139408181020624258805b03a60334239833d057a02cc1e14081831202c40ff883301020754370855f003a048c147829101c2074c11f80f701da0feca8294b9150a23f447a86af0d5a24949ad88e92e56088407996e12a2e0b3c04c96bd10c6099c3d682010e5a1022070c081016207fc0708189003a048c1d2811504ce1f1c0db83e7059e540c4a4935b14a6071c7bb818903aa1b840ed827106650456a81894b12e222644a488e90b321ec41fa9613022a0bec9cd40e1803a048c24080f6810302040ff80b18f7667a402d81288103020425881d28103175c040948f0199020600e812309023d5407b401d803a00d4040827303fe0374a4282bd01c202c42dc85a7013a163c90440b1810207fc00e803504e60374a4280b10579007601a93ad04e6037400e40b18312038407b81d30b2a51aca3880cd11fa0f0c09588f301620272070c0f7031220cc1fc83ef04e6099c098805b03a60f5c2ca814901c2033411085dd134a1b7c4a483ad23224d6c3308153059e0b84b7081d482a706ac0bc832681c3052409881d30b2a038407b83ef04ce0fe4139982700b602ec1358328829303dc1fc80dd04e5038607b83f904e6037410380e107ae074c07b83ef04ce0ffc0c48833282a3b2c0d3816503aa0f1437080cd0bba51344d289490fa20eb49ad80d9066e09bc1c687db038d04c607b83ef04ce0fe44588272825716c47b8407581d21b7c41d822f07fe23f447a88fb110224944bb82370952660c03a86450d5e1ab42fc866b0f5a257406c88550ee61122008c01102a20e3a088c2c501160b2a008d38712962264118801102a60452083c83b0dc214ac43282a911a503c637089470a660a8443240ef811e40c2064d97f09be0bac17b40b389c60854a4340b189c6329c2258215099606c425a40a3819210aa04fc4030ef6255a006c00d0649024600b8e03098207ca012c08f0116018c01a800b0f9a63140488ea9243e486c01290c68123029c01a90a91dd644dc89d912b03226304ba59921016617cc2f8872512121f4c1f18569126e0d040d6855c811f006c8f6808f052a537c0459126811f47b427b8507170a13cc045806300360a54043808f2c6e4522047c01b052a47b404783a12c6e636c8a2408fa3da189c71e967d009247b48a290690626615c04881108117006c131808b006a04841b8837b2e7e0ddc031800b00020ce403280712562189c123408b8d020014b9f87a480e3000401a803f024101ae01a80230241013e01f8000809b00d4090403f8046486a01ac063006a00fc8e0809f05fa01ac00d83dd010e0fc401f806b00360a54005804d061a462a026c06b007e006c14a804d014e01c43cd8a21009d01c601f912b006a470404f801b011604ac14989bf1fa101ae026803f060e4702026c04d00e214b404782fd007e470401a806b076e013403881250b6a122400081af096e082cb8b844b21f1023e01a82fd00d600fc8e083dd01e20134038829309e6028c00581b50faa40cc8ff836729be13fc4e685d31fa22dcc8ee406b809a16fc02680710a59013601a804d00d6) (ReplayFast.packedGroup 6 0x79c13f8041018a028467886f307de40ca023c0bf008e154c6d7404780c200b401a8d3704c604946dd8689158e0f2c02383b11b06079c98080a106e605fa023c689158e0f2c04790c305920dcc5748464807300e411d8061005a1a241e5971d009602fa01cc061005a089c4248035049e1a2413183cb273a03d2013c15514fd006600c8125007100660138089008e018401683cb017e009c044806f009a0184016801900f61e1413f80c501a1006600c806f82ba024c04f804d004e022403080a30059009e0ae80a5004e01ec1d8806f0126155c04e829a80df01bc03083cb005901be0ae802700f60ec41fd804d006a01bc00c80be80df0184016826309e607d2013c3fb014a009c02d80930b32026ca35402780c2089c0164019909220dc052822f32aa5edc044815d004e0fec0aa83b1147e13e416d4011819e0284030802d003200446cd806f18ea0f2c13181ed00e7027c5f9406f807209341f694c90b2e163405f8db7007209342eb805b01620cf46d140118032175c02d80cf0142030400880a500de01cc0b9808901361b92008c0cf014202340638a5d14c231a41fa801117d1031ecd680c70b0e16542c580bf18de2e9c030802d0aaa31b43c195df06361f0c344845110260c7a046c0cf309e0284030802d04a20354046801c81ab098c19140c787de5322060c0c10031028e1e5826303d900662eb80cf084a34e4127820f018e51ac05185950b1601dc05f8d35003234cc2aa80c2819f212c067409d817e02742aa8136819f0184bf0802c814304946c88be7054602840678d8d00c200b406a8c67335a3ddc6c340d5819e36346b1809e819f67a411f8d91019e655463340d1847216e4ae58166819f0a8c6c38849045e5edcbd98d8b00da02fa04ec0c90139031e01a8d2c818700d45e840c18bae016c03095bd0059026e04d809c814700d409099ad1a590276261809c811b029405185550aae02340ec4061852a0182051c4bd098608d204ec4bf028d01867aa8060813300d40da967d030645d204ac231045a0072030c0350132027404a80bf00c2028c00084c3041e0bc412840a380c2025405f82090006027404c805b01460d4412640b1a8e253247cd88fd0b0e02ac4928a6b092d028e24099ad2a0a0fec25e88fd067608d419e826080c3000c04c8095017e08246dd809d006a34dc1788c712a0a23f4440889f07f608ec117805b022e08dc6cf833d019200046d98daf0b26018204ac099000600d401680a31a6e08ec05880dd00362fbc04a819281630264051823b000600b4638801b17de045c0c98155200a0de4a1f40ad802a023c09d90c28147012c1a8809d806a048404c8093014a016c0018001097e051c04e808905e2057404fc557017d027604d80670071026ea8283fb11fa026c05f833b067a009a04dc55702b9026600199e90132029401c822f10926554cf297b7011202fc0368026813300d404c8001049e130469781c31a6667945e88553017d0266016884933ca006c35d80bf00fa08f43cd83ab318a50fc1ba803d072e1c3c9ba407d909200545fc939d028500b60168cd500fa655461d407d80fa000c016823f19a901f6000802d19aa67a466c950511fa23cc13d805f00fa130466681c32e5600bc6688cd328a202fa016c099005a02fa04cc557177501f601a8cb6805b026c04c8bbb00fa00b204cc1250132336204dc035196e000c13d805f0986026a016c27b00be130c0168035000632dc04dc12519b212041788c3a805b334c13d8229005a332c04d820919b1026e0d287b50bae016c02f883904f6130cb07858b12963e3c4b884690ffa32dc08a80ad187500b60928cd9013216fc016409984f6017c2618c3b09023d54001408d819202fa040c02f000101d636f891e802b1a2400d801500c601d400640158d12005203ac689002a0b6404080750d12018c00586750cfe3d54033800304220d2403498c51846005c357808d1846300456d8a2b027d020603a81b30a5a14a40d085a903661a1c33a86890cfe018c108844506c643dc9ef80991c3101d6344867f00c6005401e8075013a0dec0f88f850102058c1e886c6812305ac067819307290206344807506f63e14031801503e219fc04e803d0102057c1e883f281031a2400a807506f61a1c033806303e20dbc33f809d01021dfc0e7961901c61cc2040c0d1042501d6040820909e61a2403a8015006a19d433f80631eaa358c8aa81e9032e0dfc01a800d22ea05ac046c3db080902063448015007a018c300989b06fe01d6344801500c609540cd800c80db541447e88f3113e0fec2cd87af00da29fc282854e80bb01d4b6c4059802e011e01a82f10241007e00e85550259000e001801f008e005c2ab805c808f007c1a880808007007c0408003008e0d4402e40478102007c2aa835100b1000e0648003008d0206000811f003e000c0ee804b018e032406d85550039012e2ab801c803f000c00f804783ba000200fc00301aa020400f8079181d007e00180351aaa019c7138047068e0354040801f0042166c60781550096372c19a81750332224c4488de726b6237c1cc95611b2d012e2a993c31c35007e001804b01de0cd49e1801e8097006c00284f3006a07a200fc76b000600d46aa805b075a0cd41a7801f0146138402583c10181011e00180d50102303c6478079008e))) (q (ReplayFast.packedGroup 6 0x94c043801f92e656f400a971d13ee05c49ce811102da60d4c4d875b005204f400683e5003d0096a6f82530016487c12d9078802f1d9cb1b8019004a061400b804f0ece58dc01a82b504a6029c0b084eb22f900963b39637004a018c00b8070804b1d9c129801704ba0bf40c588af10b2009c012402984ae0a040158e7c804f58dc031845d0002197c01f8e7d0bce1a2c366401f8482268a00bc76700320b0400a400f806a59f2004c0090022025400c8003002e0eb4c4f88fd11ea23ec440935b12ee003c00e84c301e1003e00c80170bae016c005801b006a007c13782430f360014c5e8fd9083a59f42ab81b5001d007e0008003012a002400b83ad313e23e445f80190bae016c01182ab04a620e4715800b00221b8447a935b06661a3c3a580eb288a009c3cd801f23124dd43af8301008a45fc83884892305007e1d58026802f000c00c8017003a0ed40778003076a063c05640178022002437080950032130c07380170c1e627c07782a111ea4d6c3a5401781ce130c3708107053a0a7c06540099eaa005c00f8095000620f400c8011009a005c00d8029005a0ed420d88fd11e622042eb805b00160bf425f8051015606546b18555093a01540978575067a002401d9499006500b62eb805b003a040406680e7005a03ec0178209067a010c36e8084805f175c0ca402d8bae00ba014c003002e013400885d7003200a401680fb005f358c0ca402d8902019c0214029907a070400f40178022025400c8017005200b4001883d076a106c2ab88fd00b22204092810901720a6c08d402d80320f240174029803200bc1d68011012a00a401681410792000c41e841b11ea4d6c7f283bf01ad00be00a828d048500b60148017003201e425f802d01de38641d9814a805b12fc00c801700f2175c02d80270052013417e8011003219fc33a83ab0f36006c0059021287e40d41388ef302961a2cc1b4029889602d200bc04d0bae1e0c00080cd0166138c225847708e6329c0a280c905e665e400b803d3189009e00c801b0479008612180199eaa00bc01c8003024a00b402f8029004230fc26782e100ba00646278ce703c605d42e281bf1a1500660108125187e133c01482e100ba00e401680030456017c1fd89ff13f630f41d8989f2ac200646214021805200e4010802d00060494013804100be08aca3e88fb12ee23f447988f510920ffccb297b32f6e161c6228c490f5e020ca798127008e130462184b7038611a4a988c46808f017c03a8c430386154c6234041805a049400180210072009c01488492f665edc000805f0982010468281871a01010625b81c308d20fac0298d0e804f313c02f822b28fa23f444f884932ca5ecc0134029824a00a42678c3f002200e4010800300be018c006993d059e0ba410195b71e720eb40f74029807200440108849005a000c1158035024a017ca3e88fd11ea227c9ad9391059e01040238cc900526594013d7b71a2a161c0138d22808f004402f8003045651f447a935b27220b3c020801100be000c115947d10925eccbdb993d0002081426080471a1e34140e180538aa6345a023c05f0dc223d49ad886504de20ec1ff81870f5e067c06c880f19e23382020c03500ee018c0064039804221240168003045604940178279006a0a2c0e2800300525edc0fe806d017900becaa80208053020402f4021824a00b4020802f1a4e000c625950511ea4d6c47e889f07f600d46628a3503be08ac02f802119c605d402380392d7a21ac68f802907d629fc23594f3015e054407280e90205011e693950511fa077c02f8f8d19da3df408e82cf01ce03a400881bf1a0d00860178d270006312ca8288f526b600d466281df00be0efc0238ced033a0b440258020808f00e402e402f800608ac02f8047075a0ec402983a9005e4ceca3e4053800608ac02f883b0986014c2ee94c9129230fc267935b0072017467399ad187901761aa8649041a0f82029c31900970054b8e4047800608ac02f989f11fa253c01793870aaa161c1dc98d7063100be001805f045620ec01a835f0516155c2ee802f03f9004e0098010808300d4016805f00020104261828b0aae0bc40fe4041800206a401a8cc505e2086ca9b844b0152005201cc2cf05c24e44008402d80be00740168351179500b611f802d00be67a45e78833003a000c117897300726564caa8ba300822f247e9832d07d5010602f99e9179e20cc00e85a32e5642d45e14039800600b4cf48bcf07f605a2016c03517710046030802d00725fc401c801133ca02fa008c011008236542a98be8808300e4030802d0d120f2c4f7403980c200b47bb80110072018401683cb17d2155c0f580be807300440678d968033130402e401180c200b4344810f003200e40928061005a1a2401a80bf008200442618047335a16544d283ad0f4a4e742ab80c3174e088c13197752bae0dcc1ad82e700a611944f982c8808f0494039804180822fbc424812517e602fc01c822f32aa5edc5d3806d17d9010601c8061005a1a2400c83cb158e010424f8771008e012c1d8817507aa023c86188f906f62384a6782c88097018401683cb0d1227bc11380bf0aa63602023c061005a0f2c11380bf02aa05641d8995518c90106030802d079602fc0928063006a36ec69b8263008e053c0aa815918e20ec40c68d830f0a) (q (ReplayFast.packedGroup 5 0xd4001800500220032002cf770001000e0008003000a686a001c001000600d400383c7002e006c015807906a2002a003da1b0001000e01a801280030054002800900021e6c0148033000600d41cf802b0a1a679400c40038002002400a800500661e6c014850d006a004c0018007075a627c47c88bf00b6286c3308025006e10544848959013210ca000c03500260054002800f030a000200ac0090029001e00380b68033001c1c94015800e025a009c007024100460038460801b001c145400b800e2f7a004c009000a061414a800b0f360adc16080330052009c015975700ae24344378a1f001a00ba005c007001200140c280350242003c000c0230001002600a8007006a04840318065000e00d45638ed5273a00245fc8a1709e21dc40038035024220cc1ce875b0e8e1da4031800b32aa6594000993d00ee161c03584c10e02080c103821d001e1c6c05d8d448013001ccae804b006a29b4cbf81a2800f001c00a80070ff225cc004800706ea1e6c006c36b006600a404c802d083a143430d4009800e1e6c4b98005005e00cc01480993241001e7aa8007007a16dc01087a50f520dec2bc801f0031001e2db80090116098c00c80ff004225cc3d48463273a01a499497f70026001a004c5b7004225cc0068579305a0e1c1be8e3b00321d6ccc280fd010e0b9c00883570071001e00e826300060064003808b12e6003416780670122075c01d8031007e002408595b680430444010403f865601f2004c32b001100461208010807745a400840398656268a007c00f226d00de00782ae8067003c895402f801e42a2016c00f224900ae00790148053003c89d4027801e4432012c3cb0031005e1e38018801f018c0148035004a005c005802706f2003c8ef9035243e47fc01b87290faa1c22013c00b0c5200d4012801704a6009c3cd80d3116a223448581f7318a3aa40dc84d5254a477a013c01708cd009601a801704a6009414a8027030a0dac1b68a1b01a622d448598c51e7a3f649b4845e804b006401a802b06da094c0c28a1b004a0adc1b58017026900ae00a8025803200ac00b8253059a0b1c0c2836d04fa18f4012835d223e05ec17785d12a1900960158253002e0b341b6836b030a213c01a9667247a0092015c029030a005c129836d06d6286c01a802b318a00b41a58ea91fb204d2016d8c5006a005c1298ea9054e0062015c03500520614129836d14360dac00b8295077a00ac15b81348057005c1298f4e805300a4129801700fd00a600b82530032005415c4027806a59f400b82530395005e3b38019002e00d409080632c6e1a240274017873e005c02487670032) (ReplayFast.packedGroup 0 0x608fc00040038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38345 : (runProg 6 (evenMask 217) (s38345,get4 s38345 0) p38345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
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
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  intro h24 h44 h76 h88 h90 h94 h98 h100 h102 h104 h108 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38345 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3234 63),Z6731,(R u1 Z3 1)⟩,⟨(R u15 Z741 15),Z4125,(R (R (R Z7513 u24 24) u88 88) u94 94),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4995 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),Z5706,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3397,(R (R Z6946 u24 24) u88 88),(R Z166 u36 36)⟩,⟨Z952,Z4438,(R (R Z7705 u94 94) u104 104),Z952⟩,⟨Z1912,Z5131,Z1912,Z1912⟩,⟨(R u124 Z2688 124),(R Z5992 u98 98),(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u79 Z343 79),Z3620,Z7149,(R u79 Z343 79)⟩,⟨Z1082,Z4720,Z1082,Z1082⟩,⟨Z2144,Z5285,Z2144,Z2144⟩,⟨Z2862,Z6198,Z2862,Z2862⟩⟩,⟨⟨(R u79 Z555 79),Z3843,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u79 Z555 79)⟩,⟨(R (R u90 Z1337 90) u94 94),Z4856,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2344,Z5437,Z2344,Z2344⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6402,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z3255 127),(R (R Z6765 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),Z4190,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u15 Z759 15)⟩,⟨(R Z1655 u94 94),(R Z5039 u76 76),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2544 49),Z5743,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3458,(R Z6983 u94 94),(R u65 Z227 65)⟩,⟨Z980,Z4510,Z7770,Z980⟩,⟨Z1981,Z5174,Z1981,Z1981⟩,⟨(R u113 Z2739 113),Z6056,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3680,(R Z7195 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1124 u88 88) u94 94),Z4751,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2181,Z5304,Z2181,Z2181⟩,⟨(R (R Z2911 u88 88) u104 104),Z6244,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z630 15),Z3881,(R Z7351 u94 94),(R u15 Z630 15)⟩,⟨Z1376,Z4902,Z1376,Z1376⟩,⟨Z2375,Z5485,Z2375,Z2375⟩,⟨(R u124 Z3119 124),Z6471,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3292 127),(R (R Z6805 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R Z810 u76 76),Z4266,(R (R Z7562 u24 24) u88 88),(R Z810 u76 76)⟩,⟨Z1765,Z5062,Z1765,Z1765⟩,⟨(R u49 Z2595 49),Z5836,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z276,Z3512,(R (R Z7082 u24 24) u88 88),Z276⟩,⟨Z1016,Z4630,Z1016,Z1016⟩,⟨Z2040,Z5202,Z2040,Z2040⟩,⟨(R u102 Z2787 102),Z6123,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3741,(R Z7228 u98 98),(R u65 Z441 65)⟩,⟨(R Z1177 u88 88),Z4777,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2215,Z5351,Z2215,Z2215⟩,⟨(R u113 Z2956 113),Z6348,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z680,Z4002,(R (R Z7409 u24 24) u88 88),Z680⟩,⟨Z1425,(R Z4926 u76 76),Z1425,Z1425⟩,⟨(R u102 Z2394 102),Z5594,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3163 127),(R (R Z6544 u98 98) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,Z6889,(R u65 Z116 65)⟩,⟨(R Z889 u26 26),Z4327,(R Z7646 u98 98),(R Z889 u26 26)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),Z5085,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨Z2647,Z5861,Z2647,Z2647⟩⟩,⟨⟨Z300,Z3575,Z7112,Z300⟩,⟨Z1051,Z4672,Z1051,Z1051⟩,⟨Z2119,Z5240,Z2119,Z2119⟩,⟨(R u63 Z2815 63),Z6168,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z492,Z3799,Z7259,Z492⟩,⟨Z1273,Z4806,Z1273,Z1273⟩,⟨Z2300,Z5396,Z2300,Z2300⟩,⟨(R u124 Z3002 124),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z710,(R Z4074 u76 76),(R (R (R Z7494 u24 24) u88 88) u104 104),Z710⟩,⟨(R Z1494 u94 94),(R Z4949 u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5649,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3201,Z6600,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3239 63),(R Z6738 u98 98),(R u1 Z7 1)⟩,⟨(R u79 Z745 79),Z4138,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5005 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z5728,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3413,(R (R Z6951 u24 24) u88 88),(R u100 Z180 100)⟩,⟨Z963,Z4454,(R (R Z7716 u94 94) u104 104),Z963⟩,⟨(R u102 Z1959 102),Z5140,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u124 (R u100 Z2693 100) 124),(R Z6002 u104 104),(R u124 (R u100 Z2693 100) 124),(R u124 (R u100 Z2693 100) 124)⟩⟩,⟨⟨Z353,Z3637,Z7167,Z353⟩,⟨Z1086,(R Z4735 u76 76),Z1086,Z1086⟩,⟨(R u44 Z2148 44),Z5289,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2880,(R Z6208 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u44 Z574 44),Z3849,(R (R Z7319 u24 24) u88 88),(R u44 Z574 44)⟩,⟨Z1341,Z4880,Z1341,Z1341⟩,⟨Z2349,Z5447,Z2349,Z2349⟩,⟨(R u127 Z3057 127),Z6428,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3259 127),Z6777,(R u65 Z30 65)⟩,⟨(R u15 Z763 15),Z4210,(R (R Z7543 u24 24) u88 88),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5044 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),Z5751,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z244,Z3465,(R (R Z7039 u24 24) u88 88),Z244⟩,⟨Z990,Z4528,Z990,Z990⟩,⟨Z2002,Z5179,Z2002,Z2002⟩,⟨Z2750,Z6094,Z2750,Z2750⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3691,(R (R (R Z7204 u24 24) u88 88) u94 94),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1128 u88 88) u94 94),Z4757,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R (R Z2186 u98 98) u108 108),Z5311,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u49 Z2921 49),Z6264,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z646 79),Z3907,Z7375,(R u79 Z646 79)⟩,⟨Z1392,(R Z4909 u76 76),Z1392,Z1392⟩,⟨(R u102 Z2379 102),Z5490,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u124 (R Z3123 u108 108) 124),Z6492,(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 (R u124 Z3296 124) 127),Z6823,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4288,(R (R Z7566 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),Z5068,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2608 49),Z5842,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3524,(R (R Z7087 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1020,Z4646,Z1020,Z1020⟩,⟨(R (R Z2056 u36 36) u38 38),Z5207,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),(R Z6131 u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3758,Z7236,(R u65 Z450 65)⟩,⟨Z1235,Z4781,Z1235,Z1235⟩,⟨(R Z2237 u108 108),Z5359,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2982,(R (R Z6356 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z690,Z4024,(R Z7423 u94 94),Z690⟩,⟨(R u124 (R u90 Z1433 90) 124),(R Z4932 u76 76),(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5602,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3175,(R Z6548 u98 98),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,Z6905,(R u65 Z127 65)⟩,⟨(R u90 Z907 90),Z4343,Z7676,(R u90 Z907 90)⟩,⟨Z1871,Z5091,Z1871,Z1871⟩,⟨(R Z2670 u36 36),Z5883,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3589,(R (R Z7118 u94 94) u98 98),(R u15 Z309 15)⟩,⟨Z1058,Z4682,Z1058,Z1058⟩,⟨Z2130,Z5247,Z2130,Z2130⟩,⟨(R u127 Z2834 127),Z6176,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u90 Z504 90),Z3813,Z7288,(R u90 Z504 90)⟩,⟨(R u90 Z1316 90),Z4810,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2313,Z5400,Z2313,Z2313⟩,⟨(R u124 (R u90 Z3006 90) 124),(R (R Z6380 u24 24) u88 88),(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩,⟨⟨Z719,(R Z4096 u76 76),(R (R Z7500 u24 24) u88 88),Z719⟩,⟨Z1499,(R Z4955 u76 76),Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z5660,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3211,(R Z6632 u104 104),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3247 63),Z6746,(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z4158,(R (R (R Z7522 u24 24) u88 88) u98 98),(R u79 Z749 79)⟩,⟨Z1618,(R Z5009 u76 76),Z1618,Z1618⟩,⟨(R u113 Z2536 113),Z5733,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z194,Z3432,(R (R Z6957 u24 24) u88 88),Z194⟩,⟨Z967,Z4472,(R Z7735 u98 98),Z967⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5145,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u49 Z2712 49),Z6034,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z366,Z3644,(R Z7178 u98 98),Z366⟩,⟨Z1096,(R Z4740 u76 76),Z1096,Z1096⟩,⟨(R u44 Z2152 44),Z5294,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2884 u24 24),Z6220,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u44 Z581 44),Z3866,(R Z7336 u104 104),(R u44 Z581 44)⟩,⟨Z1356,Z4885,Z1356,Z1356⟩,⟨Z2355,Z5453,Z2355,Z2355⟩,⟨(R u124 Z3099 124),(R Z6452 u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨Z35,Z3264,(R (R Z6794 u24 24) u88 88),Z35⟩,⟨(R u15 Z767 15),Z4232,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5050 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2568 113),Z5820,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z261,Z3491,Z7049,Z261⟩,⟨Z999,Z4536,Z999,Z999⟩,⟨Z2022,Z5187,Z2022,Z2022⟩,⟨Z2766,Z6103,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z414 1),Z3719,(R (R (R Z7208 u24 24) u88 88) u104 104),(R u1 Z414 1)⟩,⟨(R Z1150 u24 24),Z4765,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 Z2191 44),Z5320,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u49 Z2932 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z657 79),(R Z3973 u76 76),(R (R Z7398 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1400,(R Z4916 u76 76),Z1400,Z1400⟩,⟨(R u102 Z2383 102),Z5496,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3128 63),(R Z6497 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3300 127),(R Z6835 u94 94),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4298,(R Z7579 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1799 100),Z5073,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2622 113),Z5847,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z287,Z3531,(R (R Z7093 u24 24) u88 88),Z287⟩,⟨Z1025,Z4657,Z1025,Z1025⟩,⟨Z2099,Z5216,Z2099,Z2099⟩,⟨Z2797,Z6139,Z2797,Z2797⟩⟩,⟨⟨Z460,Z3763,(R Z7242 u94 94),Z460⟩,⟨(R Z1259 u26 26),Z4788,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2243 44),Z5366,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z2989 u26 26) u60 60),(R (R (R Z6360 u24 24) u88 88) u94 94),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨Z694,(R Z4050 u76 76),Z7433,Z694⟩,⟨Z1452,(R Z4937 u76 76),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5628,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3186,(R Z6563 u98 98),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z139,Z3372,(R (R Z6918 u24 24) u88 88),Z139⟩,⟨Z922,Z4356,(R (R Z7688 u94 94) u98 98),Z922⟩,⟨Z1897,Z5098,Z1897,Z1897⟩,⟨(R u124 Z2678 124),Z5964,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R u15 Z318 15),Z3596,(R Z7128 u98 98),(R u15 Z318 15)⟩,⟨Z1069,Z4694,Z1069,Z1069⟩,⟨Z2135,Z5257,Z2135,Z2135⟩,⟨(R u127 Z2846 127),Z6184,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3823,(R Z7296 u94 94),(R u15 Z513 15)⟩,⟨(R u90 Z1323 90),Z4835,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2326,Z5407,Z2326,Z2326⟩,⟨Z3018,(R (R Z6391 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z723 u94 94),(R Z4108 u76 76),(R (R Z7504 u24 24) u88 88),(R Z723 u94 94)⟩,⟨Z1508,(R Z4963 u76 76),Z1508,Z1508⟩,⟨(R u49 Z2515 49),Z5689,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3220,Z6670,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3251 127),(R Z6753 u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),Z4174,(R (R (R Z7527 u24 24) u88 88) u98 98),(R u79 Z754 79)⟩,⟨(R Z1630 u24 24),(R Z5032 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),Z5738,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3452,(R Z6971 u94 94),(R u1 Z213 1)⟩,⟨Z973,Z4492,(R Z7757 u98 98),Z973⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5168,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u113 Z2731 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3661,Z7186,(R Z378 u24 24)⟩,⟨Z1109,(R Z4746 u76 76),Z1109,Z1109⟩,⟨Z2156,Z5299,Z2156,Z2156⟩,⟨(R Z2907 u88 88),Z6228,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z586,Z3875,(R (R Z7343 u94 94) u98 98),Z586⟩,⟨Z1366,Z4894,Z1366,Z1366⟩,⟨Z2364,Z5461,Z2364,Z2364⟩,⟨(R u124 Z3110 124),Z6460,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3272 63),(R (R Z6800 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),Z4242,(R (R Z7554 u24 24) u88 88),(R u79 Z788 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5057,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2574 113),Z5828,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3498,(R Z7072 u98 98),(R Z271 u38 38)⟩,⟨Z1006,Z4544,Z1006,Z1006⟩,⟨(R Z2028 u104 104),Z5195,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2778 u38 38),Z6112,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z429,Z3733,(R (R Z7213 u24 24) u88 88),Z429⟩,⟨Z1167,Z4771,Z1167,Z1167⟩,⟨(R u44 Z2198 44),Z5326,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2947 113),(R Z6307 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z669,Z3982,(R (R Z7403 u24 24) u88 88),Z669⟩,⟨(R (R Z1420 u26 26) u60 60),(R Z4921 u76 76),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨(R u102 Z2389 102),Z5503,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3152 127),(R Z6512 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3320,(R Z6867 u104 104),(R u1 Z92 1)⟩,⟨(R Z885 u26 26),Z4318,(R (R Z7633 u94 94) u98 98),(R Z885 u26 26)⟩,⟨Z1817,Z5081,Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z5854,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3553,(R Z7100 u104 104),(R u102 Z291 102)⟩,⟨Z1032,Z4661,Z1032,Z1032⟩,⟨Z2112,Z5221,Z2112,Z2112⟩,⟨Z2806,Z6155,Z2806,Z2806⟩⟩,⟨⟨(R Z483 u26 26),Z3773,(R Z7254 u98 98),(R Z483 u26 26)⟩,⟨(R u90 Z1265 90),Z4796,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),Z5372,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u124 Z2994 124),(R (R Z6366 u24 24) u88 88),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨Z702,(R Z4060 u76 76),Z7484,Z702⟩,⟨Z1471,(R Z4944 u76 76),Z1471,Z1471⟩,⟨(R u44 Z2465 44),Z5639,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3197,Z6572,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z158,Z3380,Z6934,Z158⟩,⟨Z941,Z4366,(R (R Z7698 u94 94) u104 104),Z941⟩,⟨(R u102 Z1905 102),Z5116,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u100 Z2683 100),(R (R Z5976 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u79 Z334 79),Z3616,(R Z7133 u98 98),(R u79 Z334 79)⟩,⟨Z1074,Z4708,Z1074,Z1074⟩,⟨(R u44 Z2139 44),Z5263,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z2852 127),(R Z6192 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3830,(R (R Z7308 u24 24) u88 88),(R u15 Z524 15)⟩,⟨(R u90 Z1330 90),Z4852,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2339,Z5412,Z2339,Z2339⟩,⟨(R u63 Z3036 63),(R (R Z6396 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4120 u76 76),(R (R Z7509 u24 24) u88 88),(R u15 Z732 15)⟩,⟨Z1515,(R Z4985 u76 76),Z1515,Z1515⟩,⟨(R u49 Z2524 49),Z5698,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3227 u94 94),Z6714,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3235 63),Z6733,(R u1 Z4 1)⟩,⟨(R u79 Z742 79),Z4126,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4998 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),Z5725,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3399,(R (R Z6947 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z960,Z4444,(R Z7706 u94 94),Z960⟩,⟨Z1917,Z5134,Z1917,Z1917⟩,⟨(R u124 (R u100 Z2690 100) 124),Z5994,(R u124 (R u100 Z2690 100) 124),(R u124 (R u100 Z2690 100) 124)⟩⟩,⟨⟨(R u79 Z344 79),Z3632,(R Z7154 u104 104),(R u79 Z344 79)⟩,⟨Z1083,Z4726,Z1083,Z1083⟩,⟨Z2145,Z5286,Z2145,Z2145⟩,⟨Z2870,Z6200,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z556 79),Z3845,(R (R Z7316 u24 24) u88 88),(R u79 Z556 79)⟩,⟨(R u90 Z1338 90),Z4858,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2345,Z5439,Z2345,Z2345⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6412 u98 98),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3256 127),(R Z6768 u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),Z4194,(R (R Z7533 u24 24) u88 88),(R u15 Z760 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5041 u76 76),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2545 49),Z5744,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3460,(R Z6986 u94 94),(R u65 Z232 65)⟩,⟨Z984,Z4522,(R Z7819 u104 104),Z984⟩,⟨Z1989,Z5175,Z1989,Z1989⟩,⟨(R u113 Z2743 113),(R Z6062 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3684,Z7198,(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1125 u88 88),Z4752,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R (R Z2183 u98 98) u108 108),Z5306,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z2912,(R Z6251 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z632 15),Z3882,(R Z7360 u98 98),(R u15 Z632 15)⟩,⟨Z1388,(R Z4904 u76 76),Z1388,Z1388⟩,⟨(R u102 Z2376 102),Z5487,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u124 (R Z3120 u108 108) 124),Z6487,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3293 127),(R Z6818 u94 94),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4270,(R (R Z7563 u24 24) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1783,Z5065,Z1783,Z1783⟩,⟨(R u49 Z2596 49),Z5838,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3517,(R (R Z7083 u24 24) u88 88),(R u102 Z277 102)⟩,⟨(R Z1017 u88 88),Z4634,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2050,Z5203,Z2050,Z2050⟩,⟨Z2788,(R Z6127 u94 94),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z446 65),Z3745,(R Z7231 u104 104),(R u65 Z446 65)⟩,⟨(R Z1179 u88 88),Z4778,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2229,Z5352,Z2229,Z2229⟩,⟨(R u113 Z2958 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z682,Z4006,(R (R Z7410 u24 24) u88 88),Z682⟩,⟨(R u124 Z1427 124),(R Z4929 u76 76),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2397,Z5597,Z2397,Z2397⟩,⟨(R u127 Z3164 127),(R Z6545 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3326,(R Z6891 u98 98),(R u65 Z117 65)⟩,⟨(R u90 Z901 90),Z4328,(R Z7648 u98 98),(R u90 Z901 90)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5087,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z2660,Z5863,Z2660,Z2660⟩⟩,⟨⟨(R u15 Z302 15),Z3577,Z7115,(R u15 Z302 15)⟩,⟨Z1052,Z4676,Z1052,Z1052⟩,⟨Z2121,Z5243,Z2121,Z2121⟩,⟨(R u63 Z2823 63),Z6172,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u90 Z495 90),Z3800,Z7264,(R u90 Z495 90)⟩,⟨Z1277,Z4807,Z1277,Z1277⟩,⟨Z2303,Z5397,Z2303,Z2303⟩,⟨(R u124 Z3003 124),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z712,(R Z4078 u76 76),(R (R Z7497 u24 24) u88 88),Z712⟩,⟨(R Z1495 u94 94),(R Z4951 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2504 u104 104),Z5655,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3202,(R Z6604 u104 104),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3240 63),(R Z6741 u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z746 79),Z4142,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5006 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z5729,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3417,(R (R (R Z6952 u24 24) u88 88) u104 104),(R u100 Z183 100)⟩,⟨Z964,Z4458,(R Z7722 u94 94),Z964⟩,⟨(R u102 Z1960 102),Z5141,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2700,Z6008,Z2700,Z2700⟩⟩,⟨⟨Z354,Z3639,Z7171,Z354⟩,⟨Z1093,(R Z4736 u76 76),Z1093,Z1093⟩,⟨(R u44 Z2149 44),Z5291,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2881 u24 24),Z6210,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u44 Z575 44),Z3854,Z7324,(R u44 Z575 44)⟩,⟨Z1343,Z4882,Z1343,Z1343⟩,⟨Z2351,Z5449,Z2351,Z2351⟩,⟨(R u127 Z3061 127),Z6444,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3260 127),(R (R Z6779 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z764 15),Z4212,(R (R Z7545 u24 24) u88 88),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5046 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z5817,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z247,Z3467,Z7041,Z247⟩,⟨(R Z992 u24 24),Z4530,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2003,Z5180,Z2003,Z2003⟩,⟨Z2753,Z6096,Z2753,Z2753⟩⟩,⟨⟨Z406,Z3697,(R (R (R Z7205 u24 24) u88 88) u98 98),Z406⟩,⟨Z1129,Z4760,Z1129,Z1129⟩,⟨(R Z2187 u98 98),Z5315,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u49 Z2926 49),Z6272,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z647 79),Z3915,Z7376,(R u79 Z647 79)⟩,⟨Z1393,(R Z4910 u76 76),Z1393,Z1393⟩,⟨Z2380,Z5491,Z2380,Z2380⟩,⟨Z3124,(R (R Z6494 u94 94) u98 98),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R u124 Z3297 124) 127),Z6825,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4290,(R Z7567 u94 94),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1796 100),Z5069,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2609 49),Z5843,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z284,Z3525,(R (R (R Z7088 u24 24) u88 88) u104 104),Z284⟩,⟨(R Z1021 u88 88),Z4650,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2083,Z5210,Z2083,Z2083⟩,⟨Z2794,(R Z6132 u98 98),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z452 65),Z3759,Z7237,(R u65 Z452 65)⟩,⟨Z1247,Z4783,Z1247,Z1247⟩,⟨(R Z2238 u108 108),Z5360,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2986 u60 60),(R (R (R Z6357 u24 24) u88 88) u94 94),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z691,Z4028,(R Z7424 u98 98),Z691⟩,⟨(R u124 (R u90 Z1435 90) 124),(R Z4933 u76 76),(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5604,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3177,(R Z6555 u98 98),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3355,(R Z6906 u94 94),(R u65 Z128 65)⟩,⟨(R u90 Z908 90),Z4348,Z7677,(R u90 Z908 90)⟩,⟨(R Z1893 u38 38),Z5095,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2671 u36 36) u60 60),Z5907,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨(R u15 Z314 15),Z3591,(R Z7119 u94 94),(R u15 Z314 15)⟩,⟨Z1059,Z4684,Z1059,Z1059⟩,⟨Z2131,Z5251,Z2131,Z2131⟩,⟨(R u127 Z2837 127),(R (R Z6177 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u90 Z505 90),Z3814,Z7290,(R u90 Z505 90)⟩,⟨(R u90 Z1317 90),Z4812,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2316,Z5402,Z2316,Z2316⟩,⟨(R u124 (R u90 Z3007 90) 124),(R (R Z6386 u24 24) u88 88),(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4098 u76 76),(R (R (R Z7501 u24 24) u88 88) u94 94),(R Z720 u94 94)⟩,⟨Z1502,(R Z4959 u76 76),Z1502,Z1502⟩,⟨(R u49 Z2511 49),Z5662,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3214,(R Z6652 u104 104),Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3248 127),Z6749,(R u65 Z19 65)⟩,⟨(R u79 Z750 79),Z4164,(R (R (R Z7523 u24 24) u88 88) u98 98),(R u79 Z750 79)⟩,⟨(R Z1627 u24 24),(R Z5011 u76 76),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2537 113),Z5734,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3433,(R (R Z6958 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z969,Z4482,(R Z7740 u98 98),Z969⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5147,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u49 Z2717 49),Z6036,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3645,Z7180,(R Z374 u24 24)⟩,⟨(R Z1100 u24 24),(R Z4743 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2153,Z5295,Z2153,Z2153⟩,⟨(R Z2885 u24 24),Z6222,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u44 Z583 44),Z3868,Z7339,(R u44 Z583 44)⟩,⟨Z1357,Z4886,Z1357,Z1357⟩,⟨Z2358,Z5457,Z2358,Z2358⟩,⟨(R u124 Z3101 124),(R Z6454 u98 98),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3266 63),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u1 Z36 1)⟩,⟨(R u15 Z768 15),Z4234,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5051 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),Z5822,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z264,Z3493,(R (R Z7054 u24 24) u88 88),Z264⟩,⟨Z1000,Z4538,Z1000,Z1000⟩,⟨(R Z2024 u104 104),Z5189,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2768,Z6104,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z415 1),Z3726,(R (R Z7209 u24 24) u88 88),(R u1 Z415 1)⟩,⟨(R Z1151 u24 24),Z4767,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 Z2192 44),Z5321,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u113 Z2940 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z658 79),(R Z3975 u76 76),(R (R Z7399 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1402,(R Z4917 u76 76),Z1402,Z1402⟩,⟨Z2384,Z5499,Z2384,Z2384⟩,⟨(R u63 Z3136 63),(R Z6500 u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3317,(R Z6837 u94 94),(R Z87 u98 98)⟩,⟨Z864,Z4300,(R (R Z7581 u94 94) u104 104),Z864⟩,⟨(R u100 Z1800 100),Z5075,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2623 113),Z5849,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3536,(R (R Z7094 u24 24) u88 88),(R u102 Z288 102)⟩,⟨Z1026,Z4658,Z1026,Z1026⟩,⟨Z2107,Z5217,Z2107,Z2107⟩,⟨(R u102 Z2798 102),Z6140,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z470,Z3764,(R Z7244 u94 94),Z470⟩,⟨(R Z1260 u26 26),Z4791,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2246 44),Z5367,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z2990 u26 26),(R (R (R Z6362 u24 24) u88 88) u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z695,(R Z4052 u76 76),(R (R Z7437 u94 94) u104 104),Z695⟩,⟨Z1464,(R Z4939 u76 76),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5629,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3194,(R Z6564 u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z141,Z3375,Z6920,Z141⟩,⟨Z924,Z4357,(R (R Z7691 u94 94) u98 98),Z924⟩,⟨(R u102 Z1899 102),Z5099,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u100 Z2679 100),Z5968,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3613,(R Z7129 u98 98),(R u15 Z320 15)⟩,⟨Z1070,Z4696,Z1070,Z1070⟩,⟨Z2136,Z5260,Z2136,Z2136⟩,⟨(R u127 Z2847 127),Z6186,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3826,Z7299,(R u15 Z517 15)⟩,⟨(R u90 Z1324 90),Z4838,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2327,Z5408,Z2327,Z2327⟩,⟨(R u63 Z3030 63),(R (R Z6392 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4110 u76 76),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u15 Z726 15)⟩,⟨Z1509,(R Z4965 u76 76),Z1509,Z1509⟩,⟨(R u49 Z2518 49),Z5690,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3224,Z6672,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3252 127),(R Z6757 u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),Z4176,(R (R (R Z7528 u24 24) u88 88) u98 98),(R u79 Z755 79)⟩,⟨(R Z1631 u24 24),(R Z5033 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,Z5739,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z221 65),Z3454,(R Z6972 u98 98),(R u65 Z221 65)⟩,⟨Z974,Z4494,(R Z7758 u98 98),Z974⟩,⟨Z1977,Z5169,Z1977,Z1977⟩,⟨(R u113 Z2732 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z380,Z3663,(R (R Z7188 u24 24) u88 88),Z380⟩,⟨Z1112,(R Z4747 u76 76),Z1112,Z1112⟩,⟨Z2168,Z5300,Z2168,Z2168⟩,⟨(R (R Z2908 u88 88) u104 104),Z6232,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z618,Z3878,(R Z7345 u94 94),Z618⟩,⟨Z1369,Z4897,Z1369,Z1369⟩,⟨Z2367,Z5463,Z2367,Z2367⟩,⟨(R u124 Z3112 124),Z6463,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3273 63),(R (R Z6802 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z792 79),Z4250,(R (R Z7555 u24 24) u88 88),(R u79 Z792 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5058,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2576 113),Z5831,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3506,Z7074,(R Z272 u38 38)⟩,⟨Z1010,Z4550,Z1010,Z1010⟩,⟨Z2029,Z5197,Z2029,Z2029⟩,⟨(R Z2779 u38 38),(R (R Z6114 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,(R (R Z7214 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1168,Z4772,Z1168,Z1168⟩,⟨(R u44 Z2199 44),Z5340,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u113 Z2952 113),(R Z6310 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z671,Z3986,(R (R (R Z7404 u24 24) u88 88) u104 104),Z671⟩,⟨(R u90 Z1421 90),(R Z4922 u76 76),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2390,Z5505,Z2390,Z2390⟩,⟨(R u127 Z3153 127),(R Z6519 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3321,Z6873,(R u1 Z103 1)⟩,⟨(R Z886 u26 26),Z4322,(R Z7640 u94 94),(R Z886 u26 26)⟩,⟨(R u100 Z1854 100),Z5082,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2634 113),Z5856,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3557,Z7104,(R u102 Z292 102)⟩,⟨Z1038,Z4662,Z1038,Z1038⟩,⟨Z2113,Z5235,Z2113,Z2113⟩,⟨(R u63 Z2808 63),Z6159,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z484 u26 26),Z3774,(R Z7255 u98 98),(R Z484 u26 26)⟩,⟨(R u90 Z1267 90),Z4801,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),Z5390,(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u124 (R u90 Z2995 90) 124),(R (R Z6368 u24 24) u88 88),(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨Z704,(R Z4062 u76 76),(R (R Z7489 u24 24) u88 88),Z704⟩,⟨Z1490,(R Z4945 u76 76),Z1490,Z1490⟩,⟨(R u44 Z2471 44),Z5640,(R u44 Z2471 44),(R u44 Z2471 44)⟩,⟨Z3198,Z6580,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3392,(R Z6935 u94 94),(R Z163 u36 36)⟩,⟨Z948,Z4422,(R Z7699 u94 94),Z948⟩,⟨(R u102 Z1906 102),Z5120,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u124 Z2684 124),Z5980,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u79 Z335 79),Z3617,(R Z7134 u98 98),(R u79 Z335 79)⟩,⟨Z1075,Z4710,Z1075,Z1075⟩,⟨(R u44 Z2140 44),Z5264,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2855,(R Z6194 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z531 15),Z3831,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u15 Z531 15)⟩,⟨(R u90 Z1334 90),Z4853,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2340,Z5414,Z2340,Z2340⟩,⟨(R u63 Z3037 63),(R (R Z6398 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4121,(R (R Z7510 u24 24) u88 88),(R u15 Z734 15)⟩,⟨Z1516,(R Z4987 u76 76),Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z5699,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3228 u94 94),Z6716,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3237 63),(R (R Z6734 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),Z4127,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5001 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z5726,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3403,(R (R (R Z6948 u24 24) u88 88) u94 94),(R u100 Z174 100)⟩,⟨Z961,Z4446,(R Z7710 u94 94),Z961⟩,⟨Z1923,Z5135,Z1923,Z1923⟩,⟨(R u124 Z2691 124),Z5996,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R u79 Z346 79),Z3633,Z7159,(R u79 Z346 79)⟩,⟨Z1084,(R Z4733 u76 76),Z1084,Z1084⟩,⟨Z2146,Z5287,Z2146,Z2146⟩,⟨Z2871,Z6202,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z557 79),Z3847,(R (R Z7317 u24 24) u88 88),(R u79 Z557 79)⟩,⟨(R (R u90 Z1339 90) u94 94),Z4876,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2347,Z5440,Z2347,Z2347⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6416,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3257 127),(R Z6772 u104 104),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z4202,(R (R Z7537 u24 24) u88 88),(R u15 Z761 15)⟩,⟨(R Z1657 u88 88),(R Z5042 u76 76),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2546 49),Z5747,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3462,(R Z6992 u98 98),(R u65 Z237 65)⟩,⟨Z985,Z4524,Z985,Z985⟩,⟨Z1990,Z5177,Z1990,Z1990⟩,⟨(R u113 Z2744 113),(R Z6064 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3686,(R (R Z7202 u24 24) u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4753,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R (R Z2184 u98 98) u108 108),Z5307,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u49 Z2914 49),(R Z6256 u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z634 15),Z3885,Z7371,(R u15 Z634 15)⟩,⟨Z1389,(R Z4905 u76 76),Z1389,Z1389⟩,⟨Z2377,Z5488,Z2377,Z2377⟩,⟨(R u124 (R Z3121 u108 108) 124),Z6488,(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3294 127),(R Z6819 u98 98),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4272,(R (R Z7564 u24 24) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1786 u36 36),Z5066,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),Z5839,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z281,Z3521,(R (R (R Z7084 u24 24) u88 88) u94 94),Z281⟩,⟨(R Z1018 u88 88),Z4636,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5204,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2789 102),(R Z6128 u94 94),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3749,Z7232,(R u65 Z447 65)⟩,⟨(R Z1180 u88 88),Z4779,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2230,Z5355,Z2230,Z2230⟩,⟨Z2961,(R (R Z6352 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z688,Z4008,Z7411,Z688⟩,⟨(R u124 Z1429 124),(R Z4930 u76 76),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2401,Z5600,Z2401,Z2401⟩,⟨(R u127 Z3165 127),(R Z6546 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,Z6902,(R u65 Z118 65)⟩,⟨(R u90 Z904 90),Z4341,(R Z7650 u98 98),(R u90 Z904 90)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5089,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R (R Z2668 u36 36) u60 60),Z5865,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩⟩,⟨⟨(R u15 Z305 15),Z3581,Z7116,(R u15 Z305 15)⟩,⟨Z1053,Z4678,Z1053,Z1053⟩,⟨Z2122,Z5244,Z2122,Z2122⟩,⟨(R u63 Z2824 63),Z6174,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u90 Z502 90),Z3810,Z7266,(R u90 Z502 90)⟩,⟨Z1280,Z4808,Z1280,Z1280⟩,⟨Z2304,Z5398,Z2304,Z2304⟩,⟨(R u124 (R u90 Z3004 90) 124),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩,⟨⟨Z715,(R Z4080 u76 76),(R (R Z7498 u24 24) u88 88),Z715⟩,⟨(R Z1496 u94 94),(R Z4953 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2505 u104 104) u108 108),Z5656,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3203,Z6608,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3241 63),Z6744,(R u1 Z9 1)⟩,⟨(R u79 Z747 79),Z4146,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5007 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z5731,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3418,(R (R Z6955 u24 24) u88 88),(R u100 Z186 100)⟩,⟨Z965,Z4466,(R Z7729 u94 94),Z965⟩,⟨(R u102 Z1970 102),Z5143,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2706 49),Z6022,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z357,Z3641,(R (R Z7174 u24 24) u88 88),Z357⟩,⟨Z1094,(R Z4738 u76 76),Z1094,Z1094⟩,⟨(R u44 Z2150 44),Z5292,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2882 u24 24),Z6212,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z579,Z3855,(R Z7332 u94 94),Z579⟩,⟨Z1350,Z4883,Z1350,Z1350⟩,⟨Z2352,Z5450,Z2352,Z2352⟩,⟨(R u127 Z3062 127),Z6448,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3261 127),Z6791,(R u65 Z32 65)⟩,⟨(R u15 Z765 15),Z4222,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5047 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z5818,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z249,Z3488,Z7044,Z249⟩,⟨(R Z995 u24 24),Z4532,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2015,Z5183,Z2015,Z2015⟩,⟨Z2755,Z6100,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z408 1),Z3703,(R (R Z7206 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1141,Z4761,Z1141,Z1141⟩,⟨(R (R Z2188 u98 98) u108 108),Z5316,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u49 Z2927 49),Z6280,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z648 79),Z3930,Z7387,(R u79 Z648 79)⟩,⟨Z1394,(R Z4913 u76 76),Z1394,Z1394⟩,⟨Z2381,Z5493,Z2381,Z2381⟩,⟨(R u63 Z3125 63),(R (R Z6495 u94 94) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3298 127),Z6827,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4292,Z7576,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1797 100),Z5070,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2610 49),Z5844,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z285,Z3527,(R (R Z7091 u24 24) u88 88),Z285⟩,⟨(R Z1022 u88 88),Z4652,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2084,Z5214,Z2084,Z2084⟩,⟨(R u102 Z2795 102),Z6135,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z455,Z3761,(R (R Z7238 u94 94) u98 98),Z455⟩,⟨Z1248,Z4784,Z1248,Z1248⟩,⟨(R Z2240 u108 108),Z5362,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z2987 u26 26) u60 60),(R (R (R Z6358 u24 24) u88 88) u94 94),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨Z692,Z4034,Z7428,Z692⟩,⟨(R u124 Z1438 124),(R Z4934 u76 76),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5605,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3182,(R Z6559 u98 98),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3357,Z6908,(R u65 Z129 65)⟩,⟨Z913,Z4350,Z7686,Z913⟩,⟨(R Z1894 u38 38),Z5096,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2672 u36 36) u60 60),Z5960,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩⟩,⟨⟨(R u15 Z315 15),Z3594,(R Z7122 u94 94),(R u15 Z315 15)⟩,⟨Z1063,Z4690,Z1063,Z1063⟩,⟨Z2133,Z5254,Z2133,Z2133⟩,⟨(R u127 Z2840 127),(R (R Z6178 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z507 u76 76),Z3816,Z7292,(R Z507 u76 76)⟩,⟨(R u90 Z1318 90),Z4827,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2318,Z5404,Z2318,Z2318⟩,⟨(R u90 Z3010 90),(R (R Z6388 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4100 u76 76),(R (R (R Z7502 u24 24) u88 88) u98 98),(R Z721 u94 94)⟩,⟨Z1503,(R Z4961 u76 76),Z1503,Z1503⟩,⟨(R u49 Z2512 49),Z5683,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3215,Z6668,Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3249 127),(R (R Z6750 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z4168,(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R u79 Z751 79)⟩,⟨(R Z1628 u24 24),(R Z5029 u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2538 113),Z5735,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3434,Z6959,(R u1 Z201 1)⟩,⟨Z970,Z4486,(R Z7742 u98 98),Z970⟩,⟨(R (R u102 Z1974 102) u104 104),Z5165,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2719 49),Z6042,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z375,Z3647,(R Z7181 u104 104),Z375⟩,⟨(R Z1102 u24 24),(R Z4744 u76 76),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2154,Z5297,Z2154,Z2154⟩,⟨Z2886,Z6226,Z2886,Z2886⟩⟩,⟨⟨(R u44 Z584 44),Z3873,Z7341,(R u44 Z584 44)⟩,⟨Z1361,Z4888,Z1361,Z1361⟩,⟨Z2360,Z5458,Z2360,Z2360⟩,⟨(R u124 Z3106 124),(R Z6455 u98 98),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3267 63),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4237,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5053 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2571 113),Z5824,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3495,(R Z7058 u98 98),(R Z269 u38 38)⟩,⟨Z1004,Z4540,Z1004,Z1004⟩,⟨(R Z2025 u104 104),Z5191,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2776 u38 38),Z6108,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z424 1),Z3727,(R (R Z7211 u24 24) u88 88),(R u1 Z424 1)⟩,⟨(R Z1153 u24 24),Z4768,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2193 44),Z5322,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u113 Z2943 113),Z6302,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z659 79),(R Z3976 u76 76),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u79 Z659 79)⟩,⟨Z1411,(R Z4918 u76 76),Z1411,Z1411⟩,⟨(R u102 Z2385 102),Z5500,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3140 63),(R Z6504 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨Z88,Z3318,(R (R Z6841 u98 98) u104 104),Z88⟩,⟨Z876,Z4302,(R Z7582 u94 94),Z876⟩,⟨(R u100 Z1801 100),Z5077,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2624 113),Z5851,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3538,(R Z7097 u98 98),(R u102 Z289 102)⟩,⟨Z1027,Z4659,Z1027,Z1027⟩,⟨Z2108,Z5218,Z2108,Z2108⟩,⟨(R u102 Z2799 102),Z6147,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z472,Z3765,(R Z7248 u98 98),Z472⟩,⟨(R u90 Z1262 90),Z4792,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2249 44),Z5369,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R Z2991 u26 26) u60 60),(R (R (R Z6363 u24 24) u88 88) u98 98),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z696,(R Z4054 u76 76),(R Z7440 u94 94),Z696⟩,⟨Z1465,(R Z4940 u76 76),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5634,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3195,(R Z6566 u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z146,Z3376,(R Z6921 u94 94),Z146⟩,⟨Z925,Z4358,(R (R Z7696 u94 94) u98 98),Z925⟩,⟨(R u102 Z1900 102),Z5101,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u124 (R u100 Z2681 100) 124),Z5970,(R u124 (R u100 Z2681 100) 124),(R u124 (R u100 Z2681 100) 124)⟩⟩,⟨⟨(R u79 Z328 79),Z3614,(R (R Z7130 u98 98) u104 104),(R u79 Z328 79)⟩,⟨Z1071,Z4698,Z1071,Z1071⟩,⟨(R u44 Z2137 44),Z5261,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z2849 127),Z6188,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3827,Z7305,(R u15 Z518 15)⟩,⟨(R u90 Z1328 90),Z4848,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2328,Z5409,Z2328,Z2328⟩,⟨(R u63 Z3031 63),(R (R Z6394 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4112 u76 76),(R (R Z7506 u24 24) u88 88),(R u15 Z728 15)⟩,⟨Z1510,(R Z4979 u76 76),Z1510,Z1510⟩,⟨(R u49 Z2519 49),Z5692,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R Z3225 u94 94),Z6712,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3253 127),Z6760,(R u65 Z24 65)⟩,⟨(R u79 Z757 79),Z4178,(R (R (R Z7529 u24 24) u88 88) u98 98),(R u79 Z757 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5037 u76 76),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2542 49),Z5740,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3455,Z6980,(R u65 Z225 65)⟩,⟨Z978,Z4498,(R Z7766 u98 98),Z978⟩,⟨Z1978,Z5172,Z1978,Z1978⟩,⟨(R u113 Z2733 113),Z6052,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z390,Z3665,Z7190,Z390⟩,⟨Z1121,(R Z4748 u76 76),Z1121,Z1121⟩,⟨Z2169,Z5302,Z2169,Z2169⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6238 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z621 15),Z3879,(R (R Z7346 u94 94) u104 104),(R u15 Z621 15)⟩,⟨Z1370,Z4898,Z1370,Z1370⟩,⟨(R Z2370 u38 38),Z5481,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u124 Z3115 124),Z6464,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3274 63),(R (R Z6803 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z793 79),Z4254,(R (R Z7556 u24 24) u88 88),(R u79 Z793 79)⟩,⟨(R Z1736 u36 36),Z5060,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2593 u98 98),Z5832,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z273 u38 38),Z3508,(R Z7075 u104 104),(R Z273 u38 38)⟩,⟨Z1011,Z4552,Z1011,Z1011⟩,⟨Z2038,Z5200,Z2038,Z2038⟩,⟨(R u102 Z2782 102),(R (R Z6116 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z437 65),Z3738,Z7215,(R u65 Z437 65)⟩,⟨Z1171,Z4773,Z1171,Z1171⟩,⟨Z2204,Z5341,Z2204,Z2204⟩,⟨(R u113 Z2953 113),Z6326,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z676,Z3990,(R (R Z7407 u24 24) u88 88),Z676⟩,⟨(R u90 Z1422 90),(R Z4924 u76 76),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u102 Z2391 102),Z5507,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3154 127),(R Z6532 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3323,Z6883,(R u1 Z104 1)⟩,⟨Z887,Z4325,(R Z7641 u94 94),Z887⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),Z5083,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108)⟩,⟨(R u113 Z2635 113),Z5857,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3559,(R Z7108 u98 98),(R u102 Z293 102)⟩,⟨Z1046,Z4663,Z1046,Z1046⟩,⟨Z2115,Z5236,Z2115,Z2115⟩,⟨(R u63 Z2811 63),Z6163,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z485 u26 26),Z3793,(R Z7256 u98 98),(R Z485 u26 26)⟩,⟨(R u90 Z1268 90),Z4802,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),Z5393,(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,⟨(R u90 Z2998 90),(R (R Z6370 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z706,(R Z4064 u76 76),(R (R (R Z7490 u24 24) u88 88) u94 94),Z706⟩,⟨Z1492,(R Z4946 u76 76),Z1492,Z1492⟩,⟨Z2478,Z5643,Z2478,Z2478⟩,⟨Z3199,Z6588,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3394,Z6937,(R Z164 u36 36)⟩,⟨Z950,Z4426,(R Z7703 u94 94),Z950⟩,⟨(R u102 Z1907 102),Z5123,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u100 Z2685 100),Z5982,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u79 Z340 79),Z3618,(R Z7135 u98 98),(R u79 Z340 79)⟩,⟨Z1076,Z4712,Z1076,Z1076⟩,⟨Z2141,Z5265,Z2141,Z2141⟩,⟨Z2859,(R Z6195 u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z550 79),Z3832,(R (R (R Z7310 u24 24) u88 88) u98 98),(R u79 Z550 79)⟩,⟨(R (R u90 Z1335 90) u94 94),Z4854,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2342,Z5416,Z2342,Z2342⟩,⟨(R Z3042 u60 60),(R (R Z6399 u24 24) u88 88),(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R u15 Z735 15),Z4122,(R (R Z7511 u24 24) u88 88),(R u15 Z735 15)⟩,⟨Z1520,(R Z4990 u76 76),Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z5701,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3229 u94 94),(R (R Z6717 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3238 63),(R Z6737 u94 94),(R u1 Z6 1)⟩,⟨(R u79 Z744 79),Z4130,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5004 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z5727,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3412,(R (R (R Z6949 u24 24) u88 88) u98 98),(R u100 Z177 100)⟩,⟨Z962,Z4450,(R (R Z7712 u94 94) u104 104),Z962⟩,⟨(R u102 Z1958 102),Z5137,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u100 Z2692 100),Z5998,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z349,Z3635,Z7161,Z349⟩,⟨Z1085,(R Z4734 u76 76),Z1085,Z1085⟩,⟨(R u44 Z2147 44),Z5288,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2873,Z6204,Z2873,Z2873⟩⟩,⟨⟨(R u44 Z569 44),Z3848,(R (R Z7318 u24 24) u88 88),(R u44 Z569 44)⟩,⟨(R (R u90 Z1340 90) u94 94),Z4877,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨Z2348,Z5443,Z2348,Z2348⟩,⟨(R u127 Z3056 127),Z6420,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3258 127),Z6775,(R u65 Z29 65)⟩,⟨(R u15 Z762 15),Z4206,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u15 Z762 15)⟩,⟨Z1659,(R Z5043 u76 76),Z1659,Z1659⟩,⟨(R u49 Z2547 49),Z5749,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3464,(R Z6995 u98 98),(R u65 Z239 65)⟩,⟨Z986,Z4526,Z986,Z986⟩,⟨Z2001,Z5178,Z2001,Z2001⟩,⟨(R u113 Z2745 113),Z6068,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3690,(R (R Z7203 u24 24) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1127 u94 94),Z4756,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2185 u108 108),Z5309,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2920 49),Z6260,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z645 79),Z3886,Z7373,(R u79 Z645 79)⟩,⟨Z1390,(R Z4906 u76 76),Z1390,Z1390⟩,⟨Z2378,Z5489,Z2378,Z2378⟩,⟨(R u124 (R Z3122 u108 108) 124),Z6490,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 (R u124 Z3295 124) 127),(R Z6822 u104 104),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4282,(R (R Z7565 u24 24) u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),Z5067,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2598 49),Z5840,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3522,(R (R (R Z7085 u24 24) u88 88) u98 98),(R u102 Z282 102)⟩,⟨(R Z1019 u88 88),Z4638,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5205,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2792,(R Z6130 u98 98),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z449 65),Z3756,Z7234,(R u65 Z449 65)⟩,⟨Z1181,Z4780,Z1181,Z1181⟩,⟨(R Z2236 u108 108),Z5356,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2965,(R (R Z6354 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z689,Z4018,(R Z7412 u94 94),Z689⟩,⟨(R u90 Z1431 90),(R Z4931 u76 76),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5601,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3166 127),(R Z6547 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,(R (R Z6903 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u90 Z905 90),Z4342,(R Z7651 u98 98),(R u90 Z905 90)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),Z5090,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108)⟩,⟨(R Z2669 u60 60),Z5870,(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨(R u15 Z308 15),Z3586,Z7117,(R u15 Z308 15)⟩,⟨Z1057,Z4680,Z1057,Z1057⟩,⟨Z2128,Z5246,Z2128,Z2128⟩,⟨(R u63 Z2826 63),Z6175,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z503,Z3811,Z7282,Z503⟩,⟨Z1287,Z4809,Z1287,Z1287⟩,⟨Z2312,Z5399,Z2312,Z2312⟩,⟨(R u124 Z3005 124),(R (R Z6378 u24 24) u88 88),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4092 u76 76),(R (R Z7499 u24 24) u88 88),(R Z718 u94 94)⟩,⟨(R Z1497 u94 94),(R Z4954 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2509 49),Z5659,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3208,Z6628,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3242 63),Z6745,(R u1 Z12 1)⟩,⟨(R u79 Z748 79),Z4148,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u79 Z748 79)⟩,⟨Z1606,(R Z5008 u76 76),Z1606,Z1606⟩,⟨(R u113 Z2535 113),Z5732,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3420,(R (R Z6956 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z966,Z4470,(R Z7733 u98 98),Z966⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5144,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u49 Z2707 49),Z6028,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z364,Z3642,(R Z7177 u94 94),Z364⟩,⟨Z1095,(R Z4739 u76 76),Z1095,Z1095⟩,⟨(R u44 Z2151 44),Z5293,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2883 u24 24),Z6219,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u44 Z580 44),Z3861,(R Z7333 u98 98),(R u44 Z580 44)⟩,⟨Z1355,Z4884,Z1355,Z1355⟩,⟨Z2354,Z5451,Z2354,Z2354⟩,⟨(R u127 Z3063 127),(R Z6451 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3263 127),(R (R Z6793 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4230,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5048 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),Z5819,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z258,Z3489,Z7047,Z258⟩,⟨(R Z996 u24 24),Z4534,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2016,Z5186,Z2016,Z2016⟩,⟨Z2764,Z6102,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z411 1),Z3718,(R (R Z7207 u24 24) u88 88),(R u1 Z411 1)⟩,⟨Z1142,Z4764,Z1142,Z1142⟩,⟨Z2189,Z5319,Z2189,Z2189⟩,⟨(R u49 Z2930 49),Z6292,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z656 79),Z3958,Z7393,(R u79 Z656 79)⟩,⟨Z1399,(R Z4914 u76 76),Z1399,Z1399⟩,⟨(R u102 Z2382 102),Z5495,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3127 63),(R (R Z6496 u94 94) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3299 127),Z6828,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4294,(R (R Z7578 u94 94) u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1798 100),Z5072,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2621 113),Z5846,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3528,(R (R Z7092 u24 24) u88 88),(R u102 Z286 102)⟩,⟨Z1023,Z4656,Z1023,Z1023⟩,⟨Z2095,Z5215,Z2095,Z2095⟩,⟨(R u102 Z2796 102),Z6136,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z459,Z3762,(R Z7239 u94 94),Z459⟩,⟨(R Z1256 u26 26),Z4786,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2241,Z5365,Z2241,Z2241⟩,⟨(R (R Z2988 u26 26) u60 60),(R (R (R Z6359 u24 24) u88 88) u94 94),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨Z693,Z4038,Z7432,Z693⟩,⟨Z1447,(R Z4936 u76 76),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5607,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3184,(R Z6562 u98 98),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3359,Z6911,(R u65 Z130 65)⟩,⟨Z917,Z4354,Z7687,Z917⟩,⟨(R Z1896 u38 38),Z5097,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2673 u36 36) u60 60),Z5962,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩⟩,⟨⟨(R u15 Z317 15),Z3595,(R Z7127 u94 94),(R u15 Z317 15)⟩,⟨Z1064,Z4692,Z1064,Z1064⟩,⟨Z2134,Z5255,Z2134,Z2134⟩,⟨(R u127 Z2841 127),(R (R Z6180 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z512,Z3817,(R (R Z7293 u24 24) u88 88),Z512⟩,⟨(R u90 Z1322 90),Z4831,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2319,Z5405,Z2319,Z2319⟩,⟨(R u90 Z3011 90),(R (R Z6390 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4106 u76 76),(R (R Z7503 u24 24) u88 88),(R Z722 u94 94)⟩,⟨Z1504,(R Z4962 u76 76),Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z5688,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3217,Z6669,Z3217,Z3217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3250 127),Z6752,(R u65 Z21 65)⟩,⟨(R u79 Z752 79),Z4170,(R (R (R Z7525 u24 24) u88 88) u98 98),(R u79 Z752 79)⟩,⟨Z1629,(R Z5031 u76 76),Z1629,Z1629⟩,⟨(R u113 Z2539 113),Z5737,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3451,(R Z6960 u94 94),(R u1 Z211 1)⟩,⟨Z972,Z4488,(R (R Z7750 u98 98) u104 104),Z972⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5167,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u113 Z2727 113),Z6044,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3649,Z7184,(R Z377 u24 24)⟩,⟨Z1108,(R Z4745 u76 76),Z1108,Z1108⟩,⟨Z2155,Z5298,Z2155,Z2155⟩,⟨(R Z2906 u104 104),Z6227,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u44 Z585 44),Z3874,Z7342,(R u44 Z585 44)⟩,⟨Z1364,Z4891,Z1364,Z1364⟩,⟨Z2361,Z5460,Z2361,Z2361⟩,⟨(R u124 Z3108 124),(R Z6456 u98 98),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3268 63),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z787 79),Z4238,(R (R Z7553 u24 24) u88 88),(R u79 Z787 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5055 u76 76),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2572 113),Z5825,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3496,(R (R Z7068 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z1005,Z4542,Z1005,Z1005⟩,⟨(R Z2027 u104 104),Z5193,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2777 u38 38),Z6110,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3729,(R (R Z7212 u24 24) u88 88),(R u1 Z426 1)⟩,⟨(R Z1154 u24 24),Z4769,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2197 44),Z5323,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2946 113),Z6304,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z660 79),Z3978,(R (R (R Z7401 u24 24) u88 88) u98 98),(R u79 Z660 79)⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z4920 u76 76),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u102 Z2388 102),Z5502,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3151 127),(R (R Z6508 u94 94) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3319,(R Z6846 u98 98),(R u1 Z91 1)⟩,⟨Z877,Z4310,(R Z7584 u94 94),Z877⟩,⟨Z1808,Z5080,Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z5853,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z290,Z3540,Z7099,Z290⟩,⟨Z1031,Z4660,Z1031,Z1031⟩,⟨Z2110,Z5219,Z2110,Z2110⟩,⟨Z2801,Z6148,Z2801,Z2801⟩⟩,⟨⟨(R Z482 u26 26),Z3767,(R Z7251 u98 98),(R Z482 u26 26)⟩,⟨(R u90 Z1264 90),Z4795,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2255 44),Z5370,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z2992 124),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z697,(R Z4058 u76 76),(R Z7442 u94 94),Z697⟩,⟨Z1470,(R Z4941 u76 76),Z1470,Z1470⟩,⟨Z2454,Z5635,Z2454,Z2454⟩,⟨Z3196,(R Z6568 u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z152,Z3378,(R (R Z6932 u24 24) u88 88),Z152⟩,⟨Z926,Z4359,(R Z7697 u94 94),Z926⟩,⟨(R u102 Z1901 102),Z5115,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u124 Z2682 124),(R (R Z5974 u24 24) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨(R u79 Z331 79),Z3615,(R Z7131 u98 98),(R u79 Z331 79)⟩,⟨Z1072,Z4706,Z1072,Z1072⟩,⟨(R u44 Z2138 44),Z5262,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z2850 127),(R Z6191 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3829,(R (R Z7307 u24 24) u88 88),(R u15 Z519 15)⟩,⟨(R u90 Z1329 90),Z4851,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2329,Z5411,Z2329,Z2329⟩,⟨(R u63 Z3035 63),(R (R Z6395 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4118 u76 76),(R (R Z7508 u24 24) u88 88),(R u15 Z730 15)⟩,⟨Z1514,(R Z4984 u76 76),Z1514,Z1514⟩,⟨(R u49 Z2520 49),Z5694,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R Z3226 u94 94),Z6713,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3254 127),Z6762,(R u65 Z25 65)⟩,⟨Z758,Z4186,(R (R (R Z7530 u24 24) u88 88) u98 98),Z758⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5038 u76 76),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2543 49),Z5742,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3456,Z6981,(R u65 Z226 65)⟩,⟨Z979,Z4502,(R Z7768 u98 98),Z979⟩,⟨Z1980,Z5173,Z1980,Z1980⟩,⟨(R u113 Z2738 113),Z6055,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3668,(R Z7191 u94 94),(R Z400 u88 88)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4750 u76 76),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2172,Z5303,Z2172,Z2172⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6240 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z622 15),Z3880,(R Z7349 u94 94),(R u15 Z622 15)⟩,⟨Z1375,Z4900,Z1375,Z1375⟩,⟨(R Z2373 u38 38),Z5484,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u124 (R Z3118 u108 108) 124),Z6470,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R u124 Z3291 124) 127),(R (R Z6804 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z794 79),Z4262,(R (R Z7561 u24 24) u88 88),(R u79 Z794 79)⟩,⟨(R Z1737 u38 38),Z5061,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,Z5834,Z2594,Z2594⟩⟩,⟨⟨Z275,Z3510,Z7079,Z275⟩,⟨Z1012,Z4628,Z1012,Z1012⟩,⟨Z2039,Z5201,Z2039,Z2039⟩,⟨Z2783,Z6120,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z440 65),Z3739,(R Z7227 u94 94),(R u65 Z440 65)⟩,⟨(R Z1176 u88 88),Z4776,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2209,Z5349,Z2209,Z2209⟩,⟨(R u113 Z2955 113),Z6344,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z679,Z3998,(R (R Z7408 u24 24) u88 88),Z679⟩,⟨(R u124 (R u90 Z1424 90) 124),(R Z4925 u76 76),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R u102 Z2392 102),Z5587,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3162 127),(R Z6536 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3324,(R (R Z6887 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R Z888 u26 26),Z4326,(R (R Z7645 u98 98) u104 104),(R Z888 u26 26)⟩,⟨(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),Z5084,(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108)⟩,⟨(R u113 Z2636 113),Z5859,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z294,Z3572,(R Z7111 u104 104),Z294⟩,⟨Z1048,Z4664,Z1048,Z1048⟩,⟨Z2116,Z5239,Z2116,Z2116⟩,⟨(R u63 Z2814 63),Z6164,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u90 Z491 90),Z3794,Z7257,(R u90 Z491 90)⟩,⟨(R u90 Z1271 90),Z4805,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2295,Z5394,Z2295,Z2295⟩,⟨(R u90 Z3001 90),(R (R Z6372 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z708,(R Z4070 u76 76),(R (R (R Z7491 u24 24) u88 88) u98 98),Z708⟩,⟨Z1493,(R Z4948 u76 76),Z1493,Z1493⟩,⟨(R (R Z2501 u104 104) u108 108),Z5647,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3200,Z6595,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3395,Z6940,(R Z165 u36 36)⟩,⟨Z951,Z4428,(R Z7704 u94 94),Z951⟩,⟨Z1911,Z5127,Z1911,Z1911⟩,⟨(R u124 (R u100 Z2687 100) 124),Z5984,(R u124 (R u100 Z2687 100) 124),(R u124 (R u100 Z2687 100) 124)⟩⟩,⟨⟨(R u79 Z341 79),Z3619,(R Z7145 u104 104),(R u79 Z341 79)⟩,⟨Z1081,Z4718,Z1081,Z1081⟩,⟨Z2142,Z5267,Z2142,Z2142⟩,⟨Z2860,(R Z6196 u98 98),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z551 79),Z3842,(R (R Z7312 u24 24) u88 88),(R u79 Z551 79)⟩,⟨(R (R u90 Z1336 90) u94 94),Z4855,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨Z2343,Z5436,Z2343,Z2343⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z6400 u24 24) u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4123,(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4991 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),Z5704,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3232 63),Z6719,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38345 ok38345)
