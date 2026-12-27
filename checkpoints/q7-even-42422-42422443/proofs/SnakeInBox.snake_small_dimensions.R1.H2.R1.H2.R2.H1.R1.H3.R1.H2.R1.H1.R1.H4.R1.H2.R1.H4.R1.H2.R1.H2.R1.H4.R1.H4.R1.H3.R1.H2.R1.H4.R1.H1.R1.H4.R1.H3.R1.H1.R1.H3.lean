import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s32077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 1098993770618060882) (lf 57349)) (node (lf 1826967) (lf 878304193596047406) (lf 1098999263142838328) (lf 1826967)) (node (lf 1026930679425286276) (lf 98966515908636) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960235) (lf 9298239994716249522262) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3162443) (lf 990868890009927692) (lf 5033517067)) (node (lf 33538124849165) (lf 981894680869027912) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583948817) (lf 900825483422728236) (lf 7583948817) (lf 7583948817)) (node (lf 16846315731) (lf 846758098034458644) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 3309941) (lf 8707745989688981749780) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 819734300642869264) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2040033) (lf 119858847760436) (lf 2040033) (lf 2040033)) (node (lf 17249018101) (lf 122609103093798) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361555) (lf 963877532842246168) (lf 97860293378086) (lf 10537361555)) (node (lf 33539064438813) (lf 7084360455804573614104) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821409) (lf 8855446067257749012544) (lf 17248821409) (lf 17248821409)) (node (lf 2105535) (lf 882810542942093372) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335431) (lf 3244331) (lf 1099008064269221996) (lf 1335431)) (node (lf 10805813393) (lf 1080962877555081268) (lf 9003074065242245660740) (lf 10805813393)) (node (lf 8486466157489772093634) (lf 8265006121918684200988) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788191944845590572) (lf 122609640030271) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652990688889487364) (lf 3342675) (lf 8707809035685718540300) (lf 9887652990688889487364)) (node (lf 1433745) (lf 16107462768) (lf 1433745) (lf 1433745)) (node (lf 102158438020456222074355730) (lf 16643981356) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250566708) (lf 1062930883168428052) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 99516339626131) (lf 3539325) (lf 107756703236132) (lf 99516339626131)) (node (lf 65424633258023) (lf 7084387473004291375120) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 8265042165009354391606) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 882798991828877354) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 864780749122306076) (lf 990885382684344362) (lf 33537050976269)) (node (lf 103916399665309) (lf 8264979098121896673304) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925351) (lf 8043744296414825070664) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 1098981670956818492) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1220741) (lf 3424565) (lf 891789696731217932) (lf 1220741)) (node (lf 29140078338053) (lf 1116992774085738550) (lf 29140078338053) (lf 29140078338053)) (node (lf 12175328519692063694914) (lf 8043708243428550230044) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194347) (lf 860290892316508172) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3408225) (lf 1098959680723795988) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 1135024766928781398) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2007261) (lf 8265042160611307880494) (lf 2007261) (lf 2007261)) (node (lf 16443547829) (lf 122608700391460) (lf 16443547829) (lf 16443547829))) (node (node (lf 3691192343) (lf 864780748316999696) (lf 990889780730806308) (lf 3691192343)) (node (lf 66524816023605) (lf 136349106503696) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605853) (lf 105565599039546) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 1004410480989077554) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386137229) (lf 1134996726765027356) (lf 846774590507515954) (lf 103914386137229)) (node (lf 516151) (lf 123155503644696) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 138552290541646) (lf 7315693637) (lf 7315693637)) (node (lf 9482761497348356702400) (lf 1062957277017636932) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1253511) (lf 3473729) (lf 6936741460621285212172) (lf 1253511)) (node (lf 32438747488267) (lf 1135009371618508858) (lf 32438747488267) (lf 32438747488267)) (node (lf 5302181903) (lf 1008905279020367916) (lf 5302181903) (lf 5302181903)) (node (lf 140753663541484) (lf 122604942589964) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10805715085) (lf 3342697) (lf 891794094777892884) (lf 10805715085)) (node (lf 33538661834789) (lf 1135043456478969976) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134471) (lf 8855256909476329340980) (lf 14430134471) (lf 14430134471)) (node (lf 16577781943) (lf 129757338239012) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261025489527685140) (lf 878287699444989976) (lf 891820483057057828) (lf 1261025489527685140)) (node (lf 138001394393259) (lf 9150287705672744402968) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 109964048269376) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 107758515421240) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 188431) (lf 113260637044780) (lf 990895278289027128) (lf 188431)) (node (lf 1597507) (lf 810733698323677212) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 8043744299713359953998) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 1004418179181199434) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 548869) (lf 3522847) (lf 120953259155548) (lf 548869)) (node (lf 1318945) (lf 1008913530592428078) (lf 8117450201319434911804) (lf 1318945)) (node (lf 47834057990151) (lf 8264961085922410414108) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 9150666044325327929434) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3293515) (lf 7231970430594467725324) (lf 11476770955)) (node (lf 11068532865973856059428) (lf 1080973874818842696) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7584096273) (lf 1116998268757737516) (lf 7584096273) (lf 7584096273)) (node (lf 2007157) (lf 882786897200971796) (lf 2007157) (lf 2007157))) (node (node (lf 29138736029715) (lf 3408249) (lf 9002920916466635718676) (lf 29138736029715)) (node (lf 134702859460787) (lf 1116971880478507024) (lf 134702859460787) (lf 134702859460787)) (node (lf 2039961) (lf 138550545711156) (lf 2039961) (lf 2039961)) (node (lf 8389615707) (lf 122610311200806) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 1116999920173121560) (lf 107756703383590) (lf 12550627475)) (node (lf 35738221977629) (lf 8855247886883911794712) (lf 35738221977629) (lf 35738221977629)) (node (lf 942181) (lf 9298239982621621616704) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 909830485197799484) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597579) (lf 3359023) (lf 6272559594774731063308) (lf 1597579)) (node (lf 15100813465) (lf 837769597188259894) (lf 9003074078436385194076) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 8043681221830785957916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399416036) (lf 134153237332063) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 702640716170477700) (lf 3539287) (lf 765693303332306964) (lf 702640716170477700)) (node (lf 16174669969) (lf 16912769148) (lf 16174669969) (lf 16174669969)) (node (lf 14698569875) (lf 1135026961187029036) (lf 14698569875) (lf 14698569875)) (node (lf 16980549875) (lf 1099000914557960212) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339658901) (lf 3441023) (lf 93462246801444) (lf 99516339658901)) (node (lf 135801968418967) (lf 9150449830861283524624) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139083) (lf 113261912113206) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084829) (lf 1004423674591936554) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85835946946058649289785356) (lf 927831143905607708) (lf 7231970447087142141994) (lf 85835946946058649289785356)) (node (lf 139101174472885) (lf 8043645190834743672856) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990891) (lf 8855419050058031251528) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 909834889686761540) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1105927) (lf 3522871) (lf 1062926485121433612) (lf 1105927)) (node (lf 10773348923200854310916) (lf 900822190994817082) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 9298167905236374257692) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 882782499154460684) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 3539297) (lf 7231889370199221420052) (lf 13892722831)) (node (lf 133602945179827) (lf 1117012567442522202) (lf 133602945179827) (lf 133602945179827)) (node (lf 2007189) (lf 123156980039726) (lf 2007189) (lf 2007189)) (node (lf 8121147495) (lf 122609103093796) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 10939924496) (lf 103358120001572) (lf 5838921751)) (node (lf 11511308765289750364184) (lf 8855364976076177129488) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12839492374438441861148) (lf 9298023806540972556346) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 990896933328093234) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6936696433977169445004) (lf 98960543219756) (lf 846774593460338738) (lf 6936696433977169445004)) (node (lf 1564855) (lf 8265069170114444247064) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 136353804124246) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 1098986069003329604) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1646725) (lf 3178821) (lf 765688909446594572) (lf 1646725)) (node (lf 129205167055019) (lf 927847087293972544) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 864791188308672556) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 1098955282677751820) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 3260781) (lf 1062930883168108564) (lf 5570207763)) (node (lf 64324987412517) (lf 6641512492847125954576) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650839) (lf 7379562419573154644020) (lf 16577650839) (lf 16577650839)) (node (lf 66528440393833) (lf 105014769303590) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1261038684137005076) (lf 878300893584719896) (lf 1098986069003108388) (lf 1261038684137005076)) (node (lf 9224227824150620029098) (lf 837753097467297816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 9298059838636526469184) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 122609103093816) (lf 1056879) (lf 1056879))) (node (node (lf 86441664369572614215221262) (lf 119857706909740) (lf 891820483057057848) (lf 86441664369572614215221262)) (node (lf 680003) (lf 10469343260) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 8855419053356566134862) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 122609103339594) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 1098999263142862940) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 878304193998700596) (lf 945859282820808764) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 7379535384781250838556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 9298276037806919712880) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3260753) (lf 846753702739410956) (lf 11476885643)) (node (lf 61026049810471) (lf 13826023502) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716473472877395984) (lf 1008916274136809516) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 68727597867061) (lf 945860935041040404) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182728842672787832836) (lf 3506553) (lf 8707854076080038838292) (lf 10182728842672787832836)) (node (lf 134153036538034) (lf 6715425569931664982032) (lf 134153036538034) (lf 134153036538034)) (node (lf 1117015867253129368) (lf 9150422830154240180278) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8255135803) (lf 129757338239014) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 107212853051420) (lf 1062964968028782630) (lf 14698373275)) (node (lf 68723839311901) (lf 100065759117336) (lf 68723839311901) (lf 68723839311901)) (node (lf 876611) (lf 123158724870216) (lf 876611) (lf 876611)) (node (lf 1958111) (lf 1004418178241675324) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3506479) (lf 8707529812508821061644) (lf 1089541)) (node (lf 8265006124671490523280) (lf 13087719478) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7047028807) (lf 113260167282716) (lf 7047028807) (lf 7047028807)) (node (lf 138554371817700) (lf 122604942032908) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 85771370446980) (lf 3178845) (lf 882786895388770324) (lf 85771370446980)) (node (lf 16174817425) (lf 1008919579315667022) (lf 16174817425) (lf 16174817425)) (node (lf 1728709) (lf 1117024657037197356) (lf 1728709) (lf 1728709)) (node (lf 16980582645) (lf 122606955348004) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147957909) (lf 878285499884830736) (lf 945849385739436068) (lf 12147957909)) (node (lf 135252682399894) (lf 7896107262643771342864) (lf 135252682399894) (lf 135252682399894)) (node (lf 9224371956933029675210) (lf 136351656640566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 1062972119015325738) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386186389) (lf 981874339434151964) (lf 7305793452179133595690) (lf 103914386186389)) (node (lf 1135012671898730676) (lf 9298023787849274884120) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1990819) (lf 9298167929425630068808) (lf 1990819) (lf 1990819)) (node (lf 17249050849) (lf 945863680263340100) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764917767) (lf 3440955) (lf 882782497342275596) (lf 4764917767)) (node (lf 56628540203047) (lf 963872585778118714) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 819750793317302316) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 909804096918732812) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 3260771) (lf 9002776801278559600660) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 1080987068958376032) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269451923604) (lf 8855446057362144362542) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986667575) (lf 120959097602084) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 981891930814890000) (lf 120952453529636) (lf 14429642899)) (node (lf 67623924949035) (lf 9298239956233342550032) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 123157785346106) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 122607492726834) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414155484147122316) (lf 107214597963820) (lf 9002902918560800620594) (lf 8117414155484147122316)) (node (lf 11806208975238779568160) (lf 8265123213309972791320) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 134156258156740) (lf 136354072559706) (lf 134156258156740) (lf 134156258156740)) (node (lf 3350935) (lf 1004418178912763974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646745) (lf 3293509) (lf 6936777489418304241676) (lf 1646745)) (node (lf 1053944578863022218) (lf 1080971125838446656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998050958) (lf 1008906378532012076) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332403) (lf 105013292875796) (lf 8255332403) (lf 8255332403))) (node (node (lf 10134659219) (lf 3457393) (lf 7453331363877431509012) (lf 10134659219)) (node (lf 64325524332597) (lf 8264825971336519286800) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761481) (lf 9150449850652492824628) (lf 1761481) (lf 1761481)) (node (lf 70926621024313) (lf 12818251814) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1253525) (lf 878304192119652376) (lf 1062964968028782628) (lf 1253525)) (node (lf 1548349) (lf 1008889885857513496) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 123158187999296) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 122610311200824) (lf 1007711) (lf 1007711))) (node (node (lf 1564833) (lf 131952334995500) (lf 1062957271447273528) (lf 1564833)) (node (lf 1728707) (lf 1116978477548273692) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004680) (lf 9298167932724164952142) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473689) (lf 990907379560972370) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 129757338239080) (lf 1335429)) (node (lf 4362346513) (lf 963877534721294388) (lf 9003074060844199149628) (lf 4362346513)) (node (lf 113812943986823) (lf 9297996768450533867548) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930605) (lf 14965792806) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 24740152582155) (lf 3195219) (lf 882782499758440460) (lf 24740152582155)) (node (lf 16040452267) (lf 15033172003) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668972421186) (lf 14362001452) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 112434676557187077582389300) (lf 105013293416468) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182836931263069331460) (lf 3375485) (lf 9003074038853966594068) (lf 10182836931263069331460)) (node (lf 134153036538004) (lf 7896017190651223769104) (lf 134153036538004) (lf 134153036538004)) (node (lf 51133398278171) (lf 8265006136212335362102) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980598971) (lf 860285396771553322) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025429) (lf 819744752848519196) (lf 9002812842170206535722) (lf 33537051025429)) (node (lf 68723570745373) (lf 8855256894083166552088) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 7896134315027861192776) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 122608163815484) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 801717702841630732) (lf 2483200005)) (node (lf 352291) (lf 981891933365026870) (lf 352291) (lf 352291)) (node (lf 1646791) (lf 131951865233436) (lf 1646791) (lf 1646791)) (node (lf 7584210991) (lf 1004396184787566604) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 3293533) (lf 1062930883167944724) (lf 5301739535)) (node (lf 32439284424723) (lf 1135020368882270286) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443400389) (lf 8855256906177794457646) (lf 16443400389) (lf 16443400389)) (node (lf 16712114357) (lf 14965735460) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147925125) (lf 107212047745040) (lf 1098971775351734308) (lf 12147925125)) (node (lf 35737953558553) (lf 117657408552976) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 8265123229802647207990) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 860290894866645042) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638229) (lf 1080953531236483100) (lf 8707755008982864412714) (lf 103914654638229)) (node (lf 1135012671898681500) (lf 9150485864056349065240) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7852597349) (lf 119860592590926) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 1004423676336767044) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1630343) (lf 3350935) (lf 76972793577484) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 1008913531397734458) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 837768490630152236) (lf 1695823) (lf 1695823)) (node (lf 8657969261) (lf 1004418175020449804) (lf 8657969261) (lf 8657969261))) (node (node (lf 9731956877) (lf 3211625) (lf 8707664924895688933396) (lf 9731956877)) (node (lf 33538930286643) (lf 1117024659922944112) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104422856248672326) (lf 7084369478396991160372) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130743) (lf 6980100132) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 1080971122617221136) (lf 882808885621522468) (lf 7896026202252887867526)) (node (lf 103916399648939) (lf 85772107743256) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766813) (lf 8265069188806141919290) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 1099000916571226162) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270351) (lf 109962102112300) (lf 9003074055346641010738) (lf 270351)) (node (lf 11806492703664705568800) (lf 9298167903037351002136) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 138553498501216) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 122608834904134) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2885787659) (lf 3227975) (lf 9002812825677532119052) (lf 2885787659)) (node (lf 59926403964965) (lf 13423108168) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583948873) (lf 12482723884) (lf 7583948873) (lf 7583948873)) (node (lf 16443662547) (lf 860285395295158292) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 3178869) (lf 8707709960891962720276) (lf 12013723795)) (node (lf 33538661720085) (lf 85771570872336) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950551) (lf 8265042163909842763828) (lf 16711950551) (lf 16711950551)) (node (lf 13872496543863466164280) (lf 107764957872166) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107144219) (lf 900827138058944536) (lf 134148204068900) (lf 6107144219)) (node (lf 68723839311931) (lf 95667712540696) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838173) (lf 9150512907644345892928) (lf 8657838173) (lf 8657838173)) (node (lf 2105595) (lf 129755190755384) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 138549404860460) (lf 1062958370958917688) (lf 1564827)) (node (lf 11953940559313576148996) (lf 8855220867485170778140) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742795) (lf 9150566962934502342742) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 115455701016658) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90117) (lf 3440927) (lf 1098993765584724050) (lf 90117)) (node (lf 1564815) (lf 11678277678) (lf 129749620686904) (lf 1564815)) (node (lf 1630279) (lf 7084369465202851627036) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 8855446081551400173658) (lf 16846266603) (lf 16846266603))) (node (node (lf 80396297311661228071944203) (lf 3195211) (lf 76972793724940) (lf 80396297311661228071944203)) (node (lf 59927477723173) (lf 1008916278633300040) (lf 59927477723173) (lf 59927477723173)) (node (lf 7584096329) (lf 12885426220) (lf 7584096329) (lf 7584096329)) (node (lf 16846315699) (lf 860290892853379092) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 3342709) (lf 9002893894868871446548) (lf 7748434236364146507923)) (node (lf 93091568007182266614972436) (lf 864770297587662864) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1843353) (lf 123157382692916) (lf 1843353) (lf 1843353)) (node (lf 140754200477940) (lf 115461539381286) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10537361547) (lf 981891931351760920) (lf 1062947375842476070) (lf 10537361547)) (node (lf 68723570860077) (lf 7379508360984463310872) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564941984) (lf 9150593972437638709312) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 882808887433527356) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597575) (lf 3375405) (lf 1099008059235991647) (lf 1597575)) (node (lf 12953329821) (lf 1080971125033140276) (lf 9003074066341757288518) (lf 12953329821)) (node (lf 7896134315035445444742) (lf 9150449837458353291292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314358828) (lf 122610311200831) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887652997285959254020) (lf 3359063) (lf 8707854071681992327180) (lf 9887652997285959254020)) (node (lf 1974447) (lf 16107724912) (lf 1974447) (lf 1974447)) (node (lf 14698602707) (lf 16912449580) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028083) (lf 1062972117538930708) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312403) (lf 3359103) (lf 108856349081636) (lf 10537312403)) (node (lf 65424633159703) (lf 9297996761853464100880) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 8855337975369133785142) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 1004410480452206634) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 900809546141335580) (lf 93465468141610) (lf 51129237020685)) (node (lf 139100906021045) (lf 7379562404179991855128) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990887) (lf 8265105225299742343240) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 891820491177246788) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1613957) (lf 3359031) (lf 945832893064970252) (lf 1613957)) (node (lf 55528894341157) (lf 1135007172595253302) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175256455500754599946) (lf 8043744272225569259548) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194343) (lf 846753702135431180) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3440993) (lf 6567806583544469602324) (lf 9731956875)) (node (lf 92487031319406406267060242) (lf 1008926174237950042) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1810581) (lf 9298059828740921819182) (lf 1810581) (lf 1810581)) (node (lf 9298276040563618513076) (lf 108864469516324) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838675991) (lf 878307490117713936) (lf 97863514603556) (lf 5838675991)) (node (lf 66524279119897) (lf 138548129792016) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057693) (lf 7600923351756606799930) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245757) (lf 1004413779524010034) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506572181645) (lf 1135014318951071772) (lf 97863514652722) (lf 121506572181645)) (node (lf 516143) (lf 131951596797976) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 119861129461846) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 1062957271447494724) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646727) (lf 3506497) (lf 7231889365801174908940) (lf 1646727)) (node (lf 58827831894059) (lf 900825489529700416) (lf 58827831894059) (lf 58827831894059)) (node (lf 61028197556295) (lf 1080962874132037676) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 1062954524816015372) (lf 1990771) (lf 1990771))) (node (node (lf 1319057) (lf 3178861) (lf 909808493555810324) (lf 1319057)) (node (lf 33538661834773) (lf 1135043458626453624) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134423) (lf 9150404814656219037748) (lf 14430134423) (lf 14430134423)) (node (lf 16577650871) (lf 134153237332004) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345598996) (lf 89620398571544) (lf 909834881834975268) (lf 10330428900450345598996)) (node (lf 102816351084699) (lf 9297861658262689251352) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 8265042170506912530496) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872510601273245884) (lf 122608700391480) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 778263) (lf 113262784528428) (lf 103361072824376) (lf 778263)) (node (lf 565315) (lf 819740897712635932) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 8265105228598277226574) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 1004423676739420234) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155655) (lf 3178789) (lf 122610311299164) (lf 155655)) (node (lf 2214830105) (lf 1080959575597105187) (lf 882808888037507132) (lf 2214830105)) (node (lf 56630687883271) (lf 8855256896282189807644) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943787) (lf 9298239996915272777818) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3178833) (lf 7305757406889440149516) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 1135017068199903304) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1513271053890732104) (lf 1135012667535654956) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 68727597867123) (lf 1004410478975811604) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 29139004497941) (lf 3424633) (lf 8117513229723985657876) (lf 29139004497941)) (node (lf 134702322573461) (lf 95667175669776) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711950537) (lf 8855401024664405458996) (lf 16711950537) (lf 16711950537)) (node (lf 8389615675) (lf 12818645030) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 1134996726496591896) (lf 108856349229094) (lf 14698111123)) (node (lf 68723839311925) (lf 9150395792063801491480) (lf 68723839311925) (lf 68723839311925)) (node (lf 876647) (lf 113263120072776) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 1004413780195098684) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335443) (lf 3408175) (lf 666609714423037964) (lf 1335443)) (node (lf 12953329809) (lf 864791194952532022) (lf 1099008059235991656) (lf 12953329809)) (node (lf 1646665) (lf 8265042150715703230492) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416036) (lf 860268902083624972) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 702640716170477700) (lf 3440987) (lf 801722100888141844) (lf 702640716170477700)) (node (lf 1581201) (lf 16913031292) (lf 1581201) (lf 1581201)) (node (lf 120410953375891) (lf 1080987063388209196) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576181) (lf 12818104356) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537345173) (lf 3506559) (lf 846770192460890148) (lf 10537345173)) (node (lf 104465887019158) (lf 9298023783451228373008) (lf 104465887019158) (lf 104465887019158)) (node (lf 121510733373595) (lf 117659958689846) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558109) (lf 105014769811498) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85837127663781805736280084) (lf 927848736091652124) (lf 8117414162626811232298) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 8265006119719660945432) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925315) (lf 9298140907827865796680) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 909834883244310596) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617368583) (lf 3277113) (lf 1098955282677268492) (lf 2617368583)) (node (lf 10773348927598900822020) (lf 12483584058) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314800843) (lf 9150666010240467468316) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 1004410478438940684) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 3162467) (lf 7453250299084138692628) (lf 13892706443)) (node (lf 102816485367955) (lf 1135026963804553306) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443482309) (lf 131953073193006) (lf 16443482309) (lf 16443482309)) (node (lf 8121147479) (lf 115461539381284) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282175639) (lf 13087408144) (lf 107756703383588) (lf 12282175639)) (node (lf 1531963) (lf 8265105194513416765456) (lf 1531963) (lf 1531963)) (node (lf 1567320846287716380) (lf 109963645616186) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224719037) (lf 1004423675128807474) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117288054694580748428) (lf 107214463729708) (lf 9002857882564526833714) (lf 8117288054694580748428)) (node (lf 1564847) (lf 9150512885654113337368) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 138552827412566) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 1099000917779185732) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1253521) (lf 3195205) (lf 8707628891700623392780) (lf 1253521)) (node (lf 837765199679471754) (lf 927848738507571264) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717199) (lf 900819985864507436) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986896979) (lf 1099000914021089292) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422740499) (lf 3309933) (lf 1098959680723943444) (lf 3422740499)) (node (lf 64324987412501) (lf 6715299469142098378768) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 105565196386356) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440295481) (lf 122606955348006) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268893333) (lf 819744752580083736) (lf 108858631045156) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 864774695634173976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 113262583201856) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 115461539381304) (lf 1056863) (lf 1056863))) (node (node (lf 1319067) (lf 119859854393388) (lf 909834881834975288) (lf 1319067)) (node (lf 1614019) (lf 927827290380140572) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820872) (lf 9150566958536455831630) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375385) (lf 1062972121162809418) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1099000919389798492) (lf 1106053)) (node (lf 2214797329) (lf 878307492533633076) (lf 8707854098070271393852) (lf 2214797329)) (node (lf 98531217821732469624815622) (lf 102265050841116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 122604942254092) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624369291) (lf 3293521) (lf 8707709956493916209164) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 14362632278) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 1117002666804314156) (lf 1728595) (lf 1728595)) (node (lf 66528306044981) (lf 1004418175557320724) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10182836931263069331474) (lf 3539321) (lf 9003001981259928535060) (lf 10182836931263069331474)) (node (lf 1098981675319574676) (lf 7084360451406527102992) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1794139) (lf 7379562420672666271798) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 134153237332006) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 878297595318222876) (lf 1099008059235991590) (lf 8043618171440365453450)) (node (lf 33538661785629) (lf 7600878297068635340824) (lf 33538661785629) (lf 33538661785629)) (node (lf 876579) (lf 131954818023496) (lf 876579) (lf 876579)) (node (lf 1958079) (lf 1004423675799896124) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409392645) (lf 3162419) (lf 9002677717688710758412) (lf 1409392645)) (node (lf 1335331) (lf 927848737836482614) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 117658213859356) (lf 7047028805) (lf 7047028805)) (node (lf 138554573168868) (lf 105012756004876) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 85771571798148) (lf 3195229) (lf 909808493555646484) (lf 85771571798148)) (node (lf 131954281660560) (lf 1080977171206242382) (lf 131954281660560) (lf 131954281660560)) (node (lf 2007251) (lf 7084369475098456277038) (lf 2007251) (lf 2007251)) (node (lf 139104933028021) (lf 105015306240036) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626117) (lf 734172510832263184) (lf 990885382684229668) (lf 99516339626117)) (node (lf 35737953558581) (lf 8265042144118633463824) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 8265069186607118663734) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 1098983323848310826) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386186381) (lf 981891931620196380) (lf 882798992432857130) (lf 103914386186381)) (node (lf 9298023808194401697948) (lf 109961363914776) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8929278100447367282850) (lf 9150666034429723279432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 1004418178778546244) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 891789696731234316) (lf 4765048839)) (node (lf 10847144912193109418018) (lf 963877535123947578) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1053955576127045770) (lf 864786790262095916) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211053) (lf 1004413776973873164) (lf 7584211053) (lf 7584211053))) (node (node (lf 1187857) (lf 3309923) (lf 801722101290909716) (lf 1187857)) (node (lf 8929061900174174208146) (lf 1117015865977405536) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761367) (lf 9150666020136072118318) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 120952655151140) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 1008895936393117712) (lf 6979780644) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 6715317487938654404632) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890977949) (lf 131953878499386) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527037) (lf 1062954527366152242) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414157133615890572) (lf 102265520603180) (lf 9002920932959310135346) (lf 8117414157133615890572)) (node (lf 11806492703664705601592) (lf 9150566928849641881624) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 138553095848026) (lf 1892455) (lf 1892455)) (node (lf 3457291) (lf 990900776048754758) (lf 3457291) (lf 3457291)))) (node (node (node (lf 900803498022584452) (lf 3342661) (lf 7231925394598193938444) (lf 900803498022584452)) (node (lf 8633913991695749628042) (lf 1116998271643877440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998018190) (lf 1116992771199516716) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 122605478920212) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 3482023) (lf 7748479269057321205780) (lf 10403094675)) (node (lf 31339638464533) (lf 9150269686876188377104) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040023) (lf 9298023803242437673012) (lf 2040023) (lf 2040023)) (node (lf 13872528070710259515496) (lf 14965735462) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1319065) (lf 864780748853870616) (lf 120953259130916) (lf 1319065)) (node (lf 35738222026805) (lf 1080947480969183256) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827031) (lf 131954281152576) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 12818645048) (lf 974943) (lf 974943))) (node (node (lf 1826977) (lf 131954482479148) (lf 1098986069003108408) (lf 1826977)) (node (lf 1613893) (lf 1134992876326191132) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044872) (lf 9298276019115222040654) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490073) (lf 990907373118521426) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 134153237332072) (lf 1597573)) (node (lf 6509830161) (lf 981891933230809140) (lf 8707755023276515573828) (lf 6509830161)) (node (lf 127008023109831) (lf 7379562406379015110684) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314408036) (lf 122608700391487) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 24740152582149) (lf 3227987) (lf 8707745985290935238668) (lf 24740152582149)) (node (lf 131403384971407) (lf 15033720928) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470404365078690807826) (lf 14630469676) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681396) (lf 81370840555540) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 86321931657363) (lf 3391869) (lf 93461307244580) (lf 86321931657363)) (node (lf 1499191) (lf 7084369458605781860368) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 8855301946572114755638) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 105014769418282) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237069845) (lf 878301993364799516) (lf 846770192461004842) (lf 51129237069845)) (node (lf 106115557187765) (lf 9150404799263056248856) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990885) (lf 8043708267617806041160) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 1062954528037240892) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630683653) (lf 3309875) (lf 76969572335628) (lf 4630683653)) (node (lf 417827) (lf 1008913531129298998) (lf 417827) (lf 417827)) (node (lf 1646789) (lf 136349911810076) (lf 1646789) (lf 1646789)) (node (lf 7449960527) (lf 860285394758287372) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301723147) (lf 3342685) (lf 1098959680723779604) (lf 5301723147)) (node (lf 92484965266054652776169490) (lf 981902379597906006) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14161584277) (lf 8855274920576303972398) (lf 14161584277) (lf 14161584277)) (node (lf 16980549861) (lf 105015977410596) (lf 16980549861) (lf 16980549861))) (node (node (lf 6641530511650192507012) (lf 810737552788455440) (lf 97860293378084) (lf 6641530511650192507012)) (node (lf 66524816023607) (lf 119856431841296) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 9150593966940080570422) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 1004406082942500914) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914654638221) (lf 1080971123422527516) (lf 8707854088174666743850) (lf 103914654638221)) (node (lf 1564735) (lf 113259898847256) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 123159127523406) (lf 7047258181) (lf 7047258181)) (node (lf 17248952545) (lf 107764958167108) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 1062926485121449996) (lf 13355835527)) (node (lf 1400875) (lf 1080966176089964602) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 864790088797028396) (lf 5302214727) (lf 5302214727)) (node (lf 13577380161132323242088) (lf 1004423672578670604) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187983) (lf 3228009) (lf 9002812830075578630164) (lf 1187983)) (node (lf 31339638579237) (lf 1117024662070427760) (lf 31339638579237) (lf 31339638579237)) (node (lf 12617996332616565440534) (lf 7379517383576880857140) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880279) (lf 14966128676) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 1134996725959720976) (lf 103361072824356) (lf 1253401)) (node (lf 103916399648923) (lf 8043483061248158040088) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386013) (lf 8043744288718243676218) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131196) (lf 105015977410616) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778273) (lf 109964249595948) (lf 882808885621522488) (lf 778273)) (node (lf 12953559201) (lf 9150666008041444212760) (lf 12953559201) (lf 12953559201)) (node (lf 7047274535) (lf 136355548954736) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 1062958370959122502) (lf 3326221) (lf 3326221)))) (node (node (node (lf 5033271307) (lf 3260743) (lf 846753699786588172) (lf 5033271307)) (node (lf 33538124898317) (lf 13423370312) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302198289) (lf 927843783054671916) (lf 5302198289) (lf 5302198289)) (node (lf 16443662515) (lf 1004400583371014164) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 3195253) (lf 9002857866071852417044) (lf 14161207443)) (node (lf 64325524299813) (lf 9297861653864642740240) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101255833) (lf 9298059832039456702516) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259417144) (lf 122608700391462) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959644179) (lf 10939990040) (lf 1099008059235991588) (lf 3959644179)) (node (lf 33539064504365) (lf 8264925054926368129048) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321697) (lf 9298086860234290741312) (lf 6510321697) (lf 6510321697)) (node (lf 2105591) (lf 134153237332024) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 138551552344108) (lf 111057654333496) (lf 1826971)) (node (lf 1459221259480481796) (lf 6862999529118679597084) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 9298140915524447191126) (lf 7315742763) (lf 7315742763)) (node (lf 3490077) (lf 122609640210514) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 1099000918718709842) (lf 155653)) (node (lf 1826959) (lf 13087653934) (lf 134148204068920) (lf 1826959)) (node (lf 47834058006599) (lf 7379517370382741323804) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726091) (lf 9150593986731289870426) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3244363) (lf 1062926485121597452) (lf 9597722763)) (node (lf 59926403915789) (lf 1008916280780783688) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510157841) (lf 927847081589604396) (lf 6510157841) (lf 6510157841)) (node (lf 16309182643) (lf 1004406080929234964) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 3252619) (lf 9002902902068126203924) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 900799095143497744) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2040009) (lf 131953475846196) (lf 2040009) (lf 2040009)) (node (lf 2056315) (lf 122609640030246) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 1080971123154092056) (lf 1098976173398310950) (lf 12550643867)) (node (lf 68723570860061) (lf 98966247473176) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 9298167925027583557696) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 891816086688284732) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1204363) (lf 3391789) (lf 1099008066416705644) (lf 1204363)) (node (lf 15100813469) (lf 1135006073083625524) (lf 8707854110164899299410) (lf 15100813469)) (node (lf 8486430125394151096454) (lf 9298023790048298139676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091627) (lf 14966128703) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321394720907) (lf 3424599) (lf 1062926485121990668) (lf 86321394720907)) (node (lf 12953444497) (lf 16644333688) (lf 12953444497) (lf 12953444497)) (node (lf 14430134419) (lf 1117010363385823276) (lf 14430134419) (lf 14430134419)) (node (lf 16712114419) (lf 1098983322371915796) (lf 16712114419) (lf 16712114419))) (node (node (lf 12147925139) (lf 3383707) (lf 129749620146212) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 105562780467216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825607806998102042) (lf 9150485880549023481910) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298289549712696230074) (lf 1004413778987139114) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 10940022812) (lf 1062942977796014122) (lf 51131384569877)) (node (lf 139100906021021) (lf 105563317338136) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 8855401035659521736776) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 891820484734795844) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 990868890009763852) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 1135014320695902262) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175328513094792527882) (lf 8265123215508996046876) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194319) (lf 1004406080392364044) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3490145) (lf 765693304271880212) (lf 9731956871)) (node (lf 102816619602099) (lf 1008926176385433690) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007237) (lf 113261375242286) (lf 2007237) (lf 2007237)) (node (lf 2023543) (lf 108858027065380) (lf 2023543) (lf 2023543))) (node (node (lf 5838659603) (lf 900809545336029200) (lf 1062947375842476068) (lf 5838659603)) (node (lf 66524816023577) (lf 7896134284241535614992) (lf 66524816023577) (lf 66524816023577)) (node (lf 1567320846489067610) (lf 8043645209526441345082) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067180253) (lf 945860937054306354) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730837) (lf 107214061027372) (lf 1062947375842525234) (lf 121508719730837)) (node (lf 1581247) (lf 136349643374616) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 123159664394326) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 1062972120760156228) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1187973) (lf 3522881) (lf 7305676342096147333132) (lf 1187973)) (node (lf 90068884478223274941366282) (lf 12886237248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43435743043599) (lf 1135006070465789996) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255348851) (lf 1062972117002059788) (lf 8255348851) (lf 8255348851))) (node (node (lf 1204243) (lf 3195245) (lf 990873288056438804) (lf 1204243)) (node (lf 64325524299827) (lf 5756068777307456864272) (lf 64325524299827) (lf 64325524299827)) (node (lf 16577650887) (lf 7084387492795500675124) (lf 16577650887) (lf 16577650887)) (node (lf 9150697582724241866934) (lf 134148203995172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1261038683667218452) (lf 107212584615960) (lf 107759119400996) (lf 1261038683667218452)) (node (lf 138001260109995) (lf 810731499300421656) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826911) (lf 8855337980866691924032) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 108858027065400) (lf 1056891) (lf 1056891))) (node (node (lf 516111) (lf 117658683621420) (lf 1062952873400696888) (lf 516111)) (node (lf 581699) (lf 837755296490553372) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 9298122896727891165262) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 111063493050442) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286727) (lf 3195173) (lf 1062972122370768988) (lf 286727)) (node (lf 2214830097) (lf 1080959575597277230) (lf 8117477222917199183932) (lf 2214830097)) (node (lf 98531217821735768226848834) (lf 9150404801462079504412) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846250187) (lf 9150666047623862812768) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 3211601) (lf 7453331359479384997900) (lf 11476787339)) (node (lf 1433647) (lf 1135017070347386952) (lf 1433647) (lf 1433647)) (node (lf 1513262256589701136) (lf 13422362668) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 66528306159669) (lf 1004411578487455764) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 29138736029701) (lf 3449251) (lf 8707809040083765051412) (lf 29138736029701)) (node (lf 134702859460757) (lf 8264925050528321617936) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101141145) (lf 8265123228703135580212) (lf 15101141145) (lf 15101141145)) (node (lf 8255332411) (lf 14966128678) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550627467) (lf 1135014318682636312) (lf 134148203675686) (lf 12550627467)) (node (lf 35738221912093) (lf 7084369463003828371480) (lf 35738221912093) (lf 35738221912093)) (node (lf 942183) (lf 117661166649416) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 945860937725395004) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597587) (lf 3440943) (lf 6936642381429482881036) (lf 1597587)) (node (lf 15100813457) (lf 900819991971561526) (lf 15100813457) (lf 15100813457)) (node (lf 4899528773) (lf 9150485866255372320796) (lf 4899528773) (lf 4899528773)) (node (lf 131957302051044) (lf 1004384090159480844) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 79174300680324) (lf 3490139) (lf 81367618846740) (lf 79174300680324)) (node (lf 1974465) (lf 981897979403911246) (lf 1974465) (lf 1974465)) (node (lf 8929206034056095482002) (lf 1117015860944044076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662517) (lf 14965588004) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516071190661) (lf 3539327) (lf 882798990016725028) (lf 99516071190661)) (node (lf 135252682399922) (lf 109960827043856) (lf 135252682399922) (lf 135252682399922)) (node (lf 138003407855819) (lf 123157516910646) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889492573) (lf 93465468461098) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85837127663781805736280076) (lf 963877533110681628) (lf 846770195413827626) (lf 85837127663781805736280076)) (node (lf 139100905971869) (lf 8855301930079440338968) (lf 139100905971869) (lf 139100905971869)) (node (lf 1925283) (lf 8855446071655795523656) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 1004413780731969604) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 765688905285812236) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 13087752250) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 120410416439435) (lf 9298239962830412316700) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 1004411577950584844) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 3195235) (lf 8117333085738890510356) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 1135026965952036954) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443482261) (lf 136351119769646) (lf 16443482261) (lf 16443482261)) (node (lf 8121147447) (lf 115455096930340) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429659287) (lf 927831143100301328) (lf 108856349229092) (lf 14429659287)) (node (lf 33539064487979) (lf 8265123208911926280208) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567320846489067548) (lf 8265042167208377647162) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 141304224653533) (lf 105015306682418) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615939732) (lf 100066497314860) (lf 8707746006181656166450) (lf 8117414157133615939732)) (node (lf 1581121) (lf 9298086838244058185752) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 123159932829786) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 1004413780866187334) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490135185) (lf 3227973) (lf 9002776796880513089548) (lf 13490135185)) (node (lf 1053944579064422562) (lf 981890282822516800) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998051014) (lf 12214255660) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986896947) (lf 105013292859412) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570256915) (lf 3342701) (lf 7231970434992514236436) (lf 5570256915)) (node (lf 33538930286629) (lf 7084234350616960499728) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 8265006135112823734324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 105015306240038) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1253527) (lf 878301993096364056) (lf 1062958370958917668) (lf 1253527)) (node (lf 9224227824150619963546) (lf 900803493190008856) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 117660629778496) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 115455096930360) (lf 1007735) (lf 1007735))) (node (node (lf 1319063) (lf 123156241842220) (lf 990899676335603768) (lf 1319063)) (node (lf 1630403) (lf 981870486713892892) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044900) (lf 8855446074954330406990) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408153) (lf 1098989372571549770) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 129755190755432) (lf 1138821)) (node (lf 4362346521) (lf 12080930868) (lf 1062952873401057340) (lf 4362346521)) (node (lf 118211393167559) (lf 7600896313666168111132) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 122605479125012) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3342673) (lf 9002857861673805905932) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 14362894422) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026216531) (lf 1135017065582231596) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329300533) (lf 990873288258060308) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 1062930883168501780) (lf 10182836929063844724740)) (node (lf 134152566751380) (lf 7379508356586416799760) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133398278219) (lf 105565330604086) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 134148203995174) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 810737553593761820) (lf 801734195918815274) (lf 1286173)) (node (lf 68723570810925) (lf 8043600154838469885976) (lf 68723570810925) (lf 68723570810925)) (node (lf 106994141370981130044981282) (lf 136352864600136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 105015977771068) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483134469) (lf 3195187) (lf 76968364376076) (lf 2483134469)) (node (lf 303139) (lf 963877534855512118) (lf 303139) (lf 303139)) (node (lf 13490512069) (lf 119857237147676) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 122604942049292) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3244381) (lf 990873288056274964) (lf 1171471)) (node (lf 1466419) (lf 1080977173353726030) (lf 1466419) (lf 1466419)) (node (lf 1728661) (lf 8043600166933097791534) (lf 1728661) (lf 1728661)) (node (lf 16712114405) (lf 122607492284452) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312389) (lf 878287698908119056) (lf 93465468026916) (lf 10537312389)) (node (lf 31339772813337) (lf 8855337954478412857360) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675162) (lf 9150512902146787754038) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 1098971775352168490) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 1008895937198424092) (lf 8707746001783609655338) (lf 121506572230797)) (node (lf 1135012671898730652) (lf 8265042148516679974936) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 9298239987019668127816) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 990899682979577924) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1171591) (lf 3506491) (lf 909804095509151756) (lf 1171591)) (node (lf 10847144907794593103878) (lf 981891933633462330) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053962173196812426) (lf 1008901980485435436) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211049) (lf 945860934504169484) (lf 7584211049) (lf 7584211049))) (node (node (lf 1140973581) (lf 3342691) (lf 6936777493816350752788) (lf 1140973581)) (node (lf 8929061901273685835922) (lf 1135030262339436640) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 9298239972726016966702) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130791) (lf 122610311200804) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 1008913528579162128) (lf 129749620293668) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 7084252369413516525592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 136351925076026) (lf 16980353243) (lf 16980353243)) (node (lf 139104664395965) (lf 1062972119552196658) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270363) (lf 107214866432044) (lf 1062947375842918450) (lf 270363)) (node (lf 96718788228421268288241696) (lf 9298140881439586730008) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 131956428636256) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 1004423676470984774) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138699) (lf 3162439) (lf 7748434228663000907788) (lf 1138699)) (node (lf 33538124898341) (lf 1116999922857476160) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 1135007169977434156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 860280997248581652) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 3506545) (lf 8117414150532183326740) (lf 12013707411)) (node (lf 64325255864357) (lf 6862891436130552741904) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761433) (lf 109963242962996) (lf 1761433) (lf 1761433)) (node (lf 113643749955258445950943288) (lf 105015977410598) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 878307490654584856) (lf 1062970465587003428) (lf 1269787)) (node (lf 35738222026797) (lf 1116976278525018136) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 136352327729216) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 6980100152) (lf 909407) (lf 909407))) (node (node (lf 1269911) (lf 136350381572140) (lf 990900775847247928) (lf 1269911)) (node (lf 1459221259681833026) (lf 6715398554930970476572) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 13282196226605860028488) (lf 8265123247394833252438) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522841) (lf 1004423677276291154) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 134148204068959) (lf 1138823)) (node (lf 6510092321) (lf 1008905283517022260) (lf 1062957271447568452) (lf 6510092321)) (node (lf 118211393151111) (lf 105563585773596) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429734148749317144620) (lf 107764958093380) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 24740957921293) (lf 3277139) (lf 891789699013197836) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 15033172035) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12470512451469747699730) (lf 15033172012) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724918087124272316468) (lf 122605479460884) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 99516071190675) (lf 3416479) (lf 97859890626596) (lf 99516071190675)) (node (lf 31339772796967) (lf 100065222246416) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 9150449851752004452406) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 860290894329774122) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143888187405) (lf 837759151358033948) (lf 882798990016839722) (lf 18143888187405)) (node (lf 106115557187741) (lf 9297978751853001097240) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 8265069196502723313736) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 1062972120223285308) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630814725) (lf 3326259) (lf 846753699786424332) (lf 4630814725)) (node (lf 1400995) (lf 1080963977066709046) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 138548935098396) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 1004400582834143244) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154239495) (lf 3318163) (lf 81367618863124) (lf 3154239495)) (node (lf 92487031319406406334308386) (lf 1008923977362178134) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443400341) (lf 9150449847353957941294) (lf 16443400341) (lf 16443400341)) (node (lf 139104664461493) (lf 107764957872164) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 819744752043212816) (lf 846774590507466788) (lf 1237015)) (node (lf 66524279136281) (lf 123154966773776) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 9150666024534118629430) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 882810542271004722) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682637) (lf 1116982328255512604) (lf 1062942977796407338) (lf 121506840682637)) (node (lf 532543) (lf 117657945423896) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 131955220676686) (lf 7047258149) (lf 7047258149)) (node (lf 17248952513) (lf 107759119622212) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 1098955282677284876) (lf 13355901063)) (node (lf 32438747504683) (lf 1080971125435793466) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 900818886352863276) (lf 7449731147) (lf 7449731147)) (node (lf 16175194349) (lf 105012756545548) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805715085) (lf 3260777) (lf 846758097833099284) (lf 10805715085)) (node (lf 31339638579221) (lf 1135039058432458864) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248672278) (lf 100067638165556) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 129755190755364) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301653) (lf 1135014318145765392) (lf 1062952873400696868) (lf 31337759301653)) (node (lf 138001394393267) (lf 8264843990133075312664) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101304989) (lf 8265123232001670463546) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345000124) (lf 107756703440952) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 221207) (lf 1335340) (lf 909830483788398648) (lf 221207)) (node (lf 17248559293) (lf 9298239960631389061144) (lf 17248559293) (lf 17248559293)) (node (lf 7449927751) (lf 138554572243056) (lf 7449927751) (lf 7449927751)) (node (lf 3375377) (lf 1098987168514957382) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2885804043) (lf 3293511) (lf 882782497342423052) (lf 2885804043)) (node (lf 59927477723179) (lf 927851485340483656) (lf 59927477723179) (lf 59927477723179)) (node (lf 7584096335) (lf 1116994970222805036) (lf 7584096335) (lf 7584096335)) (node (lf 16577880275) (lf 105013293023252) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 3228021) (lf 7453367392674450538516) (lf 12013756563)) (node (lf 64325524299797) (lf 783705503087034384) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711868617) (lf 113261777895476) (lf 16711868617) (lf 16711868617)) (node (lf 13872528070710125199416) (lf 108864469516326) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3959644171) (lf 13087473688) (lf 846770192460890150) (lf 3959644171)) (node (lf 33539064504349) (lf 8855220865286147522584) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450695200) (lf 8043744292016778559552) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 134148203995192) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 878300895061114926) (lf 120953259130936) (lf 1237135)) (node (lf 15369576645) (lf 7084360458003596869660) (lf 15369576645) (lf 15369576645)) (node (lf 7449960523) (lf 8855446079352376918102) (lf 7449960523) (lf 7449960523)) (node (lf 3522845) (lf 1062964968028889170) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 120959097700444) (lf 286725)) (node (lf 8191210140627507527822) (lf 981891932828155950) (lf 1099008059235991608) (lf 8191210140627507527822)) (node (lf 56630687948871) (lf 100066027552796) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726059) (lf 9298167939321234718810) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 3260747) (lf 1098955282677432332) (lf 10403029131)) (node (lf 59927477723149) (lf 1080973872671359048) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583899665) (lf 1008911876090232876) (lf 7583899665) (lf 7583899665)) (node (lf 9224480056519836713138) (lf 882810540257738772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496403) (lf 3375481) (lf 8707773011286746021908) (lf 15944596496403)) (node (lf 103915996995733) (lf 9664036880) (lf 103915996995733) (lf 103915996995733)) (node (lf 1646745) (lf 136351522422836) (lf 1646745) (lf 1646745)) (node (lf 8389615731) (lf 120959097602086) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698127515) (lf 1116982327987077144) (lf 103358120001574) (lf 14698127515)) (node (lf 35738221977645) (lf 8264952076524132401176) (lf 35738221977645) (lf 35738221977645)) (node (lf 876645) (lf 9150666030031676768320) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 1004411581171810364) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335435) (lf 3457325) (lf 666609713080860684) (lf 1335435)) (node (lf 12953329817) (lf 1135014320561684532) (lf 9003074072938827055186) (lf 12953329817)) (node (lf 8486466154191170060422) (lf 109961632350236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091621) (lf 12818645087) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321394720901) (lf 3490135) (lf 9003074034455920082956) (lf 86321394720901)) (node (lf 16174817455) (lf 16644595832) (lf 16174817455) (lf 16174817455)) (node (lf 16309248211) (lf 1008926169741606956) (lf 16309248211) (lf 16309248211)) (node (lf 136905641320629) (lf 1098959680724262932) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86321931657349) (lf 3408255) (lf 801734195516096548) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 8265006115321614434320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 9298059833138968330294) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 1004418177033715754) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 13087506460) (lf 1098971775351849002) (lf 51131384569869)) (node (lf 106115557138589) (lf 7600923333064909127704) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892515) (lf 8265123239698251857992) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 1004411581708681284) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 76972793561100) (lf 13221601413)) (node (lf 10773348927599370608674) (lf 864793393975787578) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12175328519691862294538) (lf 8855419025868775440412) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194287) (lf 882810539720867852) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 3514795) (lf 6936741465019331723284) (lf 11745239183)) (node (lf 100617462112403) (lf 1080983768276009050) (lf 100617462112403) (lf 100617462112403)) (node (lf 1613973) (lf 119858445107246) (lf 1613973) (lf 1613973)) (node (lf 8121147507) (lf 111063492804644) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838659591) (lf 900827137522073616) (lf 1098976173398310948) (lf 5838659591)) (node (lf 11511056563710617616408) (lf 8265069165716397735952) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1567305453124927516) (lf 9150449853951027707962) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139105067180221) (lf 1004418177570586674) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719730829) (lf 98966985670700) (lf 1098976173398360114) (lf 121508719730829)) (node (lf 1564859) (lf 138548666662936) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 131955757547606) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 1098986074036666436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1253509) (lf 3547567) (lf 8117333081340843999244) (lf 1253509)) (node (lf 90068884532266470469812234) (lf 13087801408) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532717255) (lf 837769590141796396) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 1098983321835044876) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 3244397) (lf 81370840236052) (lf 3422724115)) (node (lf 29140480991253) (lf 684626311150501904) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430036119) (lf 9297996781644673400884) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 134155384815652) (lf 2039929) (lf 2039929))) (node (node (lf 1261038684137005078) (lf 878297595049787416) (lf 1062957271447273508) (lf 1261038684137005078)) (node (lf 7010609527555859234970) (lf 819738698689380376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 9150485886046581620800) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 122608834625592) (lf 1056887) (lf 1056887))) (node (node (lf 778255) (lf 117660831105068) (lf 1098981670956531768) (lf 778255)) (node (lf 614467) (lf 864776894657429532) (lf 614467) (lf 614467)) (node (lf 135255904018630) (lf 8265123242996786741326) (lf 135255904018630) (lf 135255904018630)) (node (lf 3293461) (lf 111057654505546) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 1098999268176199772) (lf 155659)) (node (lf 4362346525) (lf 837768497676632116) (lf 8117513251714218213436) (lf 4362346525)) (node (lf 98530627489893313900199942) (lf 7084387479601361141788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250155) (lf 9298240000213807661152) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 3244369) (lf 8117414146134136815628) (lf 13624270987)) (node (lf 25841409253391) (lf 13825761358) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513271053890732048) (lf 963880277192015916) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 68727329415221) (lf 1004413777510744084) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 83417800140907063963435012) (lf 3473785) (lf 9002956945263654748180) (lf 83417800140907063963435012)) (node (lf 103366241173652) (lf 9297942718657935556624) (lf 103366241173652) (lf 103366241173652)) (node (lf 16711950489) (lf 7084387493895012302902) (lf 16711950489) (lf 16711950489)) (node (lf 8255266907) (lf 129755190755366) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698111115) (lf 89620667007004) (lf 1062958370958917670) (lf 14698111115)) (node (lf 68723839311917) (lf 7379517368183718068248) (lf 68723839311917) (lf 68723839311917)) (node (lf 942187) (lf 119860189937736) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 945859282216828988) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 7231790286609372577804) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 900827140072210486) (lf 15101075617) (lf 15101075617)) (node (lf 57729259987013) (lf 9298059818845317169180) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554573168874) (lf 105012755988492) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 85771571798154) (lf 3539291) (lf 846758097832935444) (lf 85771571798154)) (node (lf 1974417) (lf 1008919577168183374) (lf 1974417) (lf 1974417)) (node (lf 1810643) (lf 1135030259721961516) (lf 1810643) (lf 1810643)) (node (lf 139104933028069) (lf 105014769303588) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268876933) (lf 10939293740) (lf 891806189405683748) (lf 10268876933)) (node (lf 1107989974220161174) (lf 7600959357463881646096) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003407790235) (lf 131953610063926) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 122606955855914) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86322065875085) (lf 981870486713819164) (lf 8707709972986590625834) (lf 86322065875085)) (node (lf 864795044787683484) (lf 9150449835259330035736) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1990851) (lf 9150593976835685220424) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 945863686705791044) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 846753699786440716) (lf 2617434119)) (node (lf 30239724199943) (lf 927848738104918074) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173398212802) (lf 810743593928343596) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8855513644349823500462) (lf 909832137485139980) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 3228003) (lf 8707628896098669903892) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 1080987066810892384) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443285653) (lf 138550143057966) (lf 16443285653) (lf 16443285653)) (node (lf 7986798647) (lf 122609640030244) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 927848735286345744) (lf 111055640920100) (lf 12282159251)) (node (lf 32439015923739) (lf 8855446040869469945872) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 9298059835337991585850) (lf 15101305051) (lf 15101305051)) (node (lf 141304224653501) (lf 97863514972210) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414157133615939724) (lf 100060054863916) (lf 9002893911361545863218) (lf 8117414157133615939724)) (node (lf 70922862534689) (lf 8043744270026546003992) (lf 70922862534689) (lf 70922862534689)) (node (lf 16443547845) (lf 131956025983066) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 945864779774967878) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1646737) (lf 3260741) (lf 801717703244398604) (lf 1646737)) (node (lf 1053937981793255562) (lf 1008911880586788928) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999912930287337614) (lf 963870381587218476) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255332435) (lf 122605478903828) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570453523) (lf 3285391) (lf 7305757411287486660628) (lf 5570453523)) (node (lf 33538930286613) (lf 83572547584016) (lf 33538930286613) (lf 33538930286613)) (node (lf 1843415) (lf 8855301945472603127860) (lf 1843415) (lf 1843415)) (node (lf 66528306077753) (lf 122607492284454) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805780629) (lf 837759151089598488) (lf 1062960569982205988) (lf 10805780629)) (node (lf 9224227823600260169882) (lf 10200907800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 119859653066816) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 120959097602104) (lf 1007727) (lf 1007727))) (node (node (lf 1319055) (lf 123158389325868) (lf 107759119401016) (lf 1319055)) (node (lf 1663171) (lf 1008892084880769052) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040712) (lf 9150593980134220103758) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424537) (lf 1099000918181838922) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 129749620686943) (lf 1204357)) (node (lf 6509830169) (lf 13087703092) (lf 1098981670956892220) (lf 6509830169)) (node (lf 127007486189767) (lf 9150422815860589019164) (lf 127007486189767) (lf 127007486189767)) (node (lf 68726792478765) (lf 12818571300) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 3162451) (lf 7305793435686459179020) (lf 1155085)) (node (lf 11745452175) (lf 14631329882) (lf 11745452175) (lf 11745452175)) (node (lf 50033618214931) (lf 13825065004) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681444) (lf 1004423673115541524) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182836931262867980292) (lf 3219847) (lf 1098959680724336660) (lf 10182836931262867980292)) (node (lf 1098981675319574676) (lf 98965710602256) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 67626206978131) (lf 7600923349557583544374) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599003) (lf 134155384815654) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 878300893853155356) (lf 6936777505910978658346) (lf 15944730714125)) (node (lf 68723570810909) (lf 8264961083723387158552) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 138551887888456) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 103361073111100) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3227955) (lf 765688905285795852) (lf 4630618117)) (node (lf 319523) (lf 981884785264377910) (lf 319523) (lf 319523)) (node (lf 13490512069) (lf 123155772080156) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 860280996711710732) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3277149) (lf 81370840072212) (lf 3154255887)) (node (lf 32439284441139) (lf 1135020366734786638) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482323) (lf 8264961095818015064110) (lf 16443482323) (lf 16443482323)) (node (lf 136905641205941) (lf 12818251812) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147990677) (lf 89619861700624) (lf 1062942977795899428) (lf 12147990677)) (node (lf 66524279136309) (lf 113259361976336) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 8043744286519220420662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 105015306289202) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521223348365) (lf 1008913529384468508) (lf 891806191687614506) (lf 88521223348365)) (node (lf 1135011022429913244) (lf 8855337958876459368472) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315726437) (lf 117661569302606) (lf 7315726437) (lf 7315726437)) (node (lf 17249018081) (lf 990899676537126980) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1237127) (lf 3522875) (lf 945832893064986636) (lf 1237127)) (node (lf 10847144912192639614982) (lf 1008908582051905594) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478159274122) (lf 819754091852234796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194665) (lf 945832893937762316) (lf 7584194665) (lf 7584194665))) (node (node (lf 1224996691971784716) (lf 3178857) (lf 8117369114535909539860) (lf 1224996691971784716)) (node (lf 1482805) (lf 1135030264486920288) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 6863008549512073887796) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 12818645028) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 1080953530431176720) (lf 134148203675684) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 7379400274593406222360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 138550948364346) (lf 14832853149) (lf 14832853149)) (node (lf 139104127525053) (lf 1098983324385181746) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 270359) (lf 105564055535660) (lf 1098976173398753330) (lf 270359)) (node (lf 11806492703664705601568) (lf 9150593950447406153752) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986815079) (lf 136354475212896) (lf 7986815079) (lf 7986815079)) (node (lf 3260685) (lf 108858631249990) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1812045835) (lf 3211591) (lf 801717706465624076) (lf 1812045835)) (node (lf 24741897609229) (lf 1135012670153392192) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510207049) (lf 864793387331960876) (lf 6510207049) (lf 6510207049)) (node (lf 16846332147) (lf 1004396185324437524) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 3539313) (lf 846758100785922068) (lf 14161191059)) (node (lf 64325255864341) (lf 7084252365015470014480) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101255881) (lf 8043681235024925491252) (lf 15101255881) (lf 15101255881)) (node (lf 13872528070710259515448) (lf 122608163455014) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3959660571) (lf 900809545872900120) (lf 129749620686884) (lf 3959660571)) (node (lf 35738222026781) (lf 7084333434206809341976) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 138551351017536) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 14966128696) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 136352529055788) (lf 108858631045176) (lf 1269903)) (node (lf 1459205866317692932) (lf 95667980976156) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1925227) (lf 8855419057754612645974) (lf 1925227) (lf 1925227)) (node (lf 3375389) (lf 115461539561554) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 134155384815720) (lf 1204359)) (node (lf 10805813401) (lf 1008913530995081268) (lf 1098986069003403332) (lf 10805813401)) (node (lf 127007486173319) (lf 7600923335263932383260) (lf 127007486173319) (lf 127007486173319)) (node (lf 13429788193594314407980) (lf 122609103093823) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9887580933094851559428) (lf 3293523) (lf 8707754992490189996044) (lf 9887580933094851559428)) (node (lf 1581231) (lf 15033983072) (lf 1581231) (lf 1581231)) (node (lf 12470512453668770955282) (lf 16107044908) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936101522781798452) (lf 1062954525352886292) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268876947) (lf 3473789) (lf 3758407716) (lf 10268876947)) (node (lf 30239992635415) (lf 9150404794865009737744) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694811) (lf 109963377180726) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846250203) (lf 882810541734133802) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129505521685) (lf 878304192388087836) (lf 891806189405798442) (lf 51129505521685)) (node (lf 139101174472891) (lf 102264782405656) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 8855365006862502707272) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 1098983325056270396) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1155205) (lf 3391797) (lf 882782497342259212) (lf 1155205)) (node (lf 1466531) (lf 1080971125167358006) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 7896134290838605381660) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 105012756152332) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 3375457) (lf 846758097832951828) (lf 5301723143)) (node (lf 92487031301390908245950482) (lf 1117010368419266646) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810629) (lf 109962840309806) (lf 1810629) (lf 1810629)) (node (lf 16980549813) (lf 107758515421220) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910035) (lf 837759150552727568) (lf 882803388063301668) (lf 1677910035)) (node (lf 35737953542169) (lf 131951059927056) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332555816989) (lf 7379562422871689527354) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 882803389875388466) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719763613) (lf 1116999920441557020) (lf 9003074050948594499626) (lf 121508719763613)) (node (lf 516155) (lf 119856968712216) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 136353267253326) (lf 7852630117) (lf 7852630117)) (node (lf 17248821441) (lf 122608700686404) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1187975) (lf 3440961) (lf 765688906225369100) (lf 1187975)) (node (lf 58827026571307) (lf 1116994973108994106) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 12080021548) (lf 7449731143) (lf 7449731143)) (node (lf 17248952557) (lf 76972794044428) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187981) (lf 3309929) (lf 882786895388934164) (lf 1187981)) (node (lf 64325255864371) (lf 1135039060579942512) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248573974) (lf 8264961099116549947444) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 129749620613156) (lf 16577781975) (lf 16577781975))) (node (node (lf 31338296188949) (lf 734172511369134104) (lf 1098981670956531748) (lf 31338296188949)) (node (lf 103916399583387) (lf 8855139800492854706200) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218653) (lf 9298239979323086733370) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513899808129212) (lf 107764957872184) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 221199) (lf 1597484) (lf 945859281344233528) (lf 221199)) (node (lf 1153027620231151776) (lf 9298275989428408090648) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986798631) (lf 138555109113976) (lf 7986798631) (lf 7986798631)) (node (lf 3457297) (lf 1099000917913403462) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033385995) (lf 3342663) (lf 945832893065134092) (lf 5033385995)) (node (lf 59926403964941) (lf 927851487487967304) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510206993) (lf 1135009369000722476) (lf 6510206993) (lf 6510206993)) (node (lf 16577880243) (lf 122605479067668) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 3277173) (lf 8117450179329202356244) (lf 14161240211)) (node (lf 64324987297813) (lf 810727101253910544) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843401) (lf 117659824472116) (lf 1843401) (lf 1843401)) (node (lf 16712130805) (lf 122608834625574) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107389979) (lf 963859940656201752) (lf 1062942977795899430) (lf 6107389979)) (node (lf 68723570860085) (lf 6715425574329711493144) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101304993) (lf 8265123235300205346880) (lf 15101304993) (lf 15101304993)) (node (lf 2105567) (lf 134155384815672) (lf 2105567) (lf 2105567))) (node (node (lf 1564823) (lf 878301994572759086) (lf 1062970465587003448) (lf 1564823)) (node (lf 13490495621) (lf 7379508363183486566428) (lf 13490495621) (lf 13490495621)) (node (lf 7181262891) (lf 9150593984532266614870) (lf 7181262891) (lf 7181262891)) (node (lf 3359007) (lf 1062972121699680338) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p32077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c6611e9318a62715c49895311843a4c42986c3c72619499e2b89266a5ff0f1497f5301878e4c0295fc7ab257d4bd62ff92f4a5a30fbc96852d387de4b4a96ac68525a94b0e1f792c2a50b0f8c942529b8b864a6a95dc3bf25754b161f792c4a5670f94959527587d649d2253c571094d490e2ac9242853b0f2c14e44758aea11d2135c23d04d509be11e826e84db08f4136440187d61002298c5710a61115e1f7845688a30fbc228444f87de113a237c57508dd11b62ba846c88e715d4239432d87920cb2198c3c906610dbe1e3836e86d30f1c1b44367878e0d9a138c23d04e10b3611f82cc85a308fc16844ad87e212b2213c3ed084d13b62b984ec86570f24195432f87920cba16ac23f05a90b3e11f82ce85a708fc1694273847a09ca212c3ed084910861f6842088470fb4211445387de114a22ac3ef08a90f7e1e283de8a7315c429c45358ae214d2299c5710a6514de2b88536a47b0fbc91e45838ade160a678c23d19e14c8e15f92dd022d4c8646187ef921a1fba400c80103d14c7e01d83f8a63b168c36148a7918e229a422c90d10894c6e34e83f910e2240298cc297011a09ba98bc7e712014c5631286270b654c4e0c7926687f30f8c1fc53118ace1eac2be530f8e2e15643ae47fd90ce1ff2983c21d260d4c3638c8368a617190c32085b2a6130f240a5832aa607230c485c90d1215305e1f1803b022a4bbc1fc4bf1a606308c60b837517e14c1e2b387ab0afa4b0468e5303a60632241bb8c7ca60b0114311436b878e0daa15fc23b057d4c0e1c0838d1a8d4c0638c836aa5731ebc95c52ff8f660f7a2efc0b705290c862ef866d0642165412b87d111a90db61e3836ca5fb0f1c38c836ca5f706140e74cf18c2202541384ce38f321a4439d4cd98b7617c25c5c23900f2099a5c0cb2d184e027464647c584fe1f125bfcb8d16fe2e0466c834519c52e0619c833d19e12dfe5c68b8b16fe0cec5c052f99b9e377429e8dd4a5ef00dc1fd52f58472020413343fb8b820fea3e2c5c10bf60f8c11c8079006e1f12438c8bd10e14bce074803905fe4a0493c81148fcf22f43f3489d846a2274477881104954bc62e587530d854bbe43987e990b21fa2976c5a10b461c92238c56f019211c2975c3c50f7e08bc1ef52e98f7e160a973c7b30ebd4b9631c83c3016e0a4a1ebc79d077a08741c783d6a5c71e7c1ea52e18b7e1cc431052dfa4aa202a96ec8330fc510a61f685750ae610a296dc29d011e033c2294833922a20ca96ccc9d0c32376296bd2d70b8e170c91052d7a2ce16fc8b452d5820212b2192c3c106494afe1de92bea5a7022c22852d1830e060c22852cf8ae605540178181040d4b36244847d166d4b2e42d8829924a20a2964c8c10ff324743fc52c78e2a1c4c2d940b397d214fc64d40af815e005405952c58116114a932c575019e4992961c08b08a9129e38d84a70a694b0643188c5918e231295fc21d07b14af602280f1005d4aee388817f06a94ae6320879483a714546e141d183a207ac0e952b785d6039c08b52b58b7a092a959c5e100a6104a958c2fb05060932957c7190f294ab63d78758a557034c05652a991ce203a953c8a3124a1faa952c72f0c414a8e43a8868a543071c059529f8eae18ba1fac3e307e94a762ca88e3122a232a94dc235006a0a141265299807e037c056529787c60fea94ac5fb04fe1872949c621252321b4473c90511cd4a3e0dd80dd01514a3617d928b8e621a7a3e6c8710f9a207e40982488f931f2447f869e8f8b099c40f87c510d20fea440c881122a21a2944c1a301454a1e0b7816b040d4a162e2803b07f54a0e0748116a503171c17f824ca4ff08440f4857d0ffe249445f527d87d2199c074849ea4f7045c93cc8110fcb23bc3f252778142120430e5275808e1002939c1430d9649c60b3926f8df649b63f988c7122149ae4218925120d499e38b85348c470224054461f87de499a2c3c6230b0e187a934c5f90c41499e308809508a5498634e858d0be1495e2c585ee800f001c002926081e303cc0788206902f176c92d85f124ae205a932c64d08e1498e2ba864d08e91d8e13e91328ec31d843bc8762a48308fc1859240a4c319a415f481d8aea11c23e8c7d11039497e40d887d917a21f292ec915110121d63e28874a4b7001c00085db04a9496643a9257922a235a92ac915103d494e43b8882a4a30534103524f8f922272004c009000249362ec841091b317c43e3c7c711b120e63e4883890ef1f1c43b48199032245c41a524b8c424926440891511c5491e48b881891131f344444837922a205a410c837120a20823efc8f30fbd18ce11080a7039505560a88155005d18be31985990c5d49160a9814f005d490e38b81870a6907960f281df0e160d5c39e884d124a246268ec3bd07ad2ebe02f8065005d2e6e04e80d6971b2e6c5d78343066e2e325d7cb9b1a3a0cd45d74b9b86820ccc19f8b9aa48303d433d82d0a47f07b40fa81cea47b060c0c38454a4731dfc3be83ed07de11d291bc5b90dde1a5a124c235049148d691b92352472457c16d91caa46f48dc17882d905da451a91dc7810ef206141b5523985be0bd489e5235a46a48de91b82e505f644ea91bd15705c2471a91ad14923820ba48f352339b2212245965231890611e46dd522f867e0d044c443f787c60fda916c21d07a9) (ReplayFast.packedGroup 6 0xd5c9c2c84f10b90a26144855f270a4ece6ed8dd700de4fb29c2c55f27d14a9604488609aab4ecc1fc48618c0e09ba411c63906ea09741458823104e20a4430829303b24cda144c2af051133369658292904b0e949c24353843a4cca144cb4127e20ab415187af043611fc9f286150c4a19746668dbf1aea328405b92a51aaa09b412e93ef06ea025c999885b10ba20a4426882505260a243b7835306ae05fc6e893f3075a1d4c68382db27eb0ba48d353f38ab215d4921930f097a0742952c719074a4a929f2d3f108fe1ebc93f8dbea54b061497e93e5254a09ba9f7c25d06ea0a2c4118827105221849f753f18abe375a9f7c2930ed234729f6c4831b294fa69f48b40a7d7061498053e99bae12246ed53e786662c7a9f2c1f726320db29f1c711277904be08f812f005d4f86927849ea7bf00fc05453dd8c1e09c29edc7090e794f663f98846a7af010403953d58302048c0e553d3856e4aea9e8c0f505994ade2be92b70e754f3e25684d0a79b128c3c18534a7970fc41f78532a77b097497293bd06ad4f260c281cca78f1b4419253c5803e04ea992d32503514f0e3bc877d0a6e4f060fb881ca77f1ff40d653bd909e20aa9ddc7ef0fa54ee615a832ea76f07dc29b53b58fb621ca9d9c5f127631f1c43553af8a7a4c429d6c22526e54d7e9af83d8a7570104947802ea753105423653a7a56e15f29d2c543260d4e8e1c6938ea7431fbc9cfc85f07b14e76308881ca73714ac1035399883211ba9cbc22d264f1ec4993535584de09ac3089354a72b0abc3175393883211ca9c8c2ad0c5d4d1611287bb26894e3e68e81ad271b1fec4315363a6c60fe29c5c18103062eba967c0a7259d4e260c08183005d4e1e0a08166a70b061497e53838302048c0e653818ef61e0c3af537fa61e12f40e6537d8db61e5233fc67f0f294dee31f8292a6f317c49bbc7c710194d1e1c8934684cb0e14132537582ee1c2c1ab53738f76160a9b8c60704d949462b99250a6df1e7c9b6cd1d0e7a049e47f885c8237049c08d802ea6d709741ab536991a2229426f455f8f62157a990d32102cd4d9e3e388e4a6cb092c9b1c81510e54d861ea935fa5d2059a9aed24506614d6e25492668d9f1c8c29c463d894614e22dfc6d10292137a132c70b02ee0efc2a1879d0422159c45f88c1109a1fe447f835706aa06ac0d6873d0e7616fc03c85fb0cd2039c30e88e324aa20cc4048265057e1b3c31e88cea6b3052c1975357808a02aa9aac1910a6d4d4e3fc88008ffb1ff4490535182fe1c441ab534f8d521d629a6c14b0661191e3238660a6974bcc68e53498286059a9a3c79f1a394d162ae8582a687061c29b45238e12148a9a0c28525364cfe9548620a67b087c09581ca83cb1c2c39e81e5123220a4149533b83221c8c29b5339841e4cde3d48d1ca66b18d414952f38fc2218a2afc55f25e54cce3d58d1ca66305e40d6532f811602c2996c7170a6d23de43288f6a65708b42c15329845a4c9e2ad8582a64b1fe43f652f3844a160a974c7f310c54b8e2ae81caa5b718fc14a52b9a49e21ba95bc8ff11814ad604692a5812a2072947c05500ae081a946c1e911a54a063228472a4ff1914330524d8f3a48b62a1857c9737040434282d2925b209414445bf8e7616fc39e492b8ace49fa190c237064124a61f792da924f171c94649258b7e4a92491c20d1735247638a92b88bbf0f0c2ef491b8ade4ba248bc3bd25c5245611a92f287f70f8c1fd490d87ca4932482c039250123ce11a92b4918f00fc94748bd80764ada15dc23b0575091611a824487b30ef41ec429387860a4a133c23904cd099611c826488930f9c224440d87ca1032209c3e508250c9e1e0832684af08dc12b4253846e094a12ac23704a9096611b8258852b0f0c14a444587ce11121a9c3bf06a5092e11a824a848f08d4123424d846a0932161c23b05850b0611d82c0857b08ec15e48ad877a48b21eac3bd07a90f4e1de83d287a30ef41e8486780760fda24ec3e90939103e1f2840e88230f94208449987d21262250c3e90941126e1f4849a8a4715a429147ff90ce1ffa432c86710c9215e43388569093219c42447f590ce1fd20f4c8c703d11fee46387fa90b3231c45647e1918e1f823f9c8c70fe5004642c8010902b216440a47db90b21f6a41ec85910791f2e45e87ca917322f445c4893917a224a3ecc8bd0fb1227e45e889e810723cc04148f191e623c2417c8f3105d209e47988269083243442048a5921a229247fc91d1235213e48e884e907f247441f4825923a2092467c925119d1f3e49287ce91472494451484d924a2132421c925108523be47788fe916f23bc45b484b91de212a45ac9051169223e482888e910b241444247d5920a1f52446c9171119202648a88088f8724543e14897922a225a3bbc92d0eed2356493877691a724ac3bb48d192521dda467c9230eed16564688594919b233c2ca48cb919a1652404c8cb0b29201e46a8594900b234c2ca41e9900e07a2401c80503d11ffe40481e88fa7200c0f447cf8ffe07a2041c7d3010500463e780108f971f2c00847c38f860042958c2350b7e4ac21aac3bf06a90d5e1df83568a4b15a429245218ad2148226cc56b09b113762b584dc89b715ac26d44df8ad6137a221c3e70885111e1f3844688830f9c220449f87d2127a2bec5670af9)) (q (ReplayFast.packedGroup 6 0x176432b94a8a95b028c2a09268a9570f2c1e282b2a95310c42f754a790ea1042a52ce4704ee3c7a7f2c45b0889393e2fd85f91e56516c7f24e379c6e516c72754a38bb217ba929d2530889528619c8b00a93f0704058549d9a260cf46b3549b81d20f1c1e4944905aa19ec800549981ce03a475994491d95525e03c807b1e3e516c7d4549585ea092aa49c33d068a31a2a48c5a10c61523ea4785bd0b763af2a47cfbb0b923b5aa46c5a10c51522e2cb94898b4218b2a43c7c70bd952162f794838ca218baa40cf1f04ea3e02a3fc3c7079251f607a82d4a8f7050c07f9479a4da058aa3bc6510bdd51d643883f4a8e7039c08a546b807a51ac12554718dde341aa37c5a90d8551b69bb85eca8d720343e3942aa8d300f49b1824aa8cf0f1c1e48fc7286e3cf2a32c3091f01518e0448272a8c301e4050545f8f8e17baa2ec807102a0922a2dc3c707965166308809504e5515e9bb85eea8ab17ec404545380261002a28c7e7022d513e2ff8444a89b2f14a1ed43d1a61512e405824aa887145461a543d86720cf46ba53798b7a4de4479542f8b8e0ba4125542d8ada03040f4542195d60cec576527981ce0b9c93c52778b8e406a789c80b10ea2432785c89f102539c63e588129b3b18149614cb3996639c46ce942c9d5701cc00e80aa9b3b3aac01e85c91b3a0b5c783d365252d3c0e40a824a9df3202c409880f24ba1f64473927708893bd62ec840c9de3149c9614eed89c23ba602c842699673c0c785881111de367416b8eab0072204c3f381151dea32cc7748f12996732cc6ce82d71dda1a741a28ef09deb3aac77a8f070b92171c77c84cb1e254a863ab8f0f838e0ed277aceab0072367416b8ee91e26171c1258ee91e263bb475585c71e0600e46ce82d7102620443f388ef1de93c2e75580391e1e3aac2de8f0a9e1f3aac6ce8efd85ae092a774ceab0072367416b84c51df21724774881304953ba675585c9007232f6438929699673aac6ce82d71e1616f465e8cb30072093440988711dd23c4c94b942e9dd33ba47838eab1e1616f46ce82d7197a32cc01c824d102223bc40987e71e063bb477ac1170d3e1c9ca214ee99d563c2c2de8d9d05ae32f46598039049a204c43884bf1df238ce21983f89a8f0e1463b4cb39ce23bc46a38cbd07920f140b88cb3067a31a2659c3c516d52dde1e483cb078a32cc19e8b769a8f351c7558d9d05ae32f478585bd048e20343e383c528623be477e84331901351e65e83c5191132f67858d9d078e1e043c783cb078a50f4a108ef51dd238cc738830d1de23c4c38186ef1a8e097465e4e339d56508477482771c6609e4787943d1dea3c2c2de8d9d05ae00e4781803f01be4a84783824b1de2204c40887e711de512c78987532886045aa25ceab0b7a367416b86ef1dda1a72a10ceab283e50eca105443832a0f1c1e281a5076a3bd2776c66928863bb2781c0e901ce3c0c7769449878e0f24a23c1010d0a0b52a22c0430801510e1e383c90cc6199c16a81011e051f5612287d501412086001800504ce2084160543d9d560a0c13a943ca883361c19e8d1aa83f0f1c1e5941ea87f322419c8c72a87b3c3c774943b878e0f2c9b8543983820ebaa1bc67b059d36766ce8eaa9b3f01e405147d58faa203a6cecd9f1dda367416d8ef0a83f02241355279822a49e44794d9da83e367477c815b096213142638f031e2639c407485c7286b00e408a9433a4f2092aa18c7810f1e50a626287029b3b507c0ad85c9007a092c40987e7285239c46ce8114a85710bc2ec8cd8a85305c4a0f5409807a5022a0fcef12852507c78588f3101a1f1ca15942f898a3be2a15c3c9078a2dfc3738efd08660f241e28cdb99b62e0c19c8ce89dfb10ac21c8cd90bb23bf2a0fc03d0072507aa14cef11e2650ac7389429007a50b62638ef8a8533bc478983c9078a2dfc6cf8eed0cd2171c3739428a8570f241e28b7f1b3e3bb433485c70dce00e4a14d4250495367e1e383c9078a0b3c16693d10cf603947388f1305fe00e42e3824b102620443f388ef022a367c0ad86e716fe3bc2a13c24d284b1a74a11c8ef1021508678782851c65507e77c84cf1ce136b63a983b09b3f0f1c1e482cf0cc619ec34e8f129b3b0f1c1e480e501ce0b347764b358716245a599c3bf0e16233a597cb35165e36742408b32965f122423e8b2e966b2cd46cf847f1b592d2e01e87cd07e92d165a5848508ee2d125a5cb4b08f6378a33fc6830cfd507601c8244a8371eec9955419a49e1652a0bc6cb0286137a95bc1910e4614d2062c79d256d030e06180c5005d4bce97983d8a82b05dc3858354923708bc48d5413873209749ba541182861b2c26e540f909e2352a06c815100d502e15a8689062d50262e483f8a80f14f46e848499092232295ec089047a4af2193c33d02821b3419352d9a5b23752a02c53d0a862fb2a01c15709d92d8e29e8b62a803085c0b340ff8d961bda07dc0ff01f6081a9ffcbc70a862d62271c4e309a14ff60e792fb030609c2695c141028634aa9fdc21507161e7c19f83d4a7f30f1c0c28206a72703343229392a7ef06141b64bdf97be14f45e953f38f4e1864384853d0e794fc611192fea73b09bc324939ca7db11f46df53e58c9a033c23953c782924f1a9a8c37504ba4d429c2c357270a3472999c21d04ba0dd4388817f2666) (ReplayFast.packedGroup 6 0x53041264e179c2e39e417f8f569a1f343c74f82e71ea5343e2e4803d252e21cc40a8f0f1cea09e46874f0f85ce3c3c78c4f338b923c1a787c27919e5344600381c319663cf47438d111dc70c747af4d1180720b9c0738ecb1f8e12cc2608faf1f6a19cc15f883b10721f9c44f8811022e339c12581a50a2a170c7c08fa91a223f02765c5c70cd2092c15f89279066202a40cc9271016092c2c48585057e20641294927906e20cc4934ec7a68e1f3c42d4ec3841e4e3a70bc2e905ce3a92688c75316ed339e0778ce69a1f172401e824899e7172401e87cd252d339e339849e997b50b44694349863a0d225bbc5cb11f31814318483d86f2316a403c8651225001e0e18ebd000e3ada332c2c1107a201a266c21507b109863d286f704b3244c43283d882fb1e941ec4083872231fa025c23700fa012c00840079d6632cc18e8e2f0f1207e400385890b82171476e8ee302fa020c12c82611cda12f476584cd01de3b4429a82bf1b3a20ec763889f0a27145424f426181ce00ec08a92dd057d0966a5b8eaf19660c741e383c9078a056c1a28b771a1e0974634417d85ba05f47364083a96e3abc1e383c501060d3475d875307620ed418681951cda039c01d932281070f1c1e48cd70d723442003ceb3010638bc736800702fb0f1c1e282d705b250e475d40079cda001c07784b51d95001e736800702fa1324771417d99660c743348512800f13247718cb3063a19a4003883311f21a743778ed681073acc659831d1c5e039c01d82dd0cca3b2c06f8083022a1f8c41982bf0cd212cc771408385ba00ec0738cb3063a38bc70b815f02ba00fc0be88fd08723b0c029808282fb385c02480591d86020e65985e107c608dc1dd842d07f221a443a883710661f0c2088259057605f422d846104c2020c401492784a6163415f466585ba00ec0738cb3063a19cc289c2bf197a20ea0e1c6651e663af47178ce705ae070c771830b061239b4a4d8e6d0a263aea47ec15b00e5144e01d929710e61fa449341c38cca3ccc7178ce705ae3af40e1947f1cda0f1c1e482d5002e03940128ff700761f9408b81950161070ea248ecb0cce0b5c1f185a91fda3abc47e8edd03863c3c34f88f9112e127c28992c31d8e17fc67941c391fa3b74a2494991cda16a4765866705ae0f8c0e1869f1e1f1c9c81041c391f201147f68eaf0f1207e467985ff1d8e022c6ce8535038602c2679ccb3046e20242ed8ed691fb16a47f68eaf0bf65124765866705ae33cc73683071d761cc413e869f11fa239c9704cf3a8923b2c33382d724e6240434f8727078e0f14398872f1d763c3c7684ce7a8920f1c1e482cd27a20b3c00b80e5004a19ec67383c7078a0ebc0e384d099cf3b8c7658ebd1cda00ec3318ebb05fa33cc67390211db933ce393869f120202c43f381952505339e01d83c7078a0bf4398928b19ce33cc480837728a149ce43892849fef21bc9424f338cca3af42dd8ed6924f045c0d284c11da1199615a86650b92171c2e18e4728ce3f1c7e082d706120c2ca5b8f811d0e3c7c01c949b04ea507440987e7022e06942608fb48ccb51241e383c91e66249ca5d803d297e3fdc72a8e2b01d21994a628e668ccb52ec4938f33297e3fdc71594491caa03a401e83c707920f1417f8667049649cc40988110fce23bc08a81170d3a1a7c10586649fef512474c8ff7299e0bfc074803d0496204c3f38871022a045c1fc815b032a10ac75554cfa8923fdc074803d078e0f2480d94c58cf60b54a628017003e092c40987e710e204541fc815b085601caa66c017004a02b2a65c5fb0c39532600e80aca98f06540574eab807e3aaaa62c3c707920b5c17982cf0cf63dea783c03d1e0d530e33d8309059d530665e8812a97f3ccc06f8e5ca9370394a4d54bd802e00940584665867a0d1433283851a1d19963449449056a0f1c1e483c5067a0d14687817709a214ec0d687f7109a0d54a0a86650d3d49ce17f9272a9773ccc7dd52738496199c074880b1026204444b87e711de127494181150d3a1a7c105879924e54a2e333928a924f3ccc4938fbaa90309441318808924f0f241e393d105ae00f449394639e06240a493c3c9078e4f44183947f2482406c7ca866305ae1a7c3938927202a40862cd85a90c613fb61e383cb28c53cce1e383c9290200f479993d105ae3fb2800c6ef0d393ccea408f331c5600f465985db08660fe443587c7297617ba799d4811e6600f47f6c8f3102621c47194f33a90200f465985db28920f1c1e483cb078a0b5c17f82f9059a0b3c07280250cc616a433d82731cce3ccc8008f9f1fda092413c83b120421d5c2684fed87c632cc11b880b112e202424f85fb0bfe144c8108d9d1fd9520615a83c70792520416b93d128ce0bfc7435481a8923ebc1f48e471966176c11b83c707920f2ca4082cd27a20b3c07280251d0e198c2d4803904e623cc78f880b112e202424f85fb0bfe144c7e08d9d1f51520672394bd11e6091c01c8e87283e0c1ca4054bd9c8e204c40687e70f8e00fca248faf1966176c1e383c9297617bc2f6842b01be10c47d18f5f00b21bbc0398fc702b605c433d8e8705aa00e4074810f004a06549ef54bb8ca252e61e583c501be0acaa5bc3c70796181ca3154b585ae52ce40a88f2a9630a1412449258bf62492a57c515088d4aa6954861ca953))) (q (q (ReplayFast.packedGroup 6 0x2cc602c8428888b04445ca8fbf07f600eca8540bf82222e547df80bf16621254222886907f600ec0b88e9c888b04445ca8fbf0b822d147f485f907ce4974222845b1fb201647868429046e174c4044b95898a407c2588ffb0cce2d147f484bf098e2e548058e9d110e145407493e0972b12c47fd84c5203e2d147f481110c2a02fc3c3877f0ade15c425f850720161d6428a872f172a36ac23b8e06972b17e428a8440935f15cc2ba9432822326bc08884c51f7d04464d784c91d3a00ec08892970b923b6a088c9af09663fec5a28fe90982402c28a84c91d3a00ec07480bf0a1240644348873112e1fa424f81150222198c16b81a525e23e624d7c9af2016130c5ca47c98f9221ba5cac9af201612bc74e8ffb01d22e52a48c59729212e564d7900b097e3efc01d9019203e15bc2b88b95250a065443985630fd21d5c08a82fd1f3126be4d78e61203202fca898fbf2a2b17342839274aa2714ec05f856f0ae20fcca89813102565454a8bcd03180214fc6805515a03e503c7bb55139f7e407c2b985711d3a134401d928507e24b544398f510fd22f4e07382eb022926be5e989af09663fea4d7c4c1098a13248058b451fd2145405f809703f64cf47df803700f60f9c59885730ae215d474e81a301d2141c4d78c41022230a43f184050f863f640248422a867016421b842297a740645e9900b09863a74a198b94aa0f03a417b8114a86715bc2b881950342158c3ab8f9897a750cc019803717a63a72a19d01f2a0e50caa88c2010ae61e342ba84210662168c16854339d3a068c76d85c705fe50cc08c4b45968a54347fd550f896a3a72492c27f124954362b985710aea114422780250b5212b25a2c5710aea2d149698e60aa17130c74e55098ae215d404a861108ad2d165a28e9d2a0f05c405f55058cf60b4aa7fd4ff1f7d2d165a29503a9d24062a7fc42b085a2f7c7ec4b45820a53fc5a28fbf098a12fc80f8615012e1e1c3bf81f303f6402c0e587590e5e30f25a2c03301d20fa45a292f6a9ff068c80581952a06068c805929329fd540e2b7857108cb1c9c2b1446389ae1354232846325192d6e17f8eda817f02fc3938b5b0ade15c42b18195172b130c25f84af09823a747df8ffb203e00ec94280e9168902fe5ca87910efe15bc33080bf1782540623e8bc2817f15d45dd40bb817602fc3e14b95972a130c5ad4b95978e3a745ad87510eae407c7cc82fd203e2d6c25f84af1f7e3fec01d85c501d2199c5ca54ff897e3efaa7ed433021d4c5e2b9857129d92f7e2b985710aea108421185a1003a115a5ecc359075d2f4e2638fbe97631afc3ae4b95822a4c5c34f4b5ba0161dfc5ad8b950f0e2ec43ae83ad17a615c45eacbbf0a7e2d625e9c56f17812ec65ad901f1eee503c5c24b95a01615bc5ca8bc1175314f45e34b958ae22efa5add00b0ade15c4a7e8b85172a1afc5ad8ba917a2150c5ea4ba98a7e15045ec4b95a9fa2e147bb900b03e607ec5ca8b9d826e07325cac2010f1a15c41d68309074e0cbc5ce8b9517520cec35c8bd2973b15bc2b88b9d17562e5c19d86b917ad2e7629e8bb1173a0cec35c8bdea9fb3ddc76d82f329f7132474e52938ae215d4969844f0c3e1144a748e610bee1684797801d203210a413f8fd907ca170494992f6a9f303049bd54f38ae615c46e1853d1b95503e17a8edaa5df10e4a724d99807a3b6a5a2d2ef02212cc6a078b310a0e53ca598c56f0aea15cc5a28b311b4611fc6cc540f855e503a666c0c10c7e3332a7bc573167215cc2ba94f708fe36daa7bc56f0ae63712a07c56f0ae63714a0785730aea11f46db540f8ae6371a9e9c711281e4f4aa7ac56f0ae615c42ba8df51bee11f46f054f38ae62ef2093c1270e7553c607b84aca9df0b9c71e54ed87e24b52a75c2ff049553a62b8857529cf181422754e580b2108a39fc79d0e7d538e0a187a5068a4d7aa70c72303220db29b6c79f0e124db2a6fc37305d64aea338c6710e160b025b1c3a326012d6e5ad8b6316b94abe3d792aea5bb039c33482eb022a4b7416054dd87ea536e9d885eea9b30d2c138425580a60952a6bc2a304dd52be03d94aea9ab0a1448254b79016092240fc7d9103d3be603d85f91df14c8e30394b68fcb0a0499147d78fca1f5aa69c5a904e153461ac8cf0a99f225c3f154c588fe151a44fcce71077227c41d54bf8f161982a5dc49d0016104a94ed29d1ea552de1ac8270a9371d5ca2854998e2e14c2a28c6070c615076303862ca8071b7c2d9538f8b7a0922991c2f9034249ec12652e18c0a114a950c61108a94a2e2db94a924e74ddc12440a180f6028203bc3e901da01dc3e1524b8bf23d4e32b861c9e9301ec2fc84449e8b17ec13f8b8a9e731c643ad4e798cae17ba70bc093012a0db26d6c6e32805208603d85f924961112133c8210b12091c40592551066099a410c2bd104220e440882449a234ae494b4927924e092a133c2bd0576163c00782669a1f001c0e18d111a1e385c6d68f3305c20b9c7414dad8b9200f473c8f3905f2092c40987e71e8a06942608f489a1f344400381c31c2e172401e83c7078a3d4ca0f8f3305ae36b46874f45822e03a42598f449fef17247f6c03d04953d4e6598e3b1c5638fc07382e7063a092c4058833057e19cc2598e549e330f54787c8070ded3a7e1e383c52541385e70b8f329ceb) (ReplayFast.packedGroup 6 0x1d4c65446f380f60b5c37988971cde16f401a824d10261f6443880a3252e069c7458e8509720c2474986591cf51cb62598e928de70b5c4058e6f049b16f401a824c8cd7132474b8e8f07f63a8c3358e85050239ba335c5cb0ea639bc13b94511ced196628a8ce68bbb1d4c44b925d076e12cc7498515295e339c2ff8e7b06b239da1fdc07b002216dc2fc85dd1d2612e47458037252e21a4439886d24ba1f6c473844707f6194e1428e6e8bbb17e41f394af24ba21a497b8495898a3a2a205c67b01ea0c2c16940d587c64bdc14280d487f701eca5640d5806a16f43e6401181aa004473083fb1db60a0413b82851f323cbc80c84078ea6172ca2843fb81aa1304203840b07f600440f981fb0ae2072c5f6440b89920352203c0d529f6004473080d50346130480543fb915e3efc0088e61006e035425984c109923fec8058e9d0a2a068c7f4950929d23cbc80c80bf84fe01f66cf93b507f500464578fbf002202fc02c807c817f15cc008842b115e3efc2ba842300fb10b47ec4011915e3efc06a84c91d3a00ec260900b07ee21a444b925d09663fec074866b00223fa428a845b093e163c2204011915e3efc06a84c91d3a00ec260900b07ee19ac435888d10d2225c43980bf1662050c2598ffb01d20f8c71285652a123cbc11c85dd092a16342058407093e004428c807d0ffe085c109848c892b17744578fbf0ae2367480c85c12a123cbc2fd82390f221dfc33080d509663fec59884c91d3a00ec260900b07ee19ac26a886f116e21a405f814301d20f8c3448e250ade15942ba8495101219bc32986590a8e379c105819b01761ffa32cc5650ae215d42bc88cf120e1bcc32c847d1b3614146f546599c1214146d446538ae215d422f86528bbb22bc7df85711b3a40642e095091e5e17ec11c87910efe198406a84b31ff62cc42648e9d0076130480583f70cd61354435888d10de22dc434889701d20f8c71285650aea177424a88090cde19642bc88ab0eee194e3298de88cb315bc2b285710a8a380c39686530eed177626a858d0bba101c24f85170eee15e432c848a8cd70354260900b09663fec7ec866b0a2a2d147f4466b9fb23c3411b886f116e21a444b925d017e2cc40a188af1f7e03542648e9d0076130480584b31ff603a41f18e250aca127c2c7866f0cd6137c45488a7168a3fa422084470176117403f88d30ffe15e41058546968b10e45ef449596620354260900b09663fec4578fbf07c615c428a84951fd254246ce8f2f203217ec2e08808966322bc7df80d509923a7401d84c1201612cc7fd80e90d1202fc71287910efe15c42ba8b451fd23674045901908ae19841fd85a129ea21a428c851710ea225c24e858d0cd62d6c5ca8b311fb12e562b785730aca104c2068051009a117c5ca850517a637fc6fe865918831bcc48588d097a7085c3ff88aa972b15bc2b98da308fa36925adc8af29fd2d164578fbf01aa132474e803b0982402c2598ffb01d215bc2b985710aea145424d8df51bc2493c437847707ed22be26280d49157117c2bc87768fa7014c2f0841081ab03547df87d3097e402c2588ffb0ae215d49698fe90a2a15c42ba8db90ade373422d84771fb210d46c747d381aa3efc4d78fd91cc215cc0f981fb0ae215d421d84bf0962131c8058ffb1d3a072c0d187d31fd214546208c43080a30a23e9c43b0ae215d422784b78b325112232c8851e9103566cc901f0b8a4a5c43788ef096e199c06a846516b61a72232c0bf203e12dc33385c5252e21a444b80d501d21274082849307e615bc36584d10a76119417b869102161f4c10b87a30afa4c0c37d47d39bb2158461b44658ade199c2e2929710de23bc43987e901db15c4941869f032a119206ad01f096e199c06a85c5252e21bc4778e9d0fa603b434f47d38fa63a7480f84b701aa1a44261900b0a2a4a4c7f447d39d3a407c25b866701aa171494b886f11de1a5c076c0ed0a2a1cbca818fe8896f035480f85c5252e21bc4778869106621cc05f8e250ae615942b88ffb07e24b547a8950f009719a43f485c507c60bac45e80e70d3e1a7410581790ce20b0415f85410a420e140a088ab115e211442b87ff064e012c9ba40d5a03e171494b886f11de21cc3f4886910660f8c05f8e250ae615c406a8ffb07e24b547a8823b0cd212bc80584b51d3a0bac45e80e70d3a082c0cd82bf088a150c34f44458ade15cc2b285710aea37d46f38149282202ec45287d281ab407c2e2929710d2225c333849f01d23a7406a80ed8986402a06ac0bf203e171494b886f0cce21a444b8499093e03a474e80ed01ca003c0a188b710e620543ed815b1c4a1594020844505ae503c09d8165032a1fac2a585470e66085c7cc87cf0382398406a809e888b092c76d41118dce144205fcb451fd204442fc8b951f7e02fc80584451ff6145400184b7203e199c24f800f000a111c44083fa800717e444d924f110a21bc223800307f512dea7d8b951f7e11147fd8111007603a41fd88730fd2045476d82f31eed11160888b951f7e15cc2b883f125aa3d4425a8e9d0076039c1fd88730fd204541738eda817f542c05f800f0006111443987e9022a13045ad901e817f1114434925d02222d147f485f9088e130c74e84b7017e3fea25bcb951f7e00ec22288730fd215cc2b883f125aa12dc7a88bd3203d)) (q (ReplayFast.packedGroup 6 0x125c24a8e8b0b9a011c20084cb119623343e38885100a39dc04088ec91f71944393862e91db3a3c21a8fe51d1920162de84970c0e51dc31644cb8ae2047c71683fb1d46367474785f70bfe39dc044826f0c5a0aa40564495915e15c46ce8e8f07ce16f411a8497007a0fe44348873101220542fb85ff1cee0224138824b05d20bec4768e7a87f7047c71685710aea23ec24a8ea9115e2cc40088e6f0b7a08d424b83e7119a239c26581451d1612fc74b872f07f5132e7378235092a00442de8b31092e3aa445783e7119a239c32b861b100a1cbc74584bf1d2d1256008849509952cc62fc85fb1d1e542473b4495828a1252265c4cb0e5923662de8b4a89971854737811f1c5a00443c8877f0ae215d446c8e8b09963a5c4928e8f0a2a198432b8de91b52116c21a8e8c924b15c42ba92d291f74b4c74748ed86b23a1246cc5bd092e00f41fc886b0f8e39e2402d475100922be2b985710cce19a474994ed1cf5221e71c95091ca5220611c85b728a91fd619f87c582c61cae97483d48e1f3fac28a8ffe8d2f1a5c62646e9826e02ba332c0ef0ce61992335c2af0c55115e2dd83f510de21ac47787c724c1047e08f94e90cd6115c737466b8cd6115c08f80112a123ac42618ed50dd2131c76046e98bf609fc03c85b707c600dc3748ee7096a3b3c97b87c510d221cc436834b112e1f6c473840b0146188475a854119cd1ba61f1892525224bda335c4571dc117f6333869c88af047c00885fd08ae19ac751870f0dd254347ff470f8bb63c42374c5710aea08d42de95090c761c3c37485f7089d1c3ea84863b006a16f4a5b46ed804a04ea374c3e924aa20245c586730cce0d2c7aa840b204905160a2842f1d1919ae08f85fd0cd6115a34bce0b0a7e383a335c0110bf6542431d85bd1ea600d42de869688af047ca8485fd1cee542401a863b1e6200442618f2908ae16f43c8877f0cc2195c33585870d2f23b440a94b08cd715bc2b885410a86380a22bc0350b7a15c42ba866b1026203c3ec88e7014601d422b85f71ea519ae01a85bd296118ee14282771e6117f6a74811e849b0a0417d824c8baf03d409d459388b61f4a28ed3b107f110fe2dd8e32823f047c261843e8a33181c13844d5843a1eac1ec92c1262110fe08f80111d1e10fc25f8e8b0b7600dc21783f910d221d422d87d31ce510362b9857528a6108a1fdc6570c3505162b985750856539208fc01107f6047c74b8e8f028a103421fc8891d1910367548e971d1616e401b929710d2497403d809703e607ec0e5840d08b6110a206c4970b7200dc94b886f11de21a443a83e71c2a15cc2b285710a2a146c74983f125aa39ec11d8669081a1ba437688090bfa10fc46988a709aa136426e842f00a2104226ac56f0ae615d46f1853f187d125e2ed8e72881b19a434e82e91cdd051600884b11d26145421d8145135e3a320a2c5710aea10c422d8d9a823f131c33583fb002212d408f83e30b7600dc0a2840d1fc23fbc333929710d2125c40482351d91125e2ed8f00881b00dc00885bb00f6103401b94af11024a5a206c0110b7612d444492971fa221a492e8fe4828b19ac1fd811f006e00442dd83e3096a15bc2b285710aea163c2068e211fc2401494b886910e621bc3ed88ef116e05c44448fd1085e0514026805108b636e46dd8bbb0a3a14f42bd87cf246e1fac0b34145896a22247e888751fc201ec80285930b1e162c3e18413121a03940a2843f0e5510361fd88871fde387c335811f006e00442dd929710de23bc434889710ea164c2c7858b07c615940b885d70e1e14644448fcd085e103431d88af092e135426b80bb0fea14f434b86ed11a615ec0f447f58ade15946c88bc10a0a375c37786ed02ca1fd43bb48af8b1e162ca5d440d91123f340b88e1f0ade15942ba840d0822135c0268dbb177615ec9dd8160911315cc2ba92ee8baf00dc2dd929710de22dc47788730fb621a444b85710aea127c00780e51b7205c402085d70dde3da2443c66b07f6047c01b80110b764a5c434925d0efe15bc2b9878d00f61454221888702e222243818510911310e422d8fde910f163c1fd866b023e00dc00885bb252e21a444b8515093e12640a280e524ba01ec221886f116e23bc43987db0e5701ec2b8804102e2175c37486ef177e059422d87eb1146137a2ebc69d05ae04ec0ca94c5013d047e0088fad1f96047c3778f62823f3f2c25a8fb30cce00442dc8e1b0aca047c76082350bae162c39588d911f51cae34e82f51ec5175e28a86670b720f9ca578887111223bc92788050d2e126424f85d50bae1764394872b028a4da208fcfcb096a3ecc28a877f0f1a1c0c215856f0ae615c42ba8deb1bf214442028131023e3e9c6838f632a220b7c7a048ab8ae615c4a7846f381ea0b4a335c3fb0022404c37984c71f7216e494b886b0f8e22ac37385051f7219ac2b78575086617ac6c5847d1b2122ae1fd801120261bcc2638fb90b724a5c43587c711561bbc7b848ab802222ac33585b90be122ae2b78573085605c428847cd935e3f52379c037098e3ee2335c5db1e1117763a98f928973181c31543fb812e00440f981fb09923a5c74781cb00f60fec751866b0de61f3425c8e8b0b7600dc94b886910e61f6c05181a70bba3a123e6ce97012e07cc0fd81cb1d2614542b7857117da329c0d394051d0a) (q (ReplayFast.packedGroup 6 0x8846f052a7a54e059aa35c54307223f82a30c5610eb9515623c8c96a8a70b145b1543383ea0cbaa16c1411c2950560859324a81f23fc484532584164c940b154058aa214da9f8c3ad0eb94f862ec9378a77f0c5416583b4a77703c40ac53b58d9a0cf437d53b18d8217429d1d3bb02c51cae10a810b07121cac0b252018d9a050493847358e6a1cc4900537589461442936c16724da1bda9b4c15706614d8600f8072a68f0e943af42558bc209521adc0fd06b54ce61c88916a63f00d440f9460a63705e49df93daa6070d6418a4169807209220b2c16903ae059297bc1dd03554bbe17f8ca8a5ab2ecc6b083451b294b2e58d833716254b060c48baea55f1e949494aeba55e4b04574833715d54b0619e834316214abe58f8d07066a2bca94ed29d1a0e338419e8b88a53b4a741a1833717314a7669e833517b5361e5d683431b0d4a4e10a93609f7f021c7df528b80ae13b2944c6191b2d49ee0c8836ea4df1b349378ef6a4f30f54934c8070df53f663c2877d1fb1498602e84e7084d0d6e1ad82d2a4971fbc422890b1c2a058c17586f6a4871e6434886f6a04b1b340a0928c9f7f06cc054487d808a3efa40dc81b10fa4aca80fc72f19453d4600a8f50a0330cec5b346b78efa1e2c35b8702a0170d7c138500182c607740d44ffb81ea0b427f6c1c7015d3fa6078813a9fcb15840574fe1a6224b044564fd98ab61d627e6c691240d3efe0e0813b004a02a27ccc6cd0df53dde0c2836a9ed31a441a091e698ff3da41c5837318fd3da663b837f19153d8e04480ac9ea7328c63c837919053d4600e80729e630db49fb818d01613cbe01f80ac9e2f08840e44f1180b21092786d4db07f119961f486649e0b182422a4f018b7240026f5c2191bd523b62e188ec81db00d40764ecb85d23b2a77fc5b71ea53bee01c92789def084c9c34929879624a24c0c21113013bce06f93de9ddf00d4a58404b8072012a598c5bb16613bae1e392ae9db708d4a6a4ec1806e4a5a756c5b729513a762e092689d170f0ca164e7982a60cc273ac38d267139ce1c294149cc30e9c9f84e39841e4d1a71ac3e325ed241611a8904915b1eac4564e3381924a02712c57124853886218843322c1386e11f823d07620ee40c2836e995317246544e198b763fb21a4c2db06912d1e2ab8b469c2b1b341924e0f8aa64eb25a3c4a31bd92cbe5a38b2e9bdb061c29a4b4f80ba108a5a4c1f503da072a5a3cb49168e11ec2438dec968f2d245a38479169d2d26242848308ee2d22705c5e30849382602d82069bff37fc59e847b1b7537fe2428477166d37f66fe848509062cfa6fecb3d090e37526f5c3d12596177a133ccb31ee63cac7a68275069a0c741334de98cfe0b4a6f0c5750192081a6e8c21502c5260629f857c92ff25fc4c085b29b53145432c854b1b4b22d444d4da38c9216ca6cdc58303d607bc29b87851039366610887ab274514ae049852b08a932a601e8e74987f02241384c178efa1e143ac4bed84460f7a5efc21103552f4e19d833917ad2e563d180fe88af1bbc17a8456971719a415f4b4585fe0bac75a4b31885e4c7a342c5730ae214fc6e1466f8ae630ca289c0e90a250fee2b985710cf212b211dc0e92869067e01c927b049504460e0930481db0a14945407f8b96181c598404b85e6092a006c0ed1e2e00340a28ead009616f403f8b8a81db00341fd407f9de61bbca3584c71df5012e2648f1705ea3bca006cb8b02223bec217819f0b760fe443587c710de23bc43987e900963c14265807f1e12130478b800d1e2203b417e8ef70eae5212076c6670ade03b2006c04b1e0a2e2c0888efb085e067c2dd83f910d201fc78484c11e2e199c11d8f0110ea0f9426585f910120034222c45b121908ee5c583e509965424a748eeb11023c4203fcb8b02223bec217819f0b760fe443987db10d2225c92e804b1e0a1a1470c85710aea01fc780950908a253a49698eeb00ea3c4471a827f251101fe2b785650ae215d428a849b1b9a127c6dc8d8f0b1e19bc2838505088e2efc6e8807f042e1e8c231411180963c142628f170cce16e425f8f0917160f9426585710aea04447809509124a3bac71a8239089e53a42fb8f1104fe4a72088c5710aea116c28a8db88097012c2588efa809704442158b8b07ca16ec0cf83f910de23bc43987e910d220cc2b9857107e24b54777823b09261a1470c8565095e12cc7848f1705d619a40254111971612c477d85bb033e10bc2588efb0ae615c41f892d51dde1a142b784b31e2e0bac3348c172636056c088419f807a3ab2025c8bd2636305c34f82bf0336067c025854308891a1607480e7168a3c143428eee9717222477f4b5ba8ae092a3f2c0390fc92d162b9857101ca03a42568f0496631d4c31548ed850a492a466c1c126ad232e01c94ea858320cc11d8809058217dca6c48af80720452402c86d11ce186a265c8890bb6176477f4497811209ba129c28d04a512562b9857529c90fee2648145823e00447168e6f07f63a8c0a284950b7a05142628e8b007a0fe443587c710e620542e584970996198c4028e7719b2092412586e704ea0b5c9788e84828b10ac0a28e8b110b173493a44cb8ae2367474783e70b7a08d424b886910d620243e385ff100a39da24acea9115e15c408f8e2d07f63a8c6ce8e8f07ce004473785bd046a) (ReplayFast.packedGroup 6 0x48aaa9ac5c10b7645da90ec5bd0b86172490e553187522ec235ec6670d3d1aae35e86ab2615549e53c92c39536120c55051bd8c924b0cab24b9386762e4a3eac277237901e603c82770fa954462e48b5ca9ff170496b5461aa225182605c34517812dae7cc8b6a86a7302c1a94c4b9896375298fcc3908f230c21a9c06b06a5345e19e8d16a0333e6480c8b7497cb0e8c1b644a5a9fe14421a9c2af05420aac252806f263e2f945f887850efa1afc3ad875906e20e8c29d8352a953480c142915296c310cc21891e896a72d4c5b043538aaa1e2c1a9885b109a4c1c64e8dcd1aa24d4466454619b0e55828aed091050a456a849d093235e09dc8ae53b386ee0e3463c5329870235025a9c34516a52f4e00c802701610d4ea8883530f4a34725cbcbd32b120d145cb531f894a549a5efc1790a7e2f7a706c7a907b12d2e2e48b4a996311f46c54cab86760d145c84be5875a1e143be8be4989748c46c84c0b8efa1e2c5af4c09875a04dc18c44a5855e12941558cb100de2fc66b88d73090635825d0c345067625aa252c2af094a0eb4300862d0d7a1e143be946096f71ea432d4b5f8d661c0a5aec277263d2d5e9869535260112960358601055e18b435b8cb1094a4eca1a9d51116ae2d74aa78bf106a64cdc7064b5d96c256241a9838d1f322dd25abc3d107b21ea462544a580de32c415786010c5a173435b878b26521d5c252834506762d5c60544a58d6e1e2c2528b57a6d21442252c2a1055e1af4155951126520e8c5ab87a506e2347442d884d10c6231442f890b0fde1adc2cf859b2a62129409284b516ba2ebc9898b5f13022efa5afccab17422dec9a88bd0894b134425294a896af1e941b88d1d10be21143f78c0916ae0ad418a8b5d820a05925abcb5716be2d72994c7850efa1af43ae84c306312d7e2418b5e98172e3c5cb84831731136636584d89813302cac58483181132ae3d28c7119221bf46554c0996ba50b46044cb18efa4ca2625cc4b071a32c2ac6c5e90cb5562e5ab942d1809302e5af942d181554466c38215041e2d72252c4a50a213036a88873c96c3303419c8b60ab132f4c69d53eda7da376a595caf51655561e70a81dd06a956162aa8758a45b014c12b4b21826e074257bc79924592bd657a8af7070a2c82ab9c7a52ae5560e1cb87fca9eb156ca7a934f26152bd61bc839115e9236621988d8ab031a443cc821906822cd4abfc80701fd35163848d44aaef43748e082e722914f9e47f8736965355dc5d14af3a7ce2bcc594834315d92bce19f834115e54f9e6838b13068a2ba2965d3e725962ca29f3d3e706820cec58853e7a7ce341aabecdff165955ee162943306d550862448d72963f00fc0394b1b963e50841a2833d16352c7e5948af306722c7aabcc1eb0b054006105810b200155de1a18ce8a69f1e143be934eaaeb073c26181c8aab72a7caad8a9096a72d5419d8b52aae71e646c252c1831a4b02ab8c13d066155be15b8d2caadb1e941ea553187da54c2ab5c53f1add55a61bc8c1298230de460855678cf60b42a98c3ef2a625596064846e9b031e8c3d28d80a4f31e9493c544197320cec5d64d3d9a7a5102ab1c3432a3948be6ee85431871361e10e8211042e2d5253acd8719dd284e2f1842092eb25d49178d07068a25a24baca1314ea0d0c4ba55619756082c61047c582861f125c1c34506822e0aaafc3411a4955766b98d7108fa35aaaadc47714f554ee35d8c169ed30e2c7b4538d841e0e24a9d938d035154c62d29530aab3021c0428206aaaf011c05455558c1609baaa9c091040d55460a49544aa9f0b14a198b62aa9b004c00e80b0a7e31afc9f8541b8aba506aaa5c6890df14a4e1a29292aa93042c10587990d2254e23fec7090a8205e43fe55478a7a3402aa2c53f02f224aaaa1c60b04d951e6a3c86faaa83015c0ac553f8c323422925c1410d9a492aa9ec53b09a154ee107838907a94bde085838925ed4a4e0a187a507224a4a97bc20b07aa217c43187ef0ff64bda3fec1ab0ffa338aa9cc1410d9a5362a9bc33f1a0d2f9635f946097c32f945f0837718b12f961c4837317c954d60c6826eaa670d149fd86911e1d54763cc82112a3954c62d5864eaa5f07d41b7552d82165362a95c6010c5554a60c283a1058a0daaa93c6bf1fb1549611f832caa3b0e5ca8e52f7a5ee058aa8ec5430d2254742be55238c0218b26d1c64b1b45548600d80290161547e19f87c497cf0e5c5f349e783220ed23e2c2150f891bf62f486fc93a30fc41f689e71b5a27423e2c10b07121f12353c77d0f161a9c381543f99020ce46354f99a92650fa4fbc9f513ee16ca4f7c9ed13de16ca3b3c1b501611bf619d8f988df31bf43b386f8aa3b230c460890b11fe1bdc3b68ce2aa37023413755199b2e11dc6e055138e1205e439d95118ffa06aaa87c1432525542e4278800aa070e3c1a28916a95f242c47f8691295d53eea7d851096cb540c1a2834116c9540e5b5834318b5067e074819ea9ff12c42764bef87222fbaa7dc4a31b5953d635d8fd8a9e315649a154d9a8f21bdaa6ac35904d94f4e2b493d2a98b332423f8cc4a97711ec64b53a782ae0cba39fc20b0f32150c9d3873ea96f052426e54b18eae246a9e9c3c127a552be39c876d0ded52b61cd94a985aa0c52a42c05908dd51de21691649a7b0d1419c8d3ca8eb))))) (q (q (q (ReplayFast.packedGroup 6 0x23d604c840f1c52174447a92b32bc2034c328862f0eae390c05789049c8715a42b385590abe3732482ce4305f651a247ac5b51c5200f477e83f92bc221a4439865110ea497440a8ef5049a22f447a929f1f1123d694f856d0ad215ac7c78f850a4e363c6dc84151b8522f62b685691cd11fa633482e90579151ea6385468133103c71480990c2a17420f3c86907e9026676c92b32bc23b64a04886910e620543f4925d01323a6c2da803d1dfa12d47fc40998eea15b42b481db03ce1dac482865b11ea1f8406b892304ee026414088bd1e5a110c7cb8f4f06b233c47f34efd87f24ae47e4486d90da0fd2714c59f0b3a16d42cb85690aca15ac2158efd086610b47138fd71e22498402c8ee909c23fe43338499249e21bc7ba8f0b01924a5c9428031006e3a6c72f8f151c513dd62b586670ad2126445087e902b605c474d8f750076541a785c07300624a5a77ec42b0b2e15a42b58fbd08623e9402c8ee909c23ec433384f51dfa01cc01880411d123afc17f84991e1623ca77ec42b1f7a10c47d290030b2e3ba42708fb109ea3c4402c92610b6a032480880e31c923afc01a86671c3a15a42b2856b0932228440a901d1d1201040788efd0275407617f88f2a023199c70e859f0b3a15a42b2856b032a08841039389006201047448ebf05fe1264a679282a007165c77484f51e22016470e859f0b3a400c58f80c9014a088496750038b2e498470e856501be00fc0558eab02e6556206ec0dd1bc13f762618e889f93199c772c5690ad612626d2c5690ad6199c44e8da5093122762b485671dc9126e17f849b007222727bec08b005d3c560439559250e037458f4ee58e5e1512753c03f01be13d40394e29805e0374078440fa03a3c547e4843b1e2a3f240218f7d1c52103c753856d0ace578c81186570b6e122c77288949f430214045881c9e6b15b42b485f908813bd62b6856b1de93c567be840f1d4e00ec714901d0b760fe44398ee5902a012c7724e6980f6110a714ce291e2a3f22714c42b081e3a9c714856d0ace010caf19023202239a420085970b6a166480e8ee50862195c01c8fdd00b23ba4270900309362264927888d2be6123c13c828301a63cd47d080730c464c640dd81b324a157ce4088248a023103c75385690ace12fc25890112006068c24d8da50a8d126e2b4856b01d2126a07bc0f7005d57c66c98d8b1b2257b63dd927e881f103caf655ef83824cba959c56d0ace57ba207c40f1e2b10cc80e440f80823b942b68567281221a44358875111a12340698171081e15ac0398f15256610e47ee440f8ada15ac0248059081e3f72af7d40910da1232af0c56d0ace5782af6c4c71f9119ce33982be888f17e422352b58c8a4ad4430557daafa364423f8d8aa8b3550ca2c881c8d5f154448d46a38d461abc6d155eb87921b643ca52a1812a4a82af4c3ad0ec1579e36b8702abcb1eec322858303de11caa13c019004e02b29eec36127b91a062e394268cfb1a0433e8794abc7173420055e1a81221b424555df84160834577486d911e21b2aeec6770cea1e52abfc2190f4a55fc1ec55db841a0e6404e81acabb31c641b755d3871e347296dc0c125b51b560a183452ba51b4e36a86d30b65575e10c833927423bda61fc607187d4c563da93150da61a8c38155d590be4afaae9d40125d24afaae8c2b3019e1934ae09264ab9f0e9c5f642598f460d0412c8b94ab9b1eb43ac451f8c7e0f0c2b4885f10c6216c4528e8b119e147c26e55cba04e0bac81c55c984423c5c3ab81caab8f009c22a55c58396025c687558fab1e152a395c33f0e55570e2f28794ab8333c414e55bf80b6108aadec2191a3953f601c94fca69708649a580d698cb319423655bb8c72233aadcc5e90df533ee40383d293b7276c674838f19f5276e1c383951ad127664ec89db005d56de38581d8a91b165ca4655b584fa456a632c42700b6207241ecc59107a3192934d26907b1049e1c5879f024e4fea227c60d089d56ce3588702a70b15843b0423b8f0a1de433041df8d7e1d820ecc37504ba1ea431c81d5052607640ef938483ab20ac414884f10b60d5c0ea9336801b003400841198b9208ea089c119000a044a738ce71048947de3d3879d1b112d865b091ef085a47daa9ac5c92a6953fe30a94feaae71e8cab94be58e322f926c0c7a11b01501638b9404a85b0cf4a164eef8b863bbaa78c71729e156c63719368a7d70e949f544638ada118a945c059251556be1878753062956b63ab8751063156ae1429128ab531e8c2be55a7a5220fd203cc03500f1424e81b9092a0c7418c142827f2259418e8318279207d568e64b8c9d08fa327a81bd0372b45569664193b317d11f568bb87d5214940de143827d050640daad1cb7b207a09e48304b7b850a2deaacfc65722b948c6acf923108ee36f2705c0591c1556868ad909104ee46b2acfd2311ba956760b392e907a1566e2f184671e2156663c2878b09da07d429a55978a8a563e45a886ca63f4c7c61354698b9251a204fd58f04ea0a04831400f8346045c007809eab27564cac848f791ee3832acac4b10d0d564e894827f207556468aa908504ee46925bdc27f050e44aa26dc14309b523de47b8b7aa9c70854a714cb19962364aa27c081289d563e896827b207d562e11583a925fd56262e69522aac317148bc554f8b7a) (ReplayFast.packedGroup 6 0x195c207856d0ace12c422480b088af115c2078099049a10c47d28fd31b4a22f222bc40f0132093422b84310919115e2078099049a115c246c4bf1f49115e04c840f049a3bd443d924f095e12fc7a7424d8b7210cc2a341e78ad215ac2938dc28133026412681e6889321d444b8ef51f923f3a1ffc6050b65093603a856b0ace093420084ff09e23712126c5671e160ffc2778d9083cf026412681e7081e16e42248efd007a3b7a224c5b91cd20fd2220c65d0f29079e03a840f0ada15ac2b384f70892115c246848b01a6194431695230bee181422080af03ce02745c08c31275230ca220c5690ace157ca788dcc83cf16e42b685691ca2110492e81e688af16e44364449881e16e42b685670c5e1944482424d81323f0c22b84491c923afc2488891116e225440a8075081e15a42b384f7049a09dc7c18f2128a2526c39385451f6d124675f80750ada159c27b82771e421284a0e444980ea13fc2e9862d0c62112424886450bd653c436d846c892315b42b48567258a53c46f344498ca215b42b380af01a61244445925d05524a9479084491f5600fc99744498ada15a404085ff0891174e2b685690ace17dc30286071f563c840408449110621dc4468ef51f4a226436d94f10ba51b6e2b685690ad6159c6fa84151bcd174e2b685671ec91286328848a893718b431886450f5e1c5c3ca86db2805115e75f8fc30132103c22b8fb1096a3a24410880b10ea3bd47d28eed095e174c7db4457881e126c74484571f4a3bd443d924f1f91126e2dc849a88af0164207866700ea15a42b58171008201cc22b84a101ca22ca22bc8a1102a115a459c04100b205c403983ed1c3a159400280ef1e7e08fc06188b31dca04eca5a88a091670fb41109389040e49841579488813301d42158433288a3f0c219843100ea10aca228fa5081e02647d884af096a3bb47db8e890ba701d420785690ace3afc01c82ff11e6205445d88e1120622cc2a285d30b4216e4393868b0c5219442f648b38b721a7c39394908133026475f47db85ee3c0204cc0991f92228440a805908562084744817100e6115e22b80df1c91115e2dc8ef081333f24450881500823a244108ebe80eb103c2cb80990b9a01d42158457202e3b7c2188fdb1dda3ff42638fc91d42228401c82ff2965115e22b84b11ff2369425f90088bf317e479a92490c35115e218842b0b6a165c45987db11ca115c45ec4b11f9d115e77484b11cae0a1401a84bf2be6115c45e48e59d8a3bb476648bd89c23fca3edc8bd0fb522ce218842b0fb622cc45ec4bf111d22ce25885971f9e01647538ee8911f3f2445088151b4a20842638e94904300e480e47db897e12c47698da51d990ff62b685671e6a122c446888280eb01d420783fd013112ee3da866087fb12ec2e6865708760ff22f5c08b2531152643c888f091512ee2e68edf0b6a131c75088cb1016225c7e484b11ff90ff62b685672be102c6445848a814715b42b38657050a122c44a888d1126205447288df253618742c3858b0d2217aa03ac0990b9a16642da840f202e3b640588e5f00ea028c8048da51ff212ec1fe8e9b0346309a051c5690ace0ff46c8854f1b1d01d601a9017050a06542a490090fb6204c77c87d91fce028c03a855708a91f6e01a8edb25623a6c0e28f968a93065401a82850ada15a42b3872f104215247f388bb0fb620546cf92b11e5a3e5c67883a5194502c604c80470b9a405c20785690ace02c40ca88bd20121cbc459854900ea022c4588fe724ba111a45ec5690ace071c7218f970e62374c2a98dd8916715b42b485670e5e1524459888d25561232058c099008e173480b856d0ad2159c058807501163f9c2fc84491106223444cc8fb0919174621c8443808205c40394099913202642078e290ba2110c7c188bd1ec239227bac0df015d22f62218f831d7e3ef470e8e290b2e15b42b485650ace0934405887524ba3bd445e8fa51f5610e46c58d911b1e4984234857f27353d8675f84f704ea3c84719c089253113de2b585671932323427b8c9c88873afc71485b50ada15ac3ab84431ec239247f68c99191a325c31784151c653d863ab856d0ace3bc440988931ec93bc601a8f6088871d5c75f8e290ada159c2218fab0c5e1944245888b112e3bc472482771e42187c15192b49de3166477844438eae38a42cc856d0ad23dd445e8441088639242ff80751e4209bc7f682a90c5d3dd63ab856d0ace220c4468f65a906122a7b0d4951ec13bc67788f4f9f923ec247dc0d3015d22d62fd933e913302647de80991132103a44dc0452bdd22667148fb711ea3f0c2b685690ad6159c7a78fb10cce126444c889b111a22d447d4f4f9c523edc47a8fc30ada15a42b38f0b09c23e9477a887b10f222dc44788fb8a8a23ec2454f15811602b247ac56d0ace195c245889108af22dc44e4099881e026447a84568a8f21b42a34e6990d221ac43a888d1dea151c7fe8f151fb5151e2b685670cae122a22bce290b6a0fd443488751dea38a42a38ec508ae3d922a3c5b51c523d3c78a8e69007a3bf42a38e569cd339a476645478ad2159c01e940925663bf443780d31fe622dc2a34f4f8b6a38a401b8efd1e2a3b3422b8f6c9e2b1384785c56b0ace363427f8dc491eb103c71485b511ea39a67e4924f10de0fd247ac8f5095e3b32482c86d0915)) (q (ReplayFast.packedGroup 6 0x1a1a246c5670ad21124235856b1bea13d45e8833d2b6234e2235c5690ad6159c29c8df5091a14e422480b10ad2159c2c885871c0e1ecc3d78d7f08d6380a2c3c5910892186c4898865120e210c29c80b10ef215a40ed81e30ace19dc6bf85872ad919de05885690ace1ef47018619194d1646224861b121e23c429c80b100ea1a243ba87710ad2076c0f1876b0ace1644ac68e028b231ebc3de8e070b2235fa30dc0750d121dcc3b586f68b231de448389091226210c47f88650e72161e59a837107220de46868c451aba48eca9482b51c2a34e229cc44901621dd42b481db0ad61eec3df84ef1afa37dc23584ff1b4217a447b446b80ea1a243b981db0ed6195c2c84449816211242b4856b0ace37d43db8df8889313bc05880750ad2159c3808e04882b02c403a86890cf6105422487b70f621efc277877b0ee615a40ed876b0ad637ec6be8df908d63c642b585691afa1a1c19d93591a6d11ae2b4856b06e20e441bc8c432476356a224c415016201d438085690ace15ac6fa80750ee6076c0f1876b09ea38143448bd124da1ab41a18d0c882b01d433c80b10ef21b6c6f680750ad61ab420a87bf09de140c30d8c32882b15ac2b38dc500ea1a9435686890ee6076c0f1876b0ace13d4207cc371782340c6eb83432a59079e2368539103906d6207847281631b6c36785670ad2373422481b5094602c20dac4490d9e06d40fb846b279a161a0dac44b08921b3c03a85670a9206d43c2867708e6105454d83ef00ea159c2d985d31b22375436086b51a06375c27a85e917820d0c0f341b588921594251853503ea07e40da879509ca11ca224c4490d9f1b3c36dc4c100e91b3e27785830452246c03a86890ee6076c0f1876b0ad635b45de85011b920d1493646878ad215ac6be8345179d186e0f1876b0ad633fc6b6951f177917e611383de8ba7172c330459187b2201c37a45878192080c0fe85650f2a161c1f6841b082a01d42b38a9b0936172c3308dfd1b21161e276852d08d91526325841b08e50ffe1f785cb07fd151e0c5802e8a7307dc23485388a8b0cf493744f7ab8e16ca245c46d08de1e2c207c1fd09d90936236846f0f0a4eda058c5310a661e149e040a39df24a6a04cc1910d9d01d62a280a30ada15ac2b380b1013201d46f18df109461554a4c40758a8e13d427980750146151427880990162159c9ba824d103a11b40fb83ed0a6613dc2aa8ad4849b02642a293750162028c2b387850a6215546ec40998a8a028c04c856d0ad215ac2b38df51bce13c427a84f31b4e2f44702824d103a1914701848709162d341558d7e81631514051809900ea15b42b485670a8e13c40588de71b4e13d42798bd11c0a093423784e1081d09362b385690ada379c0648b4d090e0934701440f8ace15a4561856d1bce2b143b5846f103a13943c28da326d21a1c69c82b5276a49aca1640b18a8e02c403a80a30a8a151c2b3840f08da0fb454d84f6881f01d405185470e4e026420785690f0a191425185311fce3fe425f8fc91f7a54ac00190168a8f15ac2b385451b89149e3d885268a8b13bc2a2854f0ad215ac6e1454589de15a42b58dc3014615149e18d9a8a8b13bc25045278aa255e4a0244f788da2074270841b03ee14e424dc71b0e3e16ca248c6451039028e27b84ef09ee028c1f780990ada15a42b3849b1f7a2a6c6e68dbb089a13d427984f1094613445e08dd71b2204140208491085a055419e8fd71a5a1394198449b8132126c2588ff8893715b42b380a3013240246dd85691b9a112c54d8e2709ee0fbc03a840f0aca369424d901689ef159c2b58dc50132028c48d848f8ee6076c3b5856b1ada14042818dc9091e2ef2250c56d0ad636da248c77303b6078c3b59478891f0d14934448d89e2369a245c77303b61dac1a286fb100e383222bc0c908e511262b585671b89028e05185690ad6159c6e2854f1b850ff60498454849b079c15683451afd079e3b981db03c61dac93841b58f16119c27640a38146103c0f38fc9249e21bc2618099036a4a1474d41e78a4e02647fc41b5897e02647de40b18ada159c2778dba814715a42b384ef1b99026622b84490162103c04c824d014639241fe8fab036a222c44b8f4f09c2079a0dac24d07fa3eac0458e1d0cae15b42b285670916123c21580d300b200fc58f80ab02e605b472181c7036a081c7c184690e6237021fec24d1c3a195c2dc856d0aca159c79a83fd0bf2220c2158731111a3e0c2478059007e071c0698073015205cc0b695588147115c2078099049a028c7d58f3524ba238c4768ebe8147115c2078099049a16e424680a31d7d123622b84490162103c04c824d1d7e09347ee824d091a0a1402c842b07da195c2dc856d0ace0bfc76d8813101e224c473848f2996034c7908073047a02540ad802f01ca50d2246c285049a195c2dc801500823a2417f8edb1016203c4738eff2996161c2c5858f0b223c843988f8319e20d6479f80e70581115e25f844988920264207845709623fcc4478ed288af103c2dc80990cae1cbc6d2889d116e22e447489010c36163c91b84b11ed91126058840f0132093432b86150b7215ac2b38fb71b4a1cbc7d885f909c23eac224842b2b36372c6e28dc70f621982224c40f11ea0262058c40f0132093432b856d0ace115c0588fa50a923bd2058c4570132) (ReplayFast.packedGroup 6 0x3cf4a3382ff0cee315a0afccb307920b9c0af817b18ad067675e8129006a525c075804f000a32cc1e383c927a23cf40af817b0a8e315a0bdc23705720adc12789c91ce1057e1e483cb189e0adc628412981d6013c00283c7078a391c0e18d0f283e3cf478f834d28723e02075c0051d7a1e243c081f103f20f241e585390ada3e047238d0f0382507c2ee8f1f04f209747e08bf5087e3a7c7da85370b0632d429f8cb6809f0b5c0028ebd1c3a32cc1dd83c907960f140948f3d06163144634804f1c8e343ca0f81051e3e0d341a7828f1f020c340e08fc717c6171c334820f048e06a440587f710661f3c07582be809f0b5c75e8035048a525c1e283c9061631a41e58c5102523cf416b80051d7a0f1c405880f106e4974473804f001605ec07580e701de3a1c0af8f1f19e250ec1368fa91f8217dc2e18f492682111c30e94f906f21c240ea415f9f5e0f141e4830b18d2273c1e58c5102523cf40028ebd1c3a32cc1dd834d06a20a4414782631f020c347af8fc70b8e095c19085e11f46138463784dd115222943ff83cf11a1013e40588331d7a00d4a4b83c507920c2c63489cf079631440948f3d05ae001465982371c3a0eec15f87c3171616242c6870d0cda02f40278fc71ebe3eec0ce8f1f069a057c7c0830d1d0d067675e8035078e33c4a1d8fa91df23f020afc80d0f8e2044425834f052206741a485ed02be1ea4946419d8f4a524c3bb94fd033a1ffa185c1291e7a3b8c659412985ae001475e8cb3046e0f1c1e483cb078a511c0e18faf006a0fa433c8e87060e51fc1858f5f1f02198c2d48fc704da171c1228f1f1016204447781290d025204629468186f20cec34c412985ae0f241e28c6906ee0de45f186990252524c5b3467987920f1ca238faf1d7a070c16b83c501d2523c7af86791f3253f448a81a128ca3f1a33cc3c905ae19dc1e28c69000a1e043c7870306121acc7c0837918e919de1e483c7288e3ebc1f48ebd1966070c01a949701d208dc1e583c5048a202c40987c30fce093c6298f5f067222ba002c005078e17741e28c771ebe0ce419d8b690a1231f22eeccb30ada070c7718f3c800b0f1c1e48c670ada070c68780051e7915b675e8097050a5294a1d8fc0800b00141e483c718ce14e47c08ebd196615b416b830d05763f1c41a8ecb248e000412b85db1f7515b61e483c71d7a335c2a3c2db1ebd00161e483c718ce14e47c085471e7a00147af454781ca0f1c1e49447059a0c1c7d780e91d0d001675e8005078e0f2407382db1d0e335c1868fc70b8e249c3f445399d7a0a0c13a8fc128763c7a250c5c325523bba24ac3851a8111162ed85ee887f391c44d8d0e88130f3480c432781be2c7a160c21504322bc20cbc85f0fde0d140a19400822f17ec310400d801a3b5203dc7d70229003600682c10ade01462ba95a2801b00342de8010801b194403d8011001a01447dc89251fc60b0426585ef11ae238443a8815049200044d784451fa901ee00680511f721e443bf842b110a1982028c5c9007a0b040088249102621c41fc842b085e12547ea404d8ca22cba006ce5b087e3ee44d78fd5001a3f8ca74900d1dde20343e38ead0021003621f8fb9001a171c2629012801b396c03d843f1f7226bc7ea8035058208d41248051001a01348094051898e3a5a026c539058200d4124881111de204c3f3880b112e495403d83e5046a388c2b785650aea128417f87cb0fca50d408b869f0d02014c028804d1f26082c0cb87cf100207a445f884f108e2bdc1938ecb1e9639cc98b92f51fea3ca424e835908123562006c813135e3f541f285dd09421f2c029800c887f396c01a82c10b92092440988711d810b0616088891fa90b0633b856d1f7200f41608011001a014c33c8f2904f2151c8068b77087d19e60068053002219dc2b68fb9007a542421fcfe308b610fc951890c8cef15b47dc861b886600422eec4cf1d2d15b626282c1a0260b04794827904ee403472d856d05ea3dc22b6c56d1f72161e21d88848adb15cc2ba9469085610b4a728fd48583404c2e395091fc6161c01c82ff0582396c03d856d1f724d94760456d85fe00e425085c7046a512ca848fe307ce1f0c78480530f990b06809858705fe12842b695091fc60f9c29c85c70112186c7a586770bba0b0233bc2ff0072171ca25461b81120bfc01c95091fc60f9c29c85c7046a0d6413885f70bba2024a2545dd899600422c3c5870ad916462e394630d79161e74b811f1cb60224022949e8adb404c2e38f9305020bec1418e5b201a4a941468f090022132c2b68f710dde205c9bc456d885610cc4428fb88a8f09e413a85dd2019128607480e7094114e6334866709433d2c98b8ff4891f1e7c1a0891710be52bc42e448d866e0adc366870b091a241c921448d90862134ac3446b8a8608440624449873e4c02058c6b50d4a16ca03ac07509de02c425044158aa2499a0c7c18f0a8d076e01f8f7c80eb15ac2b3856d0162378c03a86890ee6076c0f1876b09ea13cc5e48def24da0cf4ad88d32881f1d4c31841e789360ffc29b40b180ea02c4380846b089210543be87790ef61dcc0ed81e30ed615ac2b38dc515362a7c34484b309ea2d1c0f381b5081e112c20d86c10b6511ae05887bf0f761edc2b584ef091e3c2c6e485e91b8d1126058844908d612343df84ef0a06))) (q (q (ReplayFast.packedGroup 6 0x1e7434487370e0e18a448a47378d961b344e84707842e15f4461890b07da0fbc37b815d07be24ac0f78475128519c61f683f10d961b3447d449f8f0a1c143c1879d0ace0fb41f783f102ea07d40fb84ed08ea127c2a18961137e264c4d689ab042e0f0c0a186cb020d127e1f6878307e207d427681eb0ef21c14344846b093e24249888391118625844df89ad12160d145ca449f86e20f7a062c689018a1e742bb856707da0fbc1f8854311da25844df8099279614c410b899f02ea07d40fb87830e0a1e141df847509da26ac4d681430d96041c4c982a52a060d1478741078c7e32f2062c79d005216ac1f783f1018a0a94484826f00060e643b18b6912c2185404c8217136615f43848b6a80070fac1f783f108d61c1438587090e0e14c452a8ac91366260c1cd873f020e4824906920f0006127a062c3ef07e208741c79311018a230446487050e1223fc432853112e2260a331c0ef0d1213044578671020a1e741f683ef13be1cdc988857d1212086c10b8931056255943314737915e1e7446088c911fe219444f821712e2242444c81850e6e18645a6873b07060ab452e4971871e540c55e8ac8913f22bc4c187090e760e0c1c789711212118e0c2889881df0b5c26080ef115e04dc44f8463115e1e7434480290b562ddc29e8ac91306085c51c8345054a242450383a71132061452a825d04de431a51cc3ed07e251eca9c8abb1b5a28e25bbd0f5074e4c1c484489f915e1e7434480290b56227c1c1838f054a24241378899030a29544b887090a7a085c866857d04fa2dae9f388c0913f22bc16b84628ce314f454b446387d627ac29e8b8a81df1a242bb82d707e21324231837106122dac468910b21ae03bc2358709113e19c2235c46b018a085c4b04b6b8f3a0fb41f783f1279614c40fa87830e0a13b4197846b135a266c4b089bf02861b2c19e821729b1118e3ce857707da0fbc1f88b6b21e243bc74090f321ea150c4768961279614c410b817503ea07dc3c187050f0a13b423a89ad08c626aa5b5c57716d623444d383eb21fe0e6416b8b76971743fc5bbcca921692dae1f783f101324f2c29881eb0ef22ddc1bc8b6a96ef267c1c88b6b87be24225b4c3990706267a5b3c3910bb91cde39b8b4d8e161c2452a4b35877a0f0c1528a0895ef2ac445e8a0895e315744df4acd82620c3a560d157234e09dc84341ab841e05e40d54abd8e121e7c39d4a71877a0f0c15289fc94d707ec3ca4a67807a17246888658948b1b641964a3b830a0d9a314c2c5065a0cac3c1862893c7070405449cf91ee29fa4e4c6390c6e281445e8a90935f1784916497d948a36b4560495188fe23dc54849038a76150c29e89029287278c06089c4924f0cdca8e49178556242248ac3c1078627fa487c3ed07de559247ac55511e92426011801b005a00a420448f787da0fbc45948d191da23dc4e142a591a20a9453347398aae22ba38dc7390e351b3e5138a1b0f3618641cc86ce920f28ec6d68abc920b07ac1ef4903926a22bc4a8490184460eac97f48d1853e234247bc8f715ad23ee4cd8dad135923de29f8acc91eb0fbc1f8949891db23b42a08543158923b64db853d1365234615188d091d3070426848e5826e1342468c943117a29ac2408a708aa7154c45748bd8c9a0fb41f780cf08e922ee0fa81ed03991d8e45d876322e922ee13a8283237522ce322846c915f061c9e5489d819e498a44dd505173603f4933489984460e9c0e64849842e2bdc424942c912b4c0c18c48938b9618b2172c2e505f61c6a172c89321760b94855489385c60bf48a348918e9a1d143ca488f915a3f8442f853b1216552c268488d89f63ba2445c14b110721dc198487b89c2134243bc5e50dc63ba2436d28703951b5e2f286d71dd1210e29684d0906b191470548218c02180c3ca481782820cf4a0048098a7e3f82400c59928dd1fde3fb880106720cd46774807a43a54d48b385b722c920065c4833317591ffe3d98f388fef33845cc833f1a351fa61fa85db29b51f9601b83f88faf16ec2ed8f0c8f9b411c0d190b68f97050c95394168f871b8c9d34547a40e151c84347758c1a1dc629484548ed70254308826e889f14a4227473985d20bec17f90d48e371c6c17382f923951c6e87d82e121b51bd636595b88db705dc1c281ac8d9f150498d46bd8c8a107423945f98f7217e235ac26b01965162356c339270d1a9615794cc8d3f09dc6544699869a3162343c57326f91a0633f82d48317062c25485328cf334f45ed46778b923b0207bc04101ed19ce1e081410ffd19b65e08663aa022eea314c1f506d517763cf81790a823b0a2b6c7a32aa1151e13f91a6891b0dfc24645398f722fb2223c26b011a554a051c5c3014510fe3258ee88813299c532802e87d325f44bd802e879f0f3ca9b8bc4879f0d041a28b8482cb05941ddc21527410d460778672869f181422a4349974a345419a8cea86434eec103430b8b5a167c31842c7a09209d483542bf850e40ea15cc2b919460de463c42b9871e0dd46ab429188122daa127c5c90b7a47ba123c5c10b76171491542458b765582051c035050a028a0eac5ad0b3e18a20cec597084d05ee6418ca1068a2dba0afc23d053904a61428c8c81d70b1c195404fa0c646d48b382772135001675e83c9000a03ac0278129292e00d40ce8e8702be) (ReplayFast.packedGroup 6 0x33ec921413f8b5e16742d585a507da0fc436586cd12fe36b44b641278d221e7c1f083eb07e24fec10a953310be216c247876d0d8e1b2436687ef1082213430b94ff024e14ec26881051ba20c1418081dd027e08d413c859506ae20e416140998f3e16bc2ce85ab0b4a272c4b289f70e6e54ca03ec003072e0c4c2d7859d0d8600b42d583eb0b4a006c1f8807d0276134404c89cb12ca27dc4c895630416042c4f787fd0a9e27aa04cc3eb0b5e167400186c307e2006c189802d00fa04ec268853b005216ac1e682a504de0e5c1f781c7076e0264156862b08d607944c489690d22481c88c82f322f507962a285af0b3a1b0c1d981e488d7186455143b3876629c44fe8a23132e286c31c820b0ad21c249ed86cf1232247c04b88cf11e25644375865a87670d0c7e641e58a8a341c4df8ac915b6082c085870902f2186460641c7855a1674001807d005216ac1e682a504de0e5c3159521212501f601485ab079a0a941378003072e16742d786c3005a1ce4111807d07be4bac3cb87790f7a4fdc1699235139627f450d8a11143e288c12e853d0c7218640f2407d8b3a000c01485ab079a0a941378195062616bc36181c7076601f42358aa7005a008c014801b142e0d0c1f4446b958211ac50b407d8b5e16742d583eb0b4a272c4b289f706861a448f991a7240e01f484341c787d60fc40e388e888d71a44553407d806e01f21d9c59d0b5618c21cbc0290b560dc423582a5121209bc2b3846b121200a42d582a504de0dc41cb839506fe26442a989d48627000c189846b0cc60e5c1ca83b31321198e01485ab08d60a94137890906e2159e4e58383073228444cb8553a7ee1de45f6446b87160e3c4e543138626000c281846b142e2a7c55389a7124e28c2235c313000616bc2ce86c30a060fc41f7802d26120b4c04c83eb02e2158c268431386260ece48485af0b3a000c36185ab0c620ecc11385af005a00a498482d325320e740c29574876700a42d582a504de4a6450b89df154e28c434883370a8d0c4e1e680030b5e16743618503005a0fbc1f8831301321ce416983b3246a287c9d28996862716bc2ce80030d860fac1f883130a76234409584d086274c1c5698a1f158a0c4c1a08691157a503c92140038006140c0018a9f0a0e11ac2a98567117a0a8c1508b2e8acf141c2b382af0cc60e3c9838903090a11fc4e74663805a008c014801b13b2121449c4567879a01ac15945538006141c54f8909055a154c24284891511154e155894709062562235c003049b141c5468a9f07da0fbc23b8485049a2ae2231c8f71355041e3de95ce8007000c0838a9e86270fb41f886cb0d9a241a083c10715560c4c2b384ef134e13fc116854507d60fc42a981370aba1344231849f0d122d345518a7b08d62a9c54a89c90bd21b2c620456789fe008c00d80728a8b1e6c3cc8ada893f0e849e44463877a0efc1e182a51212118c500446b8ad615a455d445f8bd21512189c3131296506c4d3431389fe23dc548847b14f50936ab2895c820f2aac0018107153d066605c80b715ed041e277802d004600a400d8aa707d22a544ef8799041615ac0a186cb25260a944848a0507864bac1cd8a4d0e1605dca098107109e2a4446a88f713922a8a001c15d1556000c2a1879d042215f445f884d07de0fc40cc824d054a281454b8099149a504c4ef42b187360b14189424da8d60d1455341998a861e74108857d119221940cc8e39121106660bc85430f3a08442be88c111fe1fe40cc839927e6576c15682ab12b106661e682a50a861c243ce817908be0ac42a1879d042215f44628567079a0a9449c81990499117e2d7859d0b5616944fb42b1842215f44648567138a0f0c05b892b0ce6050c4e8424d856227ca0ccc9c5078618e439b88d282bb00b4011802900360fa2001c02d004600a400d83e9154e085c555879d000615dc2b383eb07da0fbc1f8815d0fd61fbc45188c30afa14ec26881370ce223b404c93cb0a6209344cf81f50f0626ac59984ed08be505c4d6415d82ba06641f683f11b5a50040a18a948333000c1a28909033211ac155893488d7122415689ba833304dc1d3831882bb205c51840ef87da0fc40a1814112f9000e0018aaa818b0aac4ae40038d1203bc33184c1018a000c152815d13220fbc1f8839128d6150c23583450e0a1c24298898282bb0fbc1f889bf0722150c23587050e1214c4564400381de198c26080c50f3a1a242bb83ef07e2127c29888d1000624246c3931111862304464890b11fe21940ae89bf15920e4455e415d82ba258433883450ded05761c89339157a0d144c1400387e20fbc29880c50f3a1a242b3800306e21c1c3bd87bd02ba26244c1896112ce26143848981070a0f0c31c88bf119e1b2c366873f12d905763de837107e20fbc298879d0ace16bc2ce85ab0b4a085c2be88bf0e760e140cc89f7042e15f4461890b0f7a1dec0ae8b950df21bdc366873f146a28fc27885e9145d1cfe1f683f11b5a55ec529415d8ef60cf40ae873f140255ec4ff473f8ef60f0c49580b5018248e4527957b14651cee4df8993136626ec33883c30e1256ea383c0c513220314344800306e200a42d5838507be09bc4ea81eb06d9127e2bb85af0b56127c9e588d10e4a2594344870508d60dc43c287790b5e16742d585a513220e440cc890913ee)) (q (ReplayFast.packedGroup 6 0x18e41e1823f047a06441b4836715961c140ba8569204919ce4c5867115c20cf410987a102be0974972882d108a50b415b83ed144919c611f802b047a00643dc85f90b5e2fb41ef8a45131628944e0813b03d6290c0858367066a0dfc86e4663933a027449f465b847e2b322d7c23f0b5d196632c865b13a60e4c4ce465b86f60df44c74659938e283c1c0899486ff0dfc4e38a0f070628921bfc65906fe0e544e9465993f20dec530461786ea24da2d5d0b905ba4512266c6bf2bd1057e50184cd054216ac0af847f0546255a0afc15f05462aca266c4cd14060a8c56782a10b5517c6aec83ae8b5f1ae418845ab899a280c0af85ab0b3b16744a945ab899a280c0af85a589121204557459d88fa25322cac137039515ae2b589b915ba1774563456b8f5215ac4e08acb02f23b0a2b5c619131e17744f445678ace263c1bb89d28acf0dd41c6899c8aa7275c53b8383148d151623d84871565147604e83990bb9133650182a1140613fc4a4815f092f2a3c23d8a7882bf033c326815e89170abc316446b8e2e1d72231c23f0b3e16b411e8311055a45248cd86bf04f218ac8f24317826e0c5a230c23f21a60ba4856430182620c520c8c1910601117e11f823d07464c321f8c22525c50fbe3c1877b073624141b543ed8d9a05043f788451216058ca1686f7020a502a1abc3ab25cd0a2e0bf871106ae0a2c413885287d74fb46eb43e186d60d9c307849687ab1bfc38087948767162c40243978b76014c28e85ef08fa243495183f8862736c461585411b4d0c162ed85bd0be10c0611f823d0e460dba158c20f041a2502152c5430e7903162e283f88037201ca1a4003854a031400d8003056225644aa88f708ee253a158c2af121e006c0018ad108ee2ad2062c2a500362a8c4a88a9e8037000c2438003054a0c04241895480070314037801b12f2142400140c580360ac44bc8003018a143c54243038f6a1c0a180c3ed07de11e424195651561006e00d83ed07de559418082af14f62a8c23c8a90860301bc00dc2b100350b0e3d68b5e80471e143ae401b8046006c47e42b18a0a000a152c501000509361de81791d8d090e36c8330848302dc9a995da846b0e745f641dd8d9a0cec37b41c78f061d720ccc3771a3905763d0845e81330854706400380062a9a014c10b17bd000e01484f107da00a41f783f10916000caad402980522a52001c0030a0613fc9938023003608b40394029805202642818a9e813302640ae84851295057604c80290a0e03164a3847f091229fc47b8a88813300a428183ed07de141cab2955a80fb1584268402980520572016c7b1265500a6001802911ea2a5a014c099005a031400181990fde217c01481dd122e1e94266402980fa00a43d2834507b100a60a1856b0051066604c8003005a050c062856b046a071c014c2a512120ea497583a900fa16bc2ce80290b5616944db8b3512aa28240bc8199100620bc97f82ad04de27bc0f58ad117ca4b9412e8a58838f1afc1f583f1068a071a11ac099000600b435f814307d60fc40ee8917038f374408281c709a10266269857701320796037851083bb0d14ac58908813300b4062800303ba04140f280991269079610b87a30286260446187ef02c1077610b87a30d7e050c2b583eb07e2134429d95a911862324452941703ca05e40ee83ed07de02d4230846f152107964618845117e24d40f282350f9e02e405b89ab117a264a11ac17502fe267c5b19453056a50b44cd41e5877a0f0c152899283bb551433983bd077e0f0c152890914020ac44ff402d805a285a062c02d0006285c2b083eb07e21afc472402d82ba050c1a186cb000600b448487a5042a1f14062939f01df0d0c3f7890b02c60bf437b40c5842a1e941a183eb07e20f543fa885f10c6041448588c50dee1a24268853b0ac2156c98889b6805b000c014801b005a15841d580c503a20aac05640c5800600b42b084c90b560eac3b0859d055a18b2016c003018a00b410589a6805b1b2c1a1814305ae006c016813b01de0f3415280290b5609bc39383eb07e2058c3f587ed0fe6228c41f89112822505c0e384d10d1251ec37c87a103ba277c1f583ef046a090c12081e52192432c21783f90a2a565a11ac3ef06060c1485983931b510796121824104ea0c0421883eb07de528c46b88df112e21c432c83f921f907762ec83eb21fe42d421785bb007a3c320e3c55b153d03be1f583f10f46085ca6c81630d121fbc26888c30a7656a2062c10b134d0266244847f08c626ea03ec20b042624d2001c07d13f6000c03e8a2715c602644c6834301de16bc2ce86c307d60fc406289090f4a077410a838713860f543fa8863020a2314268853b0aba4c4456b4127873a28ea062c07d024e031456b41278036026401182ab09fe01ca04cc07d013103161568adf0912031204cc503049901f62d7859d00061b0c189807d121225d404c81271a0e25a410a950310be218c3f788c5038e287c0f2899709de4a4c50c41e587d60fc42ae84d109de041409f8a18838f4c4429e946b14361ce44cb412780060c4c03e890901321e7c4ba83970b3a16bc361812713124fec42f88630fde23140ee89bf038e1ce456993af1591077601683eb00360fc40ca92f7027654f20e3c3eb07e22bc426884ef020a2afc09fc1431ba1049e3cf8127027e) (q (ReplayFast.packedGroup 6 0x46e001811a825f000c09747fd80064af23f9c00327551f16001930a8f73000c963479d800649120aac00302a91db60018bae805f000c01745b3800616ca3b1d5cb20950da611f836914551cfe3da927e8e7710cc3f2473984f20a148264737a06a09fc88d47078a7e366237ed17f04ee416a37cc2152b391bde11e959287ef00dc1fb46f58cba197c364c1f914d51af610c83d885cb0dc417246718f421bd2335c7172b0919962de94948cb737fcabe46599c36026a30bc0cd0d7909162e482448bbb16f402542c1843a0b022d7c08b2aad03ae0a780ea8ad71eac8fb400f8066003a2b3c5412a25154e8de845689170f345a944638f4a1bf21f6c3372a910c7e3cf9532851f0d149574127867a3bda077c4f11525026e14781270abe2a6c04d83ed055e252204dc15f063e277412e823d01de44ac11f919722fa0fb432880d3090a509c830809b235a16f42ed85ef2336238416d8f0287db2774077823d0b3e009c2d6862d2532424a1b9c17f27c503be11f823d024e4c344ee80ef06ea292a077ca65055603ba18bc0c9103903be07783ed062e0dd41b984630ad205fc10c815f016e0f0c11f89c70cb616bc4b189f50f4a0d141ec886303d205040a189cd0f862792231c0ef062e0dcc1ba812709161ebc14789e9261e1afc4e34317862e29921f6c31701de185c4a040ef89160ab411f823d024e4c340778a5f148e274c1c385af141d03be11f823d024e4c34077896f062e291c32d8462862f0ab424540ef851e08fc11e8127261a03bc3d1855f14ad03be18b823f047a049c986893f09160fb40778a28862f0a3c11f823d024e4c341a28901148d03be11f823d024e4c343e18a510d96050c3d7828f01de283cae78a472afe1a2418b40ef842608fc11e8127261a03bc42f83d9055a291a1f6c23f047a049c986893f0426122c19e82ad148e0f6442f924b07da283a267c48914ad122e147812712020ac2231ca0f070e274a1b3cba10ce22902147c28f13490a9601580190a0604ea147c28f129227740938bd3054a08fc11e930d0b3e16b41b38a470ace122c84942a5879a0aac147823f047a049c986815f004e006449b893f01520a92147c28f25d608fc11e8127261a292c23189dd01a6009c00c80a9041a057c05b823d013a40dc9f7446381a6118a246ca730bf228aa231c23f047a049c9868a4702be009c00c80a913ae0a9612e82a486d34c244b9428f93ba0a3c0af825d063f08fc11e8127261a292a147c28f13b90ac60af828d05650a3e11f823d024e4c341588a57063e291c14782af14b6120c0378a48863f08fc11e8127261a0aac49f8489055a296a158c31f05622f4c1b3c23d07020abc2cf85ad0c5a424a18fc2b1047e08f4093930d063e0dd432c958b13410c7e11e912b047e465c093919b05b6265435f83108563009c00c80a9051e2694152c23f047a0e048be919720c202744a086c9127a0c7415b846312750a3e00c8027015208fc11e8127261a159c83089a5013a252212fca6f128211fc534412782be2774093825d051e08f41859093235e097ca134127824e292a12fc9dd04be1864120c2af1541049e147825f13ba08fc11e819106ce12340c28127048228dc4cc820f0a8217745bd936c84830a9411f823d06d21de41b381850322097c18f853b26560ac42a18240863f08fc11e8367030a0c7c04b82a5024e097c3cf817506d21c140c8828f1d86133c157856a899f1e7c9b7873d043a085449089b512be219428783d3067626f218fc4cf054b2774093825f0f3e08fc11e836703d60da43bc8705030a06441478027003202a4339903710ba23fc39e853b0b060a94158c9b10a7a26d2152c73d054a09062a08ac2824f08fc11e836702ea06142468191051e097c4ee812702be0f0c013801914da28ac4d085690a82154c4a080a905620274120904f063e41c22a9c4cf047e08f41b3818517a5133e14789dd0b3e16b411e866b21250a3e12f89dd024e08fc11e838f0732154c51d89a084bf2774093823f047a29dc12f8375071a298451d89c084bf27740af812714ee08fc11e86f704ba29840c88367091a06145658175148627042b4820f04be2894199828f10c60f4212fc23f02be277437b825d04be0c4435c823f06220c3c53084bd05ae1234521812714ee057c1198ae10676133c8e09149230e477c8ed82510b92199237bc12714ee08fc11e917d232e466c18e8a430bf24c24570834513151bae51485f914bd0a3e0af83c3047e08f419991c1230e466c18f828f03d11b3e42d882910c60f0c05b82190bbe0c8e19181e88ce71e7cade8e39126519c619c833b130d158e27f85628bf308fc522448d847e08f41b483670f0650ca093c2ab024d0dfe4e389f5091a274a093c15f047e167c2d6823d0d9219c41bf82ad147a17e40938a290c56273430c838304ba46ba2fcc67106fe1b2415689990b3e009c2d6823d003218ac05489cd0732424a1bfc23f06fe0c44264830e86ff0ab41bf867314410dfe15685b1047e00ac2cf80270b5a08f400c92350d861ee42fc8bed07be04ec0f583670c5602a41bf90932aee0cd44b14673a5d624ec2448a1c8ce3256c3648a430ce216c411f859f055a2b74339865b0d8648d451246c9847e0cb4195877b0d8f07b41ef46739316084c3388ae102be02dc3638a610ce627e2363c7a102be) (ReplayFast.packedGroup 6 0xede11f823d238e2b044e682b713a50d56013801901521474267867305ae026c2cf85ad0c560edc1a5835522ae481c8438f4525be3bba1aac2d70b3e16b43158027003202a4267802b0656143c4c7815b021604ec23042a5804e00640548117099e14742cf85ad047a1e9c3cd8325054a18ac4fc854706571b0c37b42a5804e0064054851d05ae026c11f823d073e274c52b866315821b0c1528762864b19cc16b815f047e09744e689ed056e0a948e3913b06470bfc86941e382be02dc04d837107860d54428885510a6215c422882f0bbe0c8c0f1877306490c8e1918776822f0c6c26781170a3a057c2d8823f0b3e16b42d3823d0bf227dc339832d065609743c181f506de1baa267c1170b6208fc2cf85ad0b4e08f4267831b148a0cb41958ad90f0607d41b786eb13ee509c41544cf822e026c2cf80270b5a00642678335067e28ac4e6888b0dd60e741cf80a90c56159a445c4cf066a273451e815b0a3a0b5c04d815f047e08f412e882b0d2621f416f82f72185133e08b851d099e22d4284815f047e08f44b1888b12d522d60af85b1047e167c2d685a7047a29044fb888b856e097434982f5224d20ae4a4851d01360dc40af825d0ace4b94349861510560bd449647c392e60ccc4b5476594820ccc53944cf899e143e08b89f50a12258a267c1171292057c146809b05660f742878235099d143e0af828d0566045c4a4809b0b3e009c2d680190152159c315839f099f297c52d896f0a1e133a2b3c23f047a159c17a82df2072449c13f91448acf1474349856704ee18fe13f917a8acf147411f87c320f1045e4a4809b02be08fc11e811706820cdc1a1836907ba18fc2b3869105ea0b7c17b91272156097424b888b0eca40e404e89988acf045c19b83430c7e14740af869304ba222c51e8337068625ac2b380710bd228b2445c23f047a0cb4984832b0f0654bc4b747c38a3a0b7416d90bb092e412a349c23f047a466416d91388c7f08fc4e6930912c5159e11f91d705b645e21bfc1430fe9045e460851d047e167c2d6867306fe1a44349811705fe118424b862d0acd125e04d80270032278a08bc37f013608fc013801922760bac230811713c640ea08bc37f0d261a44460859f0b5a045c3169154822f08fc89d911f0a3a19cc0108019022e238c4759255106e21c47a28e35056e452c4d7914d086e01cc44584971479159e17491c520de22d4777437f8a3a23044a4815f051a08fc8e3915705ce43ac15982d7047e00ac00c837f02764c2404d837113e227344c787a1056e08344e988c50ace0e7c4fc437f8dce026c11f83ab06fe27e43e193090656258c4f2863f0f3204f410994d89183147404d823f004e08f400c88c1238e455c56082e70152070487548c182be147404d828d056619cc12e83dd0b3e009c2d680190d221b0c3b280a920761bdc331839f0c551d9604d823507562982361c51d0ce6026c11f8027003209dc17482ff20de278c2304673847e08f48ca93f522510dfe04d83ab073a0dfa2cec8c113e114762ce86730a02141428e46738b3a097c04d87b524fe1d4c185459d85ae097c04d85b1047e167c11e92f10d861d2c2ce927f153619cc4a4451d8a3a2a1c567848512ad19ce2448aa08b3b1d542af9327123607ac2f8454588aa207228ec51d12a6120c4a2451d890e12245414497927a121c516425f929214742ce8545092e0ab412f45a5847e42ec86d82db21d5125e27f84968a3b25242ce851d0a8b2acc2a28a8708fe13fc567451d8a3a25249a285a48a3b14744a4823d047e0f3416b809b07720ebcaec81eb264e1696547847f1535147650a88d10136147422f83ad151e252423f847b0ce61d94474894908fe08642d2476594ae13fc524467380560084013801913da13fc4ec45a581360dc40af88c904ba1d943d294f91056213c9b58177136a14044de451d91a2252404d851d0742169454789490056008401380190812292c4ee82190f3e232228ec9490a3a26a423f847b136a13fc4d1451d929214742d2cab708fe11ec56a84ff151514764a488d10a3a11ec23f809b06e223940c885a510c619cc4a4847b11a223a612f84ff14c51696106809b06e21fec2d289d714da02742a093308b4b169404e8b67150213fc56148e5876a026a28ec94901360ed40c889e113522adc534851d155923462ce82ad1541232604d837102be09746668d1c8b3b1674464894d08f213fc4a248c9890e120427f8a7c8be705040a185f2918b274c0c889e88d9f0ab41d7463f8b62167c2d685a70d961b444fb85f913990dfe4fc837f1399169604d83b50322057c05b83c313d2263c4fc89e113ae15a43848179041a38e431f879f049a216c09e88cf0d8a1b3c19889cc8b3b16942ce48c184ba296a238c1f903e2571202ec05d1c1110fe21f84392ac910fe0648471087e11ba45fc7b32a6122f63f981ca915f21040e548a3a2be0bac89e455984461ecc1d581871c4a15649bf481b819a00ba2fac78b0efa1c0a2f9c81b135d16162fa85850be503de2f195c28007000c07b40b1800602c20f3c00303cd076e00181da89ef000c27b449b8006126a0c7c003031d227e00192ce9083000c9c4483f80064c52369c0030da520e6001935c8d47000c35146ab80061aaa416c00329e9209e00192c0900b000c9c548038006368a061c0030185)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15bc64e8d7125b237641c7845e87cf0144264853b00a2076409b84c702461c9c3c3877f0ae215d43ac875d29ce0da40e083a507ce22ac16984611d9e3ad46d48ec888c3118417490051f96299c7f744619c7a3d1c7a18f410cee1454ac744418ade110464e8051020a240431792d91bb204dc681839508bf3e740e0811f1cc911062b88575088211f46dc853d12023702220c56f0ae2240497c420597522efa0ecc56f0ae20d541db8c3680a314ec0f981fb0ae201440e58355076e14ec0fd81f300a2072c1f781450f2208142b785730ae215d464e8dcd1baa30dc0d281a31c8a1104a7383690ea6394c73585150a36396498b84ad1c7a00941758d0307522d8c6b885191aa2076414e8cc88883051429d81fb03e601440e5856f186e068c6ea8e650cae00421f7c56f0ae2096612c8dd91b9a150461b425988be30f429e8c3483a7194c75140518a761e1c3bf856f0ae215d496981d300a23a3c12c875907de11046e643ef80a21e1c0e9877f0a7609643ac85710aea4b4c747835707de373c220c5150e590d5e2b8835687df1e1c3bf853b0ebe1d647378ea30aea0e941f7847d192d0fbe2b8857525a63a3c13c8e77011209ac2598e930a2a36e424082a1167509660e9805107de3a8a028c1d30ae2025c29d8791040a15bc0f981fb00a24c5c12c92f908824b646ec8c9d1b9a15043848c37039a0dc42308d031132127c6b88d5103b20a2c664825b053911867aa82e71dc111062b785710a76074c028825925f215c42ba84610a7a1102230c57507d1117e29f85431ba510262b78571005700ac68442598f0e1dfc259875880a3074c2b8857525a614ec3c3877f0ade15cc2b2805108be387c7f583ef0eb21d7c35f86b106e23b2412c8dc5193a36ec6e68dd51bae340c13c85170f4218dc36582e71e4a23547a1884f06b24aec6a842598ae209641abc3b706a9096622f85710aea4b4c3c381d30efe14ec7f583ef0ebe1d641b886b10d7e1a242b7857306ae5574204857b27da0d04262888f04b2195c6e3445f83a601442b785710aea14546e78dcd088311f46dc40518a761e1c3bf856f0aea3ffc1f787590d521d7c76784410d7e02cc1d282b10ade0b9c7a382d3004a533402882791e4e0a8413540b38ade15c41d7842905ce3d1c1ac8f2704f202cc64e44418f0e1dfc29d875f0eb23b3c1ab88bf297a10a41cf950505ce3d1a214c56f0ae2545a1f7c56f0ae215d496c92f9064a18641f4c47d1b810c9664d853d1945074e2b8853b0f0e1dfc2b9862f064a1d741f483ad07ce0faca7681d287d708e47548e6f05d239ea1f3c56f0aea0ac62048d0284732d147ac82e71dcd074e31787870efe14ec192875d07d20eb41d28c3f07560dc42b8857525a615bc26885cd110a1414283862d002205141f5866d0bee132c158955d1b0208541e7956d10be216c485884d07de074c20482ff0d1a3b247678eb10a260f9c11c94188813341423e8cfc83a715cc2b88fef200a03fc0e943ef8ade15cc2b88dc51b9a354468194df01fd0fa6192853b297a15c42b98369095a1344442850706aa02bc3c3862f0efe1d7430a8575012e15bc0a2866d076e32746ea8c370216340c15582a10746557466488231aa10ede23e8c390a7e373a1b4c5a90b3618b2192c62f0ae214ec2b981f303f6172c3a9862d039a16842d494bd2a9a12b4214853b03e607ec0e685710aea4b4c19283691d1a3e1c7e881a528850da629d81f303f6073422d83558ade15c42ba8db91b7614fc618432b8ade15c46e68c370a2a06947c8432583f614ec0f981cd0ade15d47478f8b034a30dc618847d18710c6e2e6862c8617004ca6442b18b7216f477342a58cce19a47d993171e81098e342866e84bf02e49bd42518a52210a119cc111835078e36894b683230fbcabd832f0ef21b1a0afc65f0881045e10a87a5240103be06580cd025d00aeaa38d028033252408b8a15013600641d689a513ba006422f8a4b02be02dc0bb802b0fc2248a00cc019155100ae0af825d01360dc44188855004f0a4c3b7936a8033252408b809b06e2057c50a89dd00320ab41cd83a71542292c4d2870b02ee4ef200cc7270616097c04d837102be0a340158021004e006415984090c8a08643cf8d1d032219843da87bb154a2a6c28383e9032e03ba0c8c30b04be29e424295ed1535045e08b823f03220ab40f1823304a20da41a0898726122902128c31b066e1d92119c1e30bf214243e141e386860cd419f848c83230b5c08b81910f7a078a0c8c11704be49fc0c8851d0616026c1d2815f13ba292c12e867283c71de43d7865883230b5c04d8117055a0ee41d785ad004e097c0c8823d047e57640fb86450a89045e267851d0136057c08b81e3056219cc4f8835504ba0e7c52d41e3822e133c28e815f051a0acc04d815f07ba08d42ce8672822f045c267851d013608fc15883dd03c608d41d58233238e455c1db82e7092e1692119c4cf047e08cc24b846105d60bfc89d42338b3e16b4315851d099e19cc08b815f047e08cc19589cd13a624bc4fc82b704c61a3c34a913b20de46048e28251281a3bba0f1c09b02be18e408b84cf12921474013801901520a941aa839f076e078c4e986630d8640ea0f1c67302be08fc119825d04c60c944e6892f131e086c15b8177227641bc8c081e3006a171c128870d28b9) (ReplayFast.packedGroup 6 0x364420684051d1a068c726410d8ade058c0598d03021214ec35f843b09a102ee2b780bb193904260b1856f0166340c64e80510a7607cc0fd83ef026e127c0e681cb06e202ee04b856f1aa215c46e687910efe198430a828b04ba0512059c5710ae602cca7680bb0ade058c6e68c9d00a215d40cd92d30e1e043413c828303a614547c581091e49074e2b8857329da3e44793810986b20224151826a816702ec2b7857102c6373464e85750166074c08492d30335074e059950d021102ce028853b03e607ec05981d3097a0fec35281ca83a702ec2b7857102c6373464e81d30337066c11c95090c763b8413f8eb084731c3c142810c83a702cc05d856f0ae2058c6e68c9d0aea4b4c387810d0506074c28a8f911e8e07041738e9283a73e2c7a181c105ce3a3a0cdce651c62396413c8515110d02ce2b7816307de1ac46eb878701761dfc29d875f05ae01440fd819b016654241b786ce8337058c2b78c370176327425e83fb297a074c0cd8e3083a7068c0e9419ba9de38b2059c56f0ae2058c6e68051021a0ab42b7857102c6373405d870f193a0a1461b81790f0e1dfc29d83ef0ebe0b5c6b883410f4a4e3417380b30a2a3d0a0a2c2a3199102ee0b180510176172c0a2819b055215bc13182391a590aa63c381fb27d651441b7426384021e3419742398ade32746a8837b05ae0adc79d875303b30ab41d8419b828a02ec2b78163193a1e1c10081fb0f1a0fbc61b875307263cec1b58d51065e55ba0a2c0bb099215c42b994ed028a02ec2b8857529ce15bc0b18c9d07de30dc3a983931d0a0cac7c54145817619ec2b8857329da15d4a7382d70ade058c6e68dbb1b8a14ec0f981fb039a1d4c9789491021a14140a28d9108420bcc2028f66821b3b2428a8ece817715c42ba94e70a7615cc0fd80bb07de0424a76810d02564cf4a8a84d0821315bc2b8816302123732086c05102c615bc05d8dd90ade2f040868dd706861a447bf410d8f1a0c0a084c10907d612d408685151fde0ba47a1410da00a0ba47a341099d9214547679317096a0faa05dc56f02c6014405d810d0ade1e341a083031bad02ee2b781630ae6371408481491a5a02ec5e0878d269904262b781630ae237343c3877f0a761d740cb837100a2066c61b82ad1ae2083c084419b8ade058c2b88dcd0f0e1dfc29d875d032e0dc402883ab1ae2042410c82af1679065e0bc817f186e0e946a8410d855a35c2084c3bd0ade15d46dd856507a2218c74581e90336332205dc7870efe14ec3ae83710e4e15bc2b881631b9a2a7454c85751b7632742b98dc500a215940a18197186e0eac1d28d711aa20ef410a833f0e2205fc0ec8cc904c604340848239056a153495d88b110aa02ec0f442638ade15c46e6817f042a0ef42b98dc5028615d46dd85652746066e05c82a91679065e2b9856f02c637140a185711b9a042c0bc811f06ae50520b1c571032e01441aa826307d22f540b1842903360ab418f41d9877e0304a85936a8337085c0a185710f560cfca8f8be9186a0e1c23f8477115a2be4613850518760aa4365851f17ed058e0cb82630ae20fa45ea814307de0d54028853b0f0e1dfc2b788bf0d7e51843ae8371063e0764456885f10c611fc3f78163064a30d459d819b1d160aa46634325832e0d543c383ef0efe14ec35f875d0ae222fc18f805108fe0e8c29f8be918262be499982a917ed0c7eab58c1c83b30fbc35f8339068a08043c68303066234c20cbc3e900a21dfc3c68571032e0c7c10283e70812573c0ec8345064a1ae418143e78ae20cfc15681d8863f065c1f48901063e0f9c1e7c3cf1aea2e941a18cea87cf1dfc3c695b2863f14ec22041978aea0c7c1f3853d2a320c7c2b881970a0a0c921f3c31f0ae2065c19285751b7211dc2828d8e863f014418f850507cd0c7e144819780a20ab41f487a30a7607cc0fd8571032e04dc22081cd29e608140ec83712a1d065e1f487a300a215c42ba848d032e53cc10281d908121b2c0a18217070e0c7c4568dd31b82147c151845e891b15d464b847f08fb0abc58341978ae615c40cb8dc3177e35bc6808143070e0a3a0cbc2a30a761e1c3bf81f308fa065c5d29333173e20941d292fb254a1d7a0cbc575055e53dc0cb8d6b08fe2c920cbc197257d11f62ba8cc508fe0abc5854461968614f459d445f999e14f466344418f0e1dfc9f843e980a2141c1f3c56f0aea0ede157865a864b501c6ef41d99ade14f46bb41a9855a3072036c507184d01462b8805103b206541aa83ef064a04c421483b70ade37540828c9d072618dc0d485091bae1e842b98dc50d96065403683e7055602ba1f3c56f0ae2373410085650f1a3914709839f1aa21c449e987771a5a215c9dc92ba80db15bc04e8b3d0ade15d403641a98ade15c46e681791baa32742ba8d711cea083c43187fb0352027459e806d80da312a192c1d900a204142b78571064a32746e68dd5178205e410583e71ae239d41c688630ff6047c0d443e78ade0c940ec8195193a0fbc02881050a761e1c45f84290ade2f041ab83930ae615bc6e281430ae237340bc9325013a0aac59e4357840215bc3c68335066234b2192c1d9032a0d5a0ecc051020a15bc2b881d908820f9c97c812b08be0c942b5820507d204dc20443e9a9e6050c2b8857507d2085c29e83950fea35ba22fc62f020a)) (q (ReplayFast.packedGroup 6 0x116c92985929063469413a91e48fe710b402747e18c1e09b21c1c7e10fe6303c1c18c24905f340c26a8cea90570a04842482385060a1483d4821850a47c240fccf9260e33a23fed04704fe44d2372d5910dca09fcad546e5a07609e482f414d829a1b923f9c375071e306215cc2b91a820e0c6bb47e1871a0e641c08d488f731ee46b483831a7d1f0e3d7875a8f730e3c1ba8d4e8f231e445dc8b8f06762e8a3d3c38707260e5461246838d060c423d0c6250c4e1ee438947959b1e32fc6c88d612666352a3c8d49d06720d146924477a89a11dc6558ba488ef11dca1e478d8122402a36ec37f0db91e1e012826a8e3b1e8437d46cf86de1c7436746978d2e150c29e8c468eff049401746138f06184a345c68b07d11dde2ba8f508ee7029444f43618c1e0d82309c6130d8d1dbe391927a8e4b0fbc39247679c4251dc8b5442596c210947b9843300091d962ec918a8d1f007434747638216560a1b0c36104d91d3e1b783b48e5b0eb40574721801a109a38dc22103951c4e363820685d7455c89d82eb21591a568aa869521d11c3e3d6836a855303c415446878d0e1b7c2d9470d970e0cf466f451f8a3e360a37bcb1315d20ce458846eb88fe35aa33fcd190cfe360a370c21715d91b761df84d08d9f1c842d9447788ee0cf468a457f837e15fc118442581ee1092363c6e10dba16ca361c2710d7316a416a46a583720a9234ac2e7238919ce339908287ef087c1fb468f804a056228bc0030a2d0d7e1af83ae8d1b0d7c04885188d170d7c0f946858e8e1d3c10346819a260cdc6b3467f867a2eaa33ec08d01a119e6ad885108ce710cc83e466f837a089443d85108cc7467421991a28cb318c438985b28ca71b4c38140c38242030a31dc75d0f06179c3dc43eb87de0fac31843e181120f841354637810e1d9a30dc1f70c1b07bc0e645f98f061de4381459d8bf2167460d45f9871e0e3461745b182b207ca2d6d1e705fe43722d2c74906fd16761cc8d688b2b16ec786458d8b76536c3f2457582da05cc0f94573a11a116c845457185ee457a2b7c3d1015900262dd845b00120fe22b5c7b50e32189c36982070c8620fa2b3c84103e5038607a802e81b3038406c81f28acb0154a4245478a8e41242db90468a8f16f42e190a48a3f0cdc68c451d96062c0419d8b088a37063c29a436786ce29cc4b9833d1455145ea2383148a2734f4a2086788a1f35e419c8d3489af1eec28844cf8b8e232a050c035103e00d405044cb8cce5092195c32b05a1127e1d885950769125e24b849f213e09dc8dc449f84f20a14832407b806601ec0504497a08245b413f912e891b44cc822827f22e9063613c914c82df150c29e8c2882d706340c4802e8237163434585ec815701140b5816f07a2046c05581af054911de19c83451a6111961e4814b03e5117e38d88a3215d0646162839b0321046e00c83d1008a046c055445d83ee4b4491e864908e5111e21d94448883038c0f94429835e07ca1fdc04107f5103604881f2881332349448d9280bb114c228860d0a690036006805c81ef003407b4405801a22f20afc00d02bd0f5600683d487f700347f443f7801a21b21f7c00d10410fae00688908643003419043e9801a111a1f3c00d0d010f960068de887a30034aac43bf801a19f21bfc00d2bb90dae00695ea86af00349434355801a3baa195c00d0cfd0c7e00693f8856f00343fe40fb801a03ea154c00d0fe50a96006928e84c7003448e40f1801a03c2103c00d0f2907ce0068206833700340d78fe8802300d401990ac801b07cc00680111cdd0036006819b1e65074e32b929480230044152886700190046008826303a63b9a008c2a504c621ac3e3800d0022132c66c86ef1d710a9630d800c84c700340cd85730aea3fdc409887104c610ac21694e503a64a147ef4263863e0032028cdbf168211fc6eb400d855222247d382631f5a116c0e98fcb00a200342b785730aea00442188db71b76362c25785070a0a3ecc5dd8dbf09ae085c377832a84c7222415b81d31f960a94a8494e9124a3c8c7e28e4b04fe17ec00884cb1102098a195d3212b510c962c9845b08ca21e218fc19b28d10ade1f183e51f4d0aa602884bf00190a2e1428b4a8337066c0e98f7f1d720bfc0f98e7e84c7238c77f4239853e09aa119c86f07ed080600993c48337014400681d30986066a0fdc04100e2175a0f9c051098600320e9c051098200320cdc19b1dce0bdc737419b85e60bd475441978b920bcc7834163808204ea0a2c0250959047e1198c2e821b10bca344109842a0dfa059c47f1685014629d8787040215bc0fd878d0ae2058c6e680b31a0601442499317021a0dc40848b63088222fc35f81971aa230dc6b88145023e0cbc6eb8d2d0a120ce45e041458ade1dfc3c681450e06375a0a2c20f0ade15c46e68711077e15d46dd85731b8a159436587a52ada218c42d8859119e1174292411f840215bc3c6833b065e34b2086c53b03e607ec0868b9d07dd04363c3877f176101460b1856f0166340c29d87870efe04245d8810902c615bc0598d030ae237342b98dc504021e341b88197075a0ea461b8d7100a204140988307023e2f041978143264a02ee19c8d2c80a315bc0b181090efe1e1c29d80b31a060eb435f875900a2189c61b83a306e2134405d810d0ade15d46dd85731b8a) (ReplayFast.packedGroup 6 0x1a6a4e0c4910cb526fe59e809d186d26f669689bb9a5211fc58e49b9937236141cc8c2093730e3c1c68c488a3f12144dc433b8a3e341c676833b19bd26e66438cad067631c228fc51f06660d0469d49b79a3e358419d8d94936b0abc4ce440d811a1032340c68119e926cea8d868a9363121464e46418cc2190432180b09223320c1a28ca0916b22d43588702866b336c4888ba3066a344a4d6ceb705c23cda4d5c9ab15cd02ee05d8d708e6b1cd4903873323fd26aea508b02935350fc5b646838d06261a4d3c4f30dba4f3a48bc9a71706245c683448b8916300c5aa833d1845269e5948d66934b3e8432d49a3811e11524d0c679133f2c6c33f84850f21267664e8b07090a32324cdd29107f12666226802e932f2c0c584834515cd263e04781f28b4b16943a080f70ad126364c78997131a2eaa4cbc343067e360a4cac2a30ed5264e6b88c0b1bad264664e8c9708fe2c1a4c7cd0719da0d145c3498d86822f5a15cc2b91ea5262ead88476907b0ae441e4595895237b21d9c3f907661652108c21b04222b9242ac4c309820c62350d14d2252447c040914e84fb1a8413e885493130e541c38d7691eb23d418c45b38d521aec2d94987862251f418c49858ea218ba4c1d4a92105260607c82d092ff1eec323497d8f7a49fa4bcc2270f7a0f7a4b7c85326990d861ee8361040d20c6898904304fe45c2067c64d113a033cae0426584ca2492415c6c706611086ad88421169e17941984823a83a548c14e477f8c9a033c14e463fa09618fc89c427d84fa0a0c89446a19062455215fc2bf12de20ac8aa469b8326003215fc96f10460afa2c4c6a10b121a6a09cc1390efd25d614c955481fb03f41b645ad8b5a45224b9c7bd17d925c607c82d292df41ec8a4828523c925b6401846c92d710cc74c496988663e524b3cdb71b7e2eeca718d6a92cb0a048524963a2ba4852443d09704ee46c2216c431085a221a4b0cd971ac20e44613495f9aae35dc1bb8c3c92bb364426a8d6092af255c21340b39b8202cc6ec495b8b7a176c5ad4959a98a2c2a228c18f08a109360a1824c858f40dc16347a7a18e42fc877808121e1117e3d38ceb18020e4468442e585ca117a392c7250391255e97680f692ab1d243a0871292a74a84932492b83ea24aa0d9c1bb036607ca309c78b0c2525462cb931c921300bc07cc0f91211253e1f7862e8e071e3c3c08702929b061c2ab871a90db559c33d80fd01f221b4167494b8f5a1c0a4a4c78b0efa50a249bc937259a2cfc23f8dbc926b48c449a40b1816217d24a3c3050b7a49ca4a2d4e51dd2192c18b4943868a54da4a0caef178612245e0493f9a0a2c5c2448d02927724ec3b54939807a24e249ec7ad0eb91c4e1e4871292774f9430f4889806e222249cc035007240ba49bcb3d1b7612046ea4273830a09ca49accb11b2124ce1c88d3e92634964a1543ef8b961d241f7862c911b1e94446492f8d8e20e2496cc9f160e122464e492b83da072234bc5770d2d00262188008924f10cc2c6411b8b72046a0e9c5b703a522361a2950e822f0d1408b424d841e0932286c50d11192396a9f8c5e917b22f45f047a78f4e239245ec387117907763d281dc817f00dc05f492584224932490c06900c601bc00c802e8ad3189c31282af003216ca126c56904991fd610a87f48adb0f042b644a1850a128248fc9e70589247623f8bba92332c943758d709077176c8c542fb85f20bec8754763811a02441ab420b99ea365c6ca8c271766363c105876286a3339c41d83509073549441c4917867e2ee2340c6810666557a48acdd71a060d046b8410da2a247b48fa810d23f919fe5cb867e9223336c199833f171d02ee05d8bc0921f34845da83391ac5242607e81f2920f150c6cb4905904e09ca3e2c6bb0f89240e1bb8d4e91fb085c5d24273812209ca47dc96313ea0d144eb48f796ca2dd4a9b8c888d0f1a1c103483d98fe20f2472c8e517ce322a247c2150716123a099c133190d23d618a83a305a91146049845091e30294053802e91db144425a8dac8e4b061c39248eb841e0f62041c37701051f0e38c87c28ebf1e143af413397de32ba090c121026600ba474c14326bd1c960fc86c9030a1c92472c38b07122fca1e9c23b0eb504b63d283d2823b04b408e802e8be317c41dc48e38b82569c30e48d58d8e179a41fc841107d1ee6a9d934f0f891c860d980d88b3b03dc39040c3813616743dc89db04423c5c18f813301850c4e189816f185e14fc6d548d1831e14ca451d43b1145232e01280930b6123261c08bfc918b0dd41c68c1291833d6c78d82751d6d22f61ba838d17f522d631386250cbe1b4c329874102bd22c61288d9c915b1324687479d87921e7401781f301fa0cba455c6d70e05228e75d8e4104ee3c7244fc18f07f922662b081d09123427413b91b6911f050437c45b1854a16c2445c5950b1a00f481d48898076409a443d1b304ee426236fc6df0bcd21ee8ce907d04ee452a43cc5cd288921b61e381f290cf1ac4ae64845908a0a0c422827923591d3e0e0874f0771215e3c087930cc121568cd914904f2479237ec6fd2249214e3bd94be858b0ed41dc82c506dd214601e87d6909f09e41429068908b56d489a48438b3a06143dc474f860e1d3a163d093058e09ec1409136907f05ac1da45ff8b321002040c5ff0102))) (q (q (ReplayFast.packedGroup 6 0x297e77784a1101a162ca434a5d89e6067252dc5b70bde4d9c94a487f81261dda3e8c5db10fe21d43e8881511ae095c12583370609296634380f694af3174630848515fd29563d78660937326e434042c185820f62306c60d258906368cf818d23f1294e00c8017003e53344574a518e324d1a1adc35b03a1289659284871ae5073e0e7818314491fd65d987f51ac1293e2fc875887df1e2c3c9802307de1d7a526cc6318ba121c57f41938736064a525c277234529263be8bec8c3b195c219861c9483567c32b8a410ff9291e3da83eb0cc1290e1a28260912718144494a418506567a410c821229528fe078813b06412086410907c947b40a48188279204d222649c888891fb0cfc37c47f38fe6125a10ec21d1ae208545e0421d843a23f251dd15119e647b2335c6bf0cd528e619c833f19b91cf63cf873c8ebf1df43af4a3788da11cc0fe834e936326c46464a35806a0922519d51b10390efe1df8687095928c66c98b2d0902362a068c05501a128be09393d9285927fe0fb89fe94570f041de8d129453139c2884a2781ea0caa3fac7f51b25289604d89f48c1f09bc135860f1eed288e307826e94430abc50e4a1fa47e4bec1f44a1d8d2e32321f6cca116de328c63683ed17d1202667c8bff19d2202467b4a1b9872120c61b4a199a06120c682419d833a1002495cd0700d6340c6758b850daa33fa367c089273912e627f8cf483ab52342e681d509721b3a34bcc9d0906327a189c69706251fd63d487f486ef24ac1f4892b063d0dd61bb8a19182a0dd460f4a1987020e346a1437d917a0df250bcd47191528562ed82568d931df43c2875a81ef03dc213452f88ea024c29786c887130e2467a4803a95a0c6235bd1a122a209e48ff46a78d4e1adc401456d8ada3272297c52f08a90dde6428beb06ee31ea361c09101f20d8c3614a1381220d8ca6989708f2b1e546464247848e4b5a383ccf919d233dc62e870717fd040e259810294230bdca384a0f853a1dfc50947c98b8a1f22504c2a10ed51ae61ac86b929a91c7e2de85b90b6e45ea298d2b719e209c438f8530940f0abc49a47fd850e411a3eac7d5109e1ff2502c5cd2839213e42787d4940732344c0d455193d03f64c0951b01f928063f7934884370b0410d48d5858223541098b2693ff07f4081881a93bb09e483648d58582086c5d54211abbe084461b456d8ada2fa20dec0af037a15ba370c6270c4a23543d0421b84361b820a2c14508a9177e96d85df166d0cae4ee832a933702bc022899a80bb0174299413b836204ea2b6cc6d193632842b68c988303060426849fd813e45624fdcb93174d27de2a18b428ec7478c8ed907b230e176c49340d784324bcc06b446188c22cf2097c763025d271e36983028f430f243d0450f93ee143a0cdc1f9033526b64e389ac86f70dec63f47ff819a4e6236fc64b0dbd16562ab85948cdf1e7cae9460b873e1ffa14dc60b0535038611f80e08483090400c40c386e2030a212c42b0849178610f866e872f17841cb47a18f5e1e820cdc1eb0335079e2e581e6911f0ce4447472d855e1cb22b5c3c70ad51626477858893f346a413b908893ef0d1468b4419883227820d2c8c5034e069481548419082073a376c33103fa0a721cac0150dd90dee1c3837b072a35224fac135024600ba07ec2d101fa0b3a0c0c1cd0302061c25649f38c0e4c62462d0dd23c2068c83d4571918a56920fdc4ff087215c402081fb0c5e27cc0118019024a278449b49f3898615c24f8c60716ae4dc2275c4eb03e5263ea6680af104a0b524a9c9530efd15c618c81fb89fe07ec49f42e589122be20fdc57105ca07ec91a4211842e0842464c8bd19ca232462d446b8f621544235457189fe15c2379d07d28d240ea2b8c2fb127d0a6e14d951a869f0ff44c7834e85cb0b9427f893e85cb15c4172804506d218bc7b188250de648d244cc38712310b9627f889905ca24fa44cc571299a0da431782d3104a01a47b1457189fe15c41b4862f0b5a48fc0e383311ff648d449f45ad8ac218ba2b8c8990c5d02068c4919d23d602048f442fb85f60bc64f882f10ae242ba178c2f105de42ea17dc5ad05f6455c17e90ac93931dec4e449f185e60bb417a90fa93df2cac57a8b2306ee2bea4e9c46d08de1df44e949ed84061e4c40e49c383de270a20bc4170c9611b24f5c025020612a422a49e99036200c40e435b86b6072a4f3c1a3033d03be077847293cb06e40d882a4939b005c9b04245939a09148b485b922c9278e76881a31cd9278640d84728d2f120c34b49df8d9a050493649dd878e0b324ecc81b03b611ba4ebc4ef1b19275607b8ee893a707bc2c1405b811a016c068460d88e611743064933903a24da481c1f703de07221c2c08f25c1047e08f890312660d2c1c2811e93a3508459248d38c72234a40dc0cb10350df66758c1d06fa35024b5cdfd12d5273e23980cb069d008e3be8022871335841c48c26838f1dec0e3496ba466364a36fc41b0dbd0e2e0d0896a82130e2c08449cd848a171c2de921e9207240c6b449cba4be26ba4e4c7830f161e3c34343fd8c0a0ff24cdc1b70add18764cd861c938f0b641768eb28ad718942b543d38f5e0f4a4e2d3ad1381270e0fb82030b3926e696584850675255e6b08d95068233d2462c8c526523072099c9b902651a6e4ab801d003e) (ReplayFast.packedGroup 6 0x19743a3871307461d5c35f850709fe10ec282802b02b24e4c21c806913c20094092851709a1056615682af075a0a8c1d193710c4e18943d780190cba1d1c38982d7085610e423b86f3132226fc43d8f33006e454c8a68397223d04362dc85850bde528c377883a80f31f348b9402b855e02bc2b0802b0f1e1e4c03c8471110a043421a85e6821b00ac03c82af015e15840fc81f1039a0eb423887930f5e0f24a66832b0ea61e243c795950ad100ae32e810d0876043428284f10a0e0abc01580af0abe0ab42b081950616533431386250f5e1c9c00c86dd0302367425684d10d1225543a085a50ea61afc0ac82070c360b445bf86c5250217c449083d104120dd444c899086eb341c1308cea83030abc00c81db29e10436157802b015e158418594cd0c4e18943d78019110a04343a3875300fa0efc0ed9342821b13ac15787af015e158408688850056157c31281cd0c3648f40c085a506e906062b081cd0c36157c03e81c703021384297865a8a731ac44d344eb910a0abc01580af0ac253343d781bb09d61ac498789a689d70abc057821f03de006431286270f5e2214015855f0a221a1c3a088b10bc20dd623a865a8643153c28841c183ee07bc0e540d1855e00642d980d0821b221401586dc81171dfcadf8a0e805702bc261810d0056157c9d6862e80570114056802b09860704264808b00462692045c10d00560114056808b01ea266c0fe89c10c5d043602280ad0056022c26180f5133607f44e2802b09d613240e0802b008a3d8c261812b026e0434190850106e90c86015896a821b14e448d85108057070427f802b12e6011405681c117da1df47d08936805704ac282804509863d8c09b81c109920dd418581b701ea04ac0d7899b03fa13c4190850509fe0114056808b0986006425a88d1027a04dc0e084c9098e07ec248865d08721b84015891900a226441c388fd1ed22f1a015c02b079e04321bad385079e162413e8ca2826704cc4f7847f06e917c68f091df238236a48ee44eb89de25aa166c4c30b0503d6a5c8079855e0f1c1e4807901ea1ba41664079855e1324275807902e217c203cd41f09921e240fc83c500f20c422f8d41f078e0f241e285f116fe3cdc7ad8f1b118226b434c45f1a83e07e41e281c10be116be7279014860b1b9c18245898e6a479c8f0872f23c9161e42b94aa853711b414d846e89d71e3c18194aa892b07d40fc868a827713ac10340f381e604ea115c7b304550f7e2ad87570e9a08ac28284f1098656b417d892a845708ac1ef431b8c0a0c6a223c23f28b602544844437806a251a208c21504c10f562d0859712aa2542154c16b25f9094e347840c83d307a44af86bf06f907a60f49569183907a61c8849483a7172c05183d4822b273ca7340d181461d7431840a38c06196203cc72d0e9d00c694282f70b1221ba000c0790032451c8eb85bd1eae00042198431239e4744021805906ce056c0b8817302da436c8e382f3006241e41e8802f01ca53f40ca8ef28063475c00080790866473c021843123a20d9c8e3914702e2436c2de804b0062476440788e710261f9c179803902b6016400c80a303a6474c8cc8095005e039408a4031a3ae000421991cf085621e2000d14703d200f401a91cf20f200042c391d88003451c0f4803520f200e486d803d239e00040188079003246148eb85db0b7a3d5c32b85ef11ae21d441b925b051a094c1b391d10b2610448e98459011616bc068845d036e0aa21b3c059086e01ca129c1e9228e00e40b890da83d301e48c291d70bb6451c2de825320f20d9c8ec86570bde238440a81e911e50d9e1299079228e475c03c85bd0b0e473ca34936303d1094e8a391d7230a176c03c85bd1eae094c2f7892711c2473c40a8043271e23cc7778277050247648cc91cb0c0e1e3498c91c70096436c1ab86a5066f10ec0394253a3ae194432b91d9238e111c1b391d30c0a094c18d91ce84a746148eb85db228e16f43f28b4b10d221ac13b88370f8e466466c876b066e094a1b3d1d70cae47648e39147088e0bcc86d91850bb648d42de8f570c3e473c3f28b4b10d221ac13b88750f8e46642c98cd90c0e1e3498c91d106860cdc1ab83668c3f475c32b91d9238e451c22382f3098e436a223d1d7228e16f4479881310e21f948e781d58b9a111a03cd18523ae176c8a380d303aa474402984310d2621f4479880b01be21d483c84110b2611648e980790c3e466243ec87d228d1a4e8a3869310fb00d406f90788d270b5c8eb81d523a210c48c2805300d6034c8a385bd1eae036c06f80e320f2471c91a82f30fa2436c2c9804107f603c409d91d3038a2d748cc8693012a10120eac87d239e010c0ea487da28e475c8c285db086601ac2de80df20f21f94a34886b0f8e33648e38343066e0d9e21c8917171d075603591d710fa10ac15780df05420aac83c91c7119a245c2898b7f05220d9c32b8a6723b2209c5b181d4922f21dc19648cd80b2297243ec06b098e10dc15591c7062a245c522833481df006402080ef139a27820f4c03f05ae451c7ab91c7246a17747df90db10fa2334042835680ef229c0f4807709b9299e8a3828504ee47649b8919894cb1b644a5419b84020154009819b036e0a92352d1c705ae007c0098f57246a451c17990db040204ec352444181b61102530c4330669)) (q (ReplayFast.packedGroup 6 0xdc41cf8d4b053e0ab465f8d9309120dcc6c886af1b1d0cde975896a84f70b1c451800704f63aba04fc09f13fa10cc15443018a26120c33f409f8602027c13a8281086641a2180d5a1086627e2154d047226a09ecad042458c02193a120ca4b22a5064e1d38192846f01bc503423380860cda105c5cd11f104a609487a30f4a358a094cdaf0f56359a015c1290b42165c015862c83d343b40acc43321ed00ae4f681290c9600ac23685a70b2e168432f89c70b4a18c2094c02b0a12105c2cb864b062e11b420f881d0056106c2f289ed27ae27342808129148e25aa094c597288a168c094823b12d504a60fb89c30a6e12b438084d08057499409481590c96207406581fd062e105c2d385a10b2e20aca22929903d218b4015863083d325ac156899d0dca1f540278433136d067658a809d17fd047618c811d27ad05662cb84170c960c5c236841f03d2207406581fd03de17944f692650b4e05640ce81390a0616842cb85a70b46273441582b31236130440141e98086140c03941598c9611b440e81ef0bca27b42cb8159033b1eec33083eb0b0505660ac84170c960c5c236841f103a0604932812903de07dc2d085970a064f5c99383f1056618ac48d87d5009e153c219820a8303140c58f41598c9620740fe81ef03ee11b420f8317082e140c9eb8b1f07e24c9c0ac8651055a117c47b83b90ec50566526888307d904a632585a10ed628ca07ec43929ca13ec59740ed862a2254a2340dd81ba440c07680fd02510436035850312d50376086903301fa221488c80dd2212445c32b804301da364c1208431220a016425f84b111a2444c88785151b9d037688b810d206603f444291190cae010c0768ea524ea165c2cc859f258a364c218910500b2067493081db113e13d406e89cc821b03f40868879223104360869109217600d488b85bd050a3be49c7410da22e03b418d91190cae42ec1428c9e81db0abc08680ed220504363288159021905261428cf2821b42ec08691168253056488b812912d6364c32b91190c5e157c0a48b81206504a688b8159217616f4752806b01be40cc3f28129191a21cc88c82770502205486890fb0d1a110409e8e1905561fd20acc433222d05264b5855f015d04962de865724ae1282086c851218103b602180fd080221e42cb911901da441402c836709ea109a076d0bb222e10c40768ead2066235c07788752212164c86040fd81fa10ec88140fda17643ac01e842b021a40cc07e9109169651a413b82fb05b64344a688000821b01a485d806f007a3c5488480fda18242ec88b90eb085616f421c910500a61f442c940ef807e3c52068c2db000101de03b8627288a00aa060cb4115de2c94a718b38805703043ab88550182156c3a287570ea201dc01586270c4a0abc151865d021a196c95a853b0ab603f41568561055e006432884c301a20bec033806119d60aa445e8763260e0cea068c7af055e00643898b7f0a22272434383551eb63dec73e82fd1191030615680770c4a189c07e80d1021a197401580c1055e0494077835502921d1c3a0868325962dfc28184851229052632e835502be1bd4002847702e24cf42b889690ea60ebc180944909a103be03b87af0c4a189c07e865d055e00643c1878f139203bc236856501ed03be15780190c4a189c4e4878f0f0601dc3d789d5055e0064312862713921e3c3c1865d00ee03bcaf284730a2207dc0f781fd011e03340338a37005e146c08089ea824b01dc312862701fa0344086802b01820abc23b85031bfd043631382af0032189436383c90cba057c3d087170bce20ac9a684211ea207f42a240d1805601dc06082a30cba0ab406840fd855e006436986b10605034631386250f5e18541578019191a2cb465f8d61016e08640688b8127de352c2b587190e2626da068cd6101a20744590812b19ea0cfc5d940d18c4e18943d782af00321d1c3a983ad0e26271c34040c18c4e18943d78727055e006432880c116c2016441a82ad054619cc068824f006a03f451d8c8319e62c1c12480051026296424288b90e8e1c642a693b30ec50346068914a81fb19cc5b080590f5e194414082770ec6198c3a392b5084903462199152818332340608c8d055e2cb430a82a3055a32fc6b080b7043204342af8d91257e216c414884d01fa0342086c2af165a32343288b81184e420c81d86f30726222c42885d51bd503460ca882501a2352c45b823327dd03f665f825b256a53e46c540d18e4e20946a5825d26a2152c8d040c1855e41f443d8b8105464ad42af865a80ef00ac31386250f5e0abc00c8651085610ec28282a30cba0ab427f8069024a01c406887470ea61c4c1228b7f00ea087421c80fd02be1b140ac907d231247cc8a591ef23d23d7411b85db006a043402988d711c221d441b88150826243412a89af285e4f1c060814900ee211a0acc3f510d61f1c0ac810d0fd246320acd153240a51a417f82e921ce289c8e140fd996600147b988511d6d034615784ff0c4a006431387af0a0a19440c080d102b21d041ea8b7f0ec6168c21c84c90bce07443c781e9046203f45ab41818c4e18943d782af0032194429d87510e8a15843898b7f0ec606042eb837585f620ba0c0d23516ae2322092c65d0d7e049418c84c302b3189c3d782af003210e431d41258c4e18943d782af0032) (q (ReplayFast.packedGroup 6 0x18c20fcc42b169610ec87641f1a1ee42bc06c902d006a16f443c90ed03d20fe4a34833b10d60b5c4ab87c7060a42fa06cc005007e17ac06f81f901b218dc94c83eb03fa07c43bb41f981be17ac01f929907d602bc04381cd043e3d440f8c42b08721e9a0e4c6ef21b906b60d681c922be0a1490c41c985020a1c8bd41ada096429c141909483570bb416c82ef215501ee2a0870902f2083c431885d0ff6216447f81ab035a148c290873d19c603a430c807a8387205426741338786234a002c1c3026600141e381f103f20f140e4806b098a131c10183190492127c44285868407001426384c504060f1c1e28249076220f47cf8e831eb628447ca4249839201aca558005098a1e243c080770eb107260e48133000a221406f85868393001425884c7098a080c0f881f907920f140e58249171a122c15889e304f6072401a9007201e099c7f842b19c5e39747158e551cce177433394230fb509ee4f181a3039200d474c80dd1d22099e12586ef0995092675b8e3f1cfa3dbc7bd8f6b03920bfc4f34203a86200120ffc3bb1ba107262de9276838712fc00241338876001208fc50f13f62f2a07ac6bf056103562de82771469002e0308067005d001e02c8442800b001c0028d0f01ea3972002c0d5000e3b5c002800b1d3211c47a68f7305b63cca005c00701aa3b5c00281ff03e20f2c005839f1ee63cac179869e8017001400380d51dae405414292ef2036070c7a682e71e65001e0038133000e3adc002800b02923de2005c0071d6e035400281ff03e20f2c1cf8f1b04ee2362003ccb30bb6001408f806b0392343c07a88ad000e002c17a8e6683870f1c1e494c2823f32cc2ed800507920f1408f82d7001600dc49384330ca2080ca5586e700de1e42005ccb30bb600140e188ad000e343c01e88f301ea202c7338e3b106e0c7400542038b76355208fc3c9078a2dfc38180d5078e1ac41d840d581aa50ec08f80051ee63adc460803d271e204c43884e90267343c07a8e3e823f523c002811f1f2a3cac76b8275007a09244058813106621c40998677038504ce1768f2b19663d34133831d069a163c15e411f800a047c0698133040605c468742039966176c0e4c27b295504ce069800507920f1409981c904060c3c2828a6084f71944493420389921c0a0e4c13301aa18541e483c516fe0c44456827b052104ce06a8615000a0f241e281c304f60a4404b83c70f26080c0f881f907920f1437387030cf650dc92086b305aa07244e6838b0872142c2398132823f035430a8005078e1e4c3c081f107921e3c1f1809704f6138c27584ad0dce1c0ca1b867b0d664904392811f071732cc75d8969086d047e1e383c513de01bc08f838b17d112b61e483c5095a2c6a275c3e3012e00140f881f907920f140ad806b02e2072428e9449078e0f241e28703286e0b5c35989ef1d763a0c08c8f8c89c7035430a83e304f600141e483c509c613ac0b8830f0a124b2a275c3c9078a26aa271c3c9078a01ac0378433135112b603583c9078a0a421f1c3c9078a22b438181c306222dfc03592ca84f7025c256827a81ab03541f1809709c612b476e44e3850e0a1475d43e3800e343c07a8e410506398a06accb309c6176c00283e301aa070c45680071a1e00f49c780f51016203c7338e411c76398c47387310cd23a744408e3681ab001401b84e301aa3b749c7881310e213a62dd873a81ab138c00283c7079613a42fb85fb04da035475744e9800a00dc27185bb0c39138e00283c7078a3e5480a85af0b823b5c01e82830492203c47386210e4e0ae2087c0e7021d12b614088a31f3512562e4803d0492204c4388e3488e30f1c1e4830727a1114e16b82ff05d240ac7fd906e88531ea447540c5807603121e9cd9707a6364a062c7c9018906f62dd87e881b318dc06c81bc86ef240c1bb4361aa860d8212bc54f2675002e765800b04ad1096ad182af13211066047881b08a5105e184950483374f5c755813703350f7e0fb849486531d441ef419b81ea066a010c0210651104e0378944815703d405542b781ea0ada1faca2326a90d9e021836687db0fcc444421b91aa15dc10d43eb9ec6008e15780228153011405483d5836e03d421443b38b6e0eca061c84301850f4601f89d886c30f141b043bf84421dca194c013083109ce04d8840834b08f4482419d93961f4a063d03b169641f2053c19d18b9008e150862f283a0694063876b072e4dc438c80a704e6008c3ae87b1062e08da139c5cd0c0e09bc0489371004a50ec03583a302c601bc0358441005a138c28841a580d6181c1378091072e0094a1d87ad14ca579caa0844083430694462908103424392063c3970c0e1d5c063826f13e202441e4806b00de11040ab83291296156c288425393921b4c28840c78c0e09bc012875713e20e5c1b484c306320b42053c607044218bc05392a504e64dc4ae483a509864bea053c62f0ac2094c063806b0c5e50ec2af82210c0e029c3a3878d03e6055c037851105321c3a129c62f018e01aca1d82210c0e16b4053878d074a07cc28c825309d20a6434240a7818e01ac317855f04420e5c303823d27fa30fc04480a70e320c7c0aa893d03c90e7e303943b13650e5e2e5941c872752c4975433b86760aac19bc2ad066d0dce6cb853d1b1d0d5625f891a86770aac9c88c8d165a) (ReplayFast.packedGroup 6 0x9741d68023104a088415783c5048a03241e4832c84bb15840e38e79039f08849c1809b11e2073c0e8417792022dfc35f8c08804f05dc12e8026852701dc3dc817580ee29520aecc9d0a86328a093c2af055a2c92036c15d183a14740938c3302ea30dc36a806d16b106a603b850882eb057460e81750a062d620bac51d024e538c619415d85562be40ae82ad1872121c27f8c2682bb30dc172815c80db01ac57c848500d9049e09395b1180d05761568c38824f13c40938b5900d613ac57c4127984e147419e812718721b342f4871d1226219404c8c1d02ba0aac57c41278a3a05041e082af15f2049c1098a2f0fd60ad441481a90ed21e943cc8c1d187a0a9c5fb8be9016e0a4c1bf825b04ba05d4aec8c1283530abc57c95d703510b9615582e48a3b30ec290851d0aee286c2828c268a4314741578af90a42121461345218a0a30ea28ecc3b0a0230da275cc2709f6121461b417999ee1c1c0bc8bfe88eb015423a4231aae61bea0cdc2f104620e2a055c0ab03350d3618a83a1069912f626284bf2451113e01c844e895b14749a6899688cb45bc883844f899e204c3f3880b112e0bfc2c8927d0a824a0a208c48506e5102e57c89f716790d6e7a8803f163e3efc46382a485b30bcc16c4087807e021a199d28b163d0b4e8a88ca923d90b3e0998333004a103c07c429d857e09f4144c08927bd08fe4338510836719ec02283ad074a0b4ca668045074a06cc678867b075a0b4c012840b0eaa226c1d5835b03de3c1414e8a55056506ce33d8045075a0e9416782d3029e0cc402283a50cf60eb41698025059e053c14481b3081e08fc35d8612881f0a5c1354289808a0e94205867b075a1d541ad81ef05a608fc167814f004a157c35d83310f16184c13582a31265077e10f931908ca21b2022c0450f5e1584528828903be50da144c561008a1ebc528840b11764e0419840458ac20a249c0867b081e20947b18017008a22ec0ef833105a1103e9c0867b081622ec2078f63002e0cc416a440f8ebe4e0433d8901095a263a202c7410e9203d4103815f0b96548a07ac0f50ea61d44144c4c903a103d6264840f0556103c2028d9d0f160c5c03580770d8a1ac4344855f01ea0a24336955d0682104207acd9d062e03d2207c0770b961d4c3a8861b0e922fb441182b2880b19d43c5875301361d44a788e2507fe18142f284bd0c1a07421c2c45709d504ce14c954280eb01d4099437f80ea1f3a165c075119d099e3a58743040d07661d68318837f087c0e58b4903ee099a080c7ad149d03be9df83b8800706fc15780ef0cba006421c81150202061c1659393089a11cc0f781cb0006048495b81d885971814157865d01de10e408a8101030e06fc1c2837f055a13fc10586310b6a10142158371059606e4282825102be1b14157821b127603bc2078431932624640288345123a2bba207c2af0ca22464028842524f221eca6e81bd0ec90b2e0c381cb096a4adc24f4101855e06fc32e8019055a01c408084ff046104063028069076a01c421c893b081e1c8c3b7891f256e040421841bf8c0a0abc00c852b089e10e449d81bf055a01c403483b9076a0b142bf836f059610c6490841909e210c20dfc65d087206fc2ab840e889f181432e8529089e268c21c84728a370b9c417451784a2057a207c3e729cd10162e5840e87ab0abc94c85050109021e0568085810a021c220436189de5392136c05700aa0f52047c08f080905363858d44829709b41b083570b4216a40a5814c8a1f18bc1e3894a8a1b2394682450b8d8e057a284c23b255907360c2839d039913ae9f282b289571bbca36866484cf01ac00c806700c2099a191c02f0956146a175c2bf03422fa2174ca3d04fe0a1485442e785d60ba406e82e700010ba6174832289c7431413b902a88a7421c229903a895b1bb4159448b88d20e5a002c00528e904ee002813a88e3001429c4441800a1dda218c0051195103600289e4880b001443f43fb800a10321fbc005147d0fae002844087d3001450f4377800a0dda1f3c005146d03de00280f687cb001436143e3800a284a097c005025d0d3e002834e87a7001434d43cb800a15ba1e4c00512e103e600280f8877f00141df41b3800a06ca1e3c005129d0f1600286848787001434543bb800a16c21d8c0050b390e7e0028720872f00142ba438b800a0fea006c00500190e0e002840482bf00140af437f800a0fda1abc00507d10d3600283e6866700141f24311800a0dfa182c0051bc10bc6002835681f7001407d42a5800a0a92131c00504c503c600280f0840f001410341f3800a07ca177cb750bd22dca16cc2f501b9020e1c18082857b0854356408397d2020c50b42b1876e24d20e9c00503a60c0a14dc3452ad90a1e5c28333172109ee51c834884cf001410f85668493121c23c8b3683f3050c3d5951e83934f943b5829a81b343dc0ac90ed0086072406c90f90cae10ec26284bf0802037487a87610b2e1cbc1e98b43086212148778dd90a1a0d9a0acc159215e42fc06c90f921ee07c632b885083d309e4a6541c980de07a406c90f901be43dc81685b70cae131485780dd0392297a0f4c1e9055e036487c90f70cae364a06cd0dd03e243dc85790dd01b240b421590bf0bb607e413b90c7049243b4a34858d05e219441cb42498c0e1734502820380ee))))) (q (q (q (ReplayFast.packedGroup 6 0x57c2f380a284db0abc00c829282b30bcc176815882230bdc17a90b8811300fc144811104da0222194c17900590a1e53a894317120d045ed424d9a3a4cdc126427b869209ec143431ba14609dc8dd42cd8f7e08bc1664093903600bc049881c80570334234802b084d0bf649c903f006642c20f9c4c10be9009e414884d004d01e630280790c61024e04981f2855328c4124c2491b7a11ec59f427592d622cc32d4013803a004c46380df1f7e0a920dbc47d193d06bead082a904ea0a0483440f1855a24da070c93b058d022604d9305011206bc0db80e1005e0f8414b80f085d3341c5c48cef111a342a172c4cb099d0b8606c957705e60b7489e428392c60a0c4b2917685070a0c3fe42a780b211d2115c54106a1071e17a86ef27c1031626181790eae0cdc03b8179018a071c3ab87512b5a0bec19a87f7090e1bda0e3c75701361d140e386270c4a142a0e3c1790eae1d440fd855b12d505e6194806b055e03140e3875704561d4429d855b0986215417d8a190712207a062c56100ee1d5c3a880c5065207ea062c4bf05c20a9c3ab87510e4e156c2aa84c3095e004406280af1b3a0bec115817906a60c5c15840c5a10e41ec83e907f05fa199c06242e185d21d5c3a882a700ee1584170822b0ab6155417242e98eae1d4415380770ac20ca417042e58986215417d838910110b860fd8b80854f156c15342b588563c445b042a7854e1d5c3a884c310aa0bec50c42a788560ac43228174837301ac5d941b1836206e40f9424d8f4a1e7c70841f1944a35820d4c2e9147a42e413b90ce824311543ba852d0a6224a2056c1210395017626284b1097e02b4157843b03aa0ac427785030a020d549d693730f7607ac02e81a9017307c46c58bb300da363c6b08b2d1b1a365c05c824c83e3030423d896680bb017429a80150f0a10042e6866083ab02b425f84b1001e22cc322847303ee075493385350ef2082c93f41d5887602b400788b30c8a11cc25b89a28377524411d40ad837602b421d896a83870c6cac4846c837710ec15580ad0562003c22b87850efa1e2cab2806b097e131c25884c5008e06ec28884a52b3236b45a492a110f21d6412c8a1d08ee1ada0ddc00f015a0ac44a48456815b12fc00784ef0a0614041aa84ff037602b499593970f2e1df422b931f056a070c0f88479177636fc6b592931b6d070e96a8bb31b1a35844b0950e815b003c05693e506aa0aca0ddc4ff097e131c023800f044a0fc49ea845d13a602b40c194450b3e1db2056c4ff1462092415a404781be011c056843b010903a61cf81bb0795003e15384bf001d01e603b862c801f075426384b100f2131407481c32142489c8b8910d05fe133c40987e70fb20b94069800e838710d4170843509ce134c26380e900f21314a22804300b20b942cf83ad0782070c824837f21710f0685380dd06ff068c03641c3889e199c88a9031006a070c4058897093a12640728515005e119404983ea838700d433290e881d312c403c8435098a45d491492250cce131c88880e905c2134c24e81c3114101e603c82e486cf2ce46c684851b890b9621a836709ea0b8203cc43505ca0ac415384bf098e13141bf84e7083a511402185990b3e0eb403c806c875b08844574079855e287415880c90c2a0eb432b8a4100f2213c07182a107850eb61578dd5075a37741cc8543260e0aac6b943ad8562185460b8317113e0faa1bfc43505c10b9621a84ef05c3511415bc5971dd10ad627783550a0614046e38d731786538c6ed42a7886a49d42cb8ee909ea037c1b341259dde4ddc09240d185ea034212ec87b1116090212ac4530de5091631789850eae07ea0f8c1f108f22f746c48e1129c638020f8cbcd1af637cca718de483db1ce437e404d885e1f5a008c04d215a43a4008902b03da09e471990c483db439c0f690df03e2173c06e90e90cae12fc64f90e50a12407a0f8c011205607b486f843b24e90046856804d21d2439c2db86571dde1284406858b0022517a0f6d0e7009a43a4856807f2179004621580112056077e06f808680ff10cc0f8404da1ce01fc86281d521be42b401e843328122d2c434827704ea497481590dd01be00fc78a90e3289e116422d90e1009a07b485e404d80b210cc1ad8423217a13ec02687d680ff075486f90ad047a008c303807f21ba439c219946916960b5c17d82e10502172c869902b007e022461f8623125e42f40c281df2ace07b44e6407fa17a42b40ea90df13e61a341229469004600f487381ed0fae194403f82e708824c8a122c43321cd07b6856842b28122d2c4348875106e10e4870859304aa438c14685eb0ed6138a008d0e721d216dc32b90ad00220a149c784a11df217ec87190c5132a327a0f2c35905cd073611181cc834315a40014101834201b2022c0450d62071c1578019116a04020e3c0450a0a05de0bb81c7008a1ac43d68a652bce17e42fa856110ce15841d682210f5a036c032805f01be07541fb93d5129a11c20e3c0450d62252c2b081c68203158408041778abe25aa07ac457046d01164808045075a0f3a022c1e502ee24042b0804505660fbc0f6938101ea071a0f6ce7903d9011603b93852702011419641ed86621bb40f681fd247e0adc45d41e58ac207942668901079d07960bb82af29160da412286e30abe0792122c2a1080a) (ReplayFast.packedGroup 6 0x48610a829a821307ac1ef40e983ee0422010c1f701d1007e00f802081fb01ac07e410983d60f92074c1eb07c5030611e812e814b079417d409387720ed41ae831480fb0b7c17b90aa80eb00448a982ff2409003e06e800105ba0b9a006d4570bb900162bb807d001e0abc035800d0e2e02940dc82ab17e2001419f833925aa33d40498d1e800b003c15785770a7601f400680a5000a309c1558bf11b2606e415885790852217c45280c106a61afc22b840300ea041407484930946136c6c640e98526134203ac07d0aee0ac4007800d0a7615e400280a503720abc61382ab17e203041a98317089a115c35f8d930852217c3f78075027e3634251841d052604e426840c18e5633d2052c577001e0abc052800500da003c03582af09062f0c006807d0a76030469783392baa003c15784830a7601f4006800500da0304697806b17861fbc15e40c189061c5c15780750aee0ac406480c11b8e128c371854902ae526427693130526112c20e83230b66010426840c180d60abc2418bc30aee07e4a718a191bb6024e1a9870e801b001400782af001a120c917400d800a241c6134005801e0abc03a857705620324035807d0a76061c00280c1089a003422b87851bda2d1c2ca84930126054c50e81210906371c69781e31152219407481091bb904862bb82b1001e003422b853b00fa061c3c285950192030422682af00ea2874002809302a637b42498b4700d6347c6c681e3115221940748d9702130f5c05240e98aee15640bb92bf17e101d62bb9526801b15dc158853b00fa003c06480c10442061c006844d055e01d496189f501be253203ac53b0aee0ac403e800f019203042bc8a7900e9030640e8785268501d61578d930442061c006840305620014226844b08ce03040498d8d0b2a053c3828d1f024216fc3688cbf114e01d2049c8f10125030600280c902a20efc049c2210705005e18883fe801f15dc29d896b04da15dc03e853b012612146cb854300da0ac400c896b001e061c32280c101d23194774801708e503a6158801912d6003c06081870c8a03a42398275002f07bc06681cb002e076a074c5970032003c0608187083e03a40c5848b139903a60c384a701d2005401f8b490706074499e888304460dc40898d1f111e3582074c99913d103063228123026a206c4f084911dd2107c22689f4812701f42bb840b12d6006415885790a762d0c0938b25001e0d9c0498105026e04ac58b81090225024e00c800f0182024c77440c1830e191400c847302aa005e0f781fd0c36005c07493d48127024c0c384b3037614d2049c05d0032003c0c3864509a212a40aa8ee90bca107c18180c1043e4cf40b6803f01250556322847303de03341e881ca801f061c322861709462d1c29987830ef211340da89f50836126c2e9800f04a1049e1e6812680fb15dc03e81d708220abc230407d82aa0aac0aa82af00fa120c6e7853f00da08842bb82b1019214ec5f882a1143a332c9998d53104a0e9436792fa82ab15dc29d815480fb15dc2bc857b0a76363c29f806d00fa0556136896a80fb363c53c82b1055e03240dc82210526079c95088251a961c440bf820500fa02961558bf080fb10f403582af02ee08841ec886310b2149424980a5060a060c91e845d0e2a182411f84e5083a081c0e789f50e9601f2052c06b055e05dc110813d03ea07fc082871b0c6601f445d8553014a05543a587430761081603582af02ee08840dc8d9d07fa57241a7833b020a04f40ff8bf083cf29e440e926508de1df43c285e30c9249842d9831f0eba0eac3ca41d78aee0dcc24192f883670e6c97541478d921aa43e24113828e044c5e0809f1786120c0378bb2828f027c4a0811386a201ee0898bc7013e2f0c4bd848708f22bbc5dd822d019214041558ba500f601b42ae84ef26562ef43bc877d062e11cc20181b32542051c1b8837927ee2e7a0d9c1871bda1654182800d096a23c45a44147978a1b2c1de809f1786044c5e3879b177e254c3848b7900ea18e445382cb09be216c0eb824c80f7027c5e1848715de14045e28479177603240898bc71c720e4442f807b114a242c5df854f26561dec3be84ef08e6118c5de840317221b2cab884de8227027c5e181131766051c243939715dd051e0898bb3013e2f0c2418bc0822713fc04f806f128103fe9f582af03661f0a04fc2ad01fe08642828477079e027c5e082af15de25ec23f8bbb0c8a01a421c80eb13c103fe04f8bc1055e2bbc23f8bbb0c8a05d404f8bc1174a4afc1578aef0f5611fc5dd84d50a76217c485821912f64ffc1028187094e044c34481e70e7e2f1427880ff1779044e10c809f17822e9426a853b257e0abc57787ab08fe4ffc5e3805d28d6217c48588a510b60ef428284f1178a2ef45ca86cb2b021ca411882cb170a175409b86cb08561344249801109b213740898147294e1f8a0f3d49103cd086604f8bc1055e2bbc2428bb2813f13fc1578aef06922eec1518b79016e57b402e8b6f256a2e942808bc50f4a2ecc10c809f06162c7a04fc09f06e24d2a10cc349177657b402e8b6f05464ad430a82af15de2e9410c8097013a027c0368371275a157c707853b178e4db45df434986920d4627f8bb286930abc23d8aee868326c40db4337a4fe0eda19ac5050a020a4e0ea82b082bf256c82740a38cba)) (q (ReplayFast.packedGroup 6 0x5c15782b104ea19142398115019a002c0c084430239002e1578019002e0ac403b811f204209d4a4883ff0c8a11cc06680cb00ba02bc5c08189055e00643288443055a002c093896101de0bec0af4189855e0ac400b864508e6033402e8275022a01dca48801920420ffc2218517055e006400b82b100ee047c5c080af204209d4a4883ff0c8a045402e82ad12c2062436c8255121e00146b04189a9f611dc12a41818c8a0abc0bc411f802e22cc1058086823b155c0e040178872005a080c791023e11ec58d401780ee005ca488f10802f10e432280770cbe03dc301805d002e0adc3184093939a06241cb401783021b7cad886450cbe03dc3018783055a0abc02c85d100ee006408e80170922032c40d800b007e070431881d308ee04042e58092802f197cad886df030204742708645055e01642e88019002e134208ec64501ee180c21c82af023a12440478770823b14ec32280f7055a0abc02c85d1087201dc00c80cb001613bc27984c1023a0cac5bf851a823b006408e834d01250606157843909ea273207bc439040e139407b41799f423cba041c083076a15ca016c2e10356004417c82e3227500068a181db227600b4037862f02f240e40c0806d034e0004377850509fe4fa20d3c7510ea645040d3913c830344ec02284050abe07640eb893e82f3076c037862f0e4e017489f913b02c202bc00080450dde00c4855402d83b600b481c80df02aa25aa016c05d227e10cc0ed81e303ba05e40168181228107760ee896a83c7076c31741dd8abe2e020edc05d227e10cc32881bd2239075e00781ab0ea644f20e8c5c705c9073e22b8949010d02a60548d61016202a44eb80a91ac201ac089888d038714046ca41bf9ac201ac089843f2b62223c68f40b19b2200160029306815302a404382af25862fc415880c9103a19242f180b100d6044c1578511111e56c469784831a5902a605484ef087d02a6043842100d602a423b84f929c902a604382b529ca168427380a90dca0abc4c041bb862a22543c386b8836f1bf40f68736836b454484091ff050a0b4a022c12b0089022606f808883630df49c2883c825b04b442f890b03b906b611c83b4834b16ac8aa419f85e60b6c86c418b83a20baa0c3c48918a9060e1d187c282bf40f40af909082c3058431740f780b203da0c0c0051b2105fe19f900082ef05cc1fd800a82c7037c1444161880a02ba0aac30b030103ce6e38b3909123712078c7b50c810376106892525920552068c5990b5218144b6408781a24f9407880e5085603449f280f1136a03443b381c9010e0372072c64508e607bcaf695e50a9e0f9a068c0e50546039406880b508562d8407981571ea221844ba84bb0cc2262c26b4157803205b40b9806700c20d5c0b5867d072d03ce3b380e50ca2021c06e94bb036d037621680dc81e3034405a82b281cb02d412440dd912210cc44340d1855a02d41248087016a072406887f3193e121c58340d181a20e4c31740d1816a37f2043c42b016a021a062c44302e2080205ac42b055e02d449a80b50a02034205ac2af0856115c3c5877d01ba031499580b5078e17d206ec2af01be07243f984570efa0374995869681bb115c0358b6101b6038cab2878b0c961924032805f0556037c0e487f303e623ec14888f70f3a0cb422682c9276213da062c06b018a4e52068c0dd055e034206ec06b055e044c5b08345055635cc23c8d6a81a3376c23c8dbe816b01ac1578b61016a0aac18040b580d610ac33c4057803a015631f828513b9011e4e693d7081a058a01ec76b2aaa0a9a00ed17b00ae037c02a8057007a055c00e80430032110c023405782ae015a054c2a1034a0faa02bc0550962489c85384c7097a03740d180a9033d0156123922100aa429c02b817101ba481c025881310e213a49154057a442015c219922a80af007401e805708864884a3480a985b2481a02bd22b01a601548539221048e10cca348b5d16960b5c8df81ad01c6036c90382d901a201041c584c301e60d641558045093d015600e803d064e00f400e803f048e01ac0b88019008f021406e9207005e0b64072401da456015400e80dd00b2488c90385dd102621c40238b3124410156853801d01ba015491084bd0346481c16c84b1244e055c0cf4055803a037401c85c9240e5304025401d80aa015c0b884c72442007467980b51e65007602a8057003a037c054403da2f601c4915803d0872488a01ec43b244200f4123842b26c6481c8c9843b244200f4215824700a61f44486845900de386416b850509fe03c41e740b5835a0b5c05a41578b86553a080c1d1020102d60d8820081030cf44ef407d87b60aca014c0290c5d003e00782e6805311b40fd846f019607f40fb80b50ffe07240e1875713a613c428380190a0a1d5c99683710f1601f408289f5027201b4089821100d220e42b68d2b02c21fb43f887f90fbe248c59d8b3d00522c5a03ec757265a1e2c26894ed065e56bc215807d05ce1a84a34808080fb2bac94e848902ae003e00782f500f9055e3868d06801b16f400641558a86099404e86da82a7130409581be817f41ec8f291db017e466a0a8c48d063609e4142906681cb03944e6815b2869053e1b893f706f5051e64f8b07090e323209fc09b028d04be2e181e881ff0e9407f412787da0bf2091c08d081d) (q (ReplayFast.packedGroup 6 0x4f41988d2a80630abc00b80d70172041c21c800310a610c400dc2af0c8a11cc0e4817903fa02941988476802f033401e811d02e2056c08a805b003605cc00b90b7208e00cc00187d5021e00c40b682af00320a8c1ab803906964b748bc401781ca047405c8017055e0ab44dc4031a28641dc14291d48037006c08a80030096015c0018115007a05c4021804b009e06a407282f70dde000c00d8043048e1944942803110de21ac47787c702361a72025c03d02e2033400d80e501720abc15682a3023a052a021c03d009605b40b983fb008617fca6b404b807a05c4066801b022a039400186510e3e06dc0d485db00ae1bbc50882f70bda005c46e88ef0bfa12c4418401b807a018400d80c100b60abc00c803d0546006c01cc10902da05cc0bb835706b2040a00dc2ad022a039400184c5009e0334219800a802f016c08a803d055e0064001801700360c2418681a902da05cc03382a302ae0f0c25989fe8037005c08e81150006006c01c81a8803704c401e4017823a0b5c02d8115007a056c001810500960a1400b87d500720c248ea80e7098a006a01cc2a3012d005e001804b050a09dc01c8105023a0b5c07286510b7a005c00e86ef095607442ed919101da45fa00bc0e50bba20343e388111096204c3f3880b106620dc2de800300960a1416b805b06e200f40ad8651061201542ed85ed0de2005c2628f3323990156001828502b63bec8c1404b823a0b5c08a80e5007a056c001804b20b206dc02a84c520a20464259905680ab041416b905d01da1bbc0e890568097000c08a854701ca00e408e805b06e200f4328804b0bb612ac05e8309214e043c02a40bd85ae041418a84c50179012e00181150a8e039402588130fce00e408e82d700b600f40ad87d5021e51cc83b410f81d20d640918396817b012c40687c71022212c40987e7101620cc41b815b0ca2176c2f686f1002e41cc08c84b320e9005e01c80e7021e0c7440c8a1505760d1c05e802710b6005a0a5c0971371047e113814a81070d64167405b807a000c4b7803d12f2045407280b900060abc16380cd001626e40b8830f063203a42628397010e0a5c041805a823b00f4001896e81cb039408ac0b903020ac2075c0030975039601e817301720ac4072803d014a03ac77485a1022a07d40fe8396822b0feca6b40eb89ea00f2072c1c9014b000c372403d81e20abc05293d700b202ac06b82ad0172000c01e86e511da267a01ec2af014a4f5c1518f51017200f415840a581ae0abc15680b9134202e4157800301ca0d6c05286e51369029605c80d70a2256c405280e506e20ab4075811319d6223c66e40eb855e0a8c7a8826b0172035c28895b1014a03941ad8003012e0e8c1d084c509820fd412c81b4814b0abc06b80b900060ab4072835b01d63d4432880a50dca0d02078c0b91369029616b82a3000625d4a6b826b014a295440040eb85ae19e45bf40e581ae0abc4e680b901ca03ac16b82fb0cf2559a075c2af055a035c07580b9134103ae07282af01723d444e680d701d60c640018511098212cc0c58853066503ae1568003055e03ac2888a572b6209f416885a929ad03ae15780ea81cb035c15782ad01720c3c01680e501d7002c4c6848515e5039615782a31ea202e40018a57053a183c13e40d7855e006400180f0809b000c02687d481a3013c21987d4819b02e43da80ba809b000c328804f092e01340db40bb80060cda05cc2af0032000c07880b900060174af687bb0cc2190c15a897f09fe0ab41578d61165a32fc6ca8c8d02aa1e9405b86bd0dca216c12d8829266902e627f805d055a1eec0018661106a021c280800a8147000c93f409783760c62047c2af003220b2041c4f5005501de001862e802f083c0cc400b802e4b54005806b12d5002e96a89b7001625ba00bc50325a9000e03b800b002e000c15780190b96028c37f86c500e2044c15686890c62034427f821d1232290c0284003801601c404180030cbe1974005842b002e0abc00c805d02260ab40518783011e025c1ea88b509fa194c1b594510c0a034469586a1084a246437c887b131251a204bc2af002e002c02e82ad011e086c00c800301461b140898083085601dc31894510c0a0344350891900a21e940be826102ca217c17f87ef28d2059c8f485f32311020e00584ff002e0ab4001865f0cba0abc00c809701a2080a001c003011e020c005801700e20ab4034859b0cbe19741578019012e11cc0e4811513c207f4a7080b9048603ac1e740b9930e09ea001c08f0106002c00b8071055a189c32f865d055e000c45980979232044c19c834500a217e41b589bb0175023e27f800a8107002c27f800b002e173415686270b36165c32e82af0ca2020c45981c9022a05e40d094e105721d8a041c00b09e2002c15182af12b20ab448c80710436044c041825b011e1414028408f82fa217c42d8a0110522ce412f8db68107002c2e6807102260a8c1578959055a2464212821b0c4e10ac328808f00a205f4041885f14022ce2047c5050015020e05b821b2ae605f406b885b012e090412e882910f606f42ea85de8017002c281801700160394005805d055a005c04380cd055e02bc5c080b9011e149c12b80831b15023e157808f25c102e608a82ad055e140427780770171045600b8645022a22ca066d3450017) (ReplayFast.packedGroup 6 0x110a091c0230465047601193d68237008c5294119803227d208bc0231259045601189d0821f008c0fd410780462732082c02312d5040e00c89e081ff00641e840fd804624fa07dc019027103d60118b8081e3008c1e540ed803225b2028c02300a1039e00c845081c7008c49b40df80321c4a06dc0231231035e00c883e81a7006444f40d1803222ba064c0231ec5031e00c83828187008c9ab40c18046533205ec0232ba102d600c86aa8167008c57940b180463fb2057c0231ea102b601193e88153008c15940a580462c4a050c0231631027e0118ae88137008c584409980462bf204bc023161d02160118b0a8103008c586407b80462c12039c023167901be0118b4080d7008c59c406780462c5a032c02316a101860118b2480bf008c58340198046006202dd14b05fe47ca02ac695033e0692025c0431b25011613682af1fc9010e00b8c8c807708540be8a0110bd00e62a7891a805f458c3b5912c80571edc455402381be00bc01182ab005601bc157823701ea28745f8952708b2073c0e495650bea1a9c35181b91126276c44781b7033a125a017c2a101c6036c06f802f055e008c03786d70a1e00ac11b8a1d058e1dac9ce841309ce0fea017c2af004601bc36b850f01be0dc4011806f05560cd40548a0900460cd4155802b00de0abc50e8bf101a202c2015c5010047008c02e802f005601bc1b080b4805f00ac157802f065218ba017c03900d601bc155800b00ba0abc20491f122aa044c6ca8d971ac2123ca34402380460aac06f82a100de002c015805d055e00e4204862f005e45548f8876b28d22d2c0df83871ac100e69cb802a805f0abc204862f22aa47c43728b4a8047037c011806b055611dc01780c9005608b4032806f00ba02d402c82af2b62245c21f8427088e522c068402f80560aac011806b052256c464c807b1942538c641402380ba037c01182af193e017406f80d305560a8401c9153210647bc2e48b5d0142198c3b591fa805708dc01782ab00de010c015853b12b900ae01582ab01c6037c037806b005e1444021803b008a0a8402f806504e60e9435a86e50e8e2d1c3ca404580de2882021c0df00de00bc02e82af0046287201dc05d005e037c037806b0a2256c4155803b008a01bc0218d90808b01bc0dc404380de04a403594610086306c6168c0507b24ba440b404380de04a402283d9071a010c42f88630de61fbc3fd817e808b01bc1578bf0808713540d18164807701bc155812901be00bc02e806b16da32046488be902ca13540d180c6805f0aac035806f0cf2010a015c23700ba01bc03582af0056021c0e480df0556002c28895b1008a18bc372402b80de01ac15780df055600ec021802f008a00ac6d98bb71aca348c6da8141071e0a3a015c0df00560aac0378a2b025201ac28882af0f820a840718237019219540258bb51ac62a0c6608daf1b62348404c86cd2b6e216c1658d4d0e0a1c244138da70276566c31e404b81be00ac32a82ab00de28ac09480df00d628a41f580c300aa016c025888f1acd016e02f806500de344c5168d2709aa20140c7816e80ab017c032806f00d60abc4bb8ba3100a063c18984d480971b3402f806500de205c44787eb14c635a41658827031e0532022c12916da32046498c91192a31ac10b84d501021ccc447402f80de010c02e82af004600bc64f4023805610cc410802310f500be241806f008601ac01c802e808701ac1578301001500ee037806b0cf100e62f48c8900d60abc177809910be1fbc10a85e9057a4d2463995b1194900be6388c8716e2045c656402ba10609040118982800f00e402e920b22b6478c017805d241600ac8ad804b000e010c5a5403980ba482c015828319e6456a017c15900ba482c799915a800f0174003402b809602bc02e920b005648548f1802f009605843179217008a00ea015c02b00ba482c8ad8845011200e406c402f805600fc0258003242a211400d8622805700fc02e920b22b6012c04d80550856021c04280590ba200bc03980d902b605cc8f1803302b203f408c921109c200ac07d4055a2b601745a5920a807703649428873102a171401d94eb22b5012e02e805501be012a02ad20b01be42440698023235a54448ad4043808606ba025d15b242a0a0c848849500ba482a021d15b0046017490589f3008651a4003c42b000e021a021c0410006181c8f1809b05ae0b6c17a91c9242e008492085cb05e218bc4978045072900e60cb91e28037006c0388033855e005c05c899c80631304007401b855a00cc01e800310a610e4018873f003500c605c82af043600cc021804b0cde217c3f780390062000c42983cf02260af40b3813d066226f2025c043007202e4157821b006600f401884390856000c02883cf02fa217c42d81130fde20a40b381e101661ebc52a80ff0c8e18d4aa18959052a17cc0c6404381720abc48c40398a0a00f2019c03d0a0a00f40018853047610e401880b9084a19144be84730392295447b81fd0662317c6418ca1194631b40a78691025900c605c82af0032041c06b8031006600f42128645272605e401c843908e6320c64e81f703de032c26a853b015900e6488809e806701c40788031806213c400b4031802e01c4001801710a610e405c8107055e086c06b801b00a224643d280310582217c3f7811302ce)))) (q (q (ReplayFast.packedGroup 6 0x874032834511d213c400140a3818203fa04cc09b030e0262001c00301e5028600181468137000c64f409180060a1a047c003070901fe001813a80fb000c08b407b8006041203cc00301c501d6001851280d3000c2044067800602f2032c0031b01018e00180ac80bf000c054405b80061f0202cc00316f9014e0018cd280a3000c032404d800632ea024c00319a101160018bf88087000c65c403d8006283201ac003141500ce0018c4c805f000c665402b8006376a011c0031a0900760018dd48037000c6e340178006357a006c00319a9002600180fd00ce12e2003c2d9022245ea001c2ad0006006c7ba4003802e10ac00182a30046194421d8439000e00242ec8927004a00348b3912114b60c94017400d8ca2008c2ec8927000600d40068125038e4404264801c8013008c001800922c2049490d40098046000c32889270bb6448c145918e800f005c21c843b0046000c003904120a6427c03f9096800f000c00b843b100e01c400d80b9000e10ac01186512946235c46f8875106e21c4015806d0226109406d838d111e26bc828800920a900ae00b8071003602e421c806300d2001c015807d00060a8c3b5842501c2039c37282c50a0a11da00bc0170122191407580230ca2012c2198079007a009200bc6510096005c019402b80561ebc0ba808f017500ae3d780a300561414038826d003605d4050853b008601e4131804500061d541d780b900d2018c1e781390dca4c645ec814d0a35010e3d780a3005605d405a80a5026601e416187af0146011401180030dca015c37780b900a100f6328804b007a005c0ad934d0a3d00ae27f84248047006c05c8049008601c4003805d00063dd4156802b0a0a008a024c0b90ca210ac00b8340806752ec02f402ba3de454c901828b2105009602e803300a6452c02480af009a016408e8327002241f4410887b0502005428c886123b60a7c203802b112a016c03b802500ea029a026c053009202bc8c491ef010e012c32b91f12532021c026404980a60394086403380ba014c019805d00a6287402e91ef0092327c2f484870a02026a024c05d23de014c8a5824f00f6012402c91e90192202c43a890d08b2280a064ca3502d241f4055801080f701748f780530a0646248a5824f064e41f421b8a35101621d45b68a0300f6116410987d30f9613bc6474053a3de014c8f886570856452c1279189088a049446d907d11ce00fc064812f2339014e2158077087201d47ba9189009b47a402980032296093c8f7907d009a467443d8b5d01aa327c2408f12809b072402640cb85fe0042033c067090e3412030c0c3019602446b5806108f613fc6b040cb82ae13fc061cd7100c2030c0308d71090a3582061c6eb000e045205fc505017e033450e40bf802e0412059c0c91e6100660b68018814b000c0c140a1800604fa04fc3930029023e001808e800300048a2409580b20562048c0032bd901f6001823a80f3000c42940758abe0052013c381004d00ee1cd83dd07b60f4a012c003012a017401d801100f2009403a40798006024403e84ef00f10256143848701650246052848719dd01f65c48487013d01e668381211286217c48582e9090e19c4050404d8006005427f813a8077021c02c81288053000c1b440158076000c21c8369002a172c449804c802b000c21c8029012201e42cc80770006043c3a3814f09e20da4038805d012a539c0a2801509a202a403e8901117e0e2a04ac06900f2166403180d30006053c03b92670952248422680e2812301e42cc8003029e01a403b81f703de07f4048834f26b60502048c003087200a203cc00306d210e403c804d81da038a014c02901c500ee0018104806f024409640258866016a00ac43927c9001e2838015004a000c4be95ed000e1cfc01b80b110aa0f3a01bc4c10a7602c442a8374802b009400a84c10872000c4be864514aa001c94081c90196006c49080ef058d0056012853b00061914330879712fa57b439f84f1043a044c0bd8014804b000c4be95ed10a6191452a80070e7e007c03484390246006c08181c9004a52f441c812708ee013451d815d17d1005600a8dd71ae200ec6e2401589aa15f46b68a011185001e001873f01461ef403880950c8a007c07d83cf017e030c00a87af0ca210ac26484c303aa117c83d91e523b6162400380370765025605187bd0f7602fc06180150f5e1de400186510856032c2488e17012a11342b882590ac6423c8d5921304fe17ec47184c7241102fe0618071002a028c3de877900061cfc0ca80d70196124470b8095026e0f3c26484c7036202fa06bc645003e0462061c645003e3e8408c80c2802b028c3de87af0ef2191400f801501ae006c1dc83b5060e0dbc21c81c8802b028c322801f002a1ef43d780fb026a0ee2020c2ad0c2a0e7411183ab0a1a010414f84c10396046c08484170dca06a416e82f3224e034613f9038808301040e2840d044613240684023804610c20adc0230959024e01180928203008c0804019803205da0acc0230ba103ce01180f282ab008c0aa40478046011a014c0230051029e01180a6818b008c062407d804601f20a3c023028d055e01181f0829f008c122414d8046066a055c0230155052e011835a8283006420c413d8032094a09dc023055104e600c816a825b008c22041298046) (ReplayFast.packedGroup 5 0x14a018c02d091202741cc904f00b2010c83d831d109100b62bb809880471224029956300b2008603884850095004e0018012803b13fc03e40138026006600280a080270b3403d4005800a017a007c29f001e004c03182c7044601bc1bb4013873a004c001802b000a1b9c135811f015d004e00983a70012003c03186e500ae0bdc0d4812b0006011a009c39d074e003c03180030082054c02a400f8026002e001807a800b01fc3bf8005001e00640558171053e002a00cc297001e0014016836506c60e5c14f800b007e02ca005c02b0dce018c15f8283001617a403a86290121003e0028037052e09c42d085a9003a00b40078397020e0b54ad88ee90031007604a8019819e01fa007c1f503d6001414b802b0dce00b401080e901f20cc43bd8019004621542c14005801e0dc414f80c3000a00746c8848700e5003e00780370a0608940a5810700b60e840c283590012011c01880c680b70a7c033807e801f0a6414b829f00b600241dc8bd906be03141d7801b001e0e5c13482670d7604f202dc29f006e0a5c01586e700d61dec046878d04e20e5c1d183590126016c196858109de0eea046c269076a006c03d406b853e00dc9ee829901ee01ac3088269113a0ed400d82b080d70a7c035803727ba0a6407b82d702c60a5c01586e70f1a037c1cb93e5020200941f9808701ea1bca035c03700c61664138835927621b04263806a80570224015408b8736002201bc08d006d01be26183e8805700ac045848700dd023e0d980088117070c03d40898a0201ea03cc2f301b101560048047020e001ca828054800f001c8aa80cb240d000689380d1000100b6187802d001101ae18a800f00110196283807a80c7005400d807680c3140405f404f8a0601ea014c029073a3dd2014cf75030a08d43bc836d0112073426082fb06320022011c0030cf1006e2af806d00524c9c1048229045e044c030850109fe13bc1e7804f10be008c00d8d8d090e01aa027c17d1c1a00aa011c1430fde242c6e8810b004633d43388d068053018c027809f00be00a44a9406389fe01fa027c55b09de246c02784ff0d7e3f6402f808b011e01fa027c4ff00524a843d8858303de1afc7ec881d00fd00a63d8866b0f6215440148753009d00a63d885510b0607ac20a81ef0d5e11ac01484ff095212d403f88f500c60f1443b847280c7193402f404f8e2e2ec200fc6e505e606a2001c071022613fc0018439087610ac03c8459002a01f40e486e50faa013c24b81b7033a1f4c19e893080274bac058891a800713fc01f800302da05cc07840038a0a018c03c84390006028caa680131492007a001c1130186)) (q (ReplayFast.packedGroup 4 0x160018018800300140004013800a20c2008c28d04d500261848008800f007405040058006077c009802d00c60024002802f057e009a002c04f005a018c0448009015e001c002829f0022007c050401187b60f74041826f04d604242248800800b00b400288f7004d001e016806300120b640038011004a0bfc0a49086805f0bb403c402d805a04c4001800b005a047408380af003208bc97582a50072064a016c00300ba01ec281807b003601dc40382d702aa049c125881310e2140400c92eb024e006c03b880709de0e9c00d807712360c8401d808700d203d41fc909a804f33cc012400d853e0032010c0270fb9005602b87d50dde00aa006c0150042025c0068003090e330a00ac015003601240408003005d0056001808900290086010802d199100be2438cc080430184010402d805e13fc0428487197d0056042848900a6005402f402982160d0c01a4015810a008400a84890019008e1d38008802b008c004802d075239843d98577002a1afc305875b1eea1f841634023810a00a41a180310046042c01ac013002100c62bb800f013100a6014857700c900a6042848900b10086042805f00421224007809a80430084011c4890089008602f802309120082011c023001200a42448035007a037402640298736064401480310912) (q (ReplayFast.packedGroup 2 0x248a004cd97005617a4031814b015e06b43ea4001800a0064003800300c6003400592eb0046023c00d8015001202bc0a581ad002200040db831d00c6130425981510456004a00cc00500164bac011806c802b0014003800300c6003400592eb0046023c00d814b015e06b400a8011800a0afc372808b0021) (ReplayFast.packedGroup 1 0x30016140c0898005000e0004015800f005201b2000c00b0a060014005801b000e000c000800d25d6008c047800900a2005c01980b70042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32077 : (runProg 6 (evenMask 217) (s32077,get4 s32077 0) p32077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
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
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h68 h82 h84 h86 h88 h102 h104 h106 h108
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,Z6670,(R u1 Z3 1)⟩,⟨(R u79 Z753 79),Z4324,(R Z7684 u92 92),(R u79 Z753 79)⟩,⟨(R Z1761 u102 102),(R (R Z5106 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2727 113),Z5861,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3661,(R Z6978 u92 92),(R u1 Z213 1)⟩,⟨Z1093,Z4570,Z1093,Z1093⟩,⟨(R u40 Z2040 40),(R Z5363 u86 86),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2955 113),Z6125,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3848,Z7135,(R u65 Z452 65)⟩,⟨Z1311,(R Z4786 u86 86),Z1311,Z1311⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5554 u38 38) u102 102),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3109 108),(R Z6264 u83 83),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4100,(R (R Z7320 u83 83) u92 92),(R u79 Z645 79)⟩,⟨Z1508,Z4968,Z1508,Z1508⟩,⟨(R u108 Z2499 108),Z5747,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3252 127),Z6494,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3521,Z6710,(R u65 Z26 65)⟩,⟨(R u79 Z786 79),Z4410,Z7768,(R u79 Z786 79)⟩,⟨Z1812,Z5144,Z1812,Z1812⟩,⟨(R Z2778 u38 38),Z5930,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z270 u38 38),Z3706,Z7025,(R Z270 u38 38)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z4610 u38 38) u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2109,(R (R (R Z5388 u38 38) u86 86) u102 102),Z2109,Z2109⟩,⟨(R Z2991 u42 42),Z6163,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z491,Z3879,(R (R Z7178 u82 82) u83 83),Z491⟩,⟨Z1356,Z4838,Z1356,Z1356⟩,⟨Z2318,Z5613,Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z6311,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,Z4146,(R Z7430 u92 92),Z688⟩,⟨Z1532,Z4998,Z1532,Z1532⟩,⟨(R u113 Z2530 113),Z5774,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),Z6531,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3566,(R Z6908 u82 82),(R u68 (R u65 Z63 65) 68)⟩,⟨Z881,Z4462,Z881,Z881⟩,⟨(R Z1892 u38 38),Z5167,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2834 127),Z6058,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3759,(R Z7067 u83 83),(R u15 Z320 15)⟩,⟨Z1260,Z4692,Z1260,Z1260⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5469,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u106 Z3011 106),(R Z6196 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z518 15),Z4006,(R Z7223 u82 82),(R u15 Z518 15)⟩,⟨Z1407,(R (R Z4874 u38 38) u102 102),Z1407,Z1407⟩,⟨Z2358,(R (R Z5654 u38 38) u102 102),Z2358,Z2358⟩,⟨Z3208,Z6412,Z3208,Z3208⟩⟩,⟨⟨Z714,Z4186,(R Z7567 u92 92),Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5025 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z5795 u38 38) u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3316,Z6562,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3617,Z6935,(R u84 (R u68 Z175 68) 84)⟩,⟨Z1037,Z4510,Z1037,Z1037⟩,⟨(R u40 Z1984 40),(R Z5336 u86 86),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6092 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u88 Z393 88),Z3800,(R Z7109 u92 92),(R u88 Z393 88)⟩,⟨Z1293,Z4730,Z1293,Z1293⟩,⟨(R u108 Z2217 108),Z5518,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3062 127),(R Z6228 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4052,(R Z7248 u82 82),(R (R Z587 u4 4) u44 44)⟩,⟨Z1482,Z4919,Z1482,Z1482⟩,⟨(R u106 Z2393 106),(R (R Z5708 u38 38) u102 102),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3228,(R Z6455 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z735 15),(R Z4282 u86 86),(R Z7639 u92 92),(R u15 Z735 15)⟩,⟨Z1659,(R Z5074 u86 86),Z1659,Z1659⟩,⟨(R u49 Z2610 49),Z5823,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,Z6608,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3467,(R Z6691 u116 116),(R u1 Z7 1)⟩,⟨Z758,Z4356,Z7693,Z758⟩,⟨Z1783,Z5123,Z1783,Z1783⟩,⟨(R u113 Z2738 113),Z5866,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3668,Z6982,(R u65 Z226 65)⟩,⟨(R Z1098 u24 24),Z4580,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u40 Z2050 40),(R Z5371 u86 86),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2965,Z6131,Z2965,Z2965⟩⟩,⟨⟨Z462,Z3859,Z7151,Z462⟩,⟨Z1321,(R Z4797 u86 86),Z1321,Z1321⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5558 u38 38) u102 102),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3127 63),(R Z6280 u83 83),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4116,(R (R Z7333 u83 83) u92 92),(R u79 Z656 79)⟩,⟨Z1512,Z4976,Z1512,Z1512⟩,⟨(R u49 Z2511 49),Z5751,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),Z6503,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,Z6886,(R u65 Z30 65)⟩,⟨(R u79 Z791 79),Z4422,Z7851,(R u79 Z791 79)⟩,⟨Z1817,Z5152,Z1817,Z1817⟩,⟨(R Z2800 u102 102),Z5951,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3724,(R Z7038 u82 82),(R Z294 u86 86)⟩,⟨(R u88 Z1218 88),(R (R Z4618 u38 38) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2116 106),(R Z5411 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2997 106),Z6168,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z497,Z3883,(R (R Z7190 u82 82) u92 92),Z497⟩,⟨Z1383,Z4857,Z1383,Z1383⟩,⟨Z2329,(R (R Z5617 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3183,Z6336,Z3183,Z3183⟩⟩,⟨⟨Z692,Z4158,Z7434,Z692⟩,⟨Z1539,Z5007,Z1539,Z1539⟩,⟨(R u113 Z2534 113),Z5780,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),Z6538,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z88,Z3579,(R Z6915 u82 82),Z88⟩,⟨(R Z887 u20 20),Z4474,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1897,Z5189,Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6063,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3764,Z7072,(R u79 Z335 79)⟩,⟨Z1265,Z4704,Z1265,Z1265⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5477 u38 38) u102 102),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3023 63),(R Z6204 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4014 u38 38) u102 102),(R (R Z7227 u82 82) u92 92),(R u15 Z531 15)⟩,⟨(R Z1418 u20 20),Z4880,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2372 u38 38),Z5662,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3214,Z6434,Z3214,Z3214⟩⟩,⟨⟨Z718,(R Z4259 u86 86),(R Z7585 u116 116),Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5032,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z5805 u38 38) u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3324,Z6567,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3632,(R Z6943 u116 116),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1064,Z4522,Z1064,Z1064⟩,⟨Z2016,(R Z5341 u86 86),Z2016,Z2016⟩,⟨(R u49 Z2921 49),Z6099,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3814,(R Z7116 u92 92),(R u1 Z415 1)⟩,⟨Z1297,Z4737,Z1297,Z1297⟩,⟨(R u108 Z2225 108),Z5532,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3073,(R Z6234 u83 83),Z3073,Z3073⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4068,(R Z7256 u82 82),(R (R Z591 u4 4) u44 44)⟩,⟨Z1495,(R Z4940 u86 86),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5716,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R Z6464 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4294 u86 86),(R Z7643 u92 92),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,Z5829,Z2664,Z2664⟩,⟨Z3420,(R Z6620 u116 116),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z6699,(R u1 Z18 1)⟩,⟨(R u15 Z762 15),Z4376,(R Z7720 u116 116),(R u15 Z762 15)⟩,⟨Z1788,Z5128,Z1788,Z1788⟩,⟨(R u113 Z2745 113),Z5872,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3692,(R Z6989 u116 116),(R u65 Z237 65)⟩,⟨Z1142,(R (R Z4592 u38 38) u102 102),Z1142,Z1142⟩,⟨(R u40 Z2055 40),(R Z5378 u86 86),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2978,Z6146,Z2978,Z2978⟩⟩,⟨⟨(R Z481 u42 42),Z3863,Z7168,(R Z481 u42 42)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4813,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u108 Z2293 108),Z5596,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3140 63),(R Z6288 u83 83),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4128 u86 86),(R Z7386 u83 83),(R u79 Z660 79)⟩,⟨Z1516,(R (R Z4982 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2519 49),(R (R Z5757 u38 38) u102 102),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3260 127),Z6512,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3542,Z6899,Z35⟩,⟨Z810,(R (R Z4436 u38 38) u102 102),Z810,Z810⟩,⟨(R u40 Z1824 40),(R (R Z5157 u38 38) u102 102),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6036 u82 82),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3742,(R Z7043 u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1228 88),Z4636,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5415 u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z3003 106),(R Z6176 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z501 106),Z3976,(R Z7196 u82 82),(R u106 Z501 106)⟩,⟨(R (R Z1392 u83 83) u92 92),Z4862,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2342,(R (R Z5623 u38 38) u102 102),Z2342,Z2342⟩,⟨Z3195,Z6344,Z3195,Z3195⟩⟩,⟨⟨Z703,Z4170,Z7444,Z703⟩,⟨(R Z1548 u86 86),Z5011,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2538 113),Z5785,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3293 127),Z6547,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3593,(R Z6922 u83 83),(R u1 Z103 1)⟩,⟨Z935,Z4490,Z935,Z935⟩,⟨(R Z1919 u102 102),(R Z5314 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2859,Z6071,Z2859,Z2859⟩⟩,⟨⟨Z349,Z3771,Z7081,Z349⟩,⟨Z1285,Z4712,Z1285,Z1285⟩,⟨(R u106 Z2187 106),Z5503,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3037 63),(R Z6218 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4032,(R (R Z7234 u82 82) u92 92),(R u79 Z551 79)⟩,⟨Z1465,Z4902,Z1465,Z1465⟩,⟨Z2377,(R (R Z5676 u38 38) u102 102),Z2377,Z2377⟩,⟨Z3220,(R Z6440 u116 116),Z3220,Z3220⟩⟩,⟨⟨Z722,(R Z4264 u86 86),Z7604,Z722⟩,⟨(R Z1627 u24 24),Z5047,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z5809 u38 38) u102 102),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3328,Z6580,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3639,Z6960,(R u84 (R u68 Z187 68) 84)⟩,⟨(R Z1074 u86 86),Z4544,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2027 u104 104),(R Z5348 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2930 49),(R Z6106 u83 83),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3829,Z7120,(R u65 Z434 65)⟩,⟨Z1301,Z4747,Z1301,Z1301⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5540,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3089,(R (R Z6246 u83 83) u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4076,(R Z7281 u82 82),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1500,(R Z4948 u86 86),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5721 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),(R Z6480 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4302 u86 86),(R Z7650 u92 92),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5086 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2671 u20 20),Z5834,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3436,Z6658,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R Z6704 u116 116),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4400,Z7732,(R u15 Z766 15)⟩,⟨Z1798,Z5137,Z1798,Z1798⟩,⟨Z2768,(R Z5890 u83 83),Z2768,Z2768⟩⟩,⟨⟨Z250,Z3699,(R Z6998 u116 116),Z250⟩,⟨(R u88 Z1159 88),(R (R Z4605 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2104 u42 42),(R (R (R Z5384 u38 38) u86 86) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2987,(R Z6158 u116 116),Z2987,Z2987⟩⟩,⟨⟨(R Z485 u42 42),Z3873,Z7172,(R Z485 u42 42)⟩,⟨(R (R Z1340 u82 82) u92 92),Z4820,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2302,Z5604,Z2302,Z2302⟩,⟨(R u127 Z3154 127),Z6298,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z677,Z4138,Z7422,Z677⟩,⟨Z1520,Z4988,Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z5762,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z6524 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,(R Z6904 u82 82),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4452,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R (R Z5162 u38 38) u102 102),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u63 Z2815 63),Z6044,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3747,(R Z7051 u82 82),(R u15 Z309 15)⟩,⟨Z1247,Z4648,Z1247,Z1247⟩,⟨(R u106 Z2170 106),Z5440,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3007 106),(R (R Z6188 u82 82) u92 92),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z505 106),(R Z3988 u86 86),(R Z7201 u82 82),(R u106 Z505 106)⟩,⟨Z1400,(R (R Z4870 u38 38) u102 102),Z1400,Z1400⟩,⟨Z2347,Z5643,Z2347,Z2347⟩,⟨Z3199,Z6406,Z3199,Z3199⟩⟩,⟨⟨Z709,Z4178,Z7459,Z709⟩,⟨(R Z1552 u86 86),Z5019,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2543 49),(R (R Z5791 u38 38) u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),Z6556,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3613,(R (R Z6929 u83 83) u116 116),(R u68 (R u65 Z118 65) 68)⟩,⟨Z943,Z4500,Z943,Z943⟩,⟨Z1977,(R Z5328 u86 86),Z1977,Z1977⟩,⟨(R u40 Z2873 40),Z6080,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3794,Z7105,(R u88 Z382 88)⟩,⟨Z1289,Z4722,Z1289,Z1289⟩,⟨(R Z2210 u44 44),Z5510,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3051 127),(R (R Z6223 u82 82) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z562,Z4040,(R Z7238 u82 82),Z562⟩,⟨Z1478,(R (R Z4912 u38 38) u102 102),Z1478,Z1478⟩,⟨Z2384,Z5683,Z2384,Z2384⟩,⟨Z3224,Z6448,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z728 15),(R Z4274 u86 86),Z7632,(R u15 Z728 15)⟩,⟨(R Z1631 u24 24),Z5053,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),(R (R Z5813 u38 38) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R Z6592 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3645,Z6970,(R u1 Z200 1)⟩,⟨Z1083,(R (R Z4554 u38 38) u102 102),Z1083,Z1083⟩,⟨(R u40 Z2036 40),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u113 Z2946 113),Z6118,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,Z7126,(R u65 Z446 65)⟩,⟨Z1305,(R (R Z4759 u38 38) u102 102),Z1305,Z1305⟩,⟨(R u108 Z2274 108),Z5547,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3095 u44 44),(R Z6254 u83 83),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4084,(R (R Z7291 u82 82) u116 116),(R u15 Z622 15)⟩,⟨Z1504,(R (R Z4957 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u40 Z2468 40),Z5730,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3248 127),(R Z6486 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4310 u86 86),(R Z7658 u92 92),(R u79 Z749 79)⟩,⟨(R Z1736 u42 42),Z5099,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2706 49),Z5855,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,(R Z6663 u116 116),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,Z6671,(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R (R Z4334 u38 38) u102 102),(R (R Z7685 u92 92) u116 116),(R u79 Z754 79)⟩,⟨Z1765,Z5116,Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z5863,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z218,Z3663,(R (R Z6979 u92 92) u116 116),Z218⟩,⟨Z1094,Z4574,Z1094,Z1094⟩,⟨(R u40 Z2047 40),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2956 113),Z6126,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,Z3849,Z7136,Z455⟩,⟨Z1312,(R Z4788 u86 86),Z1312,Z1312⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5555 u38 38) u102 102),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6270 u83 83),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z646 79),Z4104,(R Z7330 u83 83),(R u79 Z646 79)⟩,⟨Z1509,Z4969,Z1509,Z1509⟩,⟨(R Z2504 u104 104),Z5748,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3253 127),Z6495,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3527,Z6711,(R u65 Z27 65)⟩,⟨(R u79 Z787 79),Z4412,Z7796,(R u79 Z787 79)⟩,⟨Z1813,Z5146,Z1813,Z1813⟩,⟨(R Z2779 u38 38),Z5938,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3716,Z7032,(R Z272 u38 38)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4612 u38 38) u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2110 106),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2992,Z6164,Z2992,Z2992⟩⟩,⟨⟨(R u106 Z492 106),Z3880,(R (R Z7179 u82 82) u83 83),(R u106 Z492 106)⟩,⟨Z1361,Z4848,Z1361,Z1361⟩,⟨Z2319,Z5614,Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z6312,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4150,(R (R Z7431 u92 92) u116 116),Z689⟩,⟨Z1533,Z5002,Z1533,Z1533⟩,⟨(R u113 Z2531 113),Z5775,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),Z6534,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3572,(R Z6911 u82 82),(R u68 (R u65 Z65 65) 68)⟩,⟨Z882,Z4466,Z882,Z882⟩,⟨(R Z1893 u38 38),Z5178,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2837 127),Z6059,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3760,Z7069,(R u79 Z328 79)⟩,⟨Z1261,Z4694,Z1261,Z1261⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5472,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3013,(R Z6198 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z519 15),Z4008,(R (R Z7224 u82 82) u116 116),(R u15 Z519 15)⟩,⟨Z1410,(R (R Z4875 u38 38) u102 102),Z1410,Z1410⟩,⟨Z2364,Z5655,Z2364,Z2364⟩,⟨Z3210,Z6420,Z3210,Z3210⟩⟩,⟨⟨Z715,Z4188,(R (R Z7575 u92 92) u116 116),Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5026 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),(R (R Z5802 u38 38) u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,Z6563,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3618,Z6936,(R u84 (R u68 Z177 68) 84)⟩,⟨Z1038,Z4514,Z1038,Z1038⟩,⟨Z1989,(R Z5337 u86 86),Z1989,Z1989⟩,⟨Z2912,Z6094,Z2912,Z2912⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z3810,(R Z7110 u92 92),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1294,Z4732,Z1294,Z1294⟩,⟨(R u108 Z2219 108),Z5519,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3063 127),(R Z6230 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4058 u86 86),(R Z7249 u82 82),(R Z588 u44 44)⟩,⟨Z1490,Z4920,Z1490,Z1490⟩,⟨(R Z2398 u102 102),Z5713,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3229,(R Z6456 u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z737 15),(R Z4284 u86 86),(R (R Z7640 u92 92) u116 116),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5075 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z5824,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,Z6616,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R Z6692 u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4357,(R Z7694 u116 116),(R u15 Z759 15)⟩,⟨Z1785,Z5124,Z1785,Z1785⟩,⟨(R u113 Z2739 113),Z5867,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3689,Z6983,(R u65 Z227 65)⟩,⟨(R Z1100 u24 24),Z4586,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 (R Z2051 u38 38) 40),(R Z5372 u86 86),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨Z2966,Z6132,Z2966,Z2966⟩⟩,⟨⟨Z471,Z3860,Z7159,Z471⟩,⟨Z1324,(R (R Z4804 u38 38) u102 102),Z1324,Z1324⟩,⟨(R u108 Z2285 108),Z5574,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3128 63),(R (R Z6282 u83 83) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4118,(R (R Z7334 u83 83) u92 92),(R u79 Z657 79)⟩,⟨Z1513,Z4977,Z1513,Z1513⟩,⟨(R u49 Z2514 49),(R (R Z5753 u38 38) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),Z6504,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,(R Z6889 u92 92),(R u65 Z31 65)⟩,⟨(R u79 Z792 79),Z4426,(R Z7852 u116 116),(R u79 Z792 79)⟩,⟨Z1818,Z5153,Z1818,Z1818⟩,⟨(R Z2801 u86 86),Z6030,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z295 u102 102),Z3737,(R Z7040 u82 82),(R Z295 u102 102)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4620 u38 38) u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2122,(R Z5412 u86 86),Z2122,Z2122⟩,⟨Z2998,(R (R Z6170 u82 82) u83 83),Z2998,Z2998⟩⟩,⟨⟨(R u106 Z498 106),Z3885,(R Z7191 u82 82),(R u106 Z498 106)⟩,⟨(R (R Z1388 u83 83) u92 92),Z4858,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2330,(R (R Z5619 u38 38) u102 102),Z2330,Z2330⟩,⟨Z3189,(R Z6338 u116 116),Z3189,Z3189⟩⟩,⟨⟨Z694,Z4160,Z7440,Z694⟩,⟨Z1542,Z5008,Z1542,Z1542⟩,⟨(R u113 Z2535 113),Z5782,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),Z6539,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R Z6916 u82 82),(R u1 Z100 1)⟩,⟨(R Z888 u20 20),(R (R Z4478 u38 38) u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1911,Z5190,Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6064,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3765,Z7074,(R u79 Z341 79)⟩,⟨Z1267,Z4706,Z1267,Z1267⟩,⟨(R u106 Z2179 106),(R (R Z5478 u38 38) u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3024 63),(R Z6210 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4016 u38 38) u102 102),(R (R Z7228 u82 82) u92 92),(R u79 Z544 79)⟩,⟨Z1447,Z4890,Z1447,Z1447⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z5663 u38 38) u102 102),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3216,Z6436,Z3216,Z3216⟩⟩,⟨⟨Z719,(R Z4260 u86 86),Z7587,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5034,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),(R (R Z5806 u38 38) u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3325,Z6568,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z3633,Z6944,(R u84 (R u68 Z184 68) 84)⟩,⟨(R Z1070 u86 86),Z4524,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2019,(R Z5342 u86 86),Z2019,Z2019⟩,⟨(R u49 Z2926 49),Z6100,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3816,(R Z7117 u92 92),(R u1 Z420 1)⟩,⟨Z1298,Z4738,Z1298,Z1298⟩,⟨Z2235,(R (R Z5533 u38 38) u102 102),Z2235,Z2235⟩,⟨Z3080,(R Z6236 u83 83),Z3080,Z3080⟩⟩,⟨⟨(R u68 Z593 68),Z4070,(R (R Z7262 u82 82) u116 116),(R u68 Z593 68)⟩,⟨Z1496,(R Z4941 u86 86),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5717 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6470 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4296 u86 86),(R Z7644 u92 92),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5080 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2668,Z5830,Z2668,Z2668⟩,⟨Z3432,Z6624,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,Z6700,(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4380,Z7728,(R u15 Z763 15)⟩,⟨Z1789,(R (R Z5129 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2750,Z5878,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z238 65),Z3694,Z6990,(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R (R Z4598 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,(R Z5380 u86 86),Z2083,Z2083⟩,⟨Z2980,Z6148,Z2980,Z2980⟩⟩,⟨⟨(R Z482 u42 42),Z3864,Z7169,(R Z482 u42 42)⟩,⟨(R Z1337 u92 92),Z4815,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2295,Z5598,Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R Z6290 u83 83),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,Z4132,(R Z7397 u83 83),Z669⟩,⟨Z1517,Z4983,Z1517,Z1517⟩,⟨(R u49 Z2520 49),(R (R Z5758 u38 38) u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3261 127),Z6520,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,Z6900,(R u1 Z40 1)⟩,⟨Z811,Z4440,Z811,Z811⟩,⟨(R u40 Z1830 40),(R (R Z5159 u38 38) u102 102),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6038 u83 83),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3743,(R Z7045 u82 82),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4638,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5432,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3004,(R Z6182 u82 82),Z3004,Z3004⟩⟩,⟨⟨Z502,Z3978,(R Z7198 u82 82),Z502⟩,⟨Z1395,Z4864,Z1395,Z1395⟩,⟨Z2343,Z5628,Z2343,Z2343⟩,⟨Z3196,Z6346,Z3196,Z3196⟩⟩,⟨⟨Z705,Z4172,(R Z7450 u116 116),Z705⟩,⟨Z1549,(R (R Z5012 u38 38) u102 102),Z1549,Z1549⟩,⟨(R u113 Z2540 113),Z5786,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),Z6548,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,(R Z6923 u83 83),(R u1 Z104 1)⟩,⟨(R Z939 u20 20),Z4492,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1920 u102 102),(R Z5316 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u40 Z2862 40),Z6072,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z353,Z3773,(R Z7095 u92 92),Z353⟩,⟨Z1286,Z4716,Z1286,Z1286⟩,⟨Z2189,Z5506,Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R Z6219 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4034,(R (R (R Z7235 u82 82) u92 92) u116 116),(R u79 Z555 79)⟩,⟨Z1469,Z4908,Z1469,Z1469⟩,⟨Z2378,(R (R Z5677 u38 38) u102 102),Z2378,Z2378⟩,⟨Z3221,Z6442,Z3221,Z3221⟩⟩,⟨⟨Z723,(R Z4266 u86 86),Z7611,Z723⟩,⟨(R Z1628 u24 24),Z5049,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,(R (R Z5810 u38 38) u102 102),Z2594,Z2594⟩,⟨Z3366,Z6587,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u68 Z189 68),Z3641,Z6961,(R u68 Z189 68)⟩,⟨Z1075,Z4546,Z1075,Z1075⟩,⟨(R Z2028 u104 104),(R Z5350 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6108 u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3830,Z7122,(R u65 Z437 65)⟩,⟨Z1302,Z4749,Z1302,Z1302⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5541,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R Z3092 u44 44),(R (R Z6248 u83 83) u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4078,(R (R Z7287 u82 82) u116 116),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1501,(R Z4949 u86 86),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5722 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),(R (R Z6482 u92 92) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4304 u86 86),(R Z7651 u92 92),(R u79 Z746 79)⟩,⟨Z1712,(R Z5087 u86 86),Z1712,Z1712⟩,⟨(R Z2672 u20 20),Z5837,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3437,Z6659,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z6706 u116 116),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),Z4404,Z7739,(R u15 Z767 15)⟩,⟨Z1808,Z5138,Z1808,Z1808⟩,⟨(R Z2774 u38 38),Z5914,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z259,Z3701,Z6999,Z259⟩,⟨Z1171,(R (R Z4606 u38 38) u102 102),Z1171,Z1171⟩,⟨(R Z2105 u42 42),(R (R (R Z5385 u38 38) u86 86) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2988 u42 42),(R Z6159 u116 116),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z486,Z3874,(R (R Z7173 u82 82) u83 83),Z486⟩,⟨Z1341,Z4827,Z1341,Z1341⟩,⟨Z2303,Z5605,Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R Z6302 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z678,Z4140,(R Z7423 u92 92),Z678⟩,⟨Z1527,Z4989,Z1527,Z1527⟩,⟨(R u113 Z2527 113),Z5763,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),Z6526,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3560,(R (R Z6905 u82 82) u92 92),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4456,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u68 Z1859 68) 108),(R (R Z5163 u38 38) u102 102),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u63 Z2820 63),Z6050,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3749,(R Z7052 u82 82),(R u15 Z315 15)⟩,⟨Z1256,Z4676,Z1256,Z1256⟩,⟨(R u106 Z2171 106),Z5451,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3008 106),(R Z6190 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z506,Z3994,(R (R Z7215 u82 82) u92 92),Z506⟩,⟨Z1401,(R (R Z4871 u38 38) u102 102),Z1401,Z1401⟩,⟨Z2348,Z5648,Z2348,Z2348⟩,⟨Z3200,Z6408,Z3200,Z3200⟩⟩,⟨⟨Z711,Z4180,Z7484,Z711⟩,⟨Z1553,(R (R Z5021 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2544 49),(R (R Z5792 u38 38) u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3298 127),(R Z6558 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R Z6930 u83 83),(R u65 Z127 65)⟩,⟨Z1023,Z4502,Z1023,Z1023⟩,⟨(R u40 Z1978 40),(R Z5329 u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2881 u24 24),Z6088,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z3795,Z7106,(R u88 (R u68 Z385 68) 88)⟩,⟨Z1290,Z4724,Z1290,Z1290⟩,⟨(R Z2211 u44 44),Z5511,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3056 127),(R (R Z6224 u82 82) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,Z4046,(R (R Z7245 u82 82) u116 116),Z565⟩,⟨Z1479,Z4916,Z1479,Z1479⟩,⟨(R u106 Z2386 106),Z5693,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3225,(R Z6450 u92 92),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z730 15),(R Z4276 u86 86),(R Z7633 u92 92),(R u15 Z730 15)⟩,⟨(R u88 Z1646 88),Z5054,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2598 49),(R (R Z5814 u38 38) u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,Z6595,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3647,(R Z6971 u92 92),(R u1 Z201 1)⟩,⟨Z1084,(R (R Z4556 u38 38) u102 102),Z1084,Z1084⟩,⟨(R u40 Z2037 40),(R Z5355 u86 86),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2947 113),Z6120,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3843,Z7127,(R u65 Z447 65)⟩,⟨Z1306,Z4767,Z1306,Z1306⟩,⟨(R u108 Z2275 108),Z5550,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3096 u44 44),(R Z6256 u83 83),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4086 u38 38) u102 102),(R Z7292 u82 82),(R u15 Z630 15)⟩,⟨Z1505,Z4962,Z1505,Z1505⟩,⟨(R u40 Z2469 40),Z5731,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3249 127),(R Z6490 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4312 u86 86),(R (R Z7664 u92 92) u116 116),(R u79 Z750 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5103,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2707 49),Z5856,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3456,(R Z6664 u116 116),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,Z6672,(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R (R Z4336 u38 38) u102 102),(R (R Z7686 u92 92) u116 116),(R u79 Z755 79)⟩,⟨Z1770,Z5117,Z1770,Z1770⟩,⟨(R u113 Z2732 113),Z5864,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3665,(R Z6980 u92 92),(R u65 Z221 65)⟩,⟨Z1095,Z4576,Z1095,Z1095⟩,⟨(R u40 Z2048 40),(R Z5365 u86 86),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2958 113),Z6128,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,Z3854,Z7144,Z459⟩,⟨Z1314,(R Z4789 u86 86),Z1314,Z1314⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5556 u38 38) u102 102),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3124,(R Z6272 u83 83),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4112,(R Z7331 u83 83),(R u79 Z647 79)⟩,⟨Z1510,(R (R Z4970 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z5749,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),Z6499,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3528,Z6712,(R u65 Z28 65)⟩,⟨(R u79 Z788 79),Z4418,Z7838,(R u79 Z788 79)⟩,⟨Z1814,Z5147,Z1814,Z1814⟩,⟨Z2781,(R Z5942 u116 116),Z2781,Z2781⟩⟩,⟨⟨Z275,Z3719,(R Z7034 u116 116),Z275⟩,⟨(R u88 Z1216 88),(R (R Z4614 u38 38) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2113 106),(R Z5406 u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z2994 106),Z6166,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z495 106),Z3881,(R (R Z7186 u82 82) u83 83),(R u106 Z495 106)⟩,⟨Z1364,(R (R Z4850 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2321,Z5615,Z2321,Z2321⟩,⟨Z3175,Z6320,Z3175,Z3175⟩⟩,⟨⟨Z690,(R (R Z4154 u38 38) u102 102),(R Z7432 u92 92),Z690⟩,⟨Z1536,(R (R Z5003 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z5776,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),Z6535,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R Z6913 u82 82),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),Z4468,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1894 u38 38),Z5183,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2840 127),Z6060,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3762,(R Z7070 u92 92),(R u79 Z331 79)⟩,⟨Z1262,Z4696,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5473 u38 38) u102 102),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3018,(R Z6199 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z525 15),Z4010,(R Z7225 u82 82),(R u15 Z525 15)⟩,⟨Z1413,Z4877,Z1413,Z1413⟩,⟨(R (R Z2369 u38 38) u42 42),Z5658,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3211,Z6426,Z3211,Z3211⟩⟩,⟨⟨Z716,(R Z4256 u86 86),(R Z7576 u92 92),Z716⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5027 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z5803 u38 38) u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,Z6564,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3619,Z6937,(R u84 (R u68 Z179 68) 84)⟩,⟨Z1046,(R (R Z4518 u38 38) u102 102),Z1046,Z1046⟩,⟨Z1990,(R Z5339 u86 86),Z1990,Z1990⟩,⟨(R u49 Z2917 49),Z6096,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z406,Z3811,(R Z7114 u92 92),Z406⟩,⟨Z1295,Z4733,Z1295,Z1295⟩,⟨(R u108 Z2223 108),Z5521,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3068,(R Z6231 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4060 u86 86),(R (R Z7254 u82 82) u116 116),(R (R Z589 u4 4) u44 44)⟩,⟨Z1491,(R Z4938 u86 86),Z1491,Z1491⟩,⟨Z2401,Z5714,Z2401,Z2401⟩,⟨(R u63 Z3232 63),(R Z6459 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4290 u86 86),(R Z7641 u92 92),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5076 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z5827,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R Z6618 u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3489,Z6696,(R u1 Z10 1)⟩,⟨(R u15 Z760 15),Z4359,Z7708,(R u15 Z760 15)⟩,⟨Z1786,Z5125,Z1786,Z1786⟩,⟨(R u113 Z2743 113),Z5869,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3690,Z6984,(R u65 Z232 65)⟩,⟨Z1129,Z4588,Z1129,Z1129⟩,⟨(R u40 (R Z2052 u38 38) 40),(R (R (R Z5373 u38 38) u86 86) u102 102),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z2969,Z6136,Z2969,Z2969⟩⟩,⟨⟨Z473,Z3861,Z7161,Z473⟩,⟨Z1333,Z4809,Z1333,Z1333⟩,⟨(R u108 Z2286 108),Z5577,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3137 63),(R (R Z6284 u83 83) u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4120,(R (R Z7342 u83 83) u92 92),(R u79 Z658 79)⟩,⟨Z1514,Z4980,Z1514,Z1514⟩,⟨(R u49 Z2515 49),(R (R Z5755 u38 38) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),Z6510,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3539,Z6890,(R u65 Z32 65)⟩,⟨(R u79 Z793 79),Z4430,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z1819 40),Z5155,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6032,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3739,(R (R Z7041 u82 82) u92 92),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4630,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2135,(R Z5413 u86 86),Z2135,Z2135⟩,⟨(R u106 Z3001 106),(R (R Z6172 u82 82) u83 83),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z499,Z3886,(R Z7192 u82 82),Z499⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z4859 u38 38) u102 102),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2338,(R (R Z5621 u38 38) u102 102),Z2338,Z2338⟩,⟨Z3191,(R Z6339 u116 116),Z3191,Z3191⟩⟩,⟨⟨Z695,Z4168,(R Z7441 u116 116),Z695⟩,⟨Z1545,Z5009,Z1545,Z1545⟩,⟨(R u113 Z2536 113),Z5783,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),Z6540,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R Z6917 u83 83),(R u1 Z101 1)⟩,⟨Z889,(R (R Z4480 u38 38) u102 102),Z889,Z889⟩,⟨Z1912,Z5191,Z1912,Z1912⟩,⟨(R u127 Z2852 127),Z6068,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3767,Z7078,(R u79 Z344 79)⟩,⟨Z1282,Z4708,Z1282,Z1282⟩,⟨(R u106 Z2181 106),(R (R Z5479 u38 38) u102 102),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3025 63),(R Z6211 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4018,(R (R Z7229 u82 82) u92 92),(R u79 Z545 79)⟩,⟨Z1452,Z4894,Z1452,Z1452⟩,⟨(R (R Z2374 u38 38) u42 42),Z5668,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3217,(R Z6438 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z720,(R Z4262 u86 86),Z7595,Z720⟩,⟨Z1606,Z5035,Z1606,Z1606⟩,⟨(R u113 Z2573 113),(R (R Z5807 u38 38) u102 102),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3326,Z6572,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3635,Z6945,(R u68 Z185 68)⟩,⟨(R Z1071 u86 86),Z4534,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2024 u104 104),(R (R (R Z5343 u38 38) u86 86) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2927 49),(R Z6102 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3817,Z7118,(R u1 Z424 1)⟩,⟨Z1299,Z4740,Z1299,Z1299⟩,⟨Z2241,Z5538,Z2241,Z2241⟩,⟨Z3082,(R Z6242 u83 83),Z3082,Z3082⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4072,(R Z7263 u82 82),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1497,(R Z4942 u86 86),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5719 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6471 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4298 u86 86),(R Z7648 u92 92),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5083 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2669 u20 20),Z5832,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3433,Z6626,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R Z6702 u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R (R Z4386 u38 38) u102 102),(R Z7730 u116 116),(R u15 Z764 15)⟩,⟨Z1796,Z5130,Z1796,Z1796⟩,⟨Z2753,Z5882,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z239 65),Z3696,Z6991,(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R (R Z4600 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2095,(R Z5381 u86 86),Z2095,Z2095⟩,⟨Z2983,Z6155,Z2983,Z2983⟩⟩,⟨⟨(R Z483 u42 42),Z3866,(R Z7170 u116 116),(R Z483 u42 42)⟩,⟨(R (R Z1338 u82 82) u92 92),Z4816,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2300,(R (R Z5599 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R Z6291 u83 83),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,Z4134,(R Z7411 u92 92),Z671⟩,⟨Z1518,Z4986,Z1518,Z1518⟩,⟨(R u49 Z2524 49),(R (R Z5759 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R Z6522 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3555,(R (R Z6901 u82 82) u83 83),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4448,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z1846 108),(R (R Z5160 u38 38) u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2806,(R Z6040 u83 83),Z2806,Z2806⟩⟩,⟨⟨Z300,Z3745,(R Z7049 u82 82),Z300⟩,⟨Z1235,Z4640,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5438,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3005 106),(R Z6184 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z503 106),Z3980,(R (R Z7199 u82 82) u116 116),(R u106 Z503 106)⟩,⟨Z1397,Z4865,Z1397,Z1397⟩,⟨Z2344,Z5630,Z2344,Z2344⟩,⟨Z3197,Z6347,Z3197,Z3197⟩⟩,⟨⟨Z706,Z4174,Z7451,Z706⟩,⟨(R Z1550 u86 86),Z5017,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2541,Z5787,Z2541,Z2541⟩,⟨(R u127 Z3295 127),Z6554,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3595,(R Z6924 u83 83),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z940 u20 20),Z4496,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1922 u102 102),(R Z5323 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u40 Z2865 40),Z6078,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u40 Z357 40),Z3774,Z7096,(R u40 Z357 40)⟩,⟨Z1287,Z4718,Z1287,Z1287⟩,⟨Z2203,Z5507,Z2203,Z2203⟩,⟨(R u127 Z3049 127),(R Z6220 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4036,(R (R Z7236 u82 82) u92 92),(R u79 Z556 79)⟩,⟨Z1470,Z4910,Z1470,Z1470⟩,⟨(R u106 Z2380 106),(R (R Z5678 u38 38) u102 102),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3222,Z6444,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z726 15),(R Z4268 u86 86),(R Z7630 u116 116),(R u15 Z726 15)⟩,⟨Z1629,Z5050,Z1629,Z1629⟩,⟨(R u49 Z2595 49),(R (R Z5811 u38 38) u102 102),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,Z6588,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z194,Z3642,Z6965,Z194⟩,⟨Z1081,Z4548,Z1081,Z1081⟩,⟨Z2029,(R Z5351 u86 86),Z2029,Z2029⟩,⟨(R u113 Z2940 113),Z6110,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3831,Z7124,(R u65 Z440 65)⟩,⟨Z1303,Z4756,Z1303,Z1303⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5542 u38 38) u102 102),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3093,(R Z6250 u83 83),Z3093,Z3093⟩⟩,⟨⟨Z618,Z4080,(R Z7288 u82 82),Z618⟩,⟨Z1502,(R Z4950 u86 86),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5723 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),(R (R Z6483 u92 92) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4306 u86 86),(R Z7656 u92 92),(R u79 Z747 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5089,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R Z2673 u20 20),Z5853,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3439,Z6660,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R Z6707 u116 116),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),Z4406,(R Z7766 u116 116),(R u15 Z768 15)⟩,⟨Z1809,(R (R Z5139 u38 38) u102 102),Z1809,Z1809⟩,⟨(R Z2776 u38 38),Z5915,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z261,Z3703,(R Z7006 u116 116),Z261⟩,⟨(R Z1181 u83 83),(R (R Z4607 u38 38) u102 102),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R Z2107 u42 42),(R (R (R Z5386 u38 38) u86 86) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2989 u42 42),(R Z6160 u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z488,Z3875,(R (R Z7175 u82 82) u83 83),Z488⟩,⟨Z1343,(R (R Z4829 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2304,Z5606,Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z6306,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z682,Z4142,(R Z7424 u92 92),Z682⟩,⟨Z1529,Z4990,Z1529,Z1529⟩,⟨(R u113 Z2528 113),Z5764,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),Z6528,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3561,(R Z6906 u82 82),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4458,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R (R Z5164 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u63 Z2824 63),Z6052,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3756,(R (R Z7056 u83 83) u92 92),(R u15 Z317 15)⟩,⟨Z1257,Z4680,Z1257,Z1257⟩,⟨(R u106 Z2172 106),Z5462,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3009,(R Z6194 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z512,Z3998,(R Z7216 u82 82),Z512⟩,⟨Z1404,(R (R Z4872 u38 38) u102 102),Z1404,Z1404⟩,⟨Z2351,Z5650,Z2351,Z2351⟩,⟨Z3201,Z6410,Z3201,Z3201⟩⟩,⟨⟨Z712,Z4182,(R Z7486 u116 116),Z712⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5023 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),(R (R Z5793 u38 38) u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3299 127),(R Z6559 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R Z6931 u83 83),(R u65 Z129 65)⟩,⟨Z1025,Z4504,Z1025,Z1025⟩,⟨(R u40 Z1980 40),(R Z5330 u86 86),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u88 Z2889 88),(R Z6090 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u68 Z390 68),Z3797,(R Z7107 u92 92),(R u68 Z390 68)⟩,⟨Z1291,Z4726,Z1291,Z1291⟩,⟨(R Z2212 u44 44),(R (R Z5512 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),(R Z6226 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z568,Z4048,(R Z7246 u82 82),Z568⟩,⟨Z1480,Z4917,Z1480,Z1480⟩,⟨(R u106 Z2387 106),Z5698,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3226,(R Z6453 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4278 u38 38) u86 86) u102 102),(R Z7635 u92 92),(R u15 Z731 15)⟩,⟨(R u88 Z1647 88),Z5055,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2606 49),(R (R Z5815 u38 38) u102 102),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3392,Z6599,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3649,(R Z6972 u92 92),(R u1 Z206 1)⟩,⟨Z1085,Z4558,Z1085,Z1085⟩,⟨(R u40 Z2038 40),(R Z5361 u86 86),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2952 113),(R Z6122 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3845,Z7129,(R u65 Z449 65)⟩,⟨Z1307,(R Z4784 u86 86),Z1307,Z1307⟩,⟨(R u108 Z2276 108),(R (R Z5551 u38 38) u102 102),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R Z3097 u44 44),(R Z6258 u83 83),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4088 u38 38) u102 102),(R Z7296 u83 83),(R u15 Z632 15)⟩,⟨Z1506,Z4963,Z1506,Z1506⟩,⟨(R Z2477 u44 44),Z5738,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3250 127),(R Z6491 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4316,(R (R Z7682 u92 92) u116 116),(R u79 Z751 79)⟩,⟨(R u106 Z1752 106),Z5104,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2712 49),Z5857,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3458,Z6667,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,(R Z6690 u116 116),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),Z4352,(R Z7687 u92 92),(R u79 Z757 79)⟩,⟨Z1782,(R (R Z5118 u38 38) u102 102),Z1782,Z1782⟩,⟨(R u113 Z2733 113),Z5865,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3666,(R Z6981 u92 92),(R u65 Z225 65)⟩,⟨Z1096,Z4578,Z1096,Z1096⟩,⟨(R u40 Z2049 40),(R Z5369 u86 86),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2961,Z6130,Z2961,Z2961⟩⟩,⟨⟨Z460,Z3858,Z7150,Z460⟩,⟨Z1320,(R (R (R Z4790 u38 38) u86 86) u102 102),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5557 u38 38) u102 102),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3125 63),(R Z6278 u83 83),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4114,(R (R Z7332 u83 83) u92 92),(R u79 Z648 79)⟩,⟨Z1511,Z4975,Z1511,Z1511⟩,⟨(R u49 Z2510 49),Z5750,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),Z6500,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,(R Z6884 u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z790 79),Z4420,Z7842,(R u79 Z790 79)⟩,⟨Z1815,(R (R Z5148 u38 38) u102 102),Z1815,Z1815⟩,⟨Z2790,(R Z5943 u116 116),Z2790,Z2790⟩⟩,⟨⟨Z284,Z3722,Z7036,Z284⟩,⟨(R u88 Z1217 88),(R (R Z4616 u38 38) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2115 106),(R Z5408 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2995,Z6167,Z2995,Z2995⟩⟩,⟨⟨Z496,Z3882,(R Z7189 u82 82),Z496⟩,⟨Z1366,Z4855,Z1366,Z1366⟩,⟨Z2326,Z5616,Z2326,Z2326⟩,⟨Z3177,Z6328,Z3177,Z3177⟩⟩,⟨⟨Z691,(R (R Z4156 u38 38) u102 102),(R Z7433 u92 92),Z691⟩,⟨Z1538,Z5004,Z1538,Z1538⟩,⟨(R u113 Z2533 113),Z5779,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),Z6536,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R (R Z6914 u82 82) u116 116),(R u65 Z68 65)⟩,⟨(R Z886 u20 20),Z4470,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1896 u38 38),Z5184,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2841 127),Z6062,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3763,Z7071,(R u79 Z334 79)⟩,⟨Z1264,Z4698,Z1264,Z1264⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5476 u38 38) u102 102),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3019 63),(R Z6202 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4012,(R Z7226 u82 82),(R u15 Z530 15)⟩,⟨(R Z1415 u20 20),Z4879,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5661,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3212,Z6428,Z3212,Z3212⟩⟩,⟨⟨Z717,(R Z4258 u86 86),(R Z7577 u92 92),Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5028 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R (R Z5804 u38 38) u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,Z6566,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3620,Z6942,(R u84 (R u68 Z181 68) 84)⟩,⟨Z1048,(R (R Z4520 u38 38) u102 102),Z1048,Z1048⟩,⟨Z2015,(R Z5340 u86 86),Z2015,Z2015⟩,⟨(R u49 Z2920 49),Z6098,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R (R Z7115 u92 92) u116 116),(R u1 Z414 1)⟩,⟨Z1296,(R Z4735 u86 86),Z1296,Z1296⟩,⟨(R u108 Z2224 108),Z5531,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3071,(R Z6232 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4064,(R Z7255 u82 82),(R (R Z590 u4 4) u44 44)⟩,⟨Z1494,(R Z4939 u86 86),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5715,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6460 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4292 u86 86),(R Z7642 u92 92),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5077 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2645 u83 83) u116 116),Z5828,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3418,(R Z6619 u116 116),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,Z6698,(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4374,Z7719,(R u15 Z761 15)⟩,⟨Z1787,Z5127,Z1787,Z1787⟩,⟨(R u113 Z2744 113),Z5870,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3691,Z6988,(R u65 Z233 65)⟩,⟨Z1141,(R (R Z4590 u38 38) u102 102),Z1141,Z1141⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z5376 u86 86),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨Z2972,Z6140,Z2972,Z2972⟩⟩,⟨⟨Z480,Z3862,Z7162,Z480⟩,⟨(R (R Z1335 u82 82) u92 92),Z4812,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u108 Z2287 108),Z5587,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3138 63),(R Z6286 u83 83),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4126 u86 86),(R Z7368 u83 83),(R u79 Z659 79)⟩,⟨Z1515,Z4981,Z1515,Z1515⟩,⟨(R u49 Z2518 49),(R (R Z5756 u38 38) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),Z6511,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,Z6891,(R u65 Z34 65)⟩,⟨(R u79 Z794 79),Z4432,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1821,Z5156,Z1821,Z1821⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6034 u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3741,(R Z7042 u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4634,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5414 u86 86),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3002,(R Z6174 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u106 Z500 106),(R Z3911 u86 86),(R Z7193 u82 82),(R u106 Z500 106)⟩,⟨(R Z1390 u92 92),Z4860,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2341,(R (R Z5622 u38 38) u102 102),Z2341,Z2341⟩,⟨Z3194,(R Z6340 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z702,Z4169,Z7442,Z702⟩,⟨(R Z1547 u86 86),Z5010,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2537 113),Z5784,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),Z6546,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,(R Z6921 u83 83),(R u1 Z102 1)⟩,⟨Z934,Z4484,Z934,Z934⟩,⟨(R Z1918 u102 102),(R Z5313 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2855,Z6070,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z3769,Z7080,(R u79 Z346 79)⟩,⟨Z1283,Z4710,Z1283,Z1283⟩,⟨(R u106 Z2182 106),(R (R Z5480 u38 38) u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3036 63),(R Z6212 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4020,(R (R Z7230 u82 82) u92 92),(R u79 Z550 79)⟩,⟨Z1464,Z4898,Z1464,Z1464⟩,⟨(R u106 Z2375 106),Z5671,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3218,(R Z6439 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z721,(R Z4263 u86 86),Z7596,Z721⟩,⟨Z1625,Z5042,Z1625,Z1625⟩,⟨(R u113 Z2575 113),(R (R Z5808 u38 38) u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3327,Z6579,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3637,(R Z6959 u92 92),(R u84 (R u68 Z186 68) 84)⟩,⟨(R Z1072 u86 86),Z4538,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2025 u104 104),(R Z5346 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2929 49),(R Z6104 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3823,Z7119,(R u1 Z426 1)⟩,⟨Z1300,(R (R Z4742 u38 38) u102 102),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5539,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3086,(R Z6244 u83 83),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z602 68),Z4074,(R Z7270 u82 82),(R u68 Z602 68)⟩,⟨Z1499,(R (R (R Z4943 u38 38) u86 86) u102 102),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5720 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6478 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4300 u86 86),(R (R Z7649 u92 92) u116 116),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5084 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2670 u20 20),Z5833,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3434,Z6628,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z6703 u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R (R Z4388 u38 38) u102 102),(R Z7731 u116 116),(R u15 Z765 15)⟩,⟨Z1797,Z5136,Z1797,Z1797⟩,⟨Z2762,(R Z5887 u82 82),Z2762,Z2762⟩⟩,⟨⟨Z247,Z3697,Z6992,Z247⟩,⟨(R u88 Z1158 88),(R (R Z4604 u38 38) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2096,(R (R (R Z5382 u38 38) u86 86) u102 102),Z2096,Z2096⟩,⟨(R Z2986 u42 42),Z6156,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),Z3868,(R Z7171 u116 116),(R Z484 u42 42)⟩,⟨(R Z1339 u82 82),(R (R Z4817 u38 38) u102 102),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2301,Z5600,Z2301,Z2301⟩,⟨(R u127 Z3153 127),(R Z6292 u83 83),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z676,Z4136,Z7412,Z676⟩,⟨Z1519,Z4987,Z1519,Z1519⟩,⟨(R u113 Z2525 113),(R (R Z5760 u38 38) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z6523 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,(R Z6902 u82 82),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4450,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u68 Z1848 68),(R (R Z5161 u38 38) u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u63 Z2814 63),Z6042,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3746,(R (R Z7050 u82 82) u116 116),(R u15 Z308 15)⟩,⟨Z1236,Z4646,Z1236,Z1236⟩,⟨(R u106 Z2168 106),Z5439,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3006,(R (R Z6186 u82 82) u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u106 Z504 106),(R Z3986 u86 86),(R Z7200 u82 82),(R u106 Z504 106)⟩,⟨Z1398,(R (R Z4868 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2345,Z5638,Z2345,Z2345⟩,⟨Z3198,(R Z6402 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z708,Z4176,(R Z7458 u116 116),Z708⟩,⟨(R Z1551 u86 86),Z5018,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2542 49),(R (R Z5790 u38 38) u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3296 127),Z6555,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,(R Z6926 u83 83),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z941 u20 20),Z4498,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1923,(R Z5327 u86 86),Z1923,Z1923⟩,⟨(R u40 Z2871 40),Z6079,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z3793,Z7103,(R (R Z374 u4 4) u24 24)⟩,⟨Z1288,Z4720,Z1288,Z1288⟩,⟨Z2204,Z5509,Z2204,Z2204⟩,⟨(R u127 Z3050 127),(R (R Z6222 u82 82) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4038,(R (R Z7237 u82 82) u92 92),(R u79 Z557 79)⟩,⟨Z1471,Z4911,Z1471,Z1471⟩,⟨(R u106 Z2381 106),(R (R Z5679 u38 38) u102 102),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3223,Z6446,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z727 15),(R Z4270 u86 86),(R Z7631 u116 116),(R u15 Z727 15)⟩,⟨(R Z1630 u24 24),Z5052,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2596 49),(R (R Z5812 u38 38) u102 102),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3376,(R Z6591 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3644,(R Z6968 u116 116),(R u1 Z199 1)⟩,⟨Z1082,Z4550,Z1082,Z1082⟩,⟨(R u40 Z2035 40),(R Z5352 u86 86),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u113 Z2943 113),Z6112,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3832,(R Z7125 u116 116),(R u65 Z441 65)⟩,⟨Z1304,Z4757,Z1304,Z1304⟩,⟨(R u108 Z2273 108),Z5546,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3094 u44 44),(R Z6252 u83 83),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4082,(R (R Z7290 u82 82) u116 116),(R u15 Z621 15)⟩,⟨Z1503,Z4955,Z1503,Z1503⟩,⟨Z2454,(R (R Z5724 u38 38) u102 102),Z2454,Z2454⟩,⟨(R u63 Z3247 63),(R (R Z6484 u92 92) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4308 u86 86),(R (R Z7657 u92 92) u116 116),(R u79 Z748 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5093 u38 38) u102 102),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2700,Z5854,Z2700,Z2700⟩,⟨Z3451,(R Z6662 u116 116),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R Z6708 u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z785 79),Z4408,(R Z7767 u116 116),(R u79 Z785 79)⟩,⟨Z1810,Z5140,Z1810,Z1810⟩,⟨(R Z2777 u38 38),Z5922,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3704,Z7007,(R Z269 u38 38)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z4608 u38 38) u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2108 u42 42),(R (R (R Z5387 u38 38) u86 86) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2990 u42 42),Z6162,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z489 106),Z3877,(R (R (R Z7176 u82 82) u83 83) u92 92),(R u106 Z489 106)⟩,⟨Z1355,Z4836,Z1355,Z1355⟩,⟨Z2314,(R (R Z5608 u38 38) u102 102),Z2314,Z2314⟩,⟨(R u127 Z3164 127),Z6310,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z684,Z4144,(R Z7425 u92 92),Z684⟩,⟨Z1530,(R (R Z4993 u38 38) u102 102),Z1530,Z1530⟩,⟨(R u113 Z2529 113),Z5765,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),Z6530,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3564,(R Z6907 u82 82),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4460,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,Z5166,Z1885,Z1885⟩,⟨(R u63 Z2826 63),(R Z6054 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3758,(R Z7057 u83 83),(R u15 Z318 15)⟩,⟨Z1259,Z4688,Z1259,Z1259⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z5464 u38 38) u102 102),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u106 Z3010 106),(R Z6195 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z513 15),Z4002,(R Z7217 u82 82),(R u15 Z513 15)⟩,⟨Z1406,(R (R Z4873 u38 38) u102 102),Z1406,Z1406⟩,⟨Z2352,Z5653,Z2352,Z2352⟩,⟨Z3203,Z6411,Z3203,Z3203⟩⟩,⟨⟨Z713,Z4184,Z7488,Z713⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5024 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z5794 u38 38) u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3300 127),(R Z6560 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3616,(R Z6934 u92 92),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1027,Z4506,Z1027,Z1027⟩,⟨(R u40 Z1983 40),(R (R (R Z5331 u38 38) u86 86) u102 102),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u88 Z2900 88),(R Z6091 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z3799,(R Z7108 u92 92),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1292,Z4728,Z1292,Z1292⟩,⟨(R Z2214 u44 44),Z5517,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),(R Z6227 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z577,Z4050,(R Z7247 u82 82),Z577⟩,⟨Z1481,Z4918,Z1481,Z1481⟩,⟨Z2390,Z5706,Z2390,Z2390⟩,⟨Z3227,(R Z6454 u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4280 u38 38) u86 86) u102 102),(R Z7637 u92 92),(R u15 Z732 15)⟩,⟨(R Z1655 u92 92),Z5056,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2609 49),(R (R Z5816 u38 38) u102 102),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3395,Z6600,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3651,(R Z6976 u92 92),(R u1 Z212 1)⟩,⟨Z1086,Z4560,Z1086,Z1086⟩,⟨(R u40 Z2039 40),(R Z5362 u86 86),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2953 113),(R Z6124 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3847,Z7133,(R u65 Z450 65)⟩,⟨Z1308,(R Z4785 u86 86),Z1308,Z1308⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5553 u38 38) u102 102),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u108 Z3100 108),(R Z6260 u83 83),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4098,(R Z7305 u83 83),(R u15 Z634 15)⟩,⟨Z1507,Z4966,Z1507,Z1507⟩,⟨(R u108 Z2493 108),Z5743,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3251 127),(R Z6492 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4320,(R Z7683 u92 92),(R u79 Z752 79)⟩,⟨(R u106 Z1753 106),Z5105,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2719 49),Z5858,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3460,Z6668,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32077 ok32077)
