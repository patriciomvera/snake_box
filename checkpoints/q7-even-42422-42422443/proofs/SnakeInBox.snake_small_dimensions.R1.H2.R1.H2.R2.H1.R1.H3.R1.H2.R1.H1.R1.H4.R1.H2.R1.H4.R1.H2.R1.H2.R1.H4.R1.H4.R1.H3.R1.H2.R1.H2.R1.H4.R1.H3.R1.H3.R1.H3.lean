import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s34801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 828743699323617300) (lf 57349)) (node (lf 8191210140627507527822) (lf 981891933365026870) (lf 8707854102468317904964) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 9298275991627431346204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181262891) (lf 15570821224) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268778631) (lf 3408215) (lf 7748515306650433257508) (lf 10268778631)) (node (lf 102816082665643) (lf 119859854573658) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 9150422830154240180278) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1062960569982378058) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 13087146019) (lf 828755793951522858) (lf 14161436819)) (node (lf 133602945163411) (lf 1135012667535654928) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120901657) (lf 117655261151318) (lf 8120901657) (lf 8120901657)) (node (lf 9187586568371679461560) (lf 107761266884616) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7969822190145161576584) (lf 837759151358033948) (lf 7748461271151486107698) (lf 7969822190145161576584)) (node (lf 32439015923739) (lf 83569326800920) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 1062972117538930708) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 118756651761676) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1204363) (lf 3227955) (lf 9002893894868871446548) (lf 1204363)) (node (lf 303139) (lf 102265521045562) (lf 8560262143176444936274) (lf 303139)) (node (lf 1613961) (lf 864785691690139692) (lf 1613961) (lf 1613961)) (node (lf 13429788193594314407980) (lf 1004410481391730744) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1155085) (lf 3539297) (lf 93469628776486) (lf 1155085)) (node (lf 33538124898317) (lf 819738698689216528) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241804357) (lf 1116992771199991862) (lf 6241804357) (lf 6241804357)) (node (lf 1135043461982863588) (lf 1062972122370768988) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691192343) (lf 10939383824) (lf 12348522552) (lf 3691192343)) (node (lf 1098979476094877844) (lf 6420169582758764707864) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 104575551798932480008470554) (lf 14966390792) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315707) (lf 990866690986704904) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 1134992876326379548) (lf 9002893914660080746552) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 6715389547731715719196) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258181) (lf 1004423674189283364) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 1098955282677465100) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 6567788577942053109796) (lf 9463472261)) (node (lf 3691372583) (lf 105560632983587) (lf 3691372583) (lf 3691372583)) (node (lf 99740291233317385788735498) (lf 94565516967980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960495) (lf 129749620613180) (lf 7449960495) (lf 7449960495))) (node (node (lf 774704907278172292) (lf 3506545) (lf 7453286337776762372134) (lf 774704907278172292)) (node (lf 1062944631225090188) (lf 85769423388688) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308438262711205956) (lf 9298276008120105762874) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16577781943) (lf 6051198663690790535176) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346069) (lf 774708756306296856) (lf 15838576700) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 774702705234247704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 1004393985764278284) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 8707836055084459556872) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572181645) (lf 94565516730412) (lf 990899676335603772) (lf 121506572181645)) (node (lf 1564847) (lf 819740899323330588) (lf 1564847) (lf 1564847)) (node (lf 16443547813) (lf 14966669354) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 9003074034455920082956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 115459727441956) (lf 11208302727)) (node (lf 3825524745) (lf 10939662414) (lf 3825524745) (lf 3825524745)) (node (lf 1941701) (lf 9298023799943902789678) (lf 1941701) (lf 1941701)) (node (lf 7852679251) (lf 1062957271447494724) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971784712) (lf 3441021) (lf 8560262118987189125158) (lf 1224996691971784712)) (node (lf 1071961176664260750) (lf 1116988373152940048) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415303) (lf 105560633245760) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 7969732104954111623176) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 119307280507029) (lf 89620398997528) (lf 118761349382226) (lf 119307280507029)) (node (lf 12953526455) (lf 7896026202248525037592) (lf 12953526455) (lf 12953526455)) (node (lf 778319) (lf 1004392886789505044) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 90169349013516) (lf 1007727) (lf 1007727))) (node (node (lf 516111) (lf 981891932828155950) (lf 7748524331441874059332) (lf 516111)) (node (lf 581699) (lf 864776897878818844) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 13154115652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 9002776801278559600660) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 90119) (lf 3244331) (lf 8707691946493453205524) (lf 90119)) (node (lf 4362346525) (lf 107214598438966) (lf 9003074065242245660740) (lf 4362346525)) (node (lf 1630405) (lf 6863008545114027376684) (lf 1630405) (lf 1630405)) (node (lf 15906726059) (lf 15839518828) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3277145) (lf 8707745998485074772004) (lf 5033271307)) (node (lf 129205167038635) (lf 10939662432) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107586579) (lf 864791191529979958) (lf 6107586579) (lf 6107586579)) (node (lf 8389566579) (lf 1004423677276291154) (lf 8389566579) (lf 8389566579))) (node (node (lf 1946361877) (lf 107212852920336) (lf 9002893906963499352106) (lf 1946361877)) (node (lf 12416606357) (lf 136347495546896) (lf 12416606357) (lf 12416606357)) (node (lf 14564384921) (lf 1117012562409160794) (lf 14564384921) (lf 14564384921)) (node (lf 8389615707) (lf 120955406614536) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 878307490923020316) (lf 8707746006181656166450) (lf 6107144219)) (node (lf 94905178124557991190806554) (lf 963853889584152600) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990887) (lf 14966620196) (lf 1990887) (lf 1990887)) (node (lf 1827007) (lf 134149814779916) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1597587) (lf 3359031) (lf 8707809040083765051412) (lf 1597587)) (node (lf 1351843) (lf 1135014320964337722) (lf 8707908153360427843666) (lf 1351843)) (node (lf 1908953) (lf 864785693971841068) (lf 1908953) (lf 1908953)) (node (lf 139104127639725) (lf 1004418177973239864) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887580933094851559428) (lf 3309923) (lf 8707628905994274553894) (lf 9887580933094851559428)) (node (lf 59927477723173) (lf 963853888912556048) (lf 59927477723173) (lf 59927477723173)) (node (lf 5570600981) (lf 864793389479493690) (lf 5570600981) (lf 5570600981)) (node (lf 8121147479) (lf 1099005865245966440) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 119859854393360) (lf 115461069619256) (lf 5838921751)) (node (lf 31339772796967) (lf 702645109988229144) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 1004410478170505224) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 7748515291257270468616) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569877) (lf 878301994438541356) (lf 8117513249515194957880) (lf 51131384569877)) (node (lf 68723839311901) (lf 7895981168451274506268) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 1099000915631702052) (lf 7315693605) (lf 7315693605)) (node (lf 141304157634752) (lf 7969876222341210996748) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 7453232293481722200100) (lf 10000375941)) (node (lf 6912663591) (lf 1116998268757737507) (lf 6912663591) (lf 6912663591)) (node (lf 1053962173196812426) (lf 1135001672419770412) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 1004411581708681284) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 3252619) (lf 8707691956389057855526) (lf 3154255887)) (node (lf 61026049810471) (lf 819749693805658128) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 105560633098304) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 666607515668217864) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48929945329673) (lf 819744752580083736) (lf 115461874925636) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 6715398552731947221016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 14966423564) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527069) (lf 8707908112678497615880) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084556) (lf 1135001672419213347) (lf 909835981346619452) (lf 990879889489084556)) (node (lf 11806208975238779568160) (lf 9150404801462079504412) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274567) (lf 1004423674591936554) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 7748371182666264117268) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 129753378816036) (lf 11208417415)) (node (lf 7046897701) (lf 138551552344142) (lf 7046897701) (lf 7046897701)) (node (lf 1941645) (lf 1135002771931119662) (lf 1941645) (lf 1941645)) (node (lf 8255332435) (lf 1004418178912763974) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570207763) (lf 3383707) (lf 101166478721066) (lf 5570207763)) (node (lf 32439284424723) (lf 100062001020944) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061571222) (lf 1135012667536048192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283625) (lf 6272640657369000624136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715631349909) (lf 83570400452632) (lf 134154512400466) (lf 101715631349909)) (node (lf 136902151184567) (lf 9297978751853001097240) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944728738600517664) (lf 14966489108) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 909375) (lf 9002749775282748817420) (lf 909375) (lf 909375))) (node (node (lf 1319063) (lf 107214061568046) (lf 8117477227315245695044) (lf 1319063)) (node (lf 1630403) (lf 85769423798300) (lf 1630403) (lf 1630403)) (node (lf 8121032807) (lf 13557555274) (lf 8121032807) (lf 8121032807)) (node (lf 3391773) (lf 107762072190996) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 972858889278554132) (lf 1138821)) (node (lf 6509830169) (lf 864793393975787578) (lf 9003074066341757288518) (lf 6509830169)) (node (lf 1777863) (lf 819749697698054188) (lf 1777863) (lf 1777863)) (node (lf 9224444023324234301610) (lf 1004403883919212594) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3490139) (lf 9002956954059747770404) (lf 11476770955)) (node (lf 8633913991695816810658) (lf 138549404860512) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 981902380672499858) (lf 1116992771199713334) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724936103172250681444) (lf 1099000918718709842) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268876947) (lf 100066497314832) (lf 101167015591986) (lf 10268876947)) (node (lf 16443138197) (lf 1135026961187029008) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 136347495825504) (lf 1794139) (lf 1794139)) (node (lf 8255266875) (lf 8560090965708674318344) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361547) (lf 981874339434151964) (lf 9003001997752602951730) (lf 10537361547)) (node (lf 1126004372998078634) (lf 981868289167409176) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925315) (lf 882795693293994020) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 7231952416195958210572) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 8707836061681529323540) (lf 2483101701)) (node (lf 1351717) (lf 107215269249088) (lf 9003002018643323879512) (lf 1351717)) (node (lf 1044953874094915720) (lf 94564443078700) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906676909) (lf 107758515421244) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652997286160605188) (lf 3260781) (lf 107763280150566) (lf 9887652997286160605188)) (node (lf 95119232770189) (lf 1116976278524854288) (lf 95119232770189) (lf 95119232770189)) (node (lf 6241853461) (lf 102261024473146) (lf 6241853461) (lf 6241853461)) (node (lf 7986667575) (lf 76974940848136) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429659287) (lf 10939662352) (lf 129754720993336) (lf 14429659287)) (node (lf 93694038668630720082395158) (lf 9150287705672744402968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675210) (lf 972852292678778888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 9002893888271801679880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 94568939372588) (lf 9002983986652628320312) (lf 85837127663781805736280084)) (node (lf 11658900734477227884572) (lf 9150359765465805717532) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15906709733) (lf 1004410480183771174) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 9002893890470824935436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 93469494558756) (lf 13221666949)) (node (lf 819750800901554310) (lf 1135012667535654947) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663117) (lf 837765193437495342) (lf 1663117) (lf 1663117)) (node (lf 13577380161132323242088) (lf 1004418178778546244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 3473785) (lf 1062940778772791334) (lf 11745222795)) (node (lf 11142328850567594852366) (lf 94565516541968) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106488855) (lf 963875879816708160) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950943320) (lf 8559955857719852957704) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84626873552489231146975240) (lf 864774695634100248) (lf 129755526299716) (lf 84626873552489231146975240)) (node (lf 66524816023607) (lf 7895990173451506008088) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 1004411577950584844) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606910172) (lf 6567707499954620760076) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270359) (lf 819750800632234030) (lf 1098993765584617532) (lf 270359)) (node (lf 11806492703664705568800) (lf 837755299040804892) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 14966734898) (lf 16577798375) (lf 16577798375)) (node (lf 3440913) (lf 9002749779680795328532) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3359055) (lf 7453313358275015016484) (lf 1122313)) (node (lf 1400875) (lf 117658683834454) (lf 1400875) (lf 1400875)) (node (lf 15906611341) (lf 1116988373153349678) (lf 15906611341) (lf 15906611341)) (node (lf 16846332147) (lf 1004423676470984774) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 107212852977692) (lf 118758665027626) (lf 10134659219)) (node (lf 11289920815357025861650) (lf 864793387331960848) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510288983) (lf 119853210615886) (lf 6510288983) (lf 6510288983)) (node (lf 136905641107641) (lf 8707610875103090622472) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 119309428007061) (lf 1135014318682636312) (lf 134154915053656) (lf 119309428007061)) (node (lf 16711622809) (lf 9297996766251510611992) (lf 16711622809) (lf 16711622809)) (node (lf 843877) (lf 1004411578487455764) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 93467883945996) (lf 2105583) (lf 2105583))) (node (node (lf 1269911) (lf 1135014320159031342) (lf 8560235113882099269700) (lf 1269911)) (node (lf 1459221259480481796) (lf 981870487116922908) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016103) (lf 14966997074) (lf 16712016103) (lf 16712016103)) (node (lf 3359007) (lf 120956211920916) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 7969876226739257507860) (lf 1138823)) (node (lf 10805813401) (lf 963877535123947578) (lf 9002983996548232970314) (lf 10805813401)) (node (lf 14564253833) (lf 837764095133827116) (lf 14564253833) (lf 14564253833)) (node (lf 68727060930661) (lf 1044940128856637490) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476885643) (lf 3440993) (lf 8560280132286187012132) (lf 11476885643)) (node (lf 1417261) (lf 1135043458626453624) (lf 1417261) (lf 1417261)) (node (lf 6241853523) (lf 9150548930943806783542) (lf 6241853523) (lf 6241853523)) (node (lf 139104933028069) (lf 1062972122102333528) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268876933) (lf 105557411520528) (lf 118759201898546) (lf 10268876933)) (node (lf 16443023509) (lf 136347495825424) (lf 16443023509) (lf 16443023509)) (node (lf 67626072694859) (lf 666607518017028104) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599019) (lf 8560117987306438590472) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 89620667564060) (lf 7748515317645549535288) (lf 14698111123)) (node (lf 35738222026797) (lf 1134990677303361560) (lf 35738222026797) (lf 35738222026797)) (node (lf 1597603) (lf 909817291058266148) (lf 1597603) (lf 1597603)) (node (lf 8658034785) (lf 882782497342455820) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630618117) (lf 3277117) (lf 9003056024455457079316) (lf 4630618117)) (node (lf 11611185285) (lf 105559559241763) (lf 9003074078436385194076) (lf 11611185285)) (node (lf 12175328519692063694914) (lf 9150548925446248644652) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211051) (lf 118753631862844) (lf 7584211051) (lf 7584211051))) (node (node (lf 95118293049477) (lf 3375473) (lf 118758396592166) (lf 95118293049477)) (node (lf 95119165653132) (lf 837755296490422288) (lf 95119165653132) (lf 95119165653132)) (node (lf 7852499013) (lf 1116994970223116346) (lf 7852499013) (lf 7852499013)) (node (lf 16712130743) (lf 7748263089678137262088) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 138549404860432) (lf 14093533244) (lf 14429642887)) (node (lf 101717107957911) (lf 6862963498122637312024) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 1044909887320743944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 8560235080896750436360) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230797) (lf 94568939520044) (lf 891820483057057852) (lf 121506572230797)) (node (lf 516143) (lf 783712104586002460) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 1004423674323501094) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 9002983962463372509196) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 11006345252) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 117660831105102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906611403) (lf 7896071250339426730030) (lf 15906611403) (lf 15906611403)) (node (lf 1657395039200723048) (lf 1004423676336767044) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 18143082815497) (lf 3244411) (lf 7748542329347709157414) (lf 18143082815497)) (node (lf 131403384971431) (lf 837765192095219728) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 981890278326222912) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445145505848) (lf 90169080578056) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210760) (lf 107212584894488) (lf 115462277578826) (lf 84628054252200188107210760)) (node (lf 4362543129) (lf 9297942723055982067736) (lf 4362543129) (lf 4362543129)) (node (lf 138553297944732) (lf 990868890211549196) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056887) (lf 7969660049559096819724) (lf 1056887) (lf 1056887))) (node (node (lf 221199) (lf 878307492130979886) (lf 1062970465587003452) (lf 221199)) (node (lf 140750441922720) (lf 864776895597117468) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040911015) (lf 778300) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 9002758786880050085908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1140924421) (lf 3227987) (lf 8560118002699601379364) (lf 1140924421)) (node (lf 32438613270539) (lf 1135024766928781398) (lf 32438613270539) (lf 32438613270539)) (node (lf 12322920488879339946054) (lf 9298276001523035996206) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880243) (lf 972888576562495562) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 107215269134371) (lf 134151828045866) (lf 12013723795)) (node (lf 12550824083) (lf 981890277923356688) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348761) (lf 138546787385422) (lf 53332287348761) (lf 53332287348761)) (node (lf 136904835801273) (lf 8707628889501600137224) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6789122479188201341064) (lf 783715955829489692) (lf 129757942218856) (lf 6789122479188201341064)) (node (lf 33539064487979) (lf 864774697781821464) (lf 33539064487979) (lf 33539064487979)) (node (lf 942115) (lf 1004421474092253204) (lf 942115) (lf 942115)) (node (lf 2056431) (lf 101164465455116) (lf 2056431) (lf 2056431))) (node (node (lf 1237135) (lf 878307492667850806) (lf 8560262135479863541828) (lf 1237135)) (node (lf 56630687948871) (lf 1116978477548699676) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255283307) (lf 14967046232) (lf 8255283307) (lf 8255283307)) (node (lf 3522847) (lf 7231925398996240449556) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 7231952420594004721684) (lf 90117)) (node (lf 1318945) (lf 100066497658934) (lf 9003002007648207601732) (lf 1318945)) (node (lf 15503909063) (lf 783720898397323308) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 15570108511) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268778629) (lf 3424599) (lf 7969876235535350530084) (lf 10268778629)) (node (lf 96218878664843) (lf 1117012567442522202) (lf 96218878664843) (lf 96218878664843)) (node (lf 6107619411) (lf 9297996782744185028662) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 1062972121162809418) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 136352529055779) (lf 7231952432688632627242) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 117653516173328) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769369) (lf 1117010363385905238) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854497302006923448) (lf 111059801817096) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7969822190145161560200) (lf 878304192388087836) (lf 882803388063383602) (lf 7969822190145161560200)) (node (lf 67623924949035) (lf 83570400542744) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 1099000914557960212) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 120955675049996) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335435) (lf 3277107) (lf 8117477200926966628372) (lf 1335435)) (node (lf 319523) (lf 107214866874426) (lf 9002984000946279481426) (lf 319523)) (node (lf 15638143173) (lf 7896071249239915102252) (lf 15638143173) (lf 15638143173)) (node (lf 13429788191944845590572) (lf 1004411580903374904) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944059559947) (lf 3162467) (lf 765703200144965670) (lf 15944059559947)) (node (lf 59927477723179) (lf 837753097467133968) (lf 59927477723179) (lf 59927477723179)) (node (lf 7852499027) (lf 9298276005921082507318) (lf 7852499027) (lf 7852499027)) (node (lf 2023543) (lf 1099000919389798492) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 13086867472) (lf 107764488110136) (lf 5838675991)) (node (lf 134152365310100) (lf 6715317487938654404632) (lf 134152365310100) (lf 134152365310100)) (node (lf 104576584825608357357961242) (lf 860288693024784392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 1044909887320457224) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 8707755016679445807160) (lf 1286173)) (node (lf 68723570860061) (lf 6862963500321660567580) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 1044940127917113380) (lf 7047258149) (lf 7047258149)) (node (lf 17249050873) (lf 7305793435686459179020) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 6789149506826970382372) (lf 10000343173)) (node (lf 3154436103) (lf 105564055928896) (lf 3154436103) (lf 3154436103)) (node (lf 15772377291) (lf 1116987273641721900) (lf 15772377291) (lf 15772377291)) (node (lf 7449927727) (lf 129757338239036) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 3539313) (lf 828753594928267302) (lf 1171471)) (node (lf 129753983254668) (lf 1116978477548142608) (lf 129753983254668) (lf 129753983254668)) (node (lf 12544200349672228290580) (lf 963875879145553984) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16577650871) (lf 6272559592575707807752) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301641) (lf 878296495538143256) (lf 16375513148) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 774702706307989528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369947) (lf 860280996711710732) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719085) (lf 9002983960264349253640) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 720662262378037388) (lf 107213927350316) (lf 1044942872669356092) (lf 720662262378037388)) (node (lf 1581121) (lf 7896026204447548293148) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 882798991828877354) (lf 15369543845) (lf 15369543845)) (node (lf 3326217) (lf 90169885884436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 118758262374436) (lf 13355786375)) (node (lf 7046897703) (lf 13087146062) (lf 7046897703) (lf 7046897703)) (node (lf 1613965) (lf 95663954706478) (lf 1613965) (lf 1613965)) (node (lf 7852679219) (lf 1062972120760156228) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971768328) (lf 3506557) (lf 9002983976757023670310) (lf 1224996691971768328)) (node (lf 1071961176664227982) (lf 1135002771930857488) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 1116998268757999680) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456473) (lf 8117306057544056471560) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 101715094462601) (lf 107212585041944) (lf 120960372670546) (lf 101715094462601)) (node (lf 12416639129) (lf 819738701508034584) (lf 12416639129) (lf 12416639129)) (node (lf 1827035) (lf 1004393986301149204) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 6789140486433576091660) (lf 1007711) (lf 1007711))) (node (node (lf 778255) (lf 95668451147822) (lf 8707755023276515573828) (lf 778255)) (node (lf 614467) (lf 9150449837458353291292) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 14966882372) (lf 1908841) (lf 1908841)) (node (lf 3473689) (lf 97866467393556) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155659) (lf 3260715) (lf 9002839851673342902292) (lf 155659)) (node (lf 6509830173) (lf 1116999922186387510) (lf 8117513257211776352326) (lf 6509830173)) (node (lf 14564253893) (lf 7084369473998944649260) (lf 14564253893) (lf 14564253893)) (node (lf 16040943787) (lf 16376127604) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3359067) (lf 9002893903664964468772) (lf 5033517067)) (node (lf 129204227498123) (lf 13087146080) (lf 129204227498123) (lf 129204227498123)) (node (lf 63227757748243) (lf 9150449851752004452406) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389599349) (lf 1062964968028889170) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677893637) (lf 94568939094032) (lf 8117513241818613563434) (lf 1677893637)) (node (lf 16443187379) (lf 117654187327504) (lf 16443187379) (lf 16443187379)) (node (lf 136903762043033) (lf 1135026961187078234) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389615675) (lf 127552476479496) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107127827) (lf 89620667285532) (lf 9002893911361545863218) (lf 6107127827)) (node (lf 102816351084699) (lf 963853890657894424) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 860288694903832612) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 801717703512834060) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 9002956945263654748180) (lf 7158066364012550996100)) (node (lf 1368227) (lf 105558351282211) (lf 9003056058540317540434) (lf 1368227)) (node (lf 1777801) (lf 9150449846254446313516) (lf 1777801) (lf 1777801)) (node (lf 15906726061) (lf 1044940129259290680) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652990688889487364) (lf 3342691) (lf 97867675353126) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 981868287690473488) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852417045) (lf 864793390553235514) (lf 7852417045) (lf 7852417045)) (node (lf 8121147447) (lf 1099008066416705644) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893331) (lf 10939531280) (lf 118759604551736) (lf 10268893331)) (node (lf 31339772796951) (lf 8043483061248158040088) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003542139091) (lf 891787499385962504) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732019261) (lf 7969876220142187741192) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51131384569869) (lf 837764099630121004) (lf 8707809059874974351416) (lf 51131384569869)) (node (lf 68723570745373) (lf 8043555121041219354652) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 12819152934) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 8117450174931155845132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 7969741127546529169444) (lf 11074117765)) (node (lf 100617059360903) (lf 1116998271643877440) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663173) (lf 9298276000423524368428) (lf 1663173) (lf 1663173)) (node (lf 131407344877742) (lf 909834883244310596) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5301739535) (lf 3375481) (lf 882796790993616934) (lf 5301739535)) (node (lf 61026049810447) (lf 864785690750451728) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106587207) (lf 1116998268757852224) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 7231790284410349322248) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48932092846101) (lf 878301993096364056) (lf 118760409858116) (lf 48932092846101)) (node (lf 1515577) (lf 6862972505321892069400) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 882810539720867852) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131228) (lf 9003056017858387312648) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990878240020267148) (lf 1135001675037114412) (lf 972892974139195452) (lf 990878240020267148)) (node (lf 11806492703664705601592) (lf 7084387479601361141788) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 1044940128319766570) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 7969732111551181389844) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 134151425392676) (lf 13355901063)) (node (lf 7046733833) (lf 981902379597906006) (lf 7046733833) (lf 7046733833)) (node (lf 15906611397) (lf 963865984212058158) (lf 15906611397) (lf 15906611397)) (node (lf 8255332403) (lf 972886377539240006) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422740499) (lf 3441023) (lf 11408998442) (lf 3422740499)) (node (lf 63225878470707) (lf 100063074762768) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061472918) (lf 9298276011418640646208) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283609) (lf 91268592222216) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 119307817394325) (lf 107212585173016) (lf 120960775323736) (lf 119307817394325)) (node (lf 136901614297241) (lf 7084387477402337886232) (lf 136901614297241) (lf 136901614297241)) (node (lf 106390194929471084095537184) (lf 882786897200971796) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138689183988937637950) (lf 91268860657676) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319055) (lf 1116988376039227438) (lf 8707773037675025088580) (lf 1319055)) (node (lf 1663171) (lf 1116978477548552220) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 13556768842) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473693) (lf 111060607123476) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1098959680723976212) (lf 1204357)) (node (lf 4362346513) (lf 878307492936286266) (lf 8117513259410799607882) (lf 4362346513)) (node (lf 1908935) (lf 9150404810258172526636) (lf 1908935) (lf 1908935)) (node (lf 1941613) (lf 882803389875388466) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3318163) (lf 8117540260117842952228) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 138551552344160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089988771729391762) (lf 1135007169977630774) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028083) (lf 990910671653404760) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312403) (lf 107214597963792) (lf 11945869362) (lf 10537312403)) (node (lf 12416491669) (lf 7516979216) (lf 12416491669) (lf 12416491669)) (node (lf 51133398278219) (lf 138546787516512) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 828737102253850632) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 981891931620196380) (lf 972878680487854136) (lf 12550643867)) (node (lf 1126004372998078618) (lf 9298140881439586730008) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925283) (lf 1004410480049553444) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 7969822179145682452492) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 9002983966861419020308) (lf 4630585349)) (node (lf 3020201989) (lf 963875884313002048) (lf 9003056061838852423768) (lf 3020201989)) (node (lf 1663051) (lf 1116987273641574444) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 122608700391484) (lf 16980484269) (lf 16980484269))) (node (node (lf 95118293049483) (lf 3309933) (lf 108862791794726) (lf 95118293049483)) (node (lf 130303739125925) (lf 1134990677302771728) (lf 130303739125925) (lf 130303739125925)) (node (lf 7852466245) (lf 1135009369000886330) (lf 7852466245) (lf 7852466245)) (node (lf 16712130803) (lf 6789032397843495747592) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 7516741648) (lf 134152767569976) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 9297861658262689251352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 990866691188293640) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 7748542312855034740744) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 107213927071788) (lf 8560280143281303289912) (lf 85837127663781805736280076)) (node (lf 532543) (lf 9297933718055750565916) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 1004411579695415334) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 8560235083095773691916) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 8560054952304818077732) (lf 13221798021)) (node (lf 1035927981531652258) (lf 1135012670153392192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14832722117) (lf 837765194645454894) (lf 14832722117) (lf 14832722117)) (node (lf 13577380161132323242088) (lf 972885278027612228) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 3506553) (lf 7748515307749944885286) (lf 11745222791)) (node (lf 11142328850567594819598) (lf 1116987273641295888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426781003847) (lf 963875880890449984) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943288) (lf 8707529810309797806088) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054144109948558278664) (lf 864780748853870616) (lf 134153572876356) (lf 84628054144109948558278664)) (node (lf 3825655833) (lf 783709904489005080) (lf 3825655833) (lf 3825655833)) (node (lf 14832853149) (lf 1004418175020449804) (lf 14832853149) (lf 14832853149)) (node (lf 1139548161054703836) (lf 6789068428839538032652) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 270351) (lf 878301994572759086) (lf 990910671452045372) (lf 270351)) (node (lf 106115624272032) (lf 837755300114546716) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638257863) (lf 12819300408) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 91269397528596) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271623) (lf 3457359) (lf 7748461263454904713252) (lf 13745036271623)) (node (lf 32438747504683) (lf 117660831318102) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970471896088716) (lf 1135002771931267118) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16443662547) (lf 1044943972181205062) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403094675) (lf 107214061027363) (lf 120957688315946) (lf 10403094675)) (node (lf 12550856883) (lf 1135009369000722448) (lf 12550856883) (lf 12550856883)) (node (lf 8120901719) (lf 1135026961187029070) (lf 8120901719) (lf 8120901719)) (node (lf 141303956185305) (lf 9002758780282980319240) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 101715631349897) (lf 774704900767768604) (lf 127558113624156) (lf 101715631349897)) (node (lf 136902151184537) (lf 864774696573861912) (lf 136902151184537) (lf 136902151184537)) (node (lf 876645) (lf 909808494965243924) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 6789167508031340363788) (lf 2105567) (lf 2105567))) (node (node (lf 1269903) (lf 837769597188259894) (lf 8707809066472044118084) (lf 1269903)) (node (lf 1876165) (lf 981870488190664732) (lf 1876165) (lf 1876165)) (node (lf 16712016101) (lf 14496235583) (lf 16712016101) (lf 16712016101)) (node (lf 3408159) (lf 127553281785876) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 8117450179329202356244) (lf 1204359)) (node (lf 12953329821) (lf 981891933633462330) (lf 9003002010946742485066) (lf 12953329821)) (node (lf 15637995657) (lf 837764096207568940) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930605) (lf 1099000916571226162) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624369291) (lf 3473761) (lf 9003001990056021557284) (lf 13624369291)) (node (lf 33538124898341) (lf 702645106632753168) (lf 33538124898341) (lf 33538124898341)) (node (lf 5973368901) (lf 100063075106870) (lf 5973368901) (lf 5973368901)) (node (lf 16980582645) (lf 1099000919121363032) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312389) (lf 105564055535632) (lf 120958225186866) (lf 10537312389)) (node (lf 101167016476820) (lf 138546787516432) (lf 101167016476820) (lf 101167016476820)) (node (lf 50033349713947) (lf 860277697908342792) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599003) (lf 8707691939896383438856) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 107212853608476) (lf 7969876246530466807864) (lf 12550627467)) (node (lf 35738222026781) (lf 1116976278525575192) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 1004418176631062564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 972854491232043020) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483200005) (lf 3326269) (lf 9003074038853966594068) (lf 2483200005)) (node (lf 15369347237) (lf 105564055797824) (lf 9003074085033454960744) (lf 15369347237)) (node (lf 12175256455500754599946) (lf 981879283209945132) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211047) (lf 120952655151164) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537246853) (lf 3441009) (lf 120957419880486) (lf 10537246853)) (node (lf 129753983303844) (lf 864776894657298448) (lf 129753983303844) (lf 129753983303844)) (node (lf 6241689621) (lf 1135009369001033786) (lf 6241689621) (lf 6241689621)) (node (lf 16577880279) (lf 7969624018563054534664) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 138551552344080) (lf 14496235580) (lf 14429905047)) (node (lf 101717107859607) (lf 7084324427007554584600) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1062924286098661384) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 8707809033486695284744) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88521223348365) (lf 107213927219244) (lf 909834881834975292) (lf 88521223348365)) (node (lf 1581247) (lf 9150368772665060474908) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 1062972118746890278) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 8560280119092047478796) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 107763145932836) (lf 4765048839)) (node (lf 3825524773) (lf 119859854393422) (lf 3825524773) (lf 3825524773)) (node (lf 14832722061) (lf 864786792409727022) (lf 14832722061) (lf 14832722061)) (node (lf 1657395039200706664) (lf 1044942878508122180) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10035172900632860393480) (lf 3375485) (lf 8560199068592405823526) (lf 10035172900632860393480)) (node (lf 131403384938639) (lf 864786790262095888) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215052822) (lf 981890279399964736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955257345633878072) (lf 6789140484234552836104) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107194376) (lf 963859940656201752) (lf 118760812511306) (lf 84628054252200188107194376)) (node (lf 8120705081) (lf 6863008534118911098904) (lf 8120705081) (lf 8120705081)) (node (lf 794719) (lf 1004423672578670604) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 8559955859918876213260) (lf 1056879) (lf 1056879))) (node (node (lf 778267) (lf 107214061289518) (lf 1098999263142838332) (lf 778267)) (node (lf 1153027620231119008) (lf 7896071240443822080028) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 1826876) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 93468420816916) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1677795333) (lf 3391829) (lf 8707691955289546227748) (lf 1677795333)) (node (lf 58827831877675) (lf 119857706958938) (lf 58827831877675) (lf 58827831877675)) (node (lf 12322848423038629232654) (lf 7084387493895012302902) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846315731) (lf 1004421477716131914) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 117660831105059) (lf 7231925411090868355114) (lf 14161207443)) (node (lf 16308986035) (lf 105559559241744) (lf 16308986035) (lf 16308986035)) (node (lf 66526426882073) (lf 136347495825486) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854497302812360920) (lf 97865662087176) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7969714099905612644488) (lf 878297595318222876) (lf 134155988795496) (lf 7969714099905612644488)) (node (lf 33539064487963) (lf 864774698855563288) (lf 33539064487963) (lf 33539064487963)) (node (lf 106994141370981130044981282) (lf 990873288258060308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 9395732492) (lf 2056415) (lf 2056415))) (node (node (lf 1564823) (lf 107214598160438) (lf 8707836088069808390212) (lf 1564823)) (node (lf 12027736550504854511682) (lf 1134992876326617116) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 14765514844) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 7748434233061047418900) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 7748461254658811691028) (lf 155653)) (node (lf 2214830105) (lf 107214598307894) (lf 8707908145663846449220) (lf 2214830105)) (node (lf 14430036103) (lf 783720899605282860) (lf 14430036103) (lf 14430036103)) (node (lf 16846266603) (lf 15571083368) (lf 16846266603) (lf 16846266603))) (node (node (lf 83572078723204) (lf 3490135) (lf 8117450188125295378468) (lf 83572078723204)) (node (lf 129204361732267) (lf 1135026963804553306) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839151123) (lf 864791189248278582) (lf 5839151123) (lf 5839151123)) (node (lf 68727597867123) (lf 1004421478253002834) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 107212584452112) (lf 8707691958588081111082) (lf 1220629)) (node (lf 8929061901273685835922) (lf 6443089936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900407449987498008) (lf 1135024762163822678) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 9445854496202495295672) (lf 115457848393736) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269787) (lf 864776894657355804) (lf 945853783786094642) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1116976278525296664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 1004393987374891044) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 127552744914956) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597579) (lf 3309875) (lf 7969939277134040809492) (lf 1597579)) (node (lf 352291) (lf 1116999922454822970) (lf 8560280157574954451026) (lf 352291)) (node (lf 14564237449) (lf 8043645201829859950636) (lf 14564237449) (lf 14564237449)) (node (lf 13429788193594314358828) (lf 1004413779926663224) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 15944059559941) (lf 3228003) (lf 7453250308979743342630) (lf 15944059559941)) (node (lf 59926403964941) (lf 864774695634010128) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241804309) (lf 864793388271534138) (lf 6241804309) (lf 6241804309)) (node (lf 8121147507) (lf 1062977068226936936) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838659603) (lf 117660831105040) (lf 108863999754296) (lf 5838659603)) (node (lf 134152767963284) (lf 6862891440528599253016) (lf 134152767963284) (lf 134152767963284)) (node (lf 104576584825608357357895706) (lf 74773166522376) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 1062924286098374664) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 783720904101576748) (lf 9002902921859335503928) (lf 33537050976269)) (node (lf 35738221912093) (lf 7084324429206577840156) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852630117) (lf 1062939679261450276) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 7453367388276404027404) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 747687702123823140) (lf 11074084997)) (node (lf 6912598055) (lf 105560633008192) (lf 6912598055) (lf 6912598055)) (node (lf 14698504331) (lf 1135001672419639340) (lf 14698504331) (lf 14698504331)) (node (lf 7449731119) (lf 134155384815676) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973579) (lf 3178869) (lf 7969822193439333613606) (lf 1140973579)) (node (lf 1433647) (lf 1134992876326060048) (lf 1433647) (lf 1433647)) (node (lf 12544308438262711205908) (lf 981890277923471424) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2039929) (lf 81372987424776) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 783715955561054232) (lf 108864805060676) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 9150359763266782461976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 12818939916) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719069) (lf 8560280116893024223240) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117288054694580748428) (lf 1116987276527599660) (lf 1062957271447273532) (lf 8117288054694580748428)) (node (lf 35738222010401) (lf 819740900531290140) (lf 35738222010401) (lf 35738222010401)) (node (lf 9003074085041038983332) (lf 1004410480452206634) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178765) (lf 6789140490831622602772) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 120957285662756) (lf 11208351879)) (node (lf 7046750217) (lf 136352529055822) (lf 7046750217) (lf 7046750217)) (node (lf 1941725) (lf 95665028448302) (lf 1941725) (lf 1941725)) (node (lf 7986896979) (lf 1099000917779185732) (lf 7986896979) (lf 7986896979))) (node (node (lf 1204243) (lf 3539325) (lf 8707854085975643488294) (lf 1204243)) (node (lf 8781505959233624260750) (lf 837769590141796368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 1135012667535917120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456441) (lf 8560027915313891016712) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119309428007063) (lf 83570400190488) (lf 127557442535506) (lf 119309428007063)) (node (lf 16711622839) (lf 819738702581776408) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 12819005460) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 738667308729532428) (lf 974959) (lf 974959))) (node (node (lf 86441664369572614215221262) (lf 107214061436974) (lf 9002902928456405270596) (lf 86441664369572614215221262)) (node (lf 680003) (lf 9298023790048298139676) (lf 680003) (lf 680003)) (node (lf 66528037642343) (lf 13288333382) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490073) (lf 101165002326036) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 882786895388966932) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 1135007172595253302) (lf 9002956972751445442630) (lf 2214797329)) (node (lf 15637995717) (lf 8043600165833586163756) (lf 15637995717) (lf 15637995717)) (node (lf 16846250155) (lf 16375513183) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3391835) (lf 7969939285930133831716) (lf 9597722763)) (node (lf 129204361715851) (lf 136350381572192) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020456222074355730) (lf 9298023804341949300790) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121131109) (lf 1062972121699680338) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182728842672787832836) (lf 95668450738192) (lf 9002956957358282653738) (lf 10182728842672787832836)) (node (lf 12013838485) (lf 117655261069328) (lf 12013838485) (lf 12013838485)) (node (lf 16711884953) (lf 1117012562409291866) (lf 16711884953) (lf 16711884953)) (node (lf 8255332443) (lf 129751499767816) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107389979) (lf 107212853329948) (lf 8117513246216660074546) (lf 6107389979)) (node (lf 138001260109995) (lf 9150548914451132366872) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 105014366797860) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 7231925394598193938444) (lf 2105473) (lf 2105473)))) (node (node (node (lf 872488965) (lf 3506487) (lf 8117540251321749930004) (lf 872488965)) (node (lf 1400995) (lf 105564055650368) (lf 8560280160873489334360) (lf 1400995)) (node (lf 1908873) (lf 9298023798844391161900) (lf 1908873) (lf 1908873)) (node (lf 16980484325) (lf 1062950674377728056) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652997286160605194) (lf 3178861) (lf 101166210285606) (lf 9887652997286160605194)) (node (lf 59927477723149) (lf 83569326358544) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241853509) (lf 9150449853951027707962) (lf 6241853509) (lf 6241853509)) (node (lf 7986896983) (lf 5460866824533992112136) (lf 7986896983) (lf 7986896983))) (node (node (lf 10268893319) (lf 13087014928) (lf 120958627840056) (lf 10268893319)) (node (lf 30239992635415) (lf 702645111196188696) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439131) (lf 909801897895477256) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 8117450172732132589576) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85835946946058649289785356) (lf 864785697394393132) (lf 9002956965054864048184) (lf 85835946946058649289785356)) (node (lf 11658630518499585654812) (lf 774704904257503260) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7852564517) (lf 14966636582) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 8560172032700990390284) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 8560036937906308562980) (lf 13221601413)) (node (lf 127005875364007) (lf 1116998268757762112) (lf 127005875364007) (lf 127005875364007)) (node (lf 1810635) (lf 6863008546213539004462) (lf 1810635) (lf 1810635)) (node (lf 62129856946281) (lf 1004413780731969604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154239499) (lf 3424633) (lf 909818389160493094) (lf 3154239499)) (node (lf 11142112669538808283150) (lf 94563234840592) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426915254355) (lf 1135012667535769664) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528305946681) (lf 7748299118475156291592) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48932092911641) (lf 837759151089598488) (lf 120959433146436) (lf 48932092911641)) (node (lf 4362543159) (lf 7084333434206809341976) (lf 4362543159) (lf 4362543159)) (node (lf 68725987057693) (lf 882782499154460684) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975724) (lf 9003074032256896827400) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990879889489035404) (lf 1135001672419401772) (lf 990907372917112892) (lf 990879889489035404)) (node (lf 96718788228421268288241696) (lf 837755297832845340) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 1062972119015325738) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 8117306064141126238228) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 828752495416639524) (lf 13356032135)) (node (lf 7046897673) (lf 117658683703382) (lf 7046897673) (lf 7046897673)) (node (lf 14832672909) (lf 9150548926545760272430) (lf 14832672909) (lf 14832672909)) (node (lf 7718199347) (lf 1004421477447696454) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422773267) (lf 3506559) (lf 107763548586026) (lf 3422773267)) (node (lf 11289668611578869858322) (lf 1116992771199516688) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9076798001593970114710) (lf 981902372551442510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238745) (lf 6789149491433807593480) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 101715094446217) (lf 1116982327987077144) (lf 127557845188696) (lf 101715094446217)) (node (lf 12953526425) (lf 837753100017549336) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450695200) (lf 1004410478975811604) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 747674507984289804) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 1116999921649516590) (lf 7969939303522319876164) (lf 1564833)) (node (lf 1728707) (lf 1134992876326469660) (lf 1728707) (lf 1728707)) (node (lf 7584161893) (lf 14966931530) (lf 7584161893) (lf 7584161893)) (node (lf 3490077) (lf 115458653700116) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 7453367392674450538516) (lf 1335429)) (node (lf 6509830161) (lf 102265520767034) (lf 9002956974950468698186) (lf 6509830161)) (node (lf 1630345) (lf 9297978762848117375020) (lf 1630345) (lf 1630345)) (node (lf 68727060930667) (lf 1004410480989077554) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3375457) (lf 8560262117887677497380) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 136352529055856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1089990970752647314) (lf 963870382258569270) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712114419) (lf 1004423677678944344) (lf 16712114419) (lf 16712114419))) (node (node (lf 86321931657349) (lf 102265520603152) (lf 107764085456946) (lf 86321931657349)) (node (lf 16443187365) (lf 136347495694352) (lf 16443187365) (lf 16443187365)) (node (lf 67626206978123) (lf 1135043453861691488) (lf 67626206978123) (lf 67626206978123)) (node (lf 114248065300118170422165562) (lf 7969822176946659196936) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 14698127515) (lf 89620667432988) (lf 1044936275599523896) (lf 14698127515)) (node (lf 1126004372998013082) (lf 83570400690200) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990851) (lf 891802892548751396) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 8707691942095406694412) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 8560280123490093989908) (lf 1409392645)) (node (lf 6778363941) (lf 981890282822516800) (lf 9003074076237361938520) (lf 6778363941)) (node (lf 58829979639883) (lf 963864884700430380) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135037413930598572) (lf 111057050353724) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10537246859) (lf 3342701) (lf 111061815083046) (lf 10537246859)) (node (lf 130303739125901) (lf 774704900767711248) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973254165) (lf 963872581281824826) (lf 5973254165) (lf 5973254165)) (node (lf 16712130791) (lf 630578718649188360) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 13087146000) (lf 13153894460) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 6420241640352802766872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 1004423672310235144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 9002920909869565952008) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86322065875085) (lf 963877534184423468) (lf 9003056044246666379320) (lf 86322065875085)) (node (lf 516155) (lf 783712102304301084) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 1004418176765280294) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 9002956940865608237068) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3293509) (lf 97867541135396) (lf 1105927)) (node (lf 1035923583015338118) (lf 1135012667535679552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906463941) (lf 9150422825756193669166) (lf 15906463941) (lf 15906463941)) (node (lf 1657386792662171752) (lf 1004421477313478724) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 95667109314694) (lf 3187075) (lf 8707745999584586399782) (lf 95667109314694)) (node (lf 91277957943849737030778894) (lf 1135001672419213328) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215151174) (lf 9150548936441364922432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950812216) (lf 9002677715489687502856) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107210772) (lf 864774695835664408) (lf 111063962566726) (lf 84628054252200188107210772)) (node (lf 8120639543) (lf 783709905562746904) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766813) (lf 972854491702034444) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204256988) (lf 7231790286609372577804) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 778273) (lf 837765199141748782) (lf 1098997064119550012) (lf 778273)) (node (lf 140750441922744) (lf 9150422815860589019164) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257831) (lf 14966784056) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 7231871355800711905300) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1140924423) (lf 3490127) (lf 7969822192339821985828) (lf 1140924423)) (node (lf 25841543503883) (lf 1117010366271782998) (lf 25841543503883) (lf 25841543503883)) (node (lf 61028197556295) (lf 1116988373153480750) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 1099000917913403462) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 95668450910254) (lf 127554758180906) (lf 12013707411)) (node (lf 12282388627) (lf 105558351282192) (lf 12282388627) (lf 12282388627)) (node (lf 5973401625) (lf 7516979278) (lf 5973401625) (lf 5973401625)) (node (lf 141303956185273) (lf 93467615510536) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 119309428072601) (lf 774708756574732316) (lf 129757136912476) (lf 119309428072601)) (node (lf 1116998273120780440) (lf 7896071238244798824472) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 942181) (lf 1004418175557320724) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 765688906493804556) (lf 2105535) (lf 2105535))) (node (node (lf 1564827) (lf 878304194132918326) (lf 9002956971651933814852) (lf 1564827)) (node (lf 1613957) (lf 9298140883638609985564) (lf 1613957) (lf 1613957)) (node (lf 136355080093924) (lf 14497079384) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440927) (lf 129752305074196) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 8560172037099036901396) (lf 1335431)) (node (lf 12953329817) (lf 102265520914490) (lf 9003074068540780544074) (lf 12953329817)) (node (lf 1777861) (lf 9150422824656682041388) (lf 1777861) (lf 1777861)) (node (lf 13429788193594314408036) (lf 101161445589048) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 3490145) (lf 9003056033251550101540) (lf 13624500363)) (node (lf 24741897609229) (lf 774702701744422928) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852466259) (lf 1116992771199860790) (lf 7852466259) (lf 7852466259)) (node (lf 16712114405) (lf 1044956066809110620) (lf 16712114405) (lf 16712114405))) (node (node (lf 702645114753925252) (lf 105557613084688) (lf 127555295051826) (lf 702645114753925252)) (node (lf 134152768077988) (lf 1135043453861691408) (lf 134152768077988) (lf 134152768077988)) (node (lf 67626072629275) (lf 1004392885984198664) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980598971) (lf 882780298319200264) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 1116999920441557020) (lf 8560172056890246201400) (lf 14698111115)) (node (lf 68723839311931) (lf 1134990677303492632) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 1004421475165995044) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 1044912086343712780) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 6272640672762163413028) (lf 4630683653)) (node (lf 1026915284114751620) (lf 105559559266368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328513094792527882) (lf 981879284283686956) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 122610311200828) (lf 7584211023) (lf 7584211023))) (node (node (lf 11610988677) (lf 3457393) (lf 127554489745446) (lf 11610988677)) (node (lf 1062944631225090188) (lf 85767141687312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7852498965) (lf 1116994970223247418) (lf 7852498965) (lf 7852498965)) (node (lf 16577880247) (lf 8117197971152999383048) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 734172511369134104) (lf 14764703804) (lf 1253401)) (node (lf 135802102669479) (lf 774702704026288152) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 1062972116733624328) (lf 6510321755) (lf 6510321755)) (node (lf 139105067245805) (lf 9002956938666584981512) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506840682645) (lf 94565516541987) (lf 945863679390810172) (lf 121506840682645)) (node (lf 1564859) (lf 9297942725255005323292) (lf 1564859) (lf 1564859)) (node (lf 15906676901) (lf 1099000915765919782) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 8707854071681992327180) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 108862657576996) (lf 9597689991)) (node (lf 2617548809) (lf 10939531342) (lf 2617548809) (lf 2617548809)) (node (lf 15906463885) (lf 864786793483468846) (lf 15906463885) (lf 15906463885)) (node (lf 1990771) (lf 1044942872669577284) (lf 1990771) (lf 1990771))) (node (node (lf 1224988445433233416) (lf 3391869) (lf 8707773021182350671910) (lf 1224988445433233416)) (node (lf 855780147877691534) (lf 95663954444304) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415315) (lf 9150566950839874437184) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 738665109706276872) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84122774184073) (lf 963877532842246168) (lf 127556905664586) (lf 84122774184073)) (node (lf 66524816023577) (lf 7084369463003828371480) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 1062954524816015372) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 9002677717688710758412) (lf 1056863) (lf 1056863))) (node (node (lf 188431) (lf 963877534318641198) (lf 1062977062656868412) (lf 188431)) (node (lf 1597507) (lf 8043645193033766928412) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 13153894463) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 7231889370199221420052) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1677860873) (lf 3424597) (lf 9002839860469435924516) (lf 1677860873)) (node (lf 90068884478223274941366282) (lf 119859854442586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920488879339945998) (lf 837769592691966006) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 990902975072010314) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 119859854393379) (lf 7748434245155675324458) (lf 12013756563)) (node (lf 102816619585683) (lf 105560632983568) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967257) (lf 981902372954128470) (lf 8120967257) (lf 8120967257)) (node (lf 9445854497302812360888) (lf 101164197019656) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7969822190145161576596) (lf 819744752848519196) (lf 134156257230956) (lf 7969822190145161576596)) (node (lf 67624059232307) (lf 9150449835259330035736) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892581) (lf 1044940126843371540) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 107761535320076) (lf 2056383) (lf 2056383))) (node (node (lf 1826967) (lf 963877534855512118) (lf 9002983993249698086980) (lf 1826967)) (node (lf 12027664488512300269574) (lf 1116978477548830748) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 14764728412) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 8117369114535909539860) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 8560117993903508357140) (lf 286725)) (node (lf 2214830097) (lf 100066497790006) (lf 9003056050843736145988) (lf 2214830097)) (node (lf 1035945575395639430) (lf 9150368781461153497132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 15839256684) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3227993) (lf 8560172045895129923620) (lf 2885787659)) (node (lf 102815948431499) (lf 1135026965952036954) (lf 102815948431499) (lf 102815948431499)) (node (lf 7718264915) (lf 864791190456238134) (lf 7718264915) (lf 7718264915)) (node (lf 8121131123) (lf 990907373118521426) (lf 8121131123) (lf 8121131123))) (node (node (lf 1677893651) (lf 89620666875920) (lf 9002839863767970807850) (lf 1677893651)) (node (lf 12416606373) (lf 7516831760) (lf 12416606373) (lf 12416606373)) (node (lf 16711885015) (lf 1117010363386036310) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 118756383326216) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 864780749122306076) (lf 7453367409167124955186) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 1134990677303214104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 12819136548) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 129751768203276) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335443) (lf 3326259) (lf 8117513229723985657876) (lf 1335443)) (node (lf 417827) (lf 1135009371618508858) (lf 9003002015344788996178) (lf 417827)) (node (lf 15637979273) (lf 864785692898099244) (lf 15637979273) (lf 15637979273)) (node (lf 16980484331) (lf 945860937456959544) (lf 16980484331) (lf 16980484331))) (node (node (lf 24740957921293) (lf 3260771) (lf 8560054953404329705510) (lf 24740957921293)) (node (lf 33538124849165) (lf 83568118398992) (lf 33538124849165) (lf 33538124849165)) (node (lf 7852417093) (lf 7896071256936496496698) (lf 7852417093) (lf 7852417093)) (node (lf 8121147495) (lf 1062977062656868447) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838659591) (lf 119857706909712) (lf 111063023042616) (lf 5838659591)) (node (lf 1499191) (lf 7084252369413516525592) (lf 1499191) (lf 1499191)) (node (lf 104576584825607806998102042) (lf 882780300131205128) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846119099) (lf 1098953083654209544) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 819749701120606252) (lf 7969939296925250109496) (lf 51129237020685)) (node (lf 68723839311917) (lf 774704903049543708) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693637) (lf 1062972118612672548) (lf 7315693637) (lf 7315693637)) (node (lf 17249018049) (lf 7748515293456293724172) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 7231871364596804927524) (lf 13221568645)) (node (lf 3691307015) (lf 107215269527616) (lf 3691307015) (lf 3691307015)) (node (lf 15772246155) (lf 1116987273641852972) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 891820484734795844) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973575) (lf 3277173) (lf 8560118003799113007142) (lf 1140973575)) (node (lf 25841409253391) (lf 783720896249823248) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308438262711091220) (lf 105559559356480) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 66528440295481) (lf 6789068426640514777096) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 31337759285257) (lf 878297595049787416) (lf 111063828348996) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 9297933715856727310360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 9396019212) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653533) (lf 9003001974662858768392) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990879889489084564) (lf 1116999921515298860) (lf 1098986069003108412) (lf 990879889489084564)) (node (lf 70922862567481) (lf 819740901605031964) (lf 70922862567481) (lf 70922862567481)) (node (lf 1892455) (lf 1004418177033715754) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 7231862348601457147924) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 127554355527716) (lf 13355835527)) (node (lf 3825508361) (lf 138549404860494) (lf 3825508361) (lf 3825508361)) (node (lf 1810573) (lf 1116988373153202222) (lf 1810573) (lf 1810573)) (node (lf 7986896947) (lf 909835982755938374) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422724115) (lf 3359103) (lf 8707908129171172032550) (lf 3422724115)) (node (lf 1466419) (lf 864791188308672528) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 1116998268758130752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775325369) (lf 8707601867903835865096) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88520954912905) (lf 89620399128600) (lf 129756465823826) (lf 88520954912905)) (node (lf 106115288719513) (lf 9150404799263056248856) (lf 106115288719513) (lf 106115288719513)) (node (lf 12987084341976450695256) (lf 9932890132) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 909407) (lf 7231862344203410636812) (lf 909407) (lf 909407))) (node (node (lf 1319067) (lf 95668451278894) (lf 7748542345840383574084) (lf 1319067)) (node (lf 1614019) (lf 85768350056476) (lf 1614019) (lf 1614019)) (node (lf 7584161895) (lf 14966898758) (lf 7584161895) (lf 7584161895)) (node (lf 3375389) (lf 9932603412) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 945837291111677972) (lf 1106053)) (node (lf 4362346521) (lf 1135014320695902262) (lf 9003002008747719229510) (lf 4362346521)) (node (lf 13356277897) (lf 819749696624312364) (lf 13356277897) (lf 13356277897)) (node (lf 15772246187) (lf 16376389748) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3473755) (lf 8117513238520078680100) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 136352529055840) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1089990970954113218) (lf 100062001217590) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389566565) (lf 1098993770618060882) (lf 8389566565) (lf 8389566565))) (node (node (lf 86321931657363) (lf 107214061027344) (lf 9003001993354556440618) (lf 86321931657363)) (node (lf 16443138213) (lf 1117010363385823248) (lf 16443138213) (lf 16443138213)) (node (lf 136354006220952) (lf 9298276025712291807322) (lf 136354006220952) (lf 136354006220952)) (node (lf 8255332411) (lf 134149546344456) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537361555) (lf 963877533110681628) (lf 9002956961756329164850) (lf 10537361555)) (node (lf 855786745484361882) (lf 981868288093667352) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990891) (lf 90166329311268) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 828739301277106188) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 8560262109091584475156) (lf 1409359877)) (node (lf 1466531) (lf 105558351306816) (lf 8707854113463434182744) (lf 1466531)) (node (lf 15638143113) (lf 981879282807193644) (lf 15638143113) (lf 15638143113)) (node (lf 139104127590573) (lf 1062972119954849848) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887652997285959254020) (lf 3244397) (lf 11140562982) (lf 9887652997285959254020)) (node (lf 11068532865973856059404) (lf 83570400100368) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7852499033) (lf 9298023806540972556346) (lf 7852499033) (lf 7852499033)) (node (lf 7986798647) (lf 6051162634893771505672) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282175639) (lf 7516479504) (lf 127555697705016) (lf 12282175639)) (node (lf 65424633258023) (lf 702645112269930520) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 1004418174752014344) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 8707745983091911983112) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127537679366701088780) (lf 878307491996762156) (lf 8560262128882793775160) (lf 85837127537679366701088780)) (node (lf 11658900736126696767532) (lf 774704905331245084) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 6778560549) (lf 1004403883113906214) (lf 6778560549) (lf 6778560549)) (node (lf 3195139) (lf 8707745985290935238668) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 8707610890496253411364) (lf 11074183301)) (node (lf 127005338427527) (lf 1116999922857476160) (lf 127005338427527) (lf 127005338427527)) (node (lf 1941707) (lf 819750796135940142) (lf 1941707) (lf 1941707)) (node (lf 70926084186217) (lf 945863680263340100) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301985295) (lf 3449251) (lf 990883183661121574) (lf 5301985295)) (node (lf 11142328850567594852390) (lf 94564442800144) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426915254343) (lf 8043744292016778559552) (lf 65426915254343) (lf 65426915254343)) (node (lf 66527500640313) (lf 8117233999950018412552) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48932092846089) (lf 878304192119652376) (lf 127556503011396) (lf 48932092846089)) (node (lf 35737953558553) (lf 783709903281045528) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369885) (lf 1004410478438940684) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975708) (lf 81373255860236) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270363) (lf 1135014320024813612) (lf 1044950569250865212) (lf 270363)) (node (lf 11806492703664705601568) (lf 8043618171436002656284) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040927463) (lf 12819251250) (lf 16040927463) (lf 16040927463)) (node (lf 3408145) (lf 8560027921910960783380) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 7231952429390097743908) (lf 7305658333200028598407)) (node (lf 1333122668064718856) (lf 117660831187030) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 15906414733) (lf 95665028595758) (lf 15906414733) (lf 15906414733)) (node (lf 16577896691) (lf 990900776048754758) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 3539327) (lf 115460130095146) (lf 5570453523)) (node (lf 11289920813158002606098) (lf 1135007169977434128) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777753) (lf 117654187327566) (lf 1777753) (lf 1777753)) (node (lf 136905641238713) (lf 8560036922513145774088) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 119307280490633) (lf 1116999920173121560) (lf 129756868477016) (lf 119307280490633)) (node (lf 16711688377) (lf 9150422813661565763608) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450662432) (lf 891794096455729172) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105591) (lf 7231871351402665394188) (lf 2105591) (lf 2105591))) (node (node (lf 1826977) (lf 1135002774548742190) (lf 8117513256112264724548) (lf 1826977)) (node (lf 1613893) (lf 963856088607408156) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 14094426194) (lf 8121098345) (lf 8121098345)) (node (lf 3522845) (lf 118757188632596) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 7748515297854340235284) (lf 1597573)) (node (lf 6510092321) (lf 107214866595898) (lf 8117540281008563880010) (lf 6510092321)) (node (lf 15638143175) (lf 7084387488397454164012) (lf 15638143175) (lf 15638143175)) (node (lf 62129722712109) (lf 1004421476105519154) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624270987) (lf 3408225) (lf 9002983975657512042532) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 138551552344176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 963870383332311094) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 1062968266563772504) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537345173) (lf 107214866432016) (lf 115460666966066) (lf 10537345173)) (node (lf 16443187349) (lf 138546787385360) (lf 16443187349) (lf 16443187349)) (node (lf 51133398212635) (lf 1135043453861691504) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 8117396129536604045320) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 107212853477404) (lf 1062950674377441336) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 1116976278525444120) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 1004411579561197604) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 9002839847275296391180) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483134469) (lf 3178813) (lf 9003001981259928535060) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 981891934036115520) (lf 9003056064037875679324) (lf 10773348923200854310916)) (node (lf 50033081278475) (lf 963864885774172204) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 122609640030268) (lf 1957999) (lf 1957999))) (node (node (lf 11610988683) (lf 3285391) (lf 115459861659686) (lf 11610988683)) (node (lf 130303739076749) (lf 783712100156669968) (lf 130303739076749) (lf 130303739076749)) (node (lf 7852466197) (lf 981886979791339578) (lf 7852466197) (lf 7852466197)) (node (lf 16712130775) (lf 7231754255613330292744) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 136352529055760) (lf 13556596796) (lf 12282159239)) (node (lf 101717107957927) (lf 6715389545532692463640) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1044940126038065160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 8117513223126915891208) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230805) (lf 981879287706239020) (lf 9003074058645175894072) (lf 121506572230805)) (node (lf 516151) (lf 783712103512260636) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 1004421475300212774) (lf 15638241445) (lf 15638241445)) (node (lf 3285391) (lf 8117540246923703418892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 101166076067876) (lf 2617319431)) (node (lf 1035927981061849222) (lf 1135014321366990912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13624713357) (lf 864786791201767470) (lf 13624713357) (lf 13624713357)) (node (lf 1657395039200723052) (lf 990899676537126980) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9346855575561) (lf 3219847) (lf 9002893904764476096550) (lf 9346855575561)) (node (lf 96218744414351) (lf 819750793317302288) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366625961301253300994070) (lf 9298122889031309770816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643491687329514818043960) (lf 6125057697579801018376) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054252196339615170568) (lf 878307490654584856) (lf 118760544075846) (lf 84628054252196339615170568)) (node (lf 66524279136281) (lf 9150368770466037219352) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353181) (lf 1004421473555382284) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 7748299120674179547148) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 864786796906020910) (lf 1044956066809086012) (lf 221207)) (node (lf 1153027620231119008) (lf 9297996768450533867548) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 1564732) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 7748380189865518874644) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1677795335) (lf 3539279) (lf 8117396144929766834212) (lf 1677795335)) (node (lf 58827026571307) (lf 1117010368419266646) (lf 58827026571307) (lf 58827026571307)) (node (lf 43435743043599) (lf 1135002771931398190) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 945866978798223434) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 107214866432035) (lf 129753781469226) (lf 14161191059)) (node (lf 16308953267) (lf 963875879145439248) (lf 16308953267) (lf 16308953267)) (node (lf 66526963769431) (lf 136347495694414) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956054201) (lf 8560054936911655288840) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 119309428007049) (lf 774704902311346204) (lf 134155183489116) (lf 119309428007049)) (node (lf 1531963) (lf 8043645190834743672856) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 972858889748545556) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 97865930522636) (lf 2056439) (lf 2056439))) (node (node (lf 1826971) (lf 864791194952532022) (lf 8117540277710028996676) (lf 1826971)) (node (lf 1630279) (lf 85769423945756) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 14496292952) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 134150351650836) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 8707745989688981749780) (lf 1597575)) (node (lf 105563922071704) (lf 107214866743354) (lf 8117540285406610391122) (lf 105563922071704)) (node (lf 1908933) (lf 9297996777246626889772) (lf 1908933) (lf 1908933)) (node (lf 13429734148749317144620) (lf 882806688410271800) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 9003074047650059616292) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 783709901133381648) (lf 59926403964965) (lf 59926403964965)) (node (lf 5973368853) (lf 1135007169977778230) (lf 5973368853) (lf 5973368853)) (node (lf 16980549861) (lf 1062970465587028060) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 107215269134352) (lf 134152364916786) (lf 1237015)) (node (lf 134152768077972) (lf 6346382606463792283672) (lf 134152768077972) (lf 134152768077972)) (node (lf 104576584825608357357961290) (lf 12818907144) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315739) (lf 945830694041911304) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 1134996726765027356) (lf 8707746009480191049784) (lf 14698373275)) (node (lf 33539064438813) (lf 9298275989428408090648) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852597349) (lf 990882084351082532) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 1062926485121630220) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 91270471270436) (lf 4630814725)) (node (lf 1368103) (lf 107215269396544) (lf 1368103) (lf 1368103)) (node (lf 12175328519691862294538) (lf 9298140892434703007788) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 127556167467068) (lf 7584210991) (lf 7584210991))) (node (node (lf 11611119757) (lf 3482023) (lf 134151559610406) (lf 11611119757)) (node (lf 129753983303820) (lf 85768349646864) (lf 129753983303820) (lf 129753983303820)) (node (lf 7852302357) (lf 1135009369001164858) (lf 7852302357) (lf 7852302357)) (node (lf 16577781975) (lf 9002641686692668473352) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 878287699444989976) (lf 15570108476) (lf 13745439023113)) (node (lf 135801968418983) (lf 7895981166252251250712) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 1004392886252634124) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 8560262102494514708488) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506840682637) (lf 94568939651116) (lf 972885277557686332) (lf 121506840682637)) (node (lf 1564855) (lf 7084369465202851627036) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 12819185706) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 9003001976861882023948) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 111061680865316) (lf 10134560903)) (node (lf 7046750245) (lf 13087014990) (lf 7046750245) (lf 7046750245)) (node (lf 1810629) (lf 9150449847353957941294) (lf 1810629) (lf 1810629)) (node (lf 7986913395) (lf 1062957271447273535) (lf 7986913395) (lf 7986913395))) (node (node (lf 1224996691971784716) (lf 3416479) (lf 9002956955159259398182) (lf 1224996691971784716)) (node (lf 1071961176664260774) (lf 95665028186128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748119) (lf 9298140903429819285568) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 7231862342004387381256) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 101715094462613) (lf 981891931351760920) (lf 134153975529546) (lf 101715094462613)) (node (lf 8120639513) (lf 819738700300075032) (lf 8120639513) (lf 8120639513)) (node (lf 778327) (lf 738671709124853780) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 6272631652368769122316) (lf 1007735) (lf 1007735))) (node (node (lf 516119) (lf 981880387217866798) (lf 7453376426261984362564) (lf 516119)) (node (lf 565315) (lf 864776896805077020) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 13154902084) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 8117333085738890510356) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9739988966106397196292) (lf 3359063) (lf 1044925280483246116) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 119857707090010) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12322920488879339913230) (lf 837769593765707830) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 1044946171204460618) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 13087014947) (lf 9002812842170206535722) (lf 14161240211)) (node (lf 133603213631667) (lf 1116998268757737488) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288921) (lf 9298140915524447191126) (lf 6510288921) (lf 6510288921)) (node (lf 9445854497302812229816) (lf 9127297032) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7969822186296669536392) (lf 878301993364799516) (lf 828760191998033970) (lf 7969822186296669536392)) (node (lf 67624059232299) (lf 9298023787849274884120) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925349) (lf 1062930883168428052) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 108861046964236) (lf 2023663) (lf 2023663))) (node (node (lf 1826959) (lf 981884785264377910) (lf 8560280149878373056580) (lf 1826959)) (node (lf 12027736546106338197510) (lf 1134992876326748188) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255266891) (lf 14967079004) (lf 8255266891) (lf 8255266891)) (node (lf 3260709) (lf 9002812830075578630164) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p34801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c95c5385877e1ae40978344a707156c3d0856aa7033fc489e81a51f054dfe3d084ff0a96042475e92c526e9434e869849d096e12cc80b534b87364d2a869d0d30956129c80c50d3a04a12fc8f64fd78e3615543a7449387da124a7eacfd51fae12fc8694fd58956129c7ea537d874a4d2e2a5934aa6f704c49aa53798452011499193778afa08f29bac20907364dce0c381b0a6e312ac8f7536f8f32157c9b484831116223447488df112a220497681d109b14db63cc84fd0a963af49b5c20b114206c43f7c84b0fdd4d2e10b934aa6d3063438984830a454d9e38e8390a6234c448408fc7094a42129b2c4fd09e633422b7c55b0add4d8e28084fd09e62e229b0c3bf025e0d029afc55b0f324bb4368935d9132233646788cc9d7b156c105854b0ad52d761af835506b62d7275aceb51d7a06a40d58eac9d7b3b3c0d28ebc9e4317542fa4eb59d923ad40d38f20a6b70184021808480a7170c0295359a04247f424f91f4a66f40dc90184a9244d124e33f8492a6674cdc9994c1d983a2f8c5ea839917614d5e0c880b303854d562b286bf080613aa86bc56524b64c8c35f84ea9fb33f6486f84a921ad4d4e6c18e91095239929a8d01323a212a48e3534fa2a63fdc2549168892704042494b6f96fa2dbc1cc8b44a69b0e6c5b7534b8ab61e842b592ad079d4d260c484830a414c661f5860f0b35307698c8c2b073630729a3c04b056e08f29a2cb9700fa2c529a1c58b003e095a1c9c3bd07254d060f381f102f14cfe022933d80c2021299dc495091e04d428484eaa67317f4043857b04fa22ac407c83d101d4cde1ac835319154cd60f781fd02f14cce5b3834d16f94cc698d821903e2071a997c0f709294cb600b801f01094cae98f9322a653010c08e932780360212992c5650a1d4c8e0308256a643158c2b2848ea63f17742ec878aa63b0a041c842ef844e0bba98dc21902f14c661cf83a519594c5e1568f60a62b0fb407b8492a6271c741c95311a6223f242508fcca62312ec254908e87af1e941eb530f87da124a986c22b0baa094a42cc0c9076e18fc3ce92b10cb2205642c8814a61703241694395877a0e52984c3bd0e3a0e52983c19303914c16307809d05290b8e1e082e2a6070eec10d83d2a6033dc47bd82a31f0d4bfe16f92fd8c92191c2cd52fb844a021c13f4f93880e10c27a9cf93029e05247a94f939f26051c7ac52f99fca3bf40a4912aa5ef1ddc3b68702a5eb1e4439c526f87c6180493792f0a5e7079c0f8817aa5e30894045827e90ab224c42a4f3783ce07c40c047dd907a1f72029c05304793cb679b8f47094e3cb2977d2ef097a129479e52ef9e6e12ac7a3525b8bbe496a976c4fd0ad54bae3d28750a5d318fc1dc80c905a14b9e3d283d8a5cb1e541e652e38ab61e742b652e187be169c1f852a78b4a00c495352738b4a49ca96fd2770ff54b7638c87a30f154b6e1f48565080d4b6637286f50f154b5e045827c903f235440f5089a11216b42d49208a11342242d2908a8307416c12e90b082ff05fc0f48182909f040424b4333876e0cca3e0c03307e201fc3e0884ea5ab16dc11e52a987664aa2969c03307e10c06015925f06020d12968c5b7259f0ac4966c04b04794b2e1d9879d25564ac441f92c991d22052963c55b0ada06bc962c8970fd3237c3f452c3843a4b060988180a57f1e742ad863d08fe4af632c92bb90b221c238cc7190e2e166a11ec22904794ae61158254a4b708ac92d43db87760f6a95bc5b30dde17d295ac1890a494ace31f8658a56318fc12082d2a55f156c10b92a90ada4ab6423889d913e2272955c3b7069a4aa610b83d0a5370124078802a839b04bc10e83670301072e0e581e70399235e2bd929b0c4517362e6805b08011f0646b87c0a54f0884952c2a9046d4a8e21885830afa01b4203470580da10c2380c7050ede1c02950c8af0ff94a7e3968622a53b1eb4426529b915a2354451528f844200dc94752998bf6187a94bc221053608da94ac21902f94a4e06081b503760802948c3f10c462144457c8c9115d4a3e1558236a51b1b0c09d834490cb219446a884ca517059c0ae8200a5131b0c09d84e8a50f082c0f2856b0fe223a444a52858ffe1f6e45b87daa507219446a87c4a5031b74374878aa4ff048c35481590db249f63f2889f11a51bce0f581e905c61dfc1a346e381220302312c6e30de61e2a310c6250ae6188293dc5fb0c4549a6392839081e303cc07882008eab0f0417047538ea61db43aa486191262182403d269100d49e63b5865911ce216647488b89047235443247ad8f5a2162003c007000a208a93bc8d5100d49d63d88866a4e71cbc31152718262080242dc5c907fd208e1bc866305e11ede3db88228f631ec442d487990d2232443c526f887a49b63dd880ca4d7188c432926991aa22b2436c7910cb10b761e082dc8f771eec4365267904220264648808a4cb038c931c89b0fa722fc3e95261826a04e4015525f826e04cc015412b825a04ac01543d987760f6292ec0c901c1496e0368256a4b3086c1ec43cf87660f3a92bcf71055643da92acf6120d2494e1529050a4a30aac7c4524f89fe13f4926c4f11719492e0f481f10391492610c812f0301491e0f581f3039149163ba876d03260e4a921c49b095a409a920c2ad05463dc291fc2a30552414291ec2170799) (ReplayFast.packedGroup 6 0x187e10580a727424f5c44d81d90fa6037a13ec70b030e0ed42a687930416156c44a8897105e1fa44638387070a06c40d9873b0e724bfc04385fd0cc6039c30f88ad24ee207c451827d05de1abc32188a6a80704bc1a253cf8c7a4f3aa00c3cf27ba037a181c721032e0c0c1cb53ff85021d529fec19f0a6d1fce3f487f28fdf1fbc47253fb84e20af29fcc12f068d4fde03092b8a7eb4eac2b653f38baa4ae29f8c12302b14fbe31e847ca7db06242a393eb8e1214929f4c0cb0c7a03841358658a7cf16a4155928f2542188a9ebc20b27ad4f669ec847ca7cb067c39385368cb704240d846558cb61d6c32a53e384124f863cf83cea7bf03849eec7d5108d4f6e3d083cea7b310cc23953d7a7424f5696281b2a7a71e841e793d1a55a15b29e7c0cb08f94f3645e8658a7971c6c29b48c39092230a9e4d12b0966448a9e3d3b90add4f163f28846a7873c3c3968f0ca783062438493bf8906148a9dec63d0cb14eee2b693b9913a23029dbc8710f994ed632282d2a7673c1c78084b31e1d4ec6070933b0cb14ebe3848522a75b07e40c053ab8e764ea64638896a74f4e849d2d26301c14e8e1329066a7330fc442a87f6901f203c3fc53978f7a22529c6c21b07b54dbe02e805f04014da63dc87f6a6bf16c42fa5265a4ca4e829acc1e511554d2606f865726771f5c461533980320212999c5b11e414cae06580e0a63b1e4c98bc54d0ad54c2e2538fe8a5ff1ce42d2873aa527012494952ed87d63e4a972c22526714b5e1f6933a86030efc18052878ab64a1a948c3df25210b8611582e0a5a708ac9cc42558456095286bc22b21ad4b1e354936ea56b13f49af52af87824bfa955c22b26554a7e10592c68f830f7c3e0527f89f649fa94bc22b271949be8699358a4bb15749a4523d8f324bb25aec5a5253d23be1d992ae91db0ef49cb48eb8aba4da2474c08b24dd239e154931691bf0ee498548dd87824c7246ccb5d266523561d992e4919f0f7c96948c98c024b5a45fc55d25691bce0f686f290b70f8442d489f8b5a4a5a449c7a125550bb611382ec87a30ecc1e842d187720b4213fc22504fd09f6112827c88830f8c2204891842649722b6c55b0ad90fee1f083fa88030f842004335876e0cd2169c3b905a50b361dc82cc887b0f8c21e4331876e0cc216ac3b905a90b3e1dc82ce846f088411b42f1844e0bc2425c3b324790f361d983cc87970ecc1e543c987660f221f8c3df07e10ff61f083fc87ff0f841ff448d87ca1232290c55d0a4114962ae852488fb158423e451f8aba147a3fac84b0fe921264258848906b212c41a481d909620723ebc84b0fad079644f81e48fdb227c3f64875913e21d241ec89f11211f5644f87d48fcb227c3f2400d907a003241dc83d1075200e41e88028f9720f43e547c3907a1f0a413c83d104d1ee644987b88f93224c3e448bd917e22f2439c8bf10e5206645f8818902722fc409487d919e21f2441c8cf1105231e46f88dc911b237c446487b91be21ea418c8df1061229e47488a68f7b23a43de488b91d2222a43fc8e910fd21c64748870905f23a4417482991d220a245bc8b7118d222645b8888907322dc41c471591921c52434c8c910d11f1e46487c69147235445147ab91aa1eaa3b5c8ef0ed522ae476876a915323ac3b548a791ce1daa38ac8d90e2915ee453857a914b22942bd48a3914615ea3fcc8ab0af51fde454857a83cb1fdc0f247f58ff207923f8c7f503c91ef63f881e4801b1ef400647b98f7200323dac7b500191ece3d9800c8f5f1ebc00647ab8f560032952c2210b4a4a921c4c3b507110e161da8384870f0ed41c345278aba149a291c55d0a4513562af84d489b3157c26c44d78abe135a26dc55f09b511ee2b0847a88f3158423c447f8ac211fa21dc3e3087510fe1f1843e88730f8c21c456b8ab615aa2b3c55b0acd15a62ad8568a48712d49215383842e4e0a9b3c3bd26cd0f5e1dd83d6a64708ac9915319845a4c62989c3bd26254cbe1f6932ea743085497152a98f424aa2978c60125e1213e33f884ea51f16a494745cd87c21732934c3bd24d10b7e1e082de85cb0f04172428f845a0a3a149c22d05250a4611682908a63158c298444987d611221a1c3bf06850d1e1df834686930efc1a4448f87da123a1cbc3bd072d0e461de8390871f0ef41c742578456095a129c22b04a509661158258852b08b414a449787da125a248c3ed09210946115825089db159427644eb8aca13aa274c56509d10d061df8340868b0efc1a25259877a4962182c22f06090a5e1168296880f0fa4203449587da1252272c56509c9139e2b284e687ab0eec1ea43d387760f4a29cc5630a7114d62b185348a67158c29945378ac614da9c5c3e927154dee1b59384a68f14249bd53438b7a4d1a990c3ed26414c1611693048b3316649a152e784364b9a944c56525114a361df928ca73f41ac25f905aa73b05549cdc8990fc3233c3f042e184a2095c2ec82e0a733496c12b85d508611fce3f981e484ab15f42db870504a920164678804a1af04c486b817a910b227c442482b919e20aa9cbc281071d4e5603e8efca727064c0e14fd980fa3bfa7eacfd51fb14e4610d83d8a71f08741ec538d80ca034495c470580c21c129c5c06d0bbe101a38bc22f0e3a1c5c18240d181a603440155389802e160c11e53878b16)) (q (ReplayFast.packedGroup 6 0x547c68f8d371b0e54ac1368dd306263592a95d5611c0134de6d583ef2ac2361c69b8d1f119e213440f8e01077a0f041df82530b0e094400c82972aa609b46e98dbf1b9e0c540738e0b1bae198ca9555658ce64c3aab1c733254155861df8dab07824c32aa6c6730b354dde16182b90c120a5a754c8610fed3a961ab835d181538661df83c104a2003c70c4e5baa3e347a70cc3bf07824ddc1294dcb877a0efc1e082912a9a0a3a69bd5611cb616ac2d38ea91d4a0c5469b8dcb1afb0acca994d37aac2396c2d58ea92a3e38ac69b81fb077a07b41df83bb061e0c6470c8e3f1afa05e41bc814716b72dac1a68b5aaac316846ef555f90561fc2aaec0ef0f55556e93e8154aa37546c40a88deaab319cc98a5553877a0efc1e0825104a6006caa9555781220a5aaaac60f013a0a5aa21d4431059554e2c48304961713ec2818b0a961f2c3c55884f916291ebe3d887aeaaa32a841a88aa4aa9f19b4451554d8b0e006412c52a18b5208dc950927aaa9716bc01f9528aa9317241fd55478116180421f5545811202baa94d529046d550e41687e502a955063ff88b70d2154fe33986a0aa7b0ef41df953b820219fc18240058006001413f926705e154e66738357191154de1de83c107762dac5a68273167554961de83c12a4954d6615834f182554ce1de83c1284554c61bc8c83069a32baa97c087015d54b61bc85fd25f554ae1bc82f0aa532004a93c85507e15496048828eaa47172402c8400819b033416955218ce64cbaa8fc3bf078254760308250aa3718fc32b54ff89f653faa8cc3b50e16229aa5cc1eb03e652e2a00c79f0426500233ec22d04560b7a33cc67d0cf1545e385873aa91b00ac068948caa2b1964a4ec5e3293a10c2a26c0cf289952ee10a80cb297615baa89c21d07a5544610881550fc222642b7550f833e1c9c29a54b18f2652c2a86d3dd07a1542e0c3870b070954263608348aa0f1e4c29f856caa0b0854a1455038d6204a419a525985c6504c3b89258aa0315340d954ff82461aa426c54fd85ce1a0c19154fb84ce419aa7cc36f0f4e0f6aa7bd06904d245e2a7acefd225e09ac82b46519132226c46688bd0db21d9432854f3a4be00ac17a8344a5370244116929aa0133c6c0a49008a7ab4f542b554dd86ae5372a78c35702421aac19a54ef9f0a0aac83354ed9ef20aac82b54eb835206ac7ac53bd8bde4ef2a74d06322de0aac7c054e7a0c609a48b654e5827613b2a0ac2112829538e29f8b32a7eb1c249fa54e184220562a6fc6a90da9537609094d8a9b7063c0e140fb81fe03ec10054d98f3208442819414a9af0ef40c98200a9ab06542218536a94b02ec08d81caa7b741647bd829d21d520c609494a4902720c442048118c120a4a3adc21727b50abe1398399055e204440992c9108a0b443ad83cea9a7064c98954d184264ba43cf92c9299f20fc1e854cd8f2208542a49452a997081c3ce854b28a553260658207298f50bca62d26301bd530e1408394a983034c12582e2828308542ad80e10f9a1f4c3de889b028215baa5fc04101814e5e2ad84f902464e5c2b754bd85ba07e41a4549ba93606c29d4c549275152ee23e887390e6226aa5cc0bf038552ce2a48211296552de09d84eaa7534bd49d493a0a96b04c427554b389fe52c62b593a90e7152be06580c918cd4fd63c993f4a95b034417154ab87da0fac29954a98326071aa53c1dd01c152963588332a94711140ce8536a9431e44103861b014e4d22a4fc1290d624d62a4ec07101c14ede9db80e0a9371fb4419549780ae525aa4cc26d0cb1525e2e59368a92b0124371549380fa5162a48c0490181523e03e93a4a91b0a0c3aa548b876a20bc3de8385023e0b9c1a254898312148aa20c47f08fa1724a20843ea90f113429c548588563bfaa41c7cb10ad520642b83f0839f073c2915407a80e0f42a3fc72505120e529b7c04326de00aaa3ed36f010951ee9d4856aa8f31f8442183d0a8b3082c27f810928b23af2a3bc21727a54ff6149828f0c1e4ff2a3ac57f052551ce08481aea8e3223444b546f80fa0382a36c3cf03661fb442354298196037aa12d42905020f640f381eb284951ae3bc93fea8d307ac1ec546790fe22542b74387830e0e1aa32c8150cad518e0c7819100550e1e1d18386a8c304840ac545f832a0722a2ec1932611516e2b79459a736056aa24c63f0192225444d92c90fa622f4974944901bd515e3b787770ea151563e588b4a8a7509c9d0545184e643aaa27c6bb0f155136322847c8cf319e43c5544b8c8a0b42a24c2a50cad511e3b882e2a88b211ca21c89d0add51063dd87f6a87f00e4057543d8c1a0a5aa1dc28127fe07cc984543987521e541e75437a76e037aa1ac207285e09f61d1827ca867032406f54318efe0b92a17c54d285b1e4c2b6542b8f4a4e3aa14c2810eda1dc41ca81f327fd509e44d88bd0fa6225496480c90c7e4acc46f826501c150969ff877907290e1e3858386a847182414852718aca49c2a10c795283f0f3c39d8115918e2102087c115021e00aaa0ec273070d506e0828150a8334f1c32b54178c2611caa0ac56f273605629d5c79d27564e82a09c2dd05c6191c14a54118fc21f42a07c80310ad5036931856ea8174b243e65409850a1842a03d3c502b1501692f8346a7af033c23f52ff8a9a187a357c7270a71) (q (ReplayFast.packedGroup 6 0x2e4e12b836306ca143a205c5c90b96102c25f84a91ce2562c6e4440b8b92172c20c8db7081635a4ac68dc11b92129c738451790a222bc30e44198b92172c5c98e712b1610646e4849b0a2d2e4e2e485cb093a12dc5c98dc8883317242e585e32b16372424f84990f8e36e42368d40881717242e585e3081636dc20c87c71a82358c6e48499093636e423685169ac710645c9d58d1ad110660fe81ef081604140be85c90b9636dc6d7814b0f02178c3b987030d9e2e5c2b2924c8817172c2e48db3172610646b18dc90952145c2058dd09b9315946da938b1cd136161888d68883310646b1cd851ad110663b987810bc61bf420c8565020a4cd428744199b662e4c2e484191cd236146b184a9084a145a6d9cd851ac636cc6e487730f02178c99286fd1ba31724ac58e690952373620e85169b93172c2e385650ac64e2c96d840b0036145c25484911b6936ce0fe8781068a17242e585c7266a10649918db29b0b172c2e48daf0bc604146a482691b0936be2b28e23271636ba6a0c5651a8136162b28d849b8f02441494dc18de256e26d3c563012611226a4cd4908ce369a6a4c7c71a9136ee10a92649b4f1dec3b995bd0ea235a4ade8da7063236ec7558ea30e6639126ddcdbb0e5a1cc47214dbb9d421cbc71e4da79ad21dcc70287810ac60c6418986fd1bfe383c6ea86cb1a2a14f46874da19d06144c7464d3581de19b4ab447c79a6a113c3e34d81854234f60d580ae8f8f35a469e8d350f8e11346d08d810896364a6c0d58d0942366a3e3cd811a6a1134225959f0f8e37246e2958d0942371a3e3c44b1bc63814225958d1b7637042ce8da70f8e0c64748866d061a386a6e0cded1c091f1e01c83df0bfa0a9411288a511ae1f1c2a7952e9b7736ec25c84a71d1136ee2fe82a5044a167472885171cb20f94396866111ad369e18c8ea29b0334d469e8d811b4e56347468dbb08a63a8418c84a31d5536ee6c08da71cc656347468319094e3aaa69ece051bb637046c08dbb04d634f26ddc26904be38bc73a8dba9b8335a46e08d352b3e376c6e68e051be208842d180370aca37446f3938b04be36b26e8c3e50bfa1724225844d1bc637fc94883f10e5a213470788a3062219b46e84dc19a6a567c6e04dcd85560a746e64ddb9a6a567c6ed829d1b81376e01b8e050b46382442b83f11bb5382670288032b65376e69a84551bc534d669a8ddb08be00e46f14ddb9bb63824adec4651a6956ee6cd83191d2137b62e585c9063239c26edcd351bb637b4702859d2b76117c702859d07e2378aaddc5fb0112158c42b88510f9656ea6edc2ad1bb556ee45780af0c46068cadbc7290ab1365e30482949b0b172c2e48d852716365a6b8c2170f420f4495693829a6b34d46b44d638aca172c2e48d63271635c269acd351bfe56dc20e958d2b7612642578e90ab773a6c2518e84ab7305c499255b7ab6e37c6ac68df0ab6f56e46ff55b181960854724d40d01c1145e2b285cb0b9236c49c58e488a2b145c28a93589cdb4e2c2184db78aca36dc9c58e6c9ceb05b49ad4e718aca36f49c58e749b7315942e585c91b724e2c7384d359c0a562c6b495b12b6e3a2472c849b1d2a10ac69a831904d63682adbd5b72b7312846f155b7ab1637c2a40c039015e1f2ca4055b58c1218d2ad8ce05083a1084ac58dff2b6212646fc55b19a5e09acad855b38b4600dc11b55b18632366aad7c557038d56b6434957aab574d7436c47f191061fc2ad4c35f24fd569e20795a582f60c5c0c044978b1e125aad1c0392b43169c948559f8ac6183e04e860f0891354600c80c0972715942b18d50961f2c3cacf8b8f0a9a2e4aacfc5410a8e2e62a25c0cf28955676105959bab2615b267fc5650ac614f467f559981d219849b455978f3e18f410993cda79a0f42acac79d2742564e9dc86588f671f1c3d955918f3e0f2a9e6d3cd1089045608a8738ab1f126c6a9958d8aca158cac4558b8ce64c82ac4c0f7092135461f6884e9a8335449c58d40ab0f1c9c0cf8394ab0b0ea41d18b6aa83f1e54384941ea9c708741b983da9657156c2a4868b247a4d7436a4b0f9656538c5964b0b96162c3aac1c2a7046d560638d853081570224055557f832a14e2abdc0892af555f62e4805907fd55ee2fd843ca5f717f415292faaaf30cdc12b55778e3a1d32abac7770ede55ce34f874ca9cb1b0ca725571811217ec935843caadb00dc0188eb6849303bc1788249046d15d601d837901ce09fc40592770f6e1fec1788575046d54a6294932e8493207c3fd42478446091c1249368a8db1ef441f4d5d841251b26a5c5af007e08da6a1cdd71b0e55b46a5803f0b5e54a414c829b0552350ca998d5caadb361cab68dde8017002c178556d807e16bcab6880110aa55be2d7803f07e155b611b8299053654946df556b8bfa188aab4c2f1104e1fe2ab3c2f1103e20da60fc3a9183d54ae30982ba9d1f15fc713c58f0d41386670c8d87061e382c7138dde9cb70ac4a924e27861a12fc6b24e199bbe38646b2953d1a6e12a425f8e8f0616096c7134e199bbe0c44a9e8e0b094e37ba6d5c0890a2610fa69bd52b1a6e36ac1358e5a800b0de40024d379a6e38646c35553a4ea10f2406c80d0f9254ba70cd5531b5638641e083bf077a094c2c3825100320a5c15f84611bbd558646c8dd2aaa7118c6ef4d379b56) (ReplayFast.packedGroup 6 0x57be3a684650e9d54d61f683e909c93a967529534abdb08bc1f6867f0b3526ee4dc89bb0b3557ae17b8344abd30bdca01539d89fe0844084939d1d79579e389818d0a451d6693084ea8db7140427e8b408daf1b6c3ac86d6abcb065424a55e3832a0712af0c68b0e71577e1058abaabbb154429b4fd584823f5209ac4eb026a1392aedc2110242574aaecc7390fdf1fbc0d8547ba8f6545aaebc3a917591ece3d980aeaab7556c36a55d58f3215baae9d39d0ad15746179928cab9f04ec1a455cd82521362ae5c07d29b94dae9b5856cab934b142b555c78f2615242b555c589061362ae1c35d069e328209ac135092957060909414ab7f0bcc98955bd83e20d22adcc121066556ce29b853103324c3a9e8c7a127a2212aa21c799288556ae35484daa8870844a21558f8f3a15baab9c12102a955b63ce8566a88753c42819442a4fb49f40ac554f833e065c24a552d82760d1a06dd26301b5549e08b9490a86750cca1753d9913a21d42b3856f0a76074c9ec415b875223520abc15b03a2055aa8fcd11173613e4683551b86aa3222a85c35f16f554060348256a9f715443a554efa9662e6c27f8d10a9c72df427f8ce2a9ab067c1cb54b780da4ae2a59c50109fa2e52a46c6ab1655407680e8dcd2071519e030805f0691516e3cc82110a0615ba6a8c00f1aa150e65a084f7167d50ce28184fb186950be5a28c4309f230e29fac0332b414f0610b93c0a7a70d4459b5383a7064ab442553c18f42511442547158e2a22929d5c02101814e5e2a881a0a6c756ac2b740b18d561b62056c0b1000602b29a9d35d0add4cd60c98392a643198c07382f08443039c11052ff87b2079c1c952e58ef21dc4ab94d3587ca34d2124c66d04914b6e33e948ca5af0844a2d52c784224e5a958c2a525c94aae99092d6860316541804e258d7638923c4c53d0f1136060438d80a52300e41f84b2b8f1e2caa932c53f27e9497631f951aa49f53bc8bc524d8416540291ec793296540d627b92c684ab170c12a4eabaa3e4aaa6f8c5cf1be1340e9b18d029b6308546d841ff89ee07fa67fc54919fd3a8e2d3927a9d430a8ca964e99842650ca74ac3ab25fd3a3610a93d29d1315149e04e838a8a497273dc55b247939d61dc92b09ce300fcab64e698746542a731c55329a9396610494389c8b082ca1748c9844a2322425c7a11095390e02292d49c7b04146a44e2f9c5e38f4513839b133d38f61ce83a9130138be5088a530746261a715c5a1119d38a6a09828e9c4b165c2ca9261005610142754e238d8652da70dc5cf0ba21e2a70bc54d27552cae27e8b2a86671aac1994e118502561a707c56d10e611fa704c1950a6937c630185b10b3537b62a984949bcf1e1c3bf8565027213ac6f1c0670401376ea7a8dd184da53ea6e6c4b9097e40d26e4c309038d36e669b825f04b638aa546cd3704ba347a4aec20f02a9256e4ad895d0b35102e27b840a94eb29d427c8a8c9b6f13fc2a5902c9b6b31c40648b149a07493c5cb924f09ea340a6d8c0c9298a4e82477c7a111dd36be30d87910cad36b6065863d08fd369e33a86a09b0b024414a4d638f461bea6adc7a729c534fe31e959497270dc40be484f893e12dc25a8e652b1639423c4c4f111d651c42b44599842a541a20cc351069e2e5a205c79929bd088633182ee83ff1e64108946729fd03960ff80e52b1608842058d571d0a117c2f187c7094a3a52205c40b044203942f18419020a1f1c22f8d5a88171264110958b0bc6213c6a9422188c603960ff8d6307c2102c2f18de30b4203943e38d491ad256f4ac685990f12355c6ce8e991d0a385c110803f0cda4e642fb85fb1b4e39ea3c4c5e301ca35a43e38de32b1e16642f180e51ad256340ff8d632b7a35246f185a11b5a0f841fb840b086211443c48221007e0fc44268e7504d238a47128e111c5e17ecaa747898936366a2ccc0e51b0907fe2f181ff0f1209a42cc8d3f109f03943e347898f1237522ccc5e30b3107fe0ff87899b8210660728d6883ff36b46ea826904da1e240ff81fd0f02362469085c100c20c3c96784188b333524072c0e50b3236dc4278b9304d634a25c9d58b095209ac697484f81ca562c2cc884f096a12a4742882504d238a2427c0e52b1636dc728849f08563952412c5650de205dc28740e59b6e378c2cc803b0b4636dc08285650ac612fc9a98dbd07da213c24893211c36039400d85890cba2094177832704ad2096a9388248b3336dc2f18db90b3204142b285631b5e36c425f84b526a636f474d849117264c826d8c5650ac636c47328e51096e12449908e551727006c2c48b929b5f07f42b287810ac636bc6d88e5107da213c2489321068a006c2c482569b5f04140fe85650f02158c25f84b526a636f474d83ed109e4c846d783450b124c8a2cccdb9020a1e140fe81f70f02562c6cd8db50452170418a8dc9008a01842cc4dc99c5209b46974db99b6e041425484ab1b2636c47328db9062a34a41368e209b73170411484810f0a07f40fb8781008a018418a8599861e08f41a281030b3252341284db788be10746db958b1b723a8c25b8e949b7312f42588e9a9b6f36dc25884a51d0936de744849f1d2936ce3a685589b5f1dcc2b28781266a1bf42874d638aca379c9c58dac9a83118c2184419868a0b82205c5c90b9610646db840b1b99)))) (q (q (ReplayFast.packedGroup 6 0x494c7b2829f1ee9494e1559252ac5b58b49445673ace64bf2b6cc16304015b5e1cf8bf8adab49bc86984b5093640aab2cd28905ee5962b69d06322da097c85c56ab89fe259ab50d32f0aaa592295cc06125713e9e2558fa6a69f4d3cb558fd0a69f129c25f8fc8a6175a84985934eada33e1412f8f6aad975b2c89f56cf8b7a08f2b66d6cd1fee12e47f456cd897a12ec8a956cba0b2097c85756c986b62e5ab5bd6b7069a0d6c64e56c7819e39d2b62c4f117155b0e643835316f1203e300880f11914eee3ce93bb0cad5ad6b5a9690ad830bcc9b356bf9dfa44bc13290ac9dd33bdc1318ee89de3439c7a482631de1439e136826121cd43262db85ce9e373c6c83d96bf1dcd3c6e78d96bf04b63bc278dcf1b04ba4322b5fc26704c2413ab5ed255053e495ab5dd23f22f158a610581092c5148fe786826b20d12f465e8923ead735ad49f056b799c60d5464356b591865a3ab59c4b7095e127481356b186f22e8ab57d65118515ab61bc8248a6d312e42508f3c80b7016c9b4568b845a08a415d5005a006402c2539004a09b0d6c1aa8c0a9e33099c7754eef864a5a2c18e4eed864a0cdc1914ee58b5a45f276bd0431dda3b9476b82631db53bb6776826904b63bba776ceed1e31410e821826d04c2099c82650c784c240fa821d0c72086099483c50c784d6097486352b98bb24ae2972d17d097e3fd2776c25f1dd918be31792e49dab3b5425f84a923593b568d084ab23313b2eb568ecb1d9a129c76a56adad5a12fc2548f3cad5b3cc42558f28ad5712a484856a9a2e212fc7f756a7a2a6452c25b8fe8ad4b0124b24569fa7463c2cb4f8ed8a7475a949d1903ead4b09ac12e90bcad473c2c1348ed8ad434d3c25584bf22915a7e135825f1dd510f6432843cad3b42047e384ab21155a6e78390b904ba418aacdcf0720c609ac8b650538f3a566a6b1c69b1ac540f6829826504d640f2829d05304ba429a5afc35116bd5a6616c9634ad2f3f2c0a39074a16704ac0c0405780b2015c85956958cfe5962844c5a72111593e1d29644a47f593c5ef50f7ad2a48fc87b829b20d159de87582a522814906150924121ed58f6b3b963cad2b43ac8a0829f20b13a967528b3aacdf1e74ac9564f99520e7c613564d86ae32129e9cea527a62d12aadc3572ab55916b26966ea9c7538c280964eac7b5914b1e47858f0e1e14b40c0fb09215946b408baf07322f4ab26c35d2ca1300610b820f12c1106620c964d06ba2d8a4fcc9f918015a4e81384a720355a463cf83d0ac9f13f45bc49f9ac9e0d744fc568f8f3e195a985d30b1fd94ee69dc8654ad1b44ac8b686cb22e15a2e07a811cad131e74a0c4db7821236dab43c20528e559fe10b87a10ade4ab43ad4bd1acfe2f441cc8bac8ca71e7c329500182924002b42c69b0df95a0e34d86fead030e941cd8c1aacff0e941cd8c18acfb0e941cd8b38acf71aa426a567987d20f9c2185677ac8a083c1048b2caceb59d41ce83a917a159d665d839b17f51fbe38581870fdd59ce14082fb26cd59c638481890a8e148a3f7c7ef0e7559be5e4834f166159b607b8680ac9b106464e4c01ac9a25ba5eacc01073a0ea45ea4c0198020e6c66053538f3213dc9a9840aacd72ae45805669870e20cc44e8e44accf09f472256658d1613f42a494b0acc708b4b30c2290571522ea458894a4fb048c93e94deaba71de43b885572ba5196e2a7865aa62f1e3c281931695732ae455d83a315e12ae61ce83a91571597e29f8bdcacbb085c2b7565b8c5e166aae9c6330ea14bae31992ea835f08442b481af2ba5036e06d856ca6c71e6435484f726c559660808494acaf045c98d562f85e658bc1c95551acae55441ae835715cd595e57f8ab1069e2bb2b2ac7931c1d31b627c8c6c98d7140c27d8c6a961704f4585565383d20d1ab28cb2706a22c8ab27c9f906a2252ab26ca4f069e282aa3dc54d28f5592e5ef8ca907463392659c39b1965592607b811c86630484198551faa3e592cb248b94ac97140c27d8d00ac9313dc5c556478f321e6c67055c396ca0d445bd5539ab8654e2b22c2170416084459356438c160a5ab20cce917c20e8c655563f97ca150466f4759aa6a1d62b1ecb79040a2f7ab1dc22d04520af2b1cc6330e9958de047808d0401013602680c0ac6b182c149556da77255b2b19c5092969586e095961b005558c617993132c5f07c41a2562d827657b41a4562b8042047291ec70b074248f2b0bd6170fbd58a627f854b2ba5589e08f8348ab931c2465b524d8a9a572492641af912e075c3f481aeac4b00640699412ac47012c37156218ef21dc43a684710e9d4db69ce81d726d9587e17d9334a6db04249b649f992ae0d5c4fc54bd845a08ac11794bc91970ccc4168829113a1f944658e7b02aa12f436a561d8482540ab0dc11102f157a61b195e8ac3308542b7561783121ef2aadc1210d56556ab0ac345068604dc95c561383ce0f62aecc54f2bb1584620884ec8db71b6c5a284ff1885583e090939c9a6b089c69a539ba73615aab06c2111655582e3018634ac13064cb03c2f307255816115822f0685580e9ae86d6ac03104494445cf8b9e17d2affc54f293739a41d18187293557f62c4858f0c9557ee17d8392abf32ebc1d48c48abef1e3c34586d4abeb152c08485692736054aaf9d0290936407aaf8c0490239) (ReplayFast.packedGroup 6 0x239c83482a71f0d573e36195ce8a5314a4b4a480d901a4beabebc315061e4a32245c05907ca1eb43d5848b2a455f562e0823cafa7095c98680650ea95f46af4836326f60c6c18f85c10d415ba635c96e8af9f13cc36c57cd8a9623ba9eed3dd01b95f2e179937aaabf0484aaf95b8a7c70e6c9f148078546188c40392f08367061c1d181b2af93082c2a092e328e2148a69ec0891a79513e2b2944eaf8f119c16157c586c2095ab39c679060918be3179672ab0716b4ac15751a1d244441bc912083a754e45cd40e380865d4206ec0dd03a6038ab8cc7971086211446688bd2e321b62be1c3b702421fd2be0c4b1095e3fdabdfc1ed03f605ea43dc1f10725131e2b584c710f6225a6aec7950312151c6ae5401819650029dbc0cb276e36b2bdec6bd05ee0d22bddc56d28e21492b76c7a72dd95ee613082650db157ee39095faaf6f5bdc9af57b586c20f4a9dcd3b927415ece341874eaf63155c3a957af86b64aa2bd6c3612a5942b612d825d1df93c6678c90acaf571a6c38057a98f3a564cb8f57a78f3a5124b8f452b8a56123a802ced520095e96b4a94e484df17bc13757a3890653faa3cc157041e51e2177c0ef05dd4ae63bf92b9068d5e86bb8831caf3f1a2c64653d3ad2a548418e4ea5a7a63a92bcec5a70b4216ac91d579b8b4216ac919550b86b6542abcccb9b06b2339abcbc5870afe17d2bcac58b0b0617d2bc9c58d0b0a17d2b85c22d2e155e4671194b72a595e3e35c8344af1b1de41c9578ba8c6070abc4c035034a02baaf9c8b524e54f4e1e193d2a3e757cc25a849f23e55e1e107821315595da634d9768af0b0d34bc1c24121595b8eb718f4f03523dea8c7c04f25a93ffe15996ce80b7088c02d443d887a55ba7fdd18f1ffe129c7fd518f897e12a48c757818a9a082ca58577fae3e4ab4b48577d8a8623aaa44c54529115dee0f483da911b1adc2724881911a2202b0bd61702a95db61e086490f154f5610593d4a9471544a51419d833a5db2bbcc1312eef08640bd5775861e0e4ab2cd65925195dce0cf872707253a2e74584a91cc15dc62c285970d415dbe2d986a0aebf0fac2dc975eaedb0664015576b86e205fabb4c7a306e21bfa357c19f0d5d5d9e2a885308e3f1c7c391859aaecb0054013811cac570044b15576380960302bacc5610aba5d6273bc8651ced5d8625c8e92aebf181c2cd486580725d4c43283f0ad5b0a6cb5644418ac21574045860108815d762b0855d0ab633c2badc01b023933be2b0855f0ab633babacc85d0f5a21a4426843b00060fc2ba9c5610aba5d4ababc1c129215d562b0855d0bf610e2aa4c5610abe5522ba9c08908755d4607b802aae9f1eb4a91574d80b20ff2177c66d05dd5d2e2ab96f0ae931e941ea574785662042ba2c5fb087d5d0e31e854b2b395d062859712ae7f15341d48e8c901f089440753d1842e4f42b9ec3bf0d721e2aad4c20d00fa56a2b9dd2df046d5ce635f84eaa4ff083403e927e8cef19ec33b878aae6f128c840508f894e423a7e6c4b9097e3f32b9ac5d504ad5cce338866f0f155cc610383ab014e06cab97c7090a861cd2b96c11302360342b95c39302061c9c390848ea76b033c9da54458f42085ca2283d0acb71ad4359859aa78b0d649e246298c52596ab94c7a706de4e32a86c63d0cad46c6109950ca337469c8d884a723355c9e10980cb0f3e18f49d8572581564a0cabd5723842601f4a86d50d01c14f1603e94e1278a4aa24aec1230d521e6c1e888430fc2220c466895d29fe12ac36a55ab824613ecad55721a78a5a42b8ec5f12e395c7e3ce9618ae3b17cc38c571b8f2e586444c889b119a22f436897198eca1962b8bc35d25515c561208334ae271adc2755711a2e245dc2569152a86750cca1cd43904d2098c81f45db8bb61e2ab87d12d22621cb4899522b894212e4915570d8cfa00ac068806105c55c2e11582e4ae13084cb5c570787d60f9c2395431a8620d228d4c49d23515c1610983ceae07045c0e557018a86120c91356ffaa1a037ab7ec12f02f14a16942810c9c4f16e47138634ad5319cc2474f759eea5a9eb5496a6ad9b5b348a69177097e3fc2b7dc4bb22915be62f79596adef15f42c38634a86744bca199056adeb45948a784a91fe55bce8a6916309523fc2b78c6330ea55bbe3028634addb0dbc1ea56eb817e072ab74c37127f15b9e1cc9450adcb0394702559d8f3a5672b71c1a703563f9aa07c3e9281d5b861ac834d16c55b7e5ec8ca507463332b6ec39d17fd592eb3a964aadb70b6495c56bd8f3a1e4c67456a58a9614f45ee4bf38a9614f45f952918b4e4a4281ac53d206959e60e096a4a113184c84456478f2e591aaf5c6bd2bd556e61ab95b8a7af19149eb55e98d7a57a2b0fc7212c3d54b6361952ca96f177ca5b4e638e46398a28ac55d0a2955a611395689f2759e47c9566facde563aa1cd0bd04b6419a862d1af20ea097c862543384be42b2870d0e104d2098c82550e1a12a096c870542fa85e50cca1c540f8bae166a7b1d13122463de482b85a71ec6503c9474f6387e255bc01c8f62a4af1e642b54a75ad1a1b34367917a94db0114b67496d94da29d44b64a6da4ae258427d8a6ca4af140c27b895aa4ab4954b5e9257053a3e1a7bad6a7096612d47fb4b3f89e213fc59f4f6588da0b0a7afcf65055a0a8c1548f5e9ecb)) (q (ReplayFast.packedGroup 6 0xf9c1f48e4511361f4c070807d1286270c69f85ef293a14344e35829824613e4a0a55db92be1abc4a75473a956029c0d18025002e0304103853b0b06164431a94731f0e186c53480cb01be1f4c44d93a1152551ce0538a63152e532454541af8b3206bca1597492712007c2c5932d06de0d84bca82572d3d1fce065948f274106be2cc87a507b207a4ba4834b285650943f594ab040e14ec2ca85830b22162c1f483ed305202842a887f30ab6576c0d7895f12d6253c3c487130f3a18f49d083b5306106be08484ff035d1fce1038a5f143e258c2b080cb076a061cc1a87f328e560a62cc9749285618ccc1482c2b06b0fa41f68121024660ce50294e514dd60a601481a3002e0474c14583192b6225427686a3114d60a61f383ed062a4c2aaedc3e907da285c52f8a5b12b21e2408484ff14b2576ca7289faa95724b449a94ab2dda24dac05c91329ca2492a55c53b29562424491863d0bde5672be2c1e707b552ae49185610a760fac1f6927f12260edcb9489370f321aac49a863d2852225445387072afe24a43848557127550a63cc945b0ace241427b865f124949fe10d97b48fd716643f5927f2852244c3d3980aa85324d493f94291ab62412a14c92d02420d4c6ad87a70f3a4e44482939d121149febca8937126a17bc49a892d126e1e5c2ca858307ce0fb427e89010ace48948ff8899094e233491b86d70d4249661a597489203152c29e8909302e24a23f5c59912021faa922d245151e1e7454a52458f2e1e645454dc9951e2a2c4b18a6f0bde49fa511c21b07ad0b9692382e49203086c00f858b12025ed412b490184360f4c480802524b207cc10d8591272237243b89245052a0b7a480c0bf27221dc410d83d3003e162c92397c48fd716640128017120202840609425144652ac3f59831306660a4c1a8d5b285160d61f383ed265a25c403e8f2cb06716542c196ed0d4160c600f858b0f4a4bacba483d90ef207acbe2d7c505c560a6c188a92a8535e5454b8a990bde45ca3f5d829040e1fac0d98a1f2992285a3f5c2070fd61fa43e988971c8a50a452f5435afee24fa511ca231201504e4bf94e5131d288e050898d133618f41f383e9132e1e74a8287d30faa226c460971f0cb213bc2f185ef086226746ad932c92035c1ca09890113462634309899b0c7a1e4432b88c1113a265c10a98270ad92406a0997070c26160c2c88635284a0a6410394ab1202288c5498a1f30520e8c89e4a23b066285c5348a5b07464992480c3dd152e24045119435151552ae1f583ed295560ce31e93bb0a9a60c62a08a86ab5317bcad45413ae0e18cc3d283d903d660c4a09874eb06300942c887790e3a0a543aa5413ae92504c1859612a8271e941ec81eb2e92007c012858b2f8a504ac17c3eb07da5602c16c63d2d11584e3d29613262552aea55853103ce60ae3b683d8b05360a42a3854d14f960a64cb853f1325609e2a78549132d609614082beb04704c4273581f8a0e54d635b9534a82f0bcc18e4a4f855a5412518c2810571255e3d58485824a121426c465f87d20fb4098850909cd16665188a47123e607c52b859912ae247cc0f8a57148e28c406582c507ce0fa451f82150cbe28dca83853f149e226c69f87d32939197e10a863d07ce0fac32f9817131253242a680a1282e4eea32fc3ed07d61abc509870b042a1e4431e856107ba14ec2a9856d277634fc4c48895112e18642f394c9074659a4a8c88c72562197c97a581fb03e5d9c51b581fb03e291c48f8a3107ce0fa4c118957147e293c21885e30a7a34fa527c50d149e14f42f78d3eb047291c51880cb3045607e523891f1462032c038981f14ae608e51f9767146e085407087d3113614f49d0576787d60fb438d9766b043154cc0b581f80e2291c5188599947e032c10a80e10fa6226c9d085991c8a14ec51b9817131160760f881e9038d255e48f807d12ad48c690f91f7094e48c2c0dc3e707da487c8fb84a92059606605f8472b02f0654a555815a6261c74188874eb0231e9410d9810b02749149c858119b924e32c07c219022e071ac06c2f32f1d602e1b483d4831f063c08981c6b013086c0e358078432535aaf1c2192bc560161c38ca8b0070e74b32474786ca57423a0c7470e821e2ac00c69d0e015ffe33b8494aa9b082c2a0936aa05f0fa4201954d205d181630186050f155ff63398322aff75fd41ec57f983d207e4a2383d8ac5b100c361962cadbb18c4315859aac831db434045c58d3a171265fd64117a75b745e983a9197d5b761cd96dca11b0d8c042508383d61dc43aa4fcba10642342548fca9a0313fc68055778efe1dc438146938d261a642cd5013aaee40342599012aaef12d425b91c6a36b1e94abb5199a33212748d0503ba04212bc80d5039a07240c4259903aa07312d425f9234a05f1adc2745007a36a40bc81c8315235e12d4803502f896612fc8175039a07212d491951b586260c648da57f786da544abf2c6092fc95fd60f582e2afe7369c18d57f1807a0fc2bf7c045010946d68d784b323695d7e339975eafdb16e46d357eb8586024415d57e98562371abf3c2c5296d002e1bc800b04fd5f966cb8291012a0b8abf1c471038d5f8692d928d27155f7e1b09512afbb04c435b850b09d15f6e3869488af930624be455d5842a5752becc12f2a014906920930091cf) (q (ReplayFast.packedGroup 6 0x16641ce84f123cb265c50f91bd8432045c9c949b5936a13cc4da93b1201f13f4537500d87ce0fb4a39900f237a460c806849d0622471a8c2c3e707d2126c24e84cb23c9403e1f6900e936b4ec41f689b5291651c4807d473093612cc8c2900f06224742a45c5950b0616442c584f109ea2a3c4b18d5b0b320e6c1d483a5143e2a4ca4789ba936b14ec2ca85830b22162c53b8a6f09fe256c6ad859929160e6c1d483a5143229e44da948f8e3a1e8c34d9638a91716442c585830b2a13fc4ad8d5b0b321e84a39948b14d60624aa6548b84160fac1f686af1432526cbb38a78a8e70f9c1f6849f096a46f2a38c3e707d20fb48de84cb237151262808962a86b18fc53153b189de4e169249535270a25bc27e8962a70b13bca9a850109fe2a3a883c25d1df53e5e83e9107053a3e5a933c7090f2a1ce2924c3e907da608a409c8131cd1469e83190f1053a3e02812c3e707da4094c0d84a5097647b2812c3e707da406481284a12059455e43d807f20c609a4216916c94271ae41a1487b8f860a649c447c387ce452c3e183ed142645823e1c87b06321f0a178c0ef06f20bc493392f0a067064c1c747c387da3fbc3e18df389524582246c55f0aba12326d5c7c5104636aa5e9d1ed094a406252bcd5b0b3126ce03f83ed234e05b4812487b8f86552c83147c387ce452a3dfc2f306860d043bb887a8a335d3c426407f87ce005c1f483eb08621464783914b22ae456c02c803314ae418c9c48299136644ac13090b9270e0b140d7835900fe1efc3e1927710ae23248788fff22de169c46749b387da0f9c18a83131365295e133912b07da45841f3914b0b164adc509c4a722e114661f483e70862178c1f583ed1be637dc783916122ae01f4bca8a131516258c52f865f1ab618f4537859909a6565c3cf851924f20d2c53e87071e6e14e2509cf0700fa0fa41f384310bc6284c4b589d912b1284e10a83e907ce10c4bca8f070bc6356c2cc87a12cba226c45088bd1092284cb4888930cb20d2c133863d02fe418c4fd830d270914661f583ed076645848ad851924f1291e31e8a64947f1ddc3b686fe946f1e8cb414a13a5520d2c3ad979511260d64504896b0d72500c924976905e62f4a4ecc79d2e3e18f4ac949b3a1a647f44d7d0330952488a4c4c3190395247e3bb874c91f3283ca728a78917f0edc1dc89d28b3328fc4d98a57117e60bc51b8599014206bc52389d9123e03240128591042a36c406f85410f9a262496480bf25d20a4c4d78273142522fe2cc80a1148e247c0d789d90a7636c451f4599947e291c48f81af13b2166429d8db11366295c45f8551146d22fe48f81af148e08544ec863f0a764eec9d8879d274251244d995950b3a55c444a92c911be172c97485fd1116295c47c83dd0aae235c4c4870d117d284ea2e8a128b33291c4d98a57305e5c1c51b86130a7a16629d8c91f042a291c3ce81af13b218fc06489b314ae23e41ee853b27764e84aca8e0f112a226ca24859d0b924b24438888b0fa64ba49f780e1010e180401688d70c46155c2a888ad131228dc24597da941713bcb6a49b3947e247c0d789d9299a291a3f5c215298a15b23f3c117038516660d789d90c7e20cc48f43d98a9a082c3c984f11d1251c42b541af8b321fac0d787e707b252ac29d89b3141626344d1899b0f224ec26e4c7a707a9282ea55853b2e52083409e8327003e162c1f483ed26064e44922834b0ede1dc412b97f905c613b40618dc90ada226c3e989c7841a51ba4d9d4ab0a7650d4b9489cf12b225ac4b7863d138e258a1ecd42b25ce24fca55853b07b11fce3cb927e87b31e943f983d88fcf06bc2cc87eb295614ec4d98a0b0f4a1f9c1b087f307b5282e1f483ed141653941b09473133629ccb94938d00fa048c54a878d09f60d7ca0a8a8aa8e751cca45898d14b25ca4ad48a64a91751cc9d8c0cb041a01f407093b10fa6226c2b654738f1a1e449c689a2a76349fc4cb9729151d1fce106821b131a265c3f9899a941708344bf89fb141e5ca4505878f00fa282493fc0cb0c7a17bc9d849b38b3206bc4d9897f1296273e1b69302938f17bcaca49b38b3206bca1a927f0b31250e19e8256906b28141b38962906708549dd47e7a5ce25fa0d7c5990fd652ac0d78943106a1f9ca1283e907da20cc5348a29141e2a4c06583b5030e539453c8a970f3a4b1a419c13d10660e8c9968fd8906750941038a17143e032ca478e448fcf20d44a194252956081c29d801f0b160fac1f68327076e04844d987e7142e287c2b080cb1c8a22543de81850312286c29c876d0ef20f6412b97f48fcf04841db82070a76061c1d187e714be1e4c27f9287249a035ca42913a8fcf0e8c0c38121076e081c2b080cb2f861ef40f288e50fce20cc0d98387014209c415f86132a2e1e443c98a8a9367081c5348a291526158406581872f8622849d08a96906b52ac41a80cb2fee256241ac9b312865094a5582070a7620d4bfb89711296253c38583a3030e0d841ea896312d61dbca4593a0906b26cca128835030e5fdc4a749b38ab6158452f4835906a2284bfb89711c8a258a41ac3b7064e50941038595003e160c2c8858b07d20fb441a87f5023e04a412b89b32fee253c4ad838709da09c43bf82de936725c432f8a78928752aca3989cf0a7616542c185910b1626ec4d980cb040e) (ReplayFast.packedGroup 6 0x121e92283b5070e073c1f483ed0aba1c4c0c6848728e24ec445388ab0f9a20fc45c8885107a297c4918a0529ca29bc24194ff2cf6522429384d912c611dc4cb811f03a224b441a85992d2247441a5842b2cad20d641a8a229247157492293b1070e51c445588850ed6073c47d8a6f125a504c32f8963041a5f0a47dc4832b99121e92284870caf1c4c2ae83b5070e40d429e92490d56195c45388952851195e31e8922890f063438983b5042a1e241c381cf2e3e225444582150aba1ca429e97bb0a46121c4ce88fb0cae1aac453863d14b1195e0e7971f113622f444a821507ba27b445386572b2a1a9c2fd85eb0d8e235cbbf94c5035e27724cec1cf2e3e228444a821507d20fb44ce89ed114e1a8c276811f0fea032c4fd49ed8c7a27ea4cec1cf2e3e225410a86ab114e18f431f89db035e0d44bbf49378c7a19144f4468f87d20fb435486ab131d0e1e5478a95248a1a3c1c3899d13d91ab63569522870f2a3c3478a95148e2284424889b0fa60e1c54181af14ca24dc10b853d2d22032caca8a2584da03824cec93712070854a13468f951e0e1c541853d248a073c2b34387870e60844ce4387951e5d9c54c854907da0fac3578a250e16144454a8a47248a240c0e783dd07ce0fa41058ebd0746061c44a8897296251ec926882f10e21fa434786890c3618541c393730f86021c25584bf085247c48f391e114ca11dca2053138b3227e44774333925a504c2ae94ab10521ef49898333031a0b9ca698a1eaa2b288c2cc5313932e52ac496818928261ef24c6c89910562254484951526261ef4065898ca62706140c68983262656fc17395b912fd54561d983b9035e25ea47cc3e907da1aa447c429fa1d2415c14f9130a98b0854bd354a187d60fb445395190e12522aa4dc5950b0616442c583e907da1aa4355895b29ca252a9d2c2152749523e2ca8029035e16649c3821d06da0f6c18f876f27f20c12a38c3e907da1aa43559832a893157c2ae8a6aa827032c52f53fb87d60fb4aed537387464dca4fdc3e907da27eca728a58a4930fa41f6980aa39b0e8c0c38105036146160c593ae88171e640e783e907da1b5420588f98d5623e24eec3e907da274ca7289dca01f0fa41f686a90d56504a806c193301129de08296ea931f29aca728a0092df073cbc094b1042224fa0e7c98f09de073c924953512dd295e0d78946931f13bc52b81ce85a34b9c2cc41cf94ee073c1688a92839f29dc0e7900f27f6265c4c783e707da60bc53e84830a8a47bc259869b244d0b460e79185201e29dc9fd8997131e0fb4c1382d128e2126c8e64a7789e2263e53793fb131e46140e783e707da29dc2a59449291e47bc259922706320c4480691cca91f4fec4c7854b289229dc8c281cf07ce126c24e920306320c4480691c0a893073c1f383ed291d4fee8c281cf07ce0fb4c0b93fb14d629bc29e9449291f490c80d9473893e47baa24c11723094fee08b81cf302e0f9c1f684f1248629f42419017096247ba807d49b201d4f7e31e96b8a30b4614a478a6ea70b126480b41cf88ce073a8ccd1990966126c8d642f18cda0bc293cc2190386133e0f8817c839f133c27781cf09e229dc924896f89fe25ba53bc4fd14ed073e26784ef2a6a073c8c2c5950b0616442c5948f09fe256a0e7cd5b0b32133c0e79185022e0c349bd84f109de54d44c789fd069a5f328c2cd5b0b3213bca9a84cf0a760f9c1f6918514161a6c53c947707520e744c78a1904324e4a8c2c4f1099d3a362168700899f13bc2678a6f14af54d49249449151d133e0e7948f09e62a3c2678a9314ae0c6418a830f2fa2356c5028599069a44841d4947294af0f9c1f6918522d226d62599148899f13cc547948f099e1a6c3d184ef0e9a1ddcbb444cf839e18cc9c442d18752295a0e7d279099e4e14a558e8d0abe26d417384ef07ce0fa4218846500e224b452f80cb039e2a4ca4e9767040e523c53e84f303122a3c9bd80e1140a1f3409487bc839f032ca5593b11d1a157c4da82e70a761e4416889970aa6523c53e84f309061c24547937b140a1ac445388ab0f9a20f40e780e085a3032c10382d1035e4f7c72c42d1840e032c9d885950b0616442c589e5294203844dd87cd25924fec16854ab87660ee40d789e4a4f33a342788a8a899f4e14267846524f1522e53e86af143d49e62ca8583004a16442c582c313760a4c92a44d18f3e1962267d3851d1a24b40d7879f0766297c9d885e30abe13bc1f583ed0426565c06586592e4e0d2c21688c11172053c43a89631b5a4fbc79b84cf09a249e43de87070a3a14e453e53b18c7a297a9c2c4f11d1947461f383e92a2946f62d182489d1b13bc9c28e8c92df13f44b74e8d94de26d4173853b0b2a160c2c8858b09fe13f44ad8a771d1a263c806947714ad40366ad8599075229e434d837106393a3627e8a770b22162c2c1859509fe256c4da82e7022e0dc418d49b5a76226d4806898f0aae29e42ca85830b22162c746900f2e5216641ce8a19291646f44ad500fa01e29da746c55714f216542c183e707da3a3453b86a10d16474424d91c69d1b16542c185910b16522c4ad8d5b1d1a1662a45c4ff14dd3a3629d8a6f1d1a2492806c9b5291e52aca459473201952ae278949d8aae265aa39d473293713c42798a8ea91f13c427a8962a91713c454954739ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x1194908451b870e146c0d781cf081615244918899119a0d6cafb451b870e17ac1ad851a8bd7146c0e7840b0a9235c228dc05b039e0e1c20585491246225c4638899119a14743cc85950b061a842cc851b2bee0d8412c451b80b6073c1c3840b0a92248c44b88c71132233428e87990b2a160c350834b04b21b449c3826d04c63bcc21590e284b30fa41f694e504e60e1c351875f0d521ce439a8a1912de0bcca01850e80b7073c1c3840b0a92248c44c88cd04e6016c4fa86ab0cae57dc4a783510bd5016e0e78387081615244918899119a22743cc864d0ac209cc02d83b70d56195cafb834b06a206bc2cc893711561c24a8993fa80b70fb41f586af039e0e1c20585491246225c463851d0f322804384972f0e72184c02d81af07520e9c4bf89a9017e609202dc5950b061a8428e83870f32102c0e785491246225c463972f0e122254438889910fa2274450864d0ac2007c1ee858b07d20fb445f825913a61914067944d27ae22ac21b84350d461aa435286a713fa197c276894b023e08443fa851b0316130426290df0b4e00f402d440b8a3a0e1c0e783ed07d609cc51486af150e14f44918899119a102c1a5888311f216542c186a107d20d5450794e514f2120c913922309b21564215850f023e595a28ec1cf070e1a2c1f683eb04e628a43578a870a7a248c44a88711132220c45088f90d0e1a343cc864d0ac20f741f4893b152e08540658dad0c7a4fbc21a851d141e53941798a7909060fe4a7f84d912e204941b194032ad21ddc8c696090ab114760e783b711f6229c53c851d0cbe5f0c4b8464d870e19343458a6892df073c3e1887b0552425a326c273070e073c1f583ed14d2285c52f878f0d5e156c2a4892314b6226444a8897113a1c2444188cd1116231cb97864d13f61aa4241895f89b2075c9d7464d8f1e073c1db86ab0da222ac3268a628caf1aac32b492987ce0fac1f691e92426129c90d49238f32159a389c193301d1c46149945c8e1f45dc8b184a722991a3e0b8831c879f0fa41f68a1929ca27d2168c7770e9d09ce1e7870f070e1c444cb898f035e00941bb8591052e166434585950b060b44350802907ce005c1f68273221a44242548fe12fee0472139c70f070e1c444cb898f035e25ec2cc868b304e1c2c2ca858305a21a841bb81cf00520f9c00b83e907da09cc3e197f7023a143c4b794e506f20c147fd918a879f1c441e798170d1e29f42a1895e8d1f0f3cc0b83870e221e3c38585950b060b443508377039e00a401285910d1615244c78923035e0c1414b9191221e0de439c892911c5195e1ab960c879f14ec2a9871312460e1c388878f076a073c1f483ed12be156c4c781af079e1a8c355868f09da274c0c6811f0262526c108856b112a1ef450480c90cad0f3e29d899b0ab61e3c38583ce9337263c0d78937286a276a4c7c70b042e600a4afc711070e1c4c491870b076a29f4502855d106b2a2ca38878f039e4ec445488cd0cbe57dc1ab89628e27248c3888387039e1c4c537947114fa281447d88812ef91c4e38883870d1616542c182d10d4216441f3858b07da1c4c41a83a1247a256c08b9350925322742b3492387d20fb4a729449070e1c443c7870b0b2a160c16886a1076a0fac345892314de51c453e977d090620f490a920d115611d452f49238e220e1c34583e907da5394193878f0e161c4c535818d106a0e84b328739042e236c0d7882f283a277241ac7110e1616542c182d10d420e1c0e787c30a1e20d4b328215124920d61bb89228e271c442ca858305a21a841bb8387206a1c4c41a8923873a045ca474835a06a1c2cb32821512511c4e38883870d16073c287895f247a1f0a388c2d115260b4438789a30e220e1c47c83b50ab61e6441a8a870a7a40d453c8713112a229c534863d152d20d6168870f3042268a389ce7b0422197c4b8471187d60fb438387132afe2a1a387c5950b060b443508377070e073c014801f004a16441f3858b07da061c387871115261e64105856b112a225c45087e9109220d449181af052e27c44c78305141e09644cd81b1020a3f524cdc3e707da0dfc1be90fb21fe129c87e498f8e1e0b444918599070e2a4c10581cf0f321c442b588951142212441a870707d60fb43898a870a72079cbda4923870e0b443878a930416073c3cc87110ad622844248922906b1e642ad88f9076a229c41a89f1035e248e1cd835b109520d63228a688e23152c549470f8346609c1d18387034616542c182d10d4200a41f3801707da1a2c387811d26a11c3e2ca858305a21a841c3870f07ce0e8c34583ed26a11c3e38583870f1e0e8c345873911c61fb408293750bd75fdc2cc42d1aece0b42293c3e707d618ccc0c4487841e5a42168c387039e0fa41f6924505a22a2c54090350a7a29cca728a09090e159c44c88cd0a4e06bc4f4864514c5149e35581cf06a24e0c36a839907361a0c4e1974b1335121e1f483ed206a29cca728a090d561c4c2ad853d079f0ed40e788a7112a159a168d245070e121c53e8a5b0ab61a3c1da81cf07d20fb431e8527114e1c3c38882d11326082c0c38ebd11420f3c0d7859913c250ac067895f258e5f0c4c743cf839e4d2a168c63d11fa1ca416881cf2cba2284424889b117a085c1ee83cf2d1219641cc85e50bd6235a293c1cf112a3af4b2e82d11325) (ReplayFast.packedGroup 6 0x1ac447d43cf88ce070a093c127039e00942869156824f049c0e78963120a25acb8f82150f3a226c45e8959066618f4a4c4387b03e00921b3c7a32d090cce0658e4885ab42b478c427391220966a0588de844b1de43a7412786b2049a0efc6b9068d07463c9856a824f0d2c02dc5991b9200961c38127004a0d740ef402587da0fac12c86af044a049c0128211070e1e642ad813d00b6073c01483e7002e0fa4139811d201e264c0e88e7b1132233436a90d30a1e53944bf8121131909ce12c805b29a60b9c38e83ed07d61abc093802504220e1c0e782732c120b5450088470a7a227473d42d584b2064c02d94d3004a049c1c3855730225c5c2cc427384221e643558121119509661128127004a08441c38799027a016c13981cf07d20fb44c182592ece155c50d853d1cf622643f088cd05aa055408290250a1e1324c0e83cf09da1aac3b787772f661b5216ac12700b60e1c1a5835d2a2908961c380250f32049c02d8273039e089475e97671132286c4418259273a0d5cbd183ce84b3049c139812102460f3a112c05b0e3a0fb41c380250f32049c09e81cf07d209641ae936d273a0e9408f87c30a1e13b43b7822484b3016c38e85990f4a077c112c387004a1e64093813d00b6073c1f483ed1d7a2264466939d28b2047c038807f0a1e13b435186d50d0657ba111c4650e99077e02d92590b310096093805b04e60e1c0e78a1f295660d4bb38a7d125a0834a0982230b321e9401281df06960d5c1ed8a0503ce56fa012c223035e09cc50f805b004a16444cb949d0a4e1c42111c92d2826049c106805b2ece29f41398a1f0e3a60d41c394ab039e1e6c1ae81df132e58245028333299d077e2ae8258824f016cbb38273070e073c012859107ce0fa41f583ed024e155c293822311ee287c50d8917129e0b5414a87990a7a085432f9213241647bc8858e7b1432180444c88950d52220c44584d903ae148c38681df097e045c8134223824e016c2ab81930446603c4b1422380b6049c2ab8527004a1644a2e8293035e0f0c38e82230e265824989422380b6049c2ab819304e614f4c0793fa824f016cbb3812703a3074429e854b132507464cb854514f9049e02d9767070e073c0938225295651c44b1892d132e29f4a0981d10312081c2ae84830446281447d81290fe1088e1b1805b044616641c383ed06b644a2112c1cf0f3239ec75e82151211088e10e836707ad049e112812709060e1c02d976714fa09cc9fd88a11092088a112c12705aa22644668225070e07443cc805b039e165401485830b22162c00b83e907da102a112c225070d0b5602d976704e6286c4a784830cbe2862093c8a11092016c1398387024e287c111894e83bf233443e8387039e0f740ef41279132233402d8387039e165401485830b22162c00b83e907da049c0e8879905aa102e4ad949b023a539420586d506965d244fc440b9296241410a81cf0d06102c1a584c10b325dfc4b544c19296007c1f3858b07da0f0c0d782571faa251a205c05b0e3a0e1c01283e707da4014192835113f206bc3d283db0e9a079cba3930885ab0e1c093822583a22284424805b044750acbd7859883a3102c4b14127912a222c44c88cd10fa220c02d9767070e073c1ee86a909aa1364094812711fe258c4cb8a7d140a3a0ca4485ff0eae1c340e881df8da2131426085c90b4200f49cc41d180b61c7400b868306c60bccb609631063a1dbc7ff874c824f0e1c3cc812704e6016cbb381cf1132220c1c386a909b223f40ef81dd09aa157c44a8871119a1ca41ee8a8114b618f49f783f9114e17fc0e885ef0da10746343868d0e29049e1c38799039e226444186a909b2075c44a888b00b61ca41f685210a4617fc3868223044a049c36581d1085210ac9128f3908ca119c01992291f66568415691ce83a3073c1f6807f085a4882093c4bf070e1a340e7889911061aa426c8127025204940e884d50992228442488cd04e600a41ee83e7002e0fb4be785c92ad20b5486989b302390b5602d872907ba0fb4287842b05aa409c766846508ce00cc3e08e2b20523d5c42695a11146029c47842d580b60fb40b8942b230216641799691141108961f683e72291088e0e783870d52226446687991106135436885c9112a222c26c81d70a461c343b085210bfe07744508849259221f41ee84c5098200f42d083f1109a228c111822505aa23ccbd781ae84b30424b0b405b80b62a4c12c83870d161e3c02d864d0ac216542c186a104e60fa41f583ed143e52aca3886af14fa150cb9785eb11b6528423a892908ca487212cc05b04e60fac1f682590a86522a12cc259070e1a2c3c7805b0c9a158413981cf07d60fb450f94ab28e21abc53e87090e72238446d88cd294257dc32289e506b606ba12cc3870d16016c32685610b2a160c350872b12de0964a558a050a3620d4287451b80b609cc2ca85830b22162c28d859907520e9c4cb89bb017e479228dc05b07da0fac1398a1f0d5e29f41c3947129561e3c3268561039e0f0c0d789e50c8a22ac44288fb0817197c537425987d20fb4a7283870d16016c2ca85830d4209cc1f58a1f14de143c3578a7d2e0215640c9821908ce1f9a02dc5950b061a841c381cf07d20fb43cc851d081615244918897118e016ca72851b0ebe096439c873506c6143c4b745eba41e)) (q (ReplayFast.packedGroup 6 0x8bc11588290736262c065950505d21f4c3f3893c90531e74117822b142a032ca8282e90fa625343f3c84525520f341a593608f87246c48a839b120d1cee39d87c3145a294c31e854927751f0eb5a839d0c7a299a39dca15142218f4b5a47378a9a51da329c6531186564238ac21727751c4e1ce89aa8e23083c1ac801e8d97165435289ad130e0e7c50846a58d4a25d41cd89aa8d4b0e641d289808cbf26b452983a1142119364d88399142918be4df8a43073228822d7c35b0bde007a2cac22f045a0e3c1c881f30ef25c2a1e6c34d0b290bae1ce970485d30d64b91427b910223aa119c1172bc5056e119815b134a09e6114822d048e11a487b4247845208b49ed423382b6269411989d707320e9c4ea859913dd08d603e8156835b184cb1d415b848e056c0d6974b12f106b60ad859913aa091c11989d713ce1e7c11782290412061c1cd8323063a04141a583cd108e1fb40d680a12cc5056e4f7823512f209e411989d70412056c424827a84f3091c117822904f109ee2d789e2846b091c1178229046a09e61a5831c846b27bc11a89d50e1608cc4eb839d048e279c3cf822f045209e41918117128a083c46a8841118e1cec2a489e2848f08cc4eb824713de09ec1d4839d12f208d44ea427b93ce091c4f786830466275c3cf827b12f208d44ea82790e161cdc472884905d22354109890c85d308cc4eb822f045208ac1a5831b022e2514bb8834f1426274213dc24713de1a0c11989d705d6277c174827a85d708cc4eb89e7048e27bc341879f00522754385864d0e720ba647288491cb109ee2a39266846b08bc1169032846708cc4d2823513de091e114822d0c660aea11ac6cb0466269411a897913ce1e4432f862f13aa1c2c13c873711c25fdc4a2890d041a091c38989d104525ca44f581550a06278a13cc229045a184c05f82c0848f1c4c4e897f706a6251211ac62f13aa1c2c11989a50d9608a411682bb121a184c4f18e1713cd08cebfb89450e262744365862f13aa23d41a9871106de1b2c35286cb045a43ac119823511ea18bc4ea86cb0e26274413d82790e2a1cd417582e9048d1cd611791128e2b1b2c11590ae8e2308bc114822b045a41b48bf91010e22430a389c361045e08ac1a183410ede5dea388c27b04f20bac17482350466091a365c6cb06da25141b789eb0c5e2754117801d045a0054486808513ce5e4c03e85ef1dee0de478846cb8c5e27541178229063a0c6c35389ef074625e4b9497708d4f288ca1597648cbf08bc1148683063a0d2c32f8683045e08a4191836f06da0d8408289d1128a04844f5862f13aa00741168015121a021403e81510fbe20a4adc83791de90546106807d02a1197e32f8945003a005448680851fb11a964f5822913ce5e4c2f7907e8cbf197ca1589ee8cbf1a0c11782290cbe0dbc18e465f8d1627aa326c54d13c518be117822d0bd70e3c0f3982b072116be105854d114250b2014c19f00511666117822d26cd16564f993e312f916462f7851a8b171e848d845838eee1dbcbe283928a4f005c31740b18f3202c20aac6ab02421f8441588cd02aa56e436a810529f914862ea93228a3b0e4c1c7860d1b8d146e10b863d003d134e132826b2095130636f86eb0f15102e831849f20c10fb62d785a120cd0fae7f797c11fe10fa63bf87710df50f9e35a85e0870f434c9378a0b135d04563ca81150795073e259849d23dd06be25784ad093247d2093c5450a9e152c685407fadc64e0202dc20b0412081c57d4029845e08b43938396804b051c0a58f06803f1e7c9e64017803e005c28d8598803f24b400b8599039e016c3e180250a1a258c1079835003e049cb4888430fc201f40ac4017839e016c3e180250a1a049c014801700fe258c1b79729132e0474996892d021201f4763407f878606bc0e7805b0f860094286801f00fe251cb94893f2996241203fc025039e016c3e1850d024e00a41f3801707da0dbcb94811d200a073c02d87c3004a1bb41e181af270e08442868387003e049c99683eb2b1e147444c807d098220ac492961d121d016e1f481af270e134c03f805b05324e24214904280b70fa40d793870b32102c02d83870a39134e1f4859906de00921f4c51b00b7102c00f8127004a14841f4836f06ca1664502820f2e42016a1f4c521004a0e1c537855f003e4ec4a55840b0532049c0e785830b220f9c1f483ed0a4e1a6c31a8a930f22186c8d591a3233e134c25494a10fbe055a293c521004a102c09e801f024e073c01483e7002e0fb48028ed5023a5ca42cc879f28f11486205807d1259102e2908963081601fa290c07f004a1434482801f039e0854a628a57003e049c0e78d712efe14ec480407f804a073c03f812722560dc4996451d803e049c01281cf0f3a5704a0a811f024627f41b481de898b4ffc0f988ec80b7049c0e79460803f24d400f805b0b16095c262932d004a143421681cf10f65b4a262c51d004a073c03f850d070e13140938a73151625ac3588129278a53840d787df13d220a4b8a451d80b62822262c025039e01c403f850d0989146e09381cf288913164b5807d126913064a5807d1225016e012836500b50fae01286b90b164e1cb0a830f1dad016e545805b07d625ac1078127039e1e8449a9619255a0f42205c50d00490fae012836b024e073c286912a87bb) (q (ReplayFast.packedGroup 6 0x8b4850837921550cce00381ad0a4a272c4d5890b07961e5410997051bb20cca292c1ad2cc611c405f8e2e88e308a411590af20b25b2c12e842d1dfd11666008a3b0422254a1e5c71313590cce423883f02520ee4117822b045a42bc875911304820b241638381134e54640f282498d46589a003c129045e08b40148391071e11f43838185032609245068a85133e090400383330a4a150454843338252223c40c93b514cd001e124847d141a0ddc0948241035a294c1178229045608b4bc28007215d0926117822d071e064c23e8377035a04a4114822b06660f2c1208249130e11642389785000f40fc85090ab25e218040458575101649dc7e987b70ff60c5c00390be88e304a4120822b08e2114401483770b2e08bc0138229045608b486e9049214a43042d485fd000a125486c447188ba42d222cc22f045a0e3c0c982492cc225d2003c007113d092609481ad045e08b41c78193066611f41e58241005208a41d489ad146a151c12482b90456116423890ba88b30ddc114822b045a413c85490e508b6437497892770ff611b46a590d4849306b41d489ad045a08a4a9540058cda001412443cb93ee0ea44be4333835a04a4199824107950cce117822d071e064c1c8870708fa00a411489f7134e27fc4be82090a8e35741999420879706b41bb8029045e08b41c781930456428c0c2812908b2261c4c88795069a0f2c423883f107a4b249da859311d24faa2c9c53f132911661158229208a08b485183770b2643442ca90cf08b211ac86690cb25e24b7c6a54595805215342a38a7a8b2708ac11481ad06ee00a4117822d07221c1c1c7819321464114a9589ad136e25d41a685470412357408a941f006e16b4b9d92fa88fb08bc115822d07220e3c3bb95bc835b06b4114822b06565e4cb4f43cd8436517a1c2c61305810cce30980a1058106b600e8015035a0212172c981014e24520d6cd5b0709056e00e8229045600549c79059215e021412e8efe825304a40ad81ad101e28ea0d6c2e502b604a452e8229045a06b433e892b0c6e2a24109940124a65ae20d6c2e5025229744dc892b04262a2431e94012d7202840d642e58252056c2ca8a1d109628ec1cc839d073626e454882e5132904a60948593079a11f419985e32cfe04a448d8a2d13b2290a199c22904565a7c0948593079a11f4114822b00e210ac87093c1123628b410a83330f3a290a23ec01d045208ac00a847d010a10ac216837321c2431223ec87708523c1c11490630456097485c43cd82b6203c1e6432bae520caa1e6c15b0b2a164c094847d0f4259744508849045e08a411592a911260d2c1ac8a13140e252418d8117079911f60ad85950252156c48d8a2d1422085406583b514861e74b8f863d112a226ca0c88710fa622f4527847c8b2704a44258593123628b452587992baa226c45e93bd1485164ebc98129045208ac10b87a10ade228442492a9069643842158ed68a2b085403e8332870b08bc114836d28565e82195c22f04520dbc6ad9765063504a64258129070a0cac2c9815b0b2a18bc5108515073626622c9c32b12ce0e143d0832b1262298406582e88b0b165c11785850b2608ac2c695cf0c9a0d8c1b2896c8c9b08bc11595cf0b2e16142c9858d26c2284c4b6438594860cae094832b117e007400a808502b61654114822b042e0e14326863d0cfa5a7c3bf85e3297a007c1ac834d12910e160ad82170b2a08bc114822b045a0e143eb80bf05ca0b0430984650e76492c9238359069a50c44a443858b2a1f0c48a82e5073a24e2195c15b02521654195891b0f8624541cc851512150cae0ad812909de08ac116832b070a232c44085e3085a1b2cacb821905ba0d2c9d6438582b616543f3838491971e74114822b28724e8c414488182b616543f3c5150faf38bc3f38633014258ea28ac229045a02fc16084652e050cae46a832b081210543eb432b919613f452541298ab608ac1958881042a212c51680cb14861e7431e88bf11aa21dc038841524fe4cac52587cd0fa65ba44618871113627dc51993ef27420edc09486b1086614ec3de88a70a2a0614383853714692356bc984131197230c2788a32918704c4ba04877845208acb4f47d7945a18f43ce80cb042a13bc114822b08620fdc6d692bf1c1e21dc43887d7117203849f48265095a411a45fc4ff12a5221611690f691030cac48d884b82b6203e115822d0cfa0b743b8946888fb03841178229045608b431e8dad2a1a4fbc9f4865907c2178c2ce85e704ca40f4820880f0cce19ac453432b8f42085c0ad822b045a19f416e877f0c6e1de406181f303f252f43ad8847108a1f5445e832b01c201c423e8a61140e0d34425447d845208ac32c85e32d3d0cae0ad867d0efe52f4116822b05ba07cc06187790c6e2484498832b12210e5e15d84692cc50cae117822d072e245410b847d12720cac4838881110a242c30d96b8910b02fcb1d48818c26119422792650a6e249a23ed4770eb6211c43a847d086614f4aee8926870b1654326432b8e16085c1db855b030e39142a6889527a220bc3de832b07090b96115822d0aae574c05f82e490971e841d9884b27a24f04423853b09de21d423f847d07ee10cc275853714e229fc35881290a290cbe1c1832d065e4d6243dc4fd2b8d20d635183489053032c8d847e78f3a) (ReplayFast.packedGroup 6 0x337a488c89b0fa62352487c1f70a7607bc0e480bf1222244c4878463094238ca489c5650ac630d42418c3a921f242c488890f0a7607bc0fb81c7074e0e842a1877b0ee607dc2b18cd9196e4e3418483929223242c29d81ef03ee071cac681c9017e38dc488846308a211a47288da10e66311415484b92b7524463b985631876342c1d3873119b23a4418b938c921f15942b18d050906342a486c5491621242e29d81ef03ee07243bd877308d21d42484c1232a21241e27e8ebc879336e41e449059a6e38fc12f8d8c92035614592839d164d23fe35895cc8b070d842c1962f068a1db4bbd48fd8c4e18b438348fb8022006404c808502e65b6247cc04128f923de34e869508f923d627e84ff16ad23cea5b8e2291e3140427f8cf691d318046d58d3c91cb045c0bf48e1814e531a46dd02d2486406a46ac21501bd232e3ce8658917f1fa4b9848a98a9251da44fc12b02f5224e2d88634911f2cfc5a084f5186922160358de2910317cc2f8847c90ef067c393960690b3067c393950f09260e4a425c7190389008eb0482f30a4a008a41ac2192682070a198c82b066115560ca8555301d18a631482892aea11f240ac0b901661342407c215274d1fbe75483fe8fcf16342ea85d300de00aa3ebc71b0e991a4e384853f114e22540e845db8baa08ac2d986e925025ccc306847c8baf175c2ed427b84f60f7200bc0170d251f0e00b96dc8c53005c314475b802e52b2071c01701c51c7e00b871e833b005c0ce473b802e5e2a39ac0172e191c6600b94628e27005cb8e4707802e596a365c0172e591a9e00b94048d4b005c859465f802e586a32dc0171be1193600b92da8c5f005ca79410f802e043a2cdc0172535165e00b92fc8b2b005c9b74593802e4a5a2c8c017255d15d600b92dc8a57005c38c4525802e497a095c0170255134600b92608057005c015447d802e166a238d0f504be428222cc815256510f62f797188797039c3319568879334dc6d182631b15092627f824885d71e54175439786b616420e7c4af039d0e0e31f84d08703085cbbf437f80e2376a0d6c59703590cce1b2980c865f1e84b2e432d8cf614aa195ca8d1b0d0c0638d95dc85cb00dcac142cb842e5e1a164c2132d2109e63d096bc81a3005c162812901a109de1d187ee84eb082c9b540db842a036a124c2052be9091e1a58a74845f0f0cb2241e5840a196a0d6c6bd060100a6102931680471ddc1a4401585aa40fc82b82611db1001e011800725ce08a41168397002a1cd40d6802902520ee4117822b045a242c4df89ad019218fc109879f27c243ac8578dd9107e0e041c187bd065e229c08f8835134d06b60148015025208b4a284029802a08bc116800726ce04a41148915066626ac51081ad142211c487b824721d6084c309846f08ba09dc13a93df226a10f489b40279ee20a6c7b040158046001c9738014803b573c28740158052009c00e822904560054a19969f02ee02120aac50328b60d5c0aa8898805307940148007004e08bc116936702520074114822b002a092450883cb048250ccb4f908d13ed0926003822f045a4d9c114822b04f209242c296d284f308bc116800726ce04a413c8a1d122a03249654279825209041e54249825208a41158a0313e624441e580c904c64e8c2c541e5800e009c117822d26ce04a4114822b14420f2c12096d30b0a281a014c007004e08bc116936703ca00a4510822f045a44741bc90f483cb009c011822f045a001c9b38229022e0c6c1b1911d21ea0de40f24029804e00a20adc6b71ac500a60038459045e08b49b3911d21ea45b41bc8585142227cc4a6834f0051009e011822f000e04a42cb8027003a08a400a85e32f261e8c34d8fd706460c7408b834b06ca1be424a808508b2056c12480291476246c42c89f684935aac5444029805204a20f2c129143a2454510885913e5056e1178229045a3c1c83190f1223245848b880310b5a5ab2014c63f003d008e01180070c665a2c011c029045e08b40039367025208ac01189ab12ea26e40c3820b04921cd4857838305920b1c13c89a703ca26b43d2815a84f3090409442498ab625d4105822f045a001c9b389ab030e04a41dc82290d4a0de41bf89ad28560cac4a089c50f32140c124834b06c2269c35581552abe0b2c4544249800e08bc11486a7063507962ad8129077208bc11587a10eb6211c41f81e50492229a011c0290452008c00a827905360a840608f608053001c011801500520b943d2938f066603044ba8027045a00548758f71034a04747ed42e5805208bc116800726ce0ccc4d686a521d500a60148299045e08b400393670046005406082e51ee100a614c822d025208a4011801501823d7c0148995120e266431f879d28ca4ba2014c39f048d001e0148469000e08a444240298052091c00340298052001c14c81ad045e08b41d383ab0cbe40cc4c340299272001c09481ad14a608b401496e7144d00a60d68a53042604a4064800705320ee41178023045608b400a8029071e11f40c98a85030a2834060899f0aba0e940538f6d1f160ca4196946d079111c61149058866708a41168396800f06b4094822f003a08a41168015000e0ccc5088471079609044fb857506f2414412e825b0a4a3bd22bac22f003a08a4116801520aa096c8838525a11a5d421e5c22f0456)))) (q (q (ReplayFast.packedGroup 6 0x11f2490cb0b124127b638f89eb833a14da4f4c6ab16c1279e14a858f06092796316857493c7182423e4103820603424f0c0991b2d277ebf4857f259927761ab8b7893b70eac5bf49d983d607e44b5817893af001c29589a893ab191c2cb961f0529274e5f0839f1955274610c81c28dfb1c1c37e49cb82c205ac10049c587a60f540f594469387104c03749bf93521ddc1b349bb8e3a26a24dcc0910a3a0a3a4dbc3e107c647224d9c5bd2b69250e2ee89429363143438049afaa7654fc18f45758aea18d24d6c14f028e40c24d5cf132002464a4d4c69b134f1e8c3a649a584ae1c6429282009347006c39a499f83e607ac0e3499d8eee1db437e499b837e06e410040698122524404887c7037601a42cd45758e0e15d20b1c17302c6245a4ccc81111f7025447d49978e32080226bc72d0e66450a26ac899112a220c44584d509ae1d7c0eb8522932b04ac94a4993a0d649448be4991833a14d24c7c09f0055263638f853083a754e4ae181d29317332c1a78c90930f4f941824983a2e212ac8b049818efa14da4bfd4ed226125f626884e6812f026c04b890a92f7316c66396c7190d25e601d9562900f17f440349758e3e14da4b8c5fd1a6925be18382c28337066c0cb802a92db516c956971692d7044408c80d092cf0d8cb2b458385e6160a22ec54f08b9258e1ad951a92b701a4032820092b3117c8e24953808a5f524a7c1b50401253635b850b0dfd252e4a5894d205612e480b494d8942128c810494bad2640da4a4c71d0e9d251e04c82008daf17bc1af86d6928b1c2c1d19780928341ac49fd17b04d63c3a49ec6b70a0e1c0a49dc415085613aa442c8851276053c0a48fc492773b6c0a58ec0910b5a5c77040e581ca221249cc0e528f923e607288f88bb703942ed45d781ca175a47dc0e511f5130607284c08c0b0394302493781ca5ffa49ac0e5300d1d0607287408c4b0394312493181ca59ca494c0e52ed9249e0729680922f0394b1b467781ca19da489c0e52e65243e072973c92170394945484f81ca386a33cc0e50cf1209607294d68b3703942cd40fb81ca03ea2cac0e50b291f1e07292928f17039498f478181ca3aaa3bdc0e525b115d607285748ee7039494040f181ca03c22b2c0e50f15080607282008ac73744b51445d8f1e578222ac5012ab507de1ad84fd1ae107be5bc84f116e905ee072822b0e7a1d0c313931f08f903960fb817b01ca07bc216845d1d0a12a422a8dff0f8e119c6ab445d83ee07bc0bd958b2b1a3a6c25f8d78844701849f941fd87524f420fbc0e508aa37fc233842d02f60fbc48b849b109e562c22e417b924e05ec72a81ef885603920bdc91708aa37fc493817b08ce353a0bdc17b0f8e10b4072417b924e05ec4278e5482f7249c072817b2dca209471082631c0905ee21780e59a4205ec13380e508aa37fc0fb8d9d03de24a424d845f1b2507be07281f71b3a05ec1a581fd03de0604487849f1b3507de0fb80e51a3a09b40bdc0e51b1205ec6908429121505ee6fc8d211baa1e0411180e508aa37fc3bd81fd0ee615940f785631a0605ec08b83170ab236a4135825d0e9a18b47028f211b79088e3418dd508aa37fc3bd87730ac6244c498811704461562498cdd50f02159468149138f0215940fe81ef122524b62c085f4922705ec6814781922603943c08da92b160c5c6cd849f1ad11e063b98781125a0c5c37d841f122d24b66b4884f083e242a489c7730f021a0c37d841f122524a66cd958d1ac1245e42789131cca360c24d958d1d21244e42784b3093a35b4ac68e50921f1dcc2b287812b16243a485c26b1c0907de2148e0481cb24a40fe81ef03ee03940bc8565121503960fb80e5125207f42b281ef122e0604489491788aa37fc3bd8e3d009e1dcc2b19325022e15643a6863325a907de072878112521dcc37e84290dfd03960fb80e51c0a562c4948319122e35e47428927095239520fbc5c108aa37fc49481fd0aca07bc0fb856309de060468183190d3615640e180bf259924ae1ad8bd481cb039413285e31a9224ac22a8dff08be34a2495c0e52b1609942548d2e925324a422a84651bfd24a618a892b03de0c4c0fb81c3125124ae22a84671bfd24a622a8dff0ef61dcc2b18db2924f115422f8dfe924b1cbcad0492380420a52490caad155213dc55844978e0a095a002c3790009112624b84489217143c48945138c4e1a5c23e44558ef624943b9853b08aa1d4222ec7c71aa51156491958b08aa248449289232b16115471b8633121614ec3b981ef03ee12ec2568d751d0a37041ed98150ac62f4429e854b2d4a2eac1cc8bce88ab118425284a108aa249431989231216158c7198e4d1ada144c18c8d9308ba11a46a7445d854e06ac5d54455924a18cc491890b0ef607dcacf845d08aa0e546e28e331ada353c18882a103565ac470a49238ee61dec29d892512461d2a492c90b0ac6049c492853d0a862fea492c563024e2fd42a48bf09247249c491958d124a12f46b449259b0612ec492492789461284492c4611cc9248e74884b912431184728491b819618f430d9348922f07f40f786ed264a10bc0bc4915810200aa489cd031bf1243e37f8d02921b152429e8c3e921707dc29d81ef0392242c4878cff0142158c2a4853d09e233cc48682150196244c488856e92271e643d08d0f2e52) (q (ReplayFast.packedGroup 6 0x3b1e20a85e09d83001c4f794671d6702140238e368b0b20341ba85850c6218ac1ba8d03027627bc49d480d86ea0efc536880d1d66389c34b817b2da53ace4068eb29d77418c7c082a722753ace5368eb320c63e048b8913b21e2009c01b82e51c6e200423587c91b0245aa406c3750b0a0efc75d8627145218b46e5880d0e861cf434b85651a06503c711480d94da0dd47598eed004e2034a174ebb94da0dd41df87a91d7616e431a95b50c0a009c361942e9d7729b475980270db53ace7268a6d06ea0efc4cc8d9705e60c8c0218dcb010a1dfca604e158f2a20a26e5d35b1b95232682d9115237a4522300c8c924da551a1e5d15b2172452c878916d22e23fbc88c913b07c61804bcd85cb07950a7614e914f04be42c214ec29d2a95372e7268043010a1a9c184946692bb07a40e140699b9601a20bdc62d02f5242627c890891d30a84474473b800e1cea3adc20f12b9149e2cc85268cfb19f43ad4591800e1642702ce151ba51c863908e049bff37fc6e94ead8562588a52bc79714ad3aae105931c93bf0ac44ef49b3856626ca4b3c12f12cd25263d28948920f1e644834ea9800e00aa3c5c23f0f153a6e2af949e8ca340bcb8945798f2e1942245c57909152576279895c832f065cb9547158c7a1c52748c79727792036b168e22854b0a94406462fac0a18ba742cfe5224612fc89944718db638da14ed6d1053a11c20dcc1bf037223e21e5c379079539ee003837513de0dd47268007008a4cfc5e58bd69ccb0bdc18d4e5586be2bfa728d28d049a57b2726c011267138ce6ae8e3694f729ec89d4da19b4230aa146ce332bd20a3206ac0d50401392682d915105563df271fcfc31fea0aac7a74e37a0c6552c8a549f19c6e27c481d4e3d84324d5c4ca4e37a3ee47f425e90189c670d8c317425ba162096c82d4e2f868a58142924a6f94de08ac1a04a07894a281c8fa4e2186b60d645ab4a9995320d641af8ce29c374c5429c46a7ac0a1a9a4eec6bb09c9106620c89dc9c2f2e641a78c9e81fb03f41004dc786b224046e34e159a6e098468f4e0585f60e426ffcd3704b6361a6fccbe306aa2efa6f8d0af04c644fa646cc8d16fd371e1ac8dc716e1378e17c838e9bb719dc4c64dd981320a5a6eacc5f0482322a502d337140a4dc44a54dd181f624da6e3c39b1505371646181310a16106c0c04dc19682310c1ae8c268d7f1afc2b24b3996722cea6dec2d520ad362e6c58c269b73431c76c4a478e0e291c39e85649b673f0c12f8fd29aeb35d459d4dab8e3a365a59bc359069a2cda6d4c20907a1368e1d18c169b432ec41d48c4a983f0e6c60f4d9d8e3615926cdc3592889364ea228c429b1b1de43a84b39968e0e7459c4d8babae31126c4c39d1831360e089811b005535e609194069aeb2d1c1d48b1e9adb4b249da4d699ad235b483f82671e4535b6134826d1db935a68ca906d04d63c4a6b0c3751c4650ba6aecd5d188613cc61a4d5d89fa13c461c4d23823204440154d1b9a6e348c130825b1a35355e8268c2b069a304a691cd371a4609746c54d53a0ea46bc1358f149a9f353c61583591689353e1ad835f16753526a878493146534be11f82530f1734dc3c548f391e6573a61dc543187526060fa89809a5307c404f85249a430c8c68ec493070d342e2dc86a0991b0d4c6464cff9e2e46cc135907699e709049da4cb785e62832657c56329e9326648986a0987f32641a68cd49803440c7c8829d20dd060e0c18f0097eb14f45fa406b80d604c42034b0b96163be25ebc347060e0d225e7c00f003251d411e4bcb8a4a04ac1ba4b759c46340a59fcf7305463e3a588c57d0b121a82585c29b1e492a161af835917c503c6095802b01e205f2540ca81150a2f2c1d08be4955318342b24a99ad922de254bd12120ae0aa48984a958d8604ec1a383072b9d2a4e8688f2504ca4772548ca91055a0a848824a91a32e0a948804a8fa12a09b47704a8d9ef244c4156912095174904b3b93009513416489f826b1dfd2a1e8a784bf1fe52a161cc83a717ad2a0e4808b3295030e941d5839f195d29fe6df82a31c0d29f67c282ad22f129ee8b782a920c529e66df829b1b0d009e9ed8027054e0a848284a75a2423de4153905691cf239c82c8f7b05564502539c5a10b3a4542538c5a91dc929be4f7834494d727bca0149fd8242550ca7849f593fa27d2534c42902fd299e308847c94cb07b40fd817894c71c94390888094c3213c95b4a5f96a631ac6384a5b8b6e4b3252cc7970db1295e3cc878f1a25294e08c865e949f1dfc3b886fe9497174cb9c4a358eee28d2523c7070df5290e2a6965e9477181431a4a358c2227ba519c72729a928b63d3893c945318b431389ee944f19dc9874a218f4e243a50fc95b04a128764f7856494370f0416f875500ca282a4d1c0191345286604894be942f1424bbc4a1591ee0fa2508c6b906ca0d9a507c7a3121d28361b1940294171e2c12b4a09897612fc84d4a078976252a502c94b097e4cda4d1c00f13451afea2786bf08f907be0f784ff09ea3342501c54319b1277664389dd19c528061088aa493ff4c1423949ad935a3b4c0a58f4093fb3d4c756814b1d750a36146847c93f712a425f8fb493f303ec98749f79eaa3d742538f5693eb3d4c75949f3883a11ca0e2c219038927c625a84b70962480a4f7c6c10d7a) (ReplayFast.packedGroup 6 0x77c0228e4d0452105437080551a061d643b783d48bef098c2fb46b5950e45ea2fbd0b11fa612fc85f41df808e1b847b1894328664d6c76a82690d6901560ef80470dc210b43bf957700aa17dc4cc4055808a10540388085267e015402f8bd711b220a22fbcb751ec5077e20a842d0dc239344068e3f008a4cfc042873500be17dc38086952e26077c9878319052e2d848a58df31fdd17de022808500be015499f8e4d000e105421686e1008e01c45e78299047620a446c8e2306823acc18785f71a0624948b74829a2623de48959123225e449401c85a707e2172442687ad10b6100426489212a3e193c2f7882916fa13e46714bcf8dc2011c4a98bcf13e22a2c6a74e3f882a10b437080471ec626645ba87010d2a38fc02382c29c7f26644a18f63101a38fc987888f286609a48308e4926b612a47e14e3f9332393400386b70eb2010c71f87811dab09a482d4e3f9c9212d471f4b75882a2dd446c4ec191ee293a523c30d148e0afa5b0c1ef2dc20d641a684f116c12cde59b8c0b06a62cea680cd012d8a2e52680c4f51a011b8621586e09d1b450c25b8fe68dc31b841898e25884229b618a8f748dc3011c1618421085a29b4023842b082a1b844a983132d4e0fa40228e4d101a021439a805f179e5c4c545888e8dc310542158a6d008e239c4cc8ee51c4a0dbc370869b0d2a0c2c18b888f2e2604d40f881e92ee6070c5e884ff1671389602388e7133229b47ba8043010a017cb89888e9b571ddc3b686fa948f291caaa4a6d884229b26c0ce4d010a01747144a6d808e29b41618315062624b2492d13b1f02452c8b88039124929b62158a6d008e239c71b804711ce1b6a536c31312a63dd2523d7730c1d2856834954b22a1282689d82ad1f012666a748e369287493c76a492d88563dd2464c58912591f0e2509222808f10ac023429d9fa642c425490b6852f448c7f284a92251011e230804714121a54003829d1286011c5048695000e0a5c14e9577142a1f0c99f89988f87285402382972aee282434a880d000e0a7414c8e651daa23243e183e726b65474bc8930f146309a420548c9853a0a5c02395770d2a0f0446483e7049a28c250ac04714121a540038297053a018cbf787c30bbe50ca504c047052e3a32474d71111d2452c25c916a93e34f2489949e593e2552c7e68a091fa1277689a9143097e3f9a4d7c7a3148d268e11681012a760a1c0154297853a0a64230842b052e0c5418b8e3708ca1e047f484b122990a5e2158461052e0c4c7ba48c9800e1f0a14bc42d0856011c1f4841508c22034726829d05323b5471b82b90c12268c0218309010a1cd402f82972e260ddcbb984911192552c259906a934710ac2308f7493330f9c3e149438be21f0a474c4b3095e4532205c40b1f851e06aa586b5896a3f0a2ddd7c107d612dc8bb447183da070a14ec42d08c229b4023842b082a0a7438098010d3656d4b7b8ec128664c8c7118027111d0a76023842b08c229b400385bb0d361e8c6b183e908e21e0c35a829d0c12279214ec465053916ee4068007008e0d94215846114da5bdc2329323053a1824a99899911ee285433e80431ee90a7614e8f6120a2416c832803907da0fc442b8d812d9516162c0863488e30d9403089430f024c8c6b1857d2ddd1096770914e881f47dcaa59092808f161402383d303d2079c1ea876d0ede4c0cba48e4d081e01142de933f2fde26cc3538063072a4ca44d784ed0a1e340c8b0913b1fde3e048788465089e00d48b588e922b5091e123968d225e1b24899440f8b0a011c981974926520c94bf6831a808f011c53697ef00be01147ff830706260c5499f880d1c9a001c216842b08c2113c20783cb9a060f2a207ce2526aa1f0a023c0470b7618cc31882991c9a2034003842b082a38dc2078043010a017c2128e251a0510963e197391a05103e14c8e371eea340c350953f13b9011e2dd85851c9a11c4304880d000e103c023842508d6021402f8dab06124ca49c898130ee2268a6d5cf170f863c5471283231a0655946d54f178b125ce4681930f1b553c5631887c32bda3894788cd031b573fbc8b584a522c120462cb82e28b771614726847106c2203400388111b2e3c442dd862d0f4a36acb0997fb05f6165a2ddd5b50b7616e4789c4652d993c4602183090e6a1dc43bc92fe9df300e47b04471857210ac230802708e136ae3d28e4d0f0236ac3d2880d07764d6ca8e96db0f025094498873d06453bdea60864c9de717bc8974eeda40e12f48ff42778a9e09da464cf7d20b600dc4644ee5a0b2552c89a4d818f963602770d0b104be416a76ec4932615268e4d193769dab453caa590668b0b10ac21685849d83469c71b4dcb849a11f22d0cd4f1cc916162308e4d000e16146e580451ffe29b42de933f0c56119475988d91ef2448c897912121d244b42d0803907e2520c6c04eb393de1a9a6e5c5851b96236453a8e65a246552c82b4a31901a4d6ca8e932306360c942be85870b120c140bd8a310c69372ea1983bf1c9a001c9ad8eed1cca0c6c2dc817b05e60cfc3d4860508fa18d412693768b0b10b42c2480d80264c9a2c2c375101a001c2c28dcb0b720c5418582b90c1227bca3382991d6539ee8ea9011097a474a6e5c007101a18ac1ba863113de161414c8e4d1cf6372c7608eed05e60bdc9bb847d0c92))) (q (ReplayFast.packedGroup 6 0x4d7c2e885d3089e340c9aa813503e20c02203c73d0e861afc6814321864a11bc0288d031dde492c9aa414d829a1c0434d832117322e5430d8695080e103402997d506320c3c007801323e6559424a928d2ee64b4c5b683a1152510360a68cae880f11842034321829a1c0434d8321081a3d4c30d86b70e061e9c6708359195e0c6497c491b863232ba487c2691da110360a68701081a101c6578319090d101e21887010d36600431a95b52dee11942348caf2d9e0c3c0079269080e24f494687a725a65afc6f8898917a1121e4d69008881b05347884321829a1c0434d8d1309ea341449e87a719ca0d64243884710ea33e4788843107ee36b458b414d921e0534190896117322e5430d840d083e2dd2206cb950c36103408d92d51e1a099c834490f92c238142d896ef2c161dcc449c41f0ca71194474440d965a1e4455680a7040e246c5c0432192c205345cc8b950c3638148988b99172a186c2f185b12dde161444995b52c161dcc19086b70c0a2e043d3863d16f20e9c32943218b622e24206890f200a34749878f3f0641243e029846f08d60c847cb84932d65103698a9199081a11ac79c8f18829b258470285f30be228dc1ac814d029e052c1a98c95121e2884762831906224a346598c9f1a42326a510c6b7147e293c37f8a210f4e3384643861b251a0bcc65483a11e49243e1a9814f06b23d4c0f789ad2e5258ac48783191dce3c6c58596990bb5243e51f8a4f121d3256b7785851126582c3b98a21121e1adc37f87a7190e4a3417a82f325120b9c65495ff092a398c5ef490f83de1e9c4878c94946f4be47918a3706322a5a7a9cd010c3613d46824f23883e27c2600d1b70966467a51bc5f312c23814b77960b0ee630024b0ca370eee26a479189611e8328dc359862711013cfe009823c98034be479188930be656d42c2841f233203dc9978e632c9257c40278f970966300279cc4af23513c8e51b86b70d723c8c1a98c9589ea3252791ca370eee26a451b86b70d661ddc97c869b262a466434d846b150d3c668d284cb235928866728a21193d3c5e9a183249e2b013c11e4f1180a632ba77cc2671e7d2f4e5e9935e9c6736b406594369b7b3c1c13390629b0319d42cb4d218c363c6a659d25b2a025c4a5fac04f25f12f5e944925b09ca139c2ee950097a717546de4139af220944a5b825302725ce2536c63f2d1128d630d9130943b2d9430d8b6892f332fc4bc85ef037d2856b4883d12c8e3442502c1270a922fd20dfc1bf195a0e8c67548dba486236c258938491b7490ca3988da881f103c7e5954b17a516162c7858493a733a429f8cda92f332fc2f78bd492bb4d3cb4e4939808606f40db8938920b141c711482589fe2dca406cc8719b2334413d8ca88f8f141cb8946fb8b6217c42ba45c5875232ca1e5c63f0c7a2ed20dcc1b91f5606a47aa41bf97aa2f8a0dcc1ab034a406a02fc7430e7a287202ec1f112b9011e0ce8538804710b4215802300be55dc023804100ba02fc4bc808500c60f9c97b8701000e11a422894331d5a184447b405f80ba011c020880d017e047402384670842008c4bc8a6d008e0104042806300be5c4c40683cb084a3dd434a930f24850176215802312f21bec0238e4d297e06e40dd805d00a629b202ec0231c9a011ca5f8041037206fc0dd81e7010a01744bc806300be5c4c003846308d217144e98d812bf6204428e830b1a4106e64bc802303721bee3808953286506e60238041010a017c02e8e4d297e20944bc8e2900c6008cb8981b90f061dd46fa86fb111e0c5453c89048373011c020808500be017472694bf104a25e4714806300465c4c3e381b908c611a453689d3a1ee223c1e54979808e010499e40238842008a07ec77f146903e607c80fc927744748ae90f505e24592248d65113a65aba011c04700460eec50284908f030d4c65144918046011c020808500be20343c083d307aa079c3b7876d0856119c228893b0a6e124478847818f020c544964781808e2f5c14c842b08ce11a42288ee51c6e28543c0905b1fd2451c4bc914c97af008c0238041010a0174030805f1c9a52fc9c8821b0ede20946c0842b08d224ec87b8e328047008c0238bd7140a35861df956097af008c0238375077e28169948041036a06ec49c4023804610ac5028a0791b23b52502c023008e0104042806100be0d04502830f125928160238041010a0184a194023808e0104042837500be01840038023140a2f5c9a1823b05621dfc2288a34940b008c14c842b008e0104042806306ea388c6818e3687973fbc8a584bb22d5008e21580470082021403183751c4601847268007297e008c23484511b02281418a83070795281687b8d611c6d252e502894b097a281a776c5b90c0a1cf431a4ee19fd212847f64bcfa03a2f3c7764ed5a256448c71fc4b51fc936763d28d9c9be757f44894dcda56e1e9439e884e82af055c108939a9b97165c95c4a0b921e282a0a8c7e102a12f3e80e8dcd097648da37ec7a30df92dd68a884b51fe92a1e3d1874e943b0efc50e498f8e32263a4ccc359069a2da24a1c1351a0524967db81a5205917de2fb86b490b70a146e548298c1a130239ac6b90c5d1b8601f8ef883bf1b049fb4047885610840234055aa165e62023c42d0dc201546e481df0dc2011c4cc916d22564cfc13190b883bf) (q (ReplayFast.packedGroup 6 0x42e216ac9ef068d086e7c0916f055a44ea0a6cd53151e09a477c41358baa5f4a008c4870022053410d82d51a0653bc09a80530a260c3cbeb88d111b25d2471382f685ab0534008813500a65f54187800f07ae284cbeb82d487af053409a97d5001e144c0298011090e4b4c1eb898908ca1efa1ebc48700224bdc09a8053029a5f5400792d3061e144c34d83d70d6e1c0c3d3877313661efe6f88a7d04da098c775477387221dca1ebc4871b922d821c3c3a707322dc216ac2d508610bde51a8992843700440a683190ac6121a0a6c0110e020e1c3df838707ae0c7c17a82f705e60c9402980110e02121c0a68d0317ae5a544c39749029e243c10d81951bda071a487c4fd121d261ea71835b06b22dbc809490f973e2e6c5988e9515610f5e1c380110e020f5c3dfd52d1a051dce5408df087af0e1c008813500a60c34027928d254608f21c3c0110e02121c0a688d9130e243c76b805307ae0c7c50e84ff070e1efca9d96952b0e26cc3b94a1d863e0e1ca9d96950aa225221ebc011121e3b5c0a684870e02261c46c804f047a5b3c1eb84ff13271efc77843d78b021c043a983d72aea5a840f484e91a05243e92d8011026a014c2184773a1ce40e479745d18ba2496c21841a1803206844ad45d1a51a39b216ac5df1f2504d66578011890e1dcc46480110b663c842fa85d1026a0c3c1a182d511b11efe30d899285ab340cbb78a4b03d20f5a09ac4870ee600442d98f2105a90046243890f0022296c16a4011921e1dccbcb8135090e0b5496a801115160a5414987bf138a23624c9ca1d06aa2e7a4c3c9870a060d4c65049879736250e1aa8b64923727bc1a1490f8ee604d42ea8f210b6e243c192831d21ee012407a859300d1243e79085b50b6e0c823b9c4870ee6296c16a890f0d2a16cc09a80070ee6296c70285d508fa258487b490f8ee6296c24382d50ee6296c18e832501ea012409a85d50b2601a487b4773826a381400388e700a6463c545846b1ee91d068a89135055a3df20a7c14f02963b12374c96111ed0b5616a8db888d71ba434a846b0ee6213c30588f688d708b43068880880f58549864321932612cc724413588d216c42438e05000e0c84bcb88c92f6e4d7c79085cf080e17442e98741089e11ac96a918f00260c7c681952d130e04d2235c325063a03d4013846b12920f5cb29830488d7236417997e486430c842d88e050dba17c42358575a31e3dd2235c0071c0a15d2190c5b1000e3814029890f2f2e5edc9af85cf080e11ac190490f80a616c400386dd0be215d652785750c12009a243c91b146e121c65785138b824b32243c513090e243c4bf4513946e246c65784610b72001c21889431a06389c20185129523189c23e4943afaa003c34d96f71f265f5c65996be9237381451b85b315222a4c96a8a5b061e004448d8b172f2e23242fa82950ba2174cbb98942962f2584585c695152f001c4404a93952e2a4651b85b3000e381454886dd2f2e432420397b68dbb16cc36e86e90d3628ea548c007146e121c702831b17a619d436e86e90c0a220251bc487121e0c92511c4b3096a402a510c5b30be927d644089618c1618343b9490f80a63b52442c9051965121e2438885121e5afc186805311a1246e5488b3f1f29243e2438cae910b121c366c91b0e01121e8c7848717a62a5a243d18f152e16c424395b508d2009a243c0071e81103607c8304829b053420686cd110a2a644878487172a2e5c2f7835516c6160c5b69749146e2e641d091dc890f0d7c0a7814b06a6121c6888c9d0c36160c68a8cb914465b5c764490f9532243c1868961172e0d5458b8b6292c30d7c1a98b171939243e5fa835f029e0d4c6888c9d0b0632e45858d150c363d241348ee6910b10340a6896100a622145ca8b970bde401c8ce4885a5f2258402986cd029a0c6448788851801243e4b0804f047a160418c840d0d9a05343a996a11a062f5cb5f4885a9de186c51046cd881a05345498a990d9a22145cb835516c6091cbeb8d02910b5b3c027801126860d7c0a7814b06a627d464e85831b2e3b0c1508ec88d9b2dd44428b95172e0d5436685ef16c62e242c18b6d1c4e288c6b4839f165922160a7814b121e22125bacb7517eb2e545cb83550d9a17bc5b18b8906222c5a5c4d09d04ce3d2a5bac35f06a632742c18cb9161634541d08d68962f4a346814b0b94465b5c6b44a93881a2a4c5ca814d1de62e5a549c96117ea5b3a4d6c07d041a1fca4b0c40d195d23466818431251a496a206c14d081a258496a8a5b0b6e013c2fa8f210ba226b4341830f0686234451a8b9713570d545b148d18bc626ac5ca8b9716c61e5c35586d311a222f47488b80935b05344b085b71e424b540278a5b081a26b451a8b9706aa2d8c54a8d02946b27d4243814f02960ab476449ad92c2014c4f849ab93ea121c15689aa92c310340a689ad0b663c8478d8a35146e25841af8d110c36345251bcb950c362e6251ac14d135a16cc2fa85d30ba210344648e051a0604d438d884f0f4a2a6454b49ad881a053451b8b95172e26b45cc861b146a1b347a68267213d28d62068a37172a26b451a8b98946f10340a689ad083e53bc510861b2262053c7a684b31e5d28862808d14935b10340a69797064a0c7407a89611532288c8da962b2be20a5492a4961952e10360a688c92f6e) (ReplayFast.packedGroup 6 0x454c251914c8a4f149ca1d43edade61294b7d42b5889e3b4415a82b3053211941e78f190dc20fb41f888570f961b84772954b20be34f47b04f19a0b6453c1358f008cef124c33b83229e23552c8a94ef9816602e40154ef3816602e410c810f113d3b462348ed09de33f4c0d28f6a9dcf129c89c4ed19da23b9a774d3152b1216244ba40d592b60cec06a4ee785723b6e1898f129daf01f45a94ed1862a0ae2764d13f1dfe09948574ec388ca072a081c2dd03e607e40814e9583e607ac0e144998932452216fc2df0b220b743bf877901a203d4b364a03824e28145018abf2e122fda736c0d10ea90f3e832917304d63c220d5c1ab0e620f3a1e5c63d0c7e5b7c1e583a918d1398e1fb8dac9cab094498687049c930f2cb444b1d8a9a2c7270bca570f261e7468b42258ee20892168c76f05a137e6a848374881f236c20741b7837a06dc1004dbd9792328c1d18c808b5b16b4aa082369b73213c9af4db5834a3eea689cdb91a2637e23e1c26b0f85326e7968db904d6326a33bc6772629073e9158dbc835f06bc0e74d819b0236d44bc8e17095a12bc9034d819b0225e49169237096647fa70bd233097247e26fcd737211536f68f884a3240d36e684d908f2109326e91b91ff094e48923e1d3691e52128c79841af835e1f0c25c8c9a8f8706bc3e191fc9b6b36d425684af238d36d68ea84b9237d362e1ba92891a0519eeac396950cf5073e91881cf2406126c9134d81a3a6476c25991c08cf70e441c7867b2a9d354e2f786549aa317bc9594d29832a14ca501ca0319c9007600e837497e3592cac381270a872fec2a18bf08af317bc2bc4d21801e5d6a68ec70504a1344e25c84a1212132e61b88022993f1ddc3bf87830d7d32761b180229937128c8f64c958bae11f2646d6952ffa125263dcc9d18e236d473a4c5386b62cc2498c2f3196e1ddc1c8492384ce09b484c438d8c1a0e3449189308a731c7c29c49fb8a1a00424fbc9f713f63e9c7d84c018032365a5facdf906b60d345e44bd59602153455d48e1842a23825b7cb6f16e92f4e6138c4306a2303a5b7c11716dd2efe4f793f8971306fc1ad83552f3d2dd608b883496df02e4059812b2635251e2a58d70812b02544a34b6180264eaa5adc5fb27cd2cfe05d80b502552c5e0b08a37922e52424edc9db146e2c9a4edc3a513b50f3e7b4954b1f61071e1e781c6952730b4a228c44951f385c6724a83988a33941cc8cba946f0e9c5994a3596b60d641a98c7a9447450c8a08a1d8e5a44f24ccd0af04c23bfa4c9d525155236124c3c0a7045f08bc5df8b2706ae2f8a489cacb288a2b3a480c1f91a512346774826d04c2429a33cc67912260c7a3dfc21504162a6a2a3c5471a11145e019803f1db50e862d3851725c10e1e1c38b7f07422daa3b9d19923351bee37d83591ca91bee552835b15611ba609587e68bb72edc629839b18b517464808a8316fe0e6c5b841bf97aa06fa2bac04f2d9d053e4cc8c8c804b4be40a78024864308b4374428d83da07ec0c041cd83d64eb2034c40500dd0046008817f00d21b34034801102fe07346578053061a17420e6c069039a00440bf8ed700a60c64186804f26c25b3cb5f8d571be223a49d9846700db09b453e4069802205fc8c78885002201a40bf918f051a107c9bd817f062201b2146c0110aea01a42f9822b261a0c8420f828c8643293c34a8596851b05fc8c78e05026a176c036c9f12766099c83584b320b501a600885750baa5f640c0821900d23544036801902fe463cbcb9333051a092c711829324aa3572146c57500d2243c2ea85f50b66073400893332fb2060410c8d5102fe463c1908d5713e101a600885750baa5f640c081eb045605fcb9a93f300d24dec2f9828d1b02293a146c6b90baa08ac3aa8119051901a62ba93f32e6a00442ea97d9030208640f58f3702fe463c0e685f52666243c2d980690eaa1dcc92a86fa8ee71de487b9621072a3b9460e84fd1b1501a62ba85d50bea16cc487801126665cd4bec818103d605fc8c7806906421bee2098e231ab915d6008817f231e00520e6c011043a060409692c302fe07346578053009e08f42be8f92839b004410e8181025a07340bf918f2e6a0052243c6b92c5d00462ba86fb0aea00443b984870e02223c65780532fae10c459b925b2d7d1dce2ba8011090e1e9c4c387028dbb41e4aa5919c84fb09f4755457593261dcc6fa87bf0dba2344029857493271dcc3df80112f6e5d246a7912a930f1adc44747bf91a2463c52d841f0ee6178c00880250f7d0bde17b8f0691a3107c3b980111c6d009689580251fdd22166de912a8f7f2d045a18b3d0f3a18f432c93d911811dce008888f090e17c43b9841311091dce3b9918f00a6121c008952d08265c4c0f494f9166e3b523b9c7730022223a3b9c4870be2104c4428014890f004436d421b9446400c25b91a080230044895821b090d1bee78388d12255121e4688f06843700442438df504361bec878912b1b7a4d0c7c082a122751bee36e8a4f045a1bea10dc011043600443df46fb8c121bea243c48708c200443b98486921f16d4790477380a6118ca74448780223c1c89584870ee64ccc468c26d22d91efe8958a5b1b791dce8b7913b14f60a8c15690f11f024b44967857f1b0a10c438292d32ba24e2a243c01107af3c1c89582f784c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10744a541cf839e224c38041cf8852267460682b3061a0e44232804f083a143401184ef020a37243098bc5039e59243018a03193f09b489f41cf8852107428680230a0e001c22787850c0609b40e74c0d8a0e0c7424984650a1a008c214841d0f852fa67968558978f174403e8ab8961f07ac0fc896b02f92b56bf9832495935b84b614a03ac7a32fcb2585d1157260b43ce807d2dbe371c96b492392463d141348ee2931b184c003844f131a280a4c7c06f131d2af68e991cb094a404253ace9513c9263e0e592470226263a536ccbf2d12592a4c5c5b91be61a82314c5490a9639245ff4547845a18a214dc5471315001614d800491b713bc46d473586ca1cd2408c00710211d6e1ae875a85af019416b49e3877636724d2c22d13c508ae11589a493ab1c7c70d46938aba1a4a3f7c3e10fdd18a64ea963489f713ec93e45998b3218a252bc3b71d351946283865093fb37c489041cf839e45ca2a1ca050a8527be0e194db106a06446fc48fba6661c123c3c46108ca03d447447858f0a160498a4579817e57c22bacee72269151e1ae964c8a2b0f5484183d2856b2afc5608d13157903d60aa80f511f613bc3098465083a10ac2148469056a15d41fac07f0a290ad6227846509de184c3198f2507aa0f4c3b681e70a6e2f1428a83f51bb63c22153c51514ae3ad4102807d15a22b3c0d5d82d1599055e92d969e82ab008c07a83bb11f613bc309800708ca10742088429089e11a415a857906960d840aa862d0f4a08941688d9d0e9e14ac2f0823f054e3d742a3807f020a055a0aac36106960a9c1e781551eba06ac4f742b5889e10a4208841d08ca008c07a82b50af30f541e983250ede1db40f381e90a6e143c9e984ec8a2b1e1c78d87bf0f3215bc28a8b2f305a2ca228ac79906be15e4560851517d1151e5d68ab5163e2ebc5d387bf1e45055e7ae854714ae08144fe8157181e15046064a57953a2cf45a18f571681055e10289fd1592303c03e879902ad05563c38a571e361efc2b78579165e05545e3423586be08d24f7cc45168e2b54ae58c148a8f2eb455a8b1f2b962e821fac54706be2c3a07ac41101ea0fd402985751e251e1e5fc8ed115850fd623080f504720acc425862b268616f447d84ef0c26001c232844f07ea0c3464f85a193de24021fad63d000e0c7c1fa894b020219fc7a043f594da2f1207ac46911f603d4011850f0dba58ac2d08375061204eca7287872c920fd42328f528b430c7477783f50b42009c6cb82f314e91b76232841d2d990a9e1538f5e81eb23ec14c86330c5618c442583250a1e58ac72888d911f60c9418e80f5023a0fd499484650852113c36e8d6912f24f949e987c29ca35744a9694e51ca24dda47dc8fb08d23da42ba8ec29ed3008c232841d08523d4e7af8f63054f3d4c15384b9079d3d8eaa58f18854f44d41538f7c9ebf416c83584b920c9343e25c905a94eb236453a4ac9953a2b244fe8ad291f7212c981850f10961194b7588fb061a4a342308c9f91b22f1247dc50f0c5618c400386330f52327c23296eb022602fc9259247294a212c277831d00460ae447d82830056101403784ed049e57b247dc0bf0c560a6430988fb040629b42308e648a8f151c2a685411a1d3d765d88c3318862b4c6238f57840e60b2689c7bf30592406480834499372e945d68baf07022ad23e1cd1319361f0c0e74f55967651145a0438d871a15927a9d06b22860a9c7c447bf84221efa7a4c5890d7a58527a0c0d10b2e1d5279fd4c104961dfc3534f3981021cea6fcc08312292f263b78c9e978b44b489984b92245248652f892100fe09045e48b230a062f12536ca9900aa29b4ac7889b117a19542f78e2118bd376e13691729b03008c6574d3d995e3c8400a4c9d842a577a490ca5f2a3e49744904c6b86b60d545734ab9acd62ae4579839b158927b65ce8b2f07522dea0a8c79f07a20ba442181dd02a127960c8809e930316244c08dda8b773f9c89e84a522710fae2dd83eb22e212f48b5497d8812107471148fb9a7a0ae2425c46105b51e1e9af93331bf11e16ac481951dd10b5e16b82508c073c3c78484a31e090bc688f916921f20bc48af43e981ee25f216dcf25085a0b6c7928303afee008a16dcf390c063c9431982db0606192c65c8b1086073c94232842b11d10b6e7928f4102da18c479c80070b2e0b6c33980810c9205dc2328c9d04ae0c5446d96d285b73ce43248f251e820204635817708ca18c40418007089e27b40b6846902e6212c3bf96330b2e1e1c31983e905b61e1447d82b30606360247dcf251e8205dc232816d053227923c2c007005623ec68a42db8c921de43bf82db2af21e1279ccf2508563ce423286311e4a18cc65c8f3f1e825fdc3d4953f1932377c9218df49e83008c7924f3f9eea3ce6232831711d13cb60ce853898db12fc8bd49b5893a26d2635c4151e49097683590bf04ba3c3a5a8c39b18a1297e52f8c6b16a22d5a635ca5f18d631b2792c2b508523c92794ca6307253c9679282b50dde194a792c633056a4d7c588865294c31cf45304f2380fa1fca78dcb2d157e2fdc4d68be69da308545f5982d17f9345606882dc8a8f151c68a493b8bde24ea0d5c1ab1dc92446488856696a313dc2818b508dab1e6436a47858f0a1a026ecd135228612cc89d4d3d83924c1c6ec46e1a292) (ReplayFast.packedGroup 6 0x4b948a849218ede5902468c79911a123ee306829291b7236ca75892491b740447cd81a723a523463ce8c469127364c615484b88ce5b32398d5f91851137e26f89f889af1cc426b917c902345d439791768f87368c6164727834a3eba390c02d006a3b12387c5a50b3a45ea37cc7710ef21d320efc34103be500a37bcbc3069a2f6a013c8e713c2009a37ac2f9032d1b9e04497448dbb5e94946466f8cde152c2a48bb28cf31514686466f988a153c5d646538ea64d9c9cb464d924633fa1c5c727071518ae38d95b28c53001c2958a868717521ca8740f9813203e41c589e68bbf2f2427645d9af3a176490385a5240917662ce859f241116ee93485ba8baf53dc898409b81fe026a224c7770eda3bb204dc09b0a5e11222dec0fd141900162fe80048b771c8423e4155859605522c8c2cb0b22083457d45a1963a2c5206ac0070a4a03541a44591859605545bc454395f22bec29f8b00898b290cb1f440f8d5227a2170cbad188a0e8c60c42b594f2375a13dcc231816309413d8c1682ab0854500401d803a055400386f90dde1b9437a82e10e260ad21fac557150d0b862d8801b1476377c6fa84b31c1508963028c9482ab007465c801d044a1bc41b28154856b11945434225803a0dc4112429d8aa22a1a128c4b9094245a2112c01d044a0a746b1846505a1089600e8507053a1e8c0118edb08ca08943a7877d04a10a7623288e908ca0a746ef82a79c1612e46fd429d8036161400e8507089e119414e87792b66123c37b86e7147616f401187c2853b006c00e86f70dce28ec2de850708ca008c128c6770f85055e0b6802281eb05dc011401d803a094407a81570e860a9c14e8a6103da07ecad242a781ea09440ab801b003a254c041808102da1cf43a485b9000e1a5c22784690c4e27ac23e93472d52103c46d8eba853b09440ab80f5003a10c43a1873d0b72001c18b86972f7e0a7207ac25101ea0074003802306ea0efc3c385b90e7a1d0c34b8db908620a762eb8a9084a3006c7138157803a194a07ac36d003603d40ab801d00460d840aac31502a9055e1dd8dcd2f6d05560ab843081eb0db43c3401d88d210a4215815504a200740b8862d0c4e001c36e873d0e861a5c18a847d0f165a7a00ec0f506ea0efc185869702f60072128c1550f4a4e3c07a874925ce13bc309829c82ab094400d84650b0a5bdc0aa81711c4e1b720aac01b085613bc30981550b720c5c4d281cb004e0a9a159c5b919310a7618b83f484a30c4c18a86dc849f0f7c1f091de839f2d7c5b9409f9e6e073404f412783f257aa00dc6330035005e00b87071251040e0938542803711840818007039e18ac14e801b109616e414c82b30d2a23dc2cb82510a1a4d1c97b8b0f1022177c1278431089e119404189eb0c9a5aa4088840e84a3001c0e7884b0c560a7412842b3800e073c315829d0036212c2dc86a116220accaf49433264634f2159c84b039e16e400d80231a79040e00381cf0c560a742308102853b0a7434a8880853b2c449af41038036212c0e78103053a0c441598a1326f64d6c65742b39b02143468e9432853b212c00d82990206399400381cf0c5623dc18d829d0a1a4d1c2498a312de90a76425825180363602081c01b1096073c2dc86a11622369c7a482532865006e230884b039e040c34a80070c5616e447b96ed063208e415b830f0566094400d83c10b22165c262824f05c2030ca5c829d0a1a2c3a14ec61300464b4c277846500fe0ad414e8593a26a3f9c25d913c853b58f42e88cbf2c9609e4c1682e92dbd094622785a08037040c42581cf0d2a001c315888111ee0c6400d850d2ed655dca8e841507cd006e15b81cf0632040cb7680070c5623dc34a8881061e0acc4258023003610c497b802508ca177c1c88ec90396174200dc02302065bb4003862b039e212c34a888106320c3c159801b2d7e09444fe88d10cf628d41bc8efb04c242aa128c29d04c65bd200dc103039e1bac28384ef2dda001c31588f706320adc1598613047e17641288d370036289c23281cb0b7658f4b79862917e1040e23081cf16224d7c2dc953f0d420c6411c82b7061e0acc42586790cde164c08197e1092e23ec21895e92fdd164e39080071e92094c387859313fa1e3e4bc96f48e1f236414b466f8cf20acc0e785b90d4219bca9f8319056e0c3c425861326060f4c28a830303d23d2423284e90e1d19e6215878f0566073c2dc86a10e422c449af953f06320adc187884b0532224c1e08465089e1ea40e586790c6e24840df893b197d24864c6913c912716e4350953f1e920a5c46c8a650f52262a3c7c1cf0b721a84337953f1096544c1e9850f03d258423aac49b1f911c3e0bf83d50f1a24841fa44fb8f1e13ea318c70b2b91073e31981ce8b27086408b89ee8713061c1c442f18aca178438f41cf88c2073a16fc2f12285073e23288e90856073c31882db0f0e142416f89b31a790b7e227846908ca0b6c318862b0c260b7c18f849312950b7e15c95130f5213bc0038105009e0c340b58b75022229ac44985890e42164c16f864b178a2604b5b9589140a1c3a2c9c23f04ae164c1298d3712b61d540c28637178a5adc5fa8e1700b6152c536827491274c545e296b717ea152c3874603a2c6129c8bb41cf909618cc0e786030e02107c7ba4603839e119418f85070926)) (q (ReplayFast.packedGroup 6 0x70408b851d26063c542c093430ea626e416f899d08a214dc997825085bf143c54a88d905bd0e1e1c38b388b7b001c0d081bb02e206d4089830d009216f42e3c0b5005516f64ad96252f1a19f224cd13d22360de487943af875e12648a543af894212b48b042a783821d4a0d0c007062608ec18681a105620adc0248451016e0a9a0dfcf212f2e246a0d0c30d06260684011831905620adc05081bf26065bb4ba485eb0a2a0b7c1bb83af06be0d545918b6515422d8c2de8b48875f0ebc5ab8ab117362cc45cb85bd8a9a36c21d7c35315da36f47ec437786ee1e045cf437786be0d545b442dfa24244cc89897510e5e2dc45798c831976572c66041bf817e0c3418981a106320ac415b8299037e1d4c236845b2cf20b7c1bb82b706320ac40d08313061a02fc0df89b311b10dde89184a7225106fe0118049037e053c8908efd023a03cc6f18bc6837f0a640df846d08b659e416f85bd0e5e15d20dfc29900925924128845705be16f43978a1c83430c4c186868f000e01240d085b7022206fc2fa80b70dd210a40e641bf8342104c003868f03420ac418c85b70a1a0adc79b85cf147e230c22886110e0e220434084671dd1068618c89b106320adc158868f16be0a64003823b03420ddc9b385bb126219ec2e381bf075e447c87c917d22d217f43878d34875f16f41d78ef504da43d22ded167094e128c8a8846d22e90ebe387872f2ad622d441d83af06b60d3465141bfa22244cc8749131225216944b841a182e22b9408b868f02d6001c0b0891714a608ec08882b705620c64a898b5f034206fc899975121d244c489785a50e5e201c4bc912708b61d4a0d0c5bd26c229ac22181a0837f0c6415b8653037e119c3a9465386320ac415b89630bde05c48bd911d22f243d4785868b0b4a2e241bc87530ca6201c22d895b04c2436a5afceff193e4482572c68f05620c6423182471e6e0e3c0e69513022e10c4bf0936105ba27f49d98ae51baa5afc13690bc95cb2b94ba8839b17e92b9662a978519011a3e05b80070102348a153c0fd1c5d0a36228878482e30a9c2318ddf051a05c470584b3094e37d46f784631c320a34347967882e30a347058e5b08c6377c2598df5094e0a9c29d80a11c3234dc1de83bf0782373c6eb8dbf1bde0de4b3c81711ba60ca46268c7f18fa36c457242a788c6377c14682a6963f0cac0ab8dfe879314dc997428d86322c7c146834b07912c7e18b8dd2851b0a34377842d1a350a3658f842d062e0eec1468d60963f10bc18b8d1a88df11bc00e43e787ce11f2486c90d1876311258ec0071de52ad61b88ab4962f2c5c25d84b522d52c5e7f784ad1fe118c610c800713a2536c6fc92f2893f127c7e541158c62045255ac50d152308640be81f1038d29e610c850d022e0dc40be939314db001c59f404b80960c92393c727203d094e3bb876f0f16094a46ed46b11b9299e00d89b2937f028416149b38d3626cc4df4a0ba5ee55dc5054a65834a0a72530c16b162d290e0b6940284530d94bc741ad845208ec11c8283035a216a0b1c1631c9928c64ad9734941f10a4008480b9d420de440588390761183e307847285934f741644a0581123a8ca2a943e940713bcb2c8d02902b001c40a805c8bc317842958a669403165cb2149f9a8b6140cb0149ef81be23542c842cb85960f4248fc76f123d26ce00389b293d308640418f3893cf006c161447183ea11c2427c7450e7e1a6c42785f49353001c38989a88c6718cc05f974b0632252a319c6330dc302fc16146038e3a1d42128c6e104a2180a4f0c319058524de4ce874a806f00dc0188eb08eab13ac273876f0eee14dc49b449f893e12d43aa449fa102127c7e34977816a1492475c189277d18de4a98010853b2eb44bb8b1f156a085414e84ef09fa13c45d88ba911860fdc5d380cb0c6e2ecc33796550c7a2eba31bc977163e1adcbb4429d975e2ad410a829d176225cc5d3429d92ee2c7c55a82152b1e22844248895111621c444c88830c6e2e844758ba5053a2ecc1758ba313c22ea446183f71b5a2e9a4f0cab511fe0f742408bab0d5e10cc9e78ba6853b25dc58f8ab5042a563c450884911d6225444586371742326c1a5889911061e8c34d894d17520f745d5871b053923ae4bb8d5b163d18de4bb8b1f0d7218dc6ad89e08c6f25dc58f937b0c6e283c38e871b17462eacb4a853d11d65f745d449e1974a25dc58f8ab517660bac65b8ba292af0d641e84703804600421b4c3692f2118de5d68637174e2ad4065821513ce255c06f463797622ebc31b8bb10ee21dfc4f0850d06e21c0a31bc63713c325dc58f4637956a14342f186370efe2eb4aca97690cdd25de4f08bac92e71e749e38e9092af13f410a89e72656032c3cc86372baa52ec44a887108fe0fdc02c895700fa2c7a4abd5d51132220c044802d0efe25dc4b9963317521aa405789570f89279e06586370efe1f343e98871113611fcaea945b07ee13dc58f9633175127865d784ff156a0844b8f889b0fa601f49958ba693671c4c4d349a58bfa09fa2e7ca4f0b9d204e4098e58931b1dc46c648c58b4a20843db881f115e15ec462861d1317179434849818d16580cae34935845a04ac14a829301a224d24a5c557039524ee88e8efb04d6415219ec41d0039094e19e825292533d84758826b1f092496230801c9247) (q (ReplayFast.packedGroup 6 0x1e7c6d4413f8852394a086c07d122502a627b9256805f02a41d084bf005d02a601783a1097a02a4231914d08ce02a648883a1015204344e6813f08be470a09fc3a1122227340d2845f1f590436054802f07420c4c09f810d083a117c25b88da821b00bc086872f074206942cf8307062606e47c6822701ce198c2268fa507c617ec50e88c50b9617241108f6f1f460c9c92d413f8152043442983a1027e262c8e08f99005e0c1c8c186630742039c11388531e3a167c22691bb07c617ec04494972196209c3fc84b70b9246fc20891b8827f0e8418a83130d21043649283a1144625641d0892514460c4c22f8726815300bc49283a1062a0c4c054810d083a112c22f8753039604fc25b922e827f1cbc5f68bff158a2fec25b80cb116200f490b410d88be44f2054c02f1222214c49283a1060e0c542ec898b01523c748c191c5238647047cc84b7044e039c33191bf089a10448dd89b7237217ec04485c907be1fe2054c3a110a6262c492831512221764017830701523e347d68eb71f5611347d7872f096e3ea433180e7044e3e9420883e30bf63e8c46280590b924c8411088a50af61fdc3f7837d06f622bc3ed886108ee11d430e810d2a46193c0a28a5681530e84429898b005e24444928307062a0c4c151920513b6397c73092012312089c073844d23d60f8c04483df10c612dc8fd841123c601642de957d0f561ed423b84ab0f8a1f643db80a9021a4c8411080d9027e0dec3f888fe85470e84017803d055a249418a885313160c1c18985e5089a461c11380e7142900f615685fb011249cca2a9788805f0c544039153074212ec18a9143062a0e844928911060e447c11380e70546201c2ec89a110a63e24bf888570f961f7401781a5007a0434156807d0159268618a880722a6119c18a917709760e82403c925062a201c1d0841d08be48d42589238900f0e8418a89a1134a118c22f8806934b118c18a89a107423e840d3845f23b526861d0831506262684348c41d08be1a424d0c9a1062a117c8bb49a188c6249418a853b0ea61ccc1d082a3060e447c073822712220c4c0e589a109621ccc017841d089648cc7dc92190b3a0ab40448a0124f50a8e18a891110a624941d08f271e9a0a8c798841d08be3d0c2588f4685473d2c2ce97f110ae1f2c25d8f4708ce113475f89ef1e6a0ab4044943e81170a8c1bc808b1349288e51181a9034a3ef2511cf9f034e476250ec2272ad20e7c46b482781ce089c413800d04420164193925b237117962f28472942b451c7808f7d07c602242fd83df2be5280645a83df8fba1f2c500403d807a0f7c91d92391e9a38ac233844d10ae3f0490e87dd0f960224500c10d001a01cc05449ef834a3e224e6c9cd0352069c7ce49cd9b6a475a4c5c035131527265f6839d17990fae7ba846d07d5244620f8910931700bc01e8eb692230c5418988b788523dd2458c79d12210eb6ab383ac90a70c4c07a8e24900f06a40d28fbe8d2339ec25b84b123b5185e6ef84b51be90fce0d28dd6874324941d083131fe90e861f983a107de0c5418985e5889a5b321f9c3a108960c4c7f443a186263fac18986911fd20c541898ff707e61cbc1d085fb0966568c18a83131fee0fcc1d085e5060e3d447ac861708523d6a348c3150626117c20e83ea8bcb119c2f2461787be198c113872f0b4a17ec75188d7116222dc2f4869080171cbc2d285fd2ad622b493b881f00151796228831506263fdc2f285fb08c6214a2f2c31506263fdc18385e50cc63ff430b84631ff1185e18a831309723fda2f2c3a1062a0c4c7fb85a507e61cbc31188b1116e185c96886130ea60ac44e689c911ae1a442318bcf0bca312230bc31508a20c4c7fb83f3060e118c30b400b8cc6002a30bc72f0b4a185c429880706f23fe425c8ffc90a7405425c90228c2f3f7c25c8fdc87e70c4c7f343a186263f9c14c8053062a0c4c7fb872f055a0c1c7f18f4f1fd2089c3318a5b259a3fcc1f983a101ea3b121d0c0330c2e12e47f8845b07423faa30bc3df0b4a185c715884d10a6228c45b898a874317ec1d049db9da63d3425f8f2e86770cec50f49d783ae225c3f4968692af516c44c88cd0a061e64a2186ab2f725372169c63f05a5146677e9123224a44bc28c8e2a8c0b2c3c17143f39fde0fcc2598fe88a5711f429586050ea100162d480048b9f4d0c4eb43e587ca173a4a7c17114c123ee1168a0091d7083c4ab45458a8a23aa2cdc1710b3518de47d93fc83a315240e84591862a18da0aac1550b21093e1f1824e8183012406081bb02e2253a4dcc217193926c69548a149203581448046938f261a4a4b8c0071e81216e0038f28907705c451b481193b635d23c0c22d10b5017e2dc805e8a3f1c2429f851e879b154c05f83cc8eab028406d41d1842213fc0e8470f812a0a4a251c4a31d991ba696482cc8d1f448489f826920b119f6070933b1195194e10a940d13dd189655c964b101e32fa308d2f72aee18422f5c6250ef600422dec0590f5e548a26fc1cb05390b7e33984de834305c402481a105be2d842de8a610239173e113955c8b7b118c18c846711d10b7e16f81c10632118c474451d805603942688de70ea90b7e21482de89af288c26b881085bf118c16f4341826e0d0216fc1a102e206d40dd8049000e044c05a802b12b60c4c2de8319061a) (ReplayFast.packedGroup 6 0x242a07dc00b01f50c4e0058594860f002c3bd42fd80161592100c00b04010bbe00581b51b0606ec07242959fce44ec25a9134845b1a5417e40bd85de02f4464976e817b08b404880bd052a0ac46918081195d0bbe005822d08d602f414a82b106224dec0f68caf05ae01840b3859a817b02f4176829505620bbc18d4305a27a12ec89a42ef8082024405e822d0cea020401582fd05f20bba17ec00b045a27d2177c091008208b4040802b020202f428682ef00e2544c05092f7060a264408182fd2c962ae46dd8cbe85fb0bf4182c55908b6011a17ec991020644f205ec29516220ac456a85b3012202f417e831b03da4c8c030833f0c5d0bf61588cae85df02fc14ac0912a4e0a541778ead15aa024417794bf1d5a16cc65742ef852a3a3c6c28091017624d4b0f82f90d42170418d429580160244116869d05de086459f8a79022e151c0be882905290bbe0738091292a3ab4a5f976b0dd61b7c00582ef0c162aa2177c00b0d3a1a54048822d0526165c1c6831a85bb0b9c341810503e906ce2a6820b1c8a4b140d942239f863fcc1358ec482f7002c0bd40e79ab61434af4937b05ea5ba417780e70baa088c16e8e4300c204bc1b58007161e0c94527811902ce03c473642dd8016001c34e88f7010625844b840e78d7232dc097937b06d60d9c2868701061e0c44073868f15020b72177c36b13f50bb6286817e85bb0a7460f87c285b7191c76042c7a0ce0aa48bc42b5801617aa157c2052ae503c6005809501e10a860058219132d07f62a681fc8537004c17e8e2e848f239c03f84de83f71d140fd82471e023c2425d8ec4851f3c2425d8f00848f1d1478481fb1d8a12c420e8f0683f70c6418b87a30d3e34f20f6c1fb084207b40fd8023286605dcb698247096a1092123c1fb03da50cc0ab8db31fe507b601781ed03f6008c123850d2aee1812123c1fb08560a6c14781fb00460114bea801b13fa0c0c18781ed0102091c58782a105ba3ab4163429b83f610840fd8023008a07b40408247053509fe215817c848f002c003815d02ce044469180951a2907b6147827f055e07b41868f7483db07ec011802f055e0ad4a8989fd008a08f42bf96cf053606840b7815d02ce045c380824703da307454593671b410ad615782b50573068442542b58016006c0fd8023055e001c15f808108563dd40ae8167012a348a150c00b008a001c10c82a1034205740878095057d0abe0fd8023008a00bc18c85c12faa5fdc15782b5057210544fe807105b609fc00d964b1572085465f879d000e0f2c17682ef0c4a038429d87d508e623044ef865912f255dc30883e685df032c0648bb516a25b7a176d55508a20afa16dc1fb004610ac15042b983f610540fd8023008a5f5401783190b825fdc18782af0d36006c4fe800708560a84163845105710b1e0fd802326c23b545fa8ef104c6453c7f984b522d90ae64ef8467131a515c2f042b5856a07ec15785c1000e1ddc3bc87251d8e11f215ac1fb0046001c02282b92ee90abe0fd8023005e0c3c4fe80452faa5fdc18c80070ce219cc34a8697055e0ad4afd82b98102066a15ac0232fee1e3c12fc08104bd0abe4ef8391017e1e3a150c0071c790a6e2fb8e8485231424249428f884207ea13fc42b03f5097e10c873a83f75a7c12f81fb04da098485e425fad3e3bac785826303f700bcb5f400386f216a439985fd076220dc41c92770ffe09fc001823683eb0c8c017831e83db002c38741cf85020e3c0f988dc82e310b44e141478b52168c8bc40e784322e4a057c29b039e2e12005c0af1ba600bc69b8d8704be38040058427065502be0578e0100160d2c2138e04815f098c69b400b801634dc05782631ba502be005802f1a6e097c6c3408b8d561b52005c00b1bbe34dc1de81ed03ea0efc1e08e011bae36fcaaa8de90116508ca928291051e381c6a2858f00420ab41828dcf015e0ca46e9830706262c7a057c2ad077a0efc1dd8c0918160e6c1ce8a0481170f041de95551bd2375c6ef8d370532022c0b88d450072022407381a3015e1f143e5881f104622d458f830d005e35f46e78dd31c0e0ca42fd974524e60bbc2888e0b2a4237ba073c08b02e2039c18982db0585039e70280230116010c6e98dd70efa0ef43ba83bf0f060eec0b78b1f06323ffc705874d0dfe2e22045c08b005e0b6c4df8d4281173594073808b0c2d039e05f84708117375c04580e71a8a3ab46a1408b9ba635946ff83c1077a55546f483bf077635f47568e071a8a2fd401e86ed1c15002e005808b056a3804703801b1bae35940178dd303f61df41de81ed077e0eec7218d1f02f2051ca9b83872cfa0f1415c82a11d4a0a7434d83f4854334dc1638e071bae0ef40f681f505420abc6a297e316490ae61de83c1166a0e645a542b5811609c40f681f51a860ad405081c305720bb2045cb1f00160c340b88d37077a0efc6eb8d451b9e381c01782a106f2374c194801b1811002e1388613011605c4545832706320c346eb8e0b0016373a193cb1f0117184c13881ed03ea022c15d8d4321ee0284183c1c305db0a74073c3f31ac9022e0178d651ba6022c6e7953d061e37bc2558e0a811709c43098dd714fe377c69b83bd077e0de419480e718120bb425d82bf104237ec404845b011637a2151c5112b6d088639f87450f1506e62ea8406828b)))) (q (q (ReplayFast.packedGroup 6 0x323a079c10506265d7409f86af08820fbc00e855b05c2560429885331a5211cc3bb876d0ef2079c0f880f305660c6427497dd0de204741ed80432c96100a170d75d06261abc2a9854703635d742a8853b020a007434187630ac2076c0ea875d0ab60b840d887ed11c61ce467c42e1aeba154c2a88465003a156c1cf8cbb06320eac16182e0873f5d742a9855b0aa2119400e839f13c20b8209fc6af003a1a0c3b181db03aa1d742af855b196a14bc09f855309cd14be357855b0abe32d400e86830ec6076c0ea875d2b0234a468284e78b2a2fba039c87900e511561889772880738746c782671a490c4e189855b0ac21574678844514ba33bc2028d230ac2156c1898cef0806139c647855d19e2110c52e8105003a2e0447b859a8627156c2b084e7191e1574678844d0886111452e8cef020a11041f7801d0aee115433980f70a5e0c4c5c0859b0d6e22043ac804308610c4ea5a8bc90b6610c40b383128b37156c2b08cf7003a1a0c0ea875d11e2556a2bbc01d0d0615840ea875d0ab613bc28485071702556c67b44e799de15dc00e831725191396b0094e488ab0074341855d03aa1d742ad84e5111a139cc11877703e214d46848455171d16561d195d88aef0c4400e451d8732582c1958e268883351c220851d0aee15842ae855b19e2163e2a981ca8aef35ac2b0855b17ce0694718451d8882117c0e5851c8acb4a0caa2451d9a8e117c28e8547034e37f22a3c5610ab62f9a28ec51d089635ccba988670f6213042048d6e8a3b14742108d188a3b117c2108d330962107469844419a8e110420484150afe349c00e8319093b09ac6c84441803a1104723841f084239cc695826b06323652246c4c1085a349a220cde10896107c21081e310ba21a4ba98dea83c755242608d3881df0c6400e40738cda03bc246401d83c600740398e0d08be10746ac84af1aa9078e231801d80e6007470681e3088212746a68e611cae12f46b581a11b2214743fd92a71c611476411845109bf5d54725449d8882078c039801d1c1a12e426f851d1d3e35640d08d9f093a1fec3d684c10a571044737449da54e38ea220c4411a4e078c72b8e0d095e10ac729444183c6383425c851d085634ca19ec09301220cf20f1c07308ce351a09fc55d0abe156c682855119f901ce00e8073027e39840f18e970852151c75341e38966383209fc01d083e10847538d3b04da09ac716802f1b4901ce0f182991c1a04fc204841f083a10846fb849d095e01cc22f8e8680e71584257852b088201ccabd8869110d14ae2b08d2b1a7234ccaa4845310ba56b46964073895e12dc2d285610abe156c01684412af655c4b9288670d161ec4282807307fa35bc02885a50ac2157c2ad957b2ae2208c3458505027a1f14b2481a32a89110622f844b1cf904fe70685610abe110421684130a5604fc6938e4700b20ff442e88692af61594725452b8882104c2148e0d0a5612cc735452b80724b8442687ad1c1a11042168429098212cc69844419c1a16940f182990ac2157c2c78e5d0072110497088651ce621344288e7f0f5a22bc1fd857716ba14aa2c7c5471bc11596257844d1cad078e0f18565083a37822b2c1e3003a1594730841f08423a9c69d826b00a636922b2c1e30ac2157c2b2857f1bc2107c2108e731a7201641fe885d10d255ec2258e7e8aff10242098e5c8acb078c2b2857b881237822b2ce0d03c637dc2b28e471c1a12bc22f8e6e8acb37dc36485610abe156caa4886310be2174401888910d21414abd84b7095e04f42b284211ad6395c1d8c3b1265115962f1843100a64a3c6cc84531b3d078e0f18547888238342d58865003a151c74084b9089a3a7a2a3c5ab10ca00e4970884d0f5a5524733844d097239ba0f1c441007200740f18429085639cc7538d3925c24a7426041e39c1a16ac43281e2888338342d5886508221102295c44d1d39110670681e3896614742268e78803b3834230801d0b56184c227846503c6219425c8e7c803b11a42b0855f1a9a007421684131a4e391c02c83fd10ba21a422797531c950cf66e184411c95007619e8e531c1a397436485610ab600743808cf6867b10a42158e5d1a4e09b419e8e1e8a3b12ccbb044df897212fc6bd41e38ece15840ea81e30eba156c582934919e913062b0855f2e9912ae2b0855d0bf610e4411884d2add128e438888b08fe1d84291436791fa0d9a01ecf331e7a3cec7668eb9007a3c7a238c03b250a08da235c2132dfd070e4e881910c6104b608b9777025a4bcc10c8b1d0385116e1b797488893104c0f64425abd224c42cc8cb681c7025c071440d8bc607b2034c24b00d1101e33c8bfc87eb3a941f9c9872aa10eb69778ff709463b3a0b1c66d0759002e00581628677002c19d43e7801614aa1f1c00b08190b7e00582de87bf002c28e40978016025a04ac00b01290f2e005884e878b002c50543c1801628c207cc00b01f1089600582248567002c15940d580160352178c00b05e10efe0058676836f002c0db43bd8016266a1ddc00b144d0ec600589388643002c19043a1801625821cdc00b14750e6600584488723002c6e8438d80161afa1bec00b135d0dee00589ca86f3002c50f436b8016256a115c00b0455039600580e4867f002c47c432b80161302194c00b124d0c9e00589168647002c938431f8016) (q (ReplayFast.packedGroup 6 0xc18d821900961a7c34b80070e9260744cf94a926620f8c6e5862700bd000e033846f00960c2ca6983630aaa045c10c813d00ce1a6c0ea86330e52068c0028745303a267c0c78327191a000c9828d851c52161cbcb932303f6078c0468fc3094a4192046c08d028e0aa491f82c6828f09ac89f408d828e023411141e3a0c244e48b3915900620aa4950400580960c2ca698555022e086409e806703aa18cc0d18557131a515c4cf83911326000e87b800503c6418489c9167222e000c87741e3a1ee08940f184a51f8508962528ff483c716a40468fe31fce000c7ed408d81d211c2002d06522c645d4879913d000a446a033c08d00961a7c34d869703aa18cc003802303c61d243a1873d03960c5c188801129a6143c94680670cb63602033c1cb0236491c92582fd071a019c27086090c0e263a0f1c02300961a6c0ea863325ce1ca40d188e71a9e252c18b831129a6239c7bc9057226244848888efd005a202c94790e910024c143e49545224d076e12981ec83ab18cc02583190a26252a0d8c603132500060009358829b0004a8c413f80021ef2087c0010fe903ce000876a81df000445540e58002229a06acff5097645d2060cfe5224612ec896409393063fba013c1b50326009a039c31f0045019e69785dd04ae300450d404b80ce012c0038073022e08644e88835064a536c0c88045122901ce0338073000e5ec41b3878680e75ec40258073011b045c4a540738b621e1c2f885570c51019e49297b08097155c025846f0ea5012e02580670342070408982a7022e0c7438b8a870f0d019e19293432f61012e003804b03e607ac05d80672b5e02340e08d8305a2019435340678176012c04681eb03e6001c03381c106121b2c16880d480cf012c0f581f32b5d018e6c5969a8097019c03180490095018e003806300ce1c644bb83bd04021d4c0dd8f1680cf018c0038067016a360a033c06303ea0ce417a83bd294a001c2e34063803204dc1de8753268611bc19280bf018100761f68ee12de5002619b8d2e8003018c00080091ce6019c039826b1b290026004807300ce01c400e8411029900762bd84110012007404983171aed024e00481e301e501ce03982e11bc101ce079800900e603bc0f18d7680e70acc000852b000203bc20884bb1add019e0048df7000210ac2088d2a80c7104c0334009801212d4031406780023792031c00101e6018c17084151a4e15fc18980090292157c2ad886b111214143678e1f005e1272004c0f30012089400480f300ce01cc0dd80932c56059c0b481a10812364469382671c3d024e07981e70092001c15980e5005603dc0498457027d0396033840900ce00740498673080a4c52039c00900ce03cc0d8800700e607540da80e5021d075600481b1000e03cc02484ef00e604ac0d08067003a20ec14c82b303aa36440498451062611a433993152a4203dc72588231cc20f7c45685a903b649ea0eac4ef2b4e0072049c1d5003901ce079801d011a024c04783230622556413b846d067a393c0398e1284ef15842ae855f0a6633b20d8c0f3036202d4b1541b180ce06c4204801d01e60124b2481d59c9e0c447098073062506c603380f3033b001c177413f8a665d72033c00101e6018e2318e468013002409f80f3003a548402480670622018c0f381bb2c920874bb980f30342156c159845108d24f2cb258e351c8212ac6c7406781e6001c07b8049000202340158067095a119c737406381e600743399315000e548402484ef000207540da819d0a5a592418b92c100c606c20eac0f3003a19cc98a800104020c8c2719679036312b4737413f81e6119c09f400981e6126c25684671d0d00060008e032a9207540d880f308ce114400441e38976078a0eac00105c239741cf954880030b84000831310ce1ec413b400181e6114423381b1000200260ea80091cf1075642e88690ac21574bac8573087100262568e7c800303cc22885610aba157c26083fd07f60024000857107e22134411843b085a34b20d8c2e10362075469384c1073f2174434831381e611a422884df1cc107560d882e101e611a42288e611c965d5443387b12a9210bc72e41b183aa21743d68869109a0c4cab781b107565d541cf43ab803a35fc18c8da4873f55bc00e839f1b320c646b9439f88a203ca189c5610aba5fc42b985a7087206c407984511d010b8623180f28567119c0794277aa92123472e422588c635aa0f1c4671d250756215842903c506c623480f2827f12d42568d7a81e715742ad856119e203cc6b3813f03621194226844107de351c74584a90b4e39da09fc1b10aa21194226813f01e611046a385610ab6151c58280a72a96075411281a5096a38e2112c0f30882351c6b98d7f0b4e21920eac55b0ac233bc00e85090a0e2e04a9f81090b82357a0d8c5610ab604fc5f380f300fd04fe2ae855b0ac233c42c780f3827e00740798673262a5d74189810508820fbc2b0855b14ba33e40ed81b127ca11cc29b8cb10c2616e4685872303aa2f9c925865083ab07543ae82768363156c2b0975d003a154c5f384550361076e2ad8561003a19cc341876303b607543ae81952a9e2f9c2ca8cb0827f00740798673262a5d74189810508820fbc2b0855b0e360c042a881f108e60c442dc87430c4e05ec0038bc908fa0d2411297390aee) (ReplayFast.packedGroup 6 0xa462086b72dda04f410485f318520d644778c2906b204f4568807d0046000c77e8c4907361bbc9e142098eda1dc401182b4840b1adc62084ff040a1db43d187a7189230a40af9445073a0d2c1a78248840b310427f8029127a0d2ca229729185100a614e823518920814614802918220d3c0fe8c40805300a4623823518920a741028c291cb22104463883f105e211c3f68747041100a611a8c49053a08146148e59108e22740148c40840b310414e82351892153410281d109fe042444c88970fc21fa49b98c1b053a04242c18c1106a60aba11ac29d046a0a4c22d8c288527310427f894726fe0d2c1a78c1b2ba2304211acc41188e0a742818109120e22643f0823515a10a366238357024223449ce425fa60e018ca544209853a31242a78c290f2a1cc41048c1b0e164dcc73482dd0e710926608962f183508ae0018c48833730a42488731053a066cadf834d1821066e1a5800703e2067c61e854104562d0c0cd8f370a1a07dc623422b86ba0d3c6238333182106be1a595d118220d4462387a30d3625320cec24903ba203a09dc1dd049103d69878493032d02ee4388e62816b04ec2548ce301ea000c05a842919ca309c67084690bde186c8bc40b58006339409d8c270952338c07a81170432001c67084690bde186c05a80bb22f210b444f419186c618ba09dc0bf01eb03d40c8830b0275064608b805d13d24c6a07ac11700ba03d498d8325008a097a07ac11713a206440e5853b04324e4c1b1819d01ea18c20cec195022e4bcc2778509101904ee08b8e9513a206440ca81cb0a7608649c9863109de1424406836312ce28349b080830102177411540c381861d5474a40658c7e206445e92e9070a5a3a031c063037606d408b833f00ca350405a819c80c702d403280070092018c372813b08261d6209dc06300ca1bbc231800703820a340d740638526018c08b80bf0db5018e0d081bb036a045c19f806500c60f04b4d406386c2068405a81bb036a045c19f8065000e01241ba8bcb1b0604ec1b597bd262a018a149c0b5053211a40d090f705f65e5c14980b5009211a40d08065000e06d40dd8a7b05de1b2c10042fb800e06d41838d8511020bec42d42ef822e1344681413b800e06ec711813b064e0bba032c065022e143c23180650de2001c0e084510f0a0942032c507036a133c0dd806506c20de421481ec80cb0c240dd81b5000e012405a84d10402045c6c180652b9e0dd2267c049000e06d40dd86cb040202d426843e980420fa2054c4f729be4d7405444c186f207b219ac007066a4d1c4ba44ab842e085457f410f855a299201fc10f114100ce019803f1db1005e3d1801682a30d640a84425884a32da112c4f5044904362f7810c801f003c79f44a9822e2ad2252c7971aa10cee0f8833a87db00bc1f6424d8b1a09320eac02f03a912762db8f2083e71e7c47540f983e603e21c5c3e10b7906febc981be841f067c1c54151841e05421e1c3c3136106b601781ac891b1e8c49b41df825e077a16fc0070b7507e60fc82de81f3079c07c447191c239140ec88bf112d11beb1896c10d821af42cc4455ae9200bc161444183363cda212c6c1084901a609d8068887715249d04439a60610be017840f817e279a204c54b2c52275c2b44403864a0f7c77743fd86ca26ca026c09100990fee71f912a87db011400843af875e458c8b5849b22990f9e109820d16f50e161388384860f182c306830687c744c477e9123224e17ec9fa43df8092013c4f3424d8afa161c126891a802f1a6400b421b843644aa147c28f1ce23b7c0168f66812f025c69143db8532552a1ded25b1dee52da1d5c45f08610ea63cd87971851091e22f8246873f008c040816702ba0254691439181fa24021bec01b06fa18d21c6c09505810dce20f870086930114027817e808305fc0039279008226521a3c4c9092508861108b1083370204041819a849726e402d8bde835b092c0d6433d884e108c00842478586091a19cc0ff2bc90cde70b856e85c7276417142e198d60b8219acee90a650c8e2078b670d622e3218fc76d1c110c4e10a867c860b0ea439b42e195fe0d3457640f3903a03ca168d5532af90b1e42a92e085671a8c07242a786c25d2214fc4fd13010a6e08b97768483090446f876506690a3e01c8033007e3aba13bc34b26062362112c1232b8908760ee89c683f708741b98dc51459078e0f384ce83ab390c00841b180360b020c7c215040e2cb20b0d56d1195057e620967f185100ae05d80b5053600aa0a3cb171fd212c48a540f182ce03c20a0cb612be104a614c897f14320a7a086c2150f3201f4281835f2cde536496b876903ba075c0a04067a4c65c7a02fc2c50252165a025c15f02ba05840084003800611a403340038006008c025869f0d36075402f83171a79017e001802300be0754025869f0d3634f202fc557303a515c4c680030046019c025869f0d361a5c0ea8633000e4b9c1a5830b06ea0d2408681b107ce43dc2ea822308c6017c147410d8096155c34d800325ce0d2c011806703aa18cc0fd846300be02360308305011a035683284bb20b5023615480d522a101867e18ff505523f9a02fc6db000b04347aa400380ce012c34b81d5022e000c18d80050aae045c10c9457303a267ca549331064e0f8c020862f00c20d1a002c1d5022e))) (q (ReplayFast.packedGroup 6 0x3292003c00705a90bbe00382ee85b7001c16d4557800e37e2078c00701e1011e00380468923001c248415d800e0572220c00708810ad600382b4802f001c00b43e9800e0fa21c8c00707210e7e003839e81c7001c071402b800e00aa2aac0071df10d9e00383668543001c1504547800e348a29cc0070df914de00385de8a63001c4f542f1800e0bc2297c007179114b60038b6e8a57001c5df4525800e14e2285c00713a914160038eb281fb001c07e44dd800e29aa268c0072ebd133e003871e88fb001c389445d800e197a223c0070a4904ae003812a887f001c2684427800e11f21f0d12320b6099c7804395a0d6099c787438fa27e09b477f43438b6e17d216ac23b093a0b52177c5bf2a7e3a3c1a142a3811255140d185fb109a214441188af087e0a8c75141b985de06e21c2c67f2a510df61ac939486e745443979152869f45e48bd872d22e50af61ca838f061e26720d3c6650cd20392087c10f034e51da04cc3e10f89023e047809905790cf61c2835506b6321219ac11715210a2e621835b184d082656b834d15b503c602180f081732a1405c41818e161172032c0a100c905a66668c93069e2e1a04fcaef16020d3c559409d924a5d2204bc0510432025c2df816702d2079c22f82090632107c22583350206193204bc05102d605a41b9406b86f207b2028c3710a1a1374286800700a201ac22b809f0e0202740408096813b001c352809d063206c4008409f80d60144286833d000e16d42f88427039a4b043528445088e0ca4383888111ee248437f406b883e014428680070e020df447b8421000e0604352806b1a82027c145801086fb143438080510632001cabb85bf0b0e0df421086a52fd6004219ec4cf061a0c441b8850d0e020cf427bc46313cd133e28684f706e2133c0bf44f786161376210817e87771dbc26e83ba89d3000c5f144e789fe2dfa271c02f11cd1386017913089bf2a0c1d38d88829f053c1ce8a348917284c0df43a98f3e0ea461543e18bf617241f0859d114601641f088230f56122c8c29744899f109c3804491ac9234845f444718b5208da22dc34514de08a4a2b8e8e87b3253c0a043cba79e21cc9d043c58dee152c12485c51985011e2ac844d008d0f061408a3285ef5564249831c85bf10b4214837905be05fc18c888485bf10b416f82f708520de4008801b045a0afa16fc42d08520de416f80bf00210b7e216842906f20f041bc8429085a0bdc00885f10b663c1c83182b10b9e0c3cb7682df178e44ea17bc42906f244ac17b83c5093a418a1e2c42906f210b41e0c23111090bde214842d05ed0e6e38d94a2871b18fc0648312870b32441a68cca86f30de42d986ef079623243504379862e107c214814686bb084c10b8ace86af00bc49282c286a3119c0a343438bbe143a193c0cb0c7a4af49f7431f8196194a183c63f0f2e196217dc5b10ea616dcbe342ef8d724c3215aca6325ed0abe064946e852707f4b33428d8eae1d8432c427d990e1ac46684249a742226c3e98215265609b469f42358aea450a00bc73d002d08ae1389586844b04c414d420f847e1032104c50d06e2299c0084205822e285a0a3cb17028e4532020c11704324d5c02040b998a62c9a059c0b901661cd20fec54d08e1057600d808102ce05746918327071907ee359868083b718f43ce94ba83872cb45b683a31731002e00594be835f045c0e1419b8a420f120bdcf89055a450a0afd79703b500a60af8b43005230dc620821109f2066c354817b189207443ad868b0cae2cac44c8c2918220d2c441858329fe089460d8481187a251414e938d0aa60c7a0bdc1af1882066c3cc86c502be2d0c0148c370246001c3ad850f18521e940fd92e70e360a74146874f0ea24e746db8c110d2e05ec514834b06220d0a0fdc15f1686066c0148c370eb630a4362850f035e310427c8c3d206a120c29e8c1b243e5aa44a441af805230dc0cd86a902be2d0c62084f9042214ec2a89257187a226444182248337311cb768029186e057c5a18c4109f2366c614415f83360a74115819b053a31040148c3709e206bc614944502be0e7460d8a7906b6311a0d7c029186e066c14e8c4109e22b446ad8c470d52575444c88951106222c0d78553187a07ec2ab8c4883f7120c278854912bd06be6ad8c471882045c0148c37201a603c60d8195206a30f20cdc1af189250ac0148c37188213c40d18c2902be066cbe641af95a2081c0148c370a9e31042788e451132226c44188cd0fa607ec62386a90d1657dc0d792b503ba28920fdce451142212472c8d5b185106be0148c3718820f6461e84f10d521a2c26c89450902083c60d4029988207f414e8029168607ec2a58205041230a44778235188e13f49a581af183507f60fe8c40846b00a45a1850b2ed108260fd802928562d0a102c54b03f600a45a186c30d6e30446238205285630a2102c35111dd07f600181fb98921524624820503fa0a740fd8c4709fa08220fdc20500522d0c0fd8c290e6251da104c02916860d2c4e089bd1d5609f44508c1b1092574472c8c11185207ec1aa8c4683fb0a7462481fd185200a45a181fb0a12311c27e836d225508160148b43040a0d2c477836d185108160148b4302fb086408b81310a1205f2014cad10052311c620821128b6226c3e9835f00fa529ca6c4029840a) (q (ReplayFast.packedGroup 6 0x12f478441359e1e3b1425f8f00812f0d2c0bf8caf110a1754986848d05b6025c1f0813506420e52246c34b195e17544878a2108db0f841cac4b3072911a611b82be88cb01c41fd444188820ad4a614457896a12c4211cf7d08be3e0a1edc02f05750ae615d802f20ce0f6c8b684631f0a45ec15d892502de108c22982b887b7419c2318f8522f60aec492816f04ce3fcc21184bd07b5108e5ad915c87c745ec397913e87b7114c8b942bb8576117c20e83db226644ac257912c87b710841368f0f1e0e12bc78443d99e1e1cb478442bb883a117c8bd916d057312bc8b942b7846e0aea158c5512d5108de11b82b1056e0a6434b802f2e920c3c11a85c10342118c228846728ae00740a381f70852116c0f6872924b610ac1f188d90a1218ac95542b188ce08dc15b82b10342118c187816f0b82051c00e8593062a07dc33d953f1b925e3c15c8499225a143451a42b98e660ae425d90ed222a54c489142b99fb63f8ca988fe4846f118c15c41c1924a08dc21581c0846f055c492831714e205bc1338f0f08fa00c411b88010ffa215445783d908ae11b48af84d724f50f66467915284cf070413383d91e22108c49f43d9862e08c4155c429195d099e118816f055610a449441c1883a070411884291e310706133846503820f6c1ec44658462239caa5426782de169425c8267046200cc11b880110aa233c784426782de0aa489e416f84ce3c34234804302de008a20dccb90e01010e8b7804322a2099c2108f0c80870b941338f0d08d212cc8be8465093612b48b391750bae19cca90955901ee010c2d9841b1bda1544a9f88c32c911196259848d22f90b961338f0d084211a4215916f08ca4542133c2e509c2099c1369178891b0c5c23442e584ce01c4b5d4267883e4544234842922de099c898802f20d255bc42b8803091a107c8a8842922de099c898802f20d255bc42b880306f20b948be426788d2099c834846586321192246cd4b08fb018c02481a105321b8c87b42e59f0e0b948a0446988d211f48bc848d06f2248a23ec4cf08fa48fa267c02f08d11236234802f08fa41a420f8f0d04d645e2234c47d1e1a44c4234916f04da10a48bc44699fea11a4246841f22f1123623e8f0d04da44c223ec47d0842454223ecff5096a10ac8b74469896a4542232c4b322f91186267853508a6149222ad589265e1aecb19444f86f210a43814449984e2b3c6188c4500fa38521a0c5dd27ed02161a08084800b353c00884ef000a3bf21fdc3fb0749031e06380e0881341a482c872f20d50ff601783ce87db032c3f543e9908e20fc43a92c927ae17349da43c996f202d45ef43bf823a08cc0aa43bb820a44ac1fd8149074b448c2108efc8733230c9a38cb308910c461fb93b685f71a6c3d194fa84f71a6c3d1874b08fa123211ac69b00060e641888a11002e141c17d834b06de00bc3d187d70ea626ec37c83bf0a7613bc233841d13ce239c11a827b288a2f421ccc69b002e269c23e8daa81c7038c57c40f5a62a03d2054c799015106ae27f81aa86cf3b5c56e41818746060219dc01b07f90ce600b845480d3034c0344311802e26a217dc01713650a6e492896e84971dfc1dd40198b660bea009c01307d1003e00c800e841707a419d41f984720fb20fbc1e903f106be0d08a468357082c20440278532009a07cc0f9053629b40d740f9835602fc0d5811703ea13bc1b1802f06960864001801708ce071c26b80f921ee2a4a0d5c11703ea0a440e5845f2615050e1bc88b680cf019c46a411d80b626e42ad824a81c7120c57b409da74a5c7a00bc01b01c6005c2c28461013a1194b668251262a141c2848786813b16e428e40178286005c08e80e30c2611a4214842b0356029c5898b050c7a027402d8afb074a5ae20d5c9251ef23e141368eb08287005c00180e3124a2afc5fb809d17be084c2148be70c7a0d9c2d78bf8802f050c04e892508ca000c07184ef003610a4227801717c259fcb2893e506ce2fcc0fb8bfc802f038c2148003028602744dc862709de184cc16958f1c922f64450801710925ebc5f5414388d20474071820b08ca13bc309854b26fa3e0c053809d15fa60b457a411d8036047407184ef00522b3c001829d0c26082c0d5411d8006006c14e802901c613bc4928613023a5c7c44d88bd08561954232854b1e1209b4896411d803600a4071811d0a1a310c3cb8509186a13bc492861308c21194313862d08d230c4a8688bb110623340a1825109020a4447f84dd181d050e00d802901c6143462187970a1230d4001829d09de2494341974929be01fc5e9831109b90476309801b01c6000c014829d040e10a408e8c310c7a027461396b5124a0d9c6e0411d81c613bc00d802900060a7410386132d121da4c16879d082210ac2148461023a2494084854b033a0ce406b8399250e4b1c0a185188733000c00d829d030a0624617844f06010ce694f81d90fd5047614e820709de2d04c168b3c81c7006c232846106720ebc474814701ee54841cc83c90086047404080e30a610f2649280108673118400d846500061614b7b83af11d2051c19c839909a20f2216dc64905b5005e492862d002e14e22bad5fb28fe109a2b9c925005e118c16145718aa65baa2b0c17f012e10c22afc1a100360afa2aecae300062ada2adc213157d0b565788cab1b5a) (ReplayFast.packedGroup 6 0xc1455281751536391444b88c7284a2a8c0ba8a9b0302065eb768ab082eb000c5598175003a4c0c2178a9c82f7007454e417582ea2a944548aac82eb2a941d98aaf0f220e9c1ce8a9d1546005c55681550a9205d4553856d11de18f438a88950696414c39592c901ca178c3638ab102f609c4140944b153d05ee0c982bd058105d655283a7017e2a720b3c6a909e657da0a5c6ab0d2504a605f8232824f041c3d940fd84e20132063c075018d03d6140804c81e31aac1aa85ef14b103562fc87090e1a235a069c48309a903063cf863f04e6237c1368458817b18fc448838304ca237a053c0451df90216b4a928d0652049c247404d856e0afa025caff19ce1444671804b19d601345f181fd0a9a021416280a7195a59a430083cb1995029e042804b19d62bfc671804d17c607f47088c2a810b339c62f8aff19c60134a658be2809b06540258ceb15fe339c67180170aa615249d08899113621f445e8ccb0c7a0f2c6d78433185614cc05f8481046611cca7183ef14ee130a025c4e919c62bfc673804b060210cc665854b0795012e2a8839b0332012c5be818519ce338c3ce84ab15fe005c3a9868329c6152c084929f098e02841f784730866076c665404b99c6005c3a9854b0aae07c40f395a508520ff40f881e72b4a10a40bc83190c990116038842b07f6008c03883a507de010400b811702523992020c42b0096010418a831908c9008601082be8083013402585c1062a005c0538041008a077c9b0812f280606b407e844d08b50116022933f010902be5b28aa1071a2d22046c35f13550106026842b00960c5418c808d0d8a08dc0388023060601045fa96e32d6e1b141708963101e032c19e40a7861e012a046c04b061e0c0c046409599420d4c5cd409195620d4c576408d8096011402682370b820c5400b8023011a077c9bd93612bd21e04a0183910d421134a2b408d80960c642158315009a008c0208237084201842908497268e02345fa8c3f0442236c27896b6811b0134025831908560c5401181e3084239544768521092e4d1c0408041046a066c3c68421085601c414a964b157232fc1e284f12b625b7c03fc34d0b8a2f02030c42d03d901364a9804b809a011411e857d1c8600bc210842b0e0607b47ba80810096059c2a38255092e0c34088809514861dfc736404d809a014e210892c809b0e7c2af4049803a00a2013c1170389007600b802700a60a642278049004e014c00e83171b01012603f8463003a01840b78467011a164a013c07f003a43dc0488299004e0124bab846304a1012601380a72615009e03f802708c602ba013c07f003a43dc0488299009a012423e975701ee0bdc01381bb1d5210fc9e9863701a60802057c01d00c205bc4ee82a9273d029e231807f803a239a029c07f003a005c473846300a60d4203fc053003a005c03090f711ce05bc14c846300fe000c50c846708522a24046c2a901a901fe00e801711ce119c00e801711ce0a6487b846300a6142428696cd017a3a3c0ba8165061636140cb825f10b2559408196f280db0d2ca224053822e005c026c01d0532239ca4a90f6803b007402980170342013200ec053034200742158053002e05bc03f81a100da029a03fc053034201fa010c0c11daa008414b4053811a005c0298299005e144c54640538532014c0178e85011b005c04682990a2602ba046c08d07d602ba046c429015e0a6421580530a2603c4046826d18da453a078cec504da3fca057c16f00fe007403680af055a10ac75840af80da521400e406d80e201b41c7408d872a3c0203fc429003b005c47380af003a107c07a401d805e03c403f801d02fe0c6415d80170e8202345af40f180fe007414c8045084200bc2c881ed047a4de412a812f161e3dd40408017005e03c454540f581ea01fe504807e81eb03d40a584b322860ab403f414b802e1d0207acf7d1f1212cc7c0402183ee19cca9f85072aca0cb407a802111f60caa0a0c07d162502360b782ad09663e2200ec4ef011a0a640ea801c814f3ac41568efe803b007404683db002e1d0400e801702de12cc0bd401d811a007418c8f4f002e05bc1568fe6803b0074046c01711cd007600b801d08ae04140b782ad1d19007600e814b002e01360178a8c803b01fc22b801d055a013405384b5011a262422f9134815f0a642c8408d9666186c597407f802e05ba026cab30c362aba00ec01d009a02bc00b802f04f65d2400187530d2e0c64046807f151a08bc225841d12fa18ac681848f03a62af2046c4630039013600e801700060a64026401d802e007447380af002e023418c8752811b00bc00b80af003a0a6454589ff002e0a1405780030e3a515c4dd807f151a58bc117401d815e000c14c8b6102820fb434b808d2ec60e6c24a801c811b000c14c8141015e005c04643ed80060a640a096cd015f005c0018467050a154411a88e7005e2a3405781d31ef644ec50183f283a7005c0b78003055a3e04501964f29c502be22f855100060a64233853b002e05bc21584110852143c36e849903a61064aa880af07ea29f432783ec8933132436e851903a61064117861f2aa10a162719748809b43dc02688e680cb019474c40b3801e02cc15f82c3050a0a0c0d6823b04721412246cf1909760f3a1cac4bf1e1d0d3e0018ac086430d3c15c42db9d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a66708791009600f457d8cc70196028c31e805b034600746138b79043e01f44e393b70fa21f343e787d507ee1f8496487e9118219642f1854f038a04249b98cd1195224143e3888d024e25ec0f8969511d9028e02d8afb0a1a141c5bc8cd100fa271ca0881c481171ae49fc823f28060b9c67087910c7a016c57d8017064e21b421988c111721f54964882f26564ed4734807118b632a42b082b505fe017a01ec01d184e2f7c01e8ce100962bec1e4820d00fa04f4663932b276e1f441fb87e103de24143e38ac9023e506c40a403d95f60f24106807d19c2012c01e8cc726564edc3e883f70fc2054c08f81230f8e334201ec04b003a309c5ef83c915f601f41068ce1020a00f440a87c70622331a01ec10519a2022c41683c9003a309c0258bdf0c662bec106807d027a041c01e93f1014e1f7c011836510fe222c77f8c87014620c40b188fe807b334400e8c2700962f7c57d83c900fa04f400b8ac900ea08a424986e1002e010411b830f075a3b2c2298553007a120c66c408b803a309c0258bdf0c66339457d83c9041a01f409e87e5107a4fc456480750666022c65440a399ca0414045d77d0ae2336203ac133026e155402e404b80962bec03a8207041a0f2203ac04b19c6007457d808b00ea0f2403e835f0a02028c46987e50faa08740ac40a387922f7c61386d70d1618cc67240758096338cb23808b0bde2bec00b80b516f201d42779365198e3a4445d88c1119a21d46d683f71c4658ccb5b86a30ede1ddc36986830d161d346724075809602d45bc808b19c6007461380c319a21aa4b2385ef147a28e457d8cc70152032c748832700f201d445d88c1110623343ea8875090a1b4406f8dad0d061a2c346868701460fe467287b92de21fdc2a8843519b1030e02580b516f2338c57d808b0a12030c45d88c1119a21d40788c871c46398c66340c38096338c0458e91198d02d60258ce3011604f405a404b8116005c00e879d018604f410894e32b1e226444a889b119a20bc45e804b0bde0d7c086895713f212949b186d915962b9c3458adb15ee1d7c5808003009a149c55d827115e206ac1c480a105ce0d5c946404b8116030c108813d29c6563c44d87d311321f8400e804b1492293457f80c719ba01f44e3853d01ba0774062819d0216054a061c08b003a030c097804b1492293457f84ab19ba14f49d0889510e2059c2f685e70262058466a8ccb01ab120c29e93a111361f4c06388bd112a222c3ce932b2a0a0f2ca868079011203542a2852303161eca0b0caff0a12388c7318cca8263022c061812f0f3a2bfc0258cdd0a7a4e840b385e70bda226c45e889510e222644418a4d1492007464583b702c233540988509199618f46d683f709d6543406a82b282cf2bfc0258cdd0a7a34fc665416189e20f72097c12f02c215242a58b0100062aea0b0c08b15ea18f427e85ef02c104be045801d042a17bc27e971f12e65ea4b8d889b0c7218ec345868d0d0e22f46a98a2f1456235a06dc34b003a259c2968d568187022c00e94e316fa052c4a889552e3e17bc44d97a92e3622f431c863b0d0e1a2c34688d71aa502d657d8b79135a331a058c5e307ee01c41d5401980323c82054cafb016a331c08e87f28117339cb238ce115fa0074014801701162f8405480b119d21524061950b16f601f4a6c80a703ba00bc4df80da8187152408b8205026201c4041808101860a82058c08b00062f82054c08b17c2000c6738cd30d52022c5f08ce115fa0854674819b1656045c10c834b12c65bf4097827e8117338400e802919ce591c058808b0152258c0b38afd09fa575444d87d3042a2bf49958cc882cf02a41a58cd30d52152c57e821504da4ad4341868b19d211bc0f196f08153334c35480b10a962bf427e95d51132233441582150152059c3418ce92de2067cbdc9503191210940f1c55102f5067e57e84fd2baa2264466816719d2220c053836319120f742a88cda81632bf4a85949316f5022e6708ce70a962bf427e95d5112a222c438882f003a1424045834b12c654b4ae88139251a388c9448cab058a0b9c66483f70902579c065847b08fe1d843008388811714246738ce115fa13f4aea889b0fa622644668215002e44ac0178363191202c4a46808b19d21a0c48f96331992496c06584d301c1049e0cf8e1110ee1302085c10b024d077e31e8dad257621b20cdcafd19d2339c1f3868b0335075611b92cc80bf17cc54b805f28110716091810909ea054a0cdcafd00aa2dec6748cd300fa13ea0cbc68306e21c020c0cabb2c1e2b9a0bdccdb19a61e24655409181220d7c0a54175867e00420a5caad02f6052c552817515360c1411a8ab282f7052c5568aa503021bec477414b803a2a74556817b1556066c5598aaf02ea1efc0cb8aa3284a160c54f8aa1077218fcb768ab109fa052a0cbc19b156605ec555870902ea2a6c3df83a32cca065a0cdc17515362abc11a8aad1562241c27e8899119a03c41538aa0830305ec555817515361504556417b82f62ab40cd8ab3030207120e9ce45112e231c3f48895105e153438583a31cd24dcc16e92f4838b05d454d830515490606b76819b156605d454d8e45113622f40c08a9f155e1294558418183022acc0cdc71b0aa24bac5528aaf002e0bec5588aad072e2a9a0ccc2811a91060655681751536) (ReplayFast.packedGroup 6 0x5f24240889d0a7e009c2778af50c7a56740458af717ae1032045c4cb099a11fc0f080ee806b08d40254027809608d4045803d04f200d408e8027098a15ac44d87d3112a21c4025801d014633a452a8a5117ca337c04e8b7f014a335c46183f71b5a3332052c89b0fa6031c45e88951116151474180d3051a1c342ff85ed0bce03543f740a3806a009c01e8279023a13142b5889b0fa6022c0518bdd013a2ddc013803519b6022c01e8279098a331407895b08147022c01e8279006a047401384c50ad6226c45e87d3112a222c438804b003a028c5f08985014a2f64a8295b12a1a34fc6d68099886e01e404c40a58e125eec28f81d90902120c4e38bdb2fba2c9a051c035007a009c262804b01461564286916a814700f413c8035023a009c262856b112a222c9f696710116226c3e988711d12122404e8b7b12a22dcca8295b11a7e36b421b80a50715027603e813b28dd022e01e8279006a047401384c50ad6225c3f488951116012c5808af9157659c40c4848101c65f740a581e515721d1c0c0835315cd00d6013803d04f2005c00e80a3006a2c0457c85430ace225444d92c910e2222c45e808b013a2bd431e84351196179c05a80a9159602fc4458919123a068c07a8af1076a579c0d387f90f9602b421140b5816a2b6a054c035003a2b2c05f8017009600f413c81a301462c040138af90a86159c44a8871111602741f78af5086e226c45e808b290202a49d780e30a0e3e02054c185031a2bc414088ed058219ec186830f13ed02769f581d927de2bd201ac035014600f40258ccd2e3e226c3e980cb138e12a45bf40358146009c01e804b006a14fc04e40358096028c01e8027006a027604e80cb19890276b8f889b0fa6271c2548b76806b028c01e8279007a012c00e82152e3e226c3e980c7112a222c0d1809d03b2077406280cb275e28bc515803509522dca01ad71f11321f8410a807d02a636ec01a80e90f650276b8f889b0fa622544458871042a068c04e87eb138e01e4254895116e6076cc168d3f1b5a10dc04cc0992a89028e013803d04f2012c57e8ce919b60854a83889b0fa6332406595b128de01c45bd8a79040a05ea045c5ed0c321952033c5530251009e01e801d011602a4061802715962aec2a980bf0a923e0a013c02700fa00f4045827900ce0c7c5b94067807a02a404580a317c2019c0658bd8818702a40138b0117ca01f40518b7e8153022c01e80a919d22c0403380cb199902a602d808b007a09e475580c3299202a4664942718ad02a601e808b018653242a6801d034609e461080a90fd607649ea40c3818600f2045c027007a09e404580d700b6037401e808b01ca035c75588952592009c13c801d020e2904522966718ba3324655822b2895041e03e803d1d56153402d942718ae2d34078c0f11a7d039613c8ce916023184481971e81af009c04580a1007a09e406b8abb0aa60efc06ecafd15b618fc01e856f2cde22541328d6d15e9035e0258027011600b4288803d003a01f406b8be109522dea06bc279042a15bca1380dd18ad022e01e827901ca009c045802d0a22007406b8be101ba2f6206bc03d003a035c5208a45005233a4b3381059c2232aa06bc0e501ae022c08e8511007a09e400e8105199a18f4a5d982d2f5217ec37385ed24d5041601e8279023a15bc44b87e9004e022c025850d00e200742a680f11a7e3084708976b239a3292078c04b0a1a09b41b8912a81af039408e82c5004e144401e8279003a15bc44a8871011601f406b8b2716fe2dec59d8b7327de1534c168dad086618043738d3f2cd2219c5b587b107821abc1a395228117047401e801d15fa2b2c55d8bd515ea18f4c16808b2b3903960138511007a09e400e81a3014603c40aa891d12322bf45658b011c222bc41da870b015a2bd43e2856f0c7a60b43d68823112a59bc07286190c2a1b9c43885e711461ab423c40f1834600b4288827900fa2dec5b980dd842a18f4a5d982d0aca1b9a051c4a90095009e01e8279004e56c4664803d0146009c07882792b62085400e971f013a226444d81dd0fc21f4c06e80a10aa608cc6108b7314ee054a078c2792b622f62013c0a3007a00745658b011576065405f8553004e008c2a48f08814700f405180c396023aac44d88bd003a2b2c57e805b04f2030c57a863d305a232c045cafd0bce2c0430c82c5123a022c06fce1115e1022eb348945011606ca061c89b117a22549648afd15b62bd495980b5841e4ed2051c03d04f256c4666805b009600f413c856f11361f4c07080c92b62007462b82792b6228bc2a6856f11361f4c06e80a501c203140ee81d9018e22f444c8883034633245158c21015209d405a966f27720a343b286390c761864bc0959909b2330c28384bf014610b420f8f2a816b178c05140a99c225b7a051d5b1199215340ce8b730a1a065c4a28e111949022e34492b0807b012c01e823519c900f601e804b003a02a41b88ce10f222bec66380cb014618f461380b503be21b41fb88c11172230c045883d2592334413e897b1d12053466c8e11195102d61b88afb0196028c02d8c2719c2005c2f18701016a0fdc9db8e3300e202844f0976a816b178c1b88ce115f6032c051805b184e230c2b08cd100e2011499582630f9a4b24417887111164ed49e78e8918b633643008e113009)) (q (ReplayFast.packedGroup 6 0x107c474408588522394013841f0aa606f4042814f13e101fe214801100ea5bb40138319147e08d400b8469061a17cc0ea83df0be2107c2f1808903f6592479b937b0aea3764b3a8ab9197e23a429d88ef1a7e01fa044c5f10be6005c20f931908e6104c2ac849111863cdc285407580ea10a400e841f1cca11b471b40758852004400b8b0b07420132034c52f09d5019e162955480cb30545a38c4512ae312a02dc09506be250a02cc02916822d144b98b3c80730b34a2582cf019218fc583402d8a96152401640018002016c01c80170632135a027c16f00820c64b87826d07b100e6032805b085200e403480f70496016c18c8017082201940d0804f0082000421489f300b205ac284850d08aa4c5404d8443088a11742c4858106f61d4ca89836b13b2192c3d482f080b3005c02d81a1000227cc2198069061a0164020806502de29cc03380f704960c6402784ef2c92000c981924b178a0d1404f8a8f03b605a2034c05b008200040348f091e021284782406980ca0004034912d22461284894406984da0162033c01d0c4222cc42a8067224609b47804065805e016e21582ab00020c5c0e0906b20ca10746874059885610a402c9067038232ba02cc429083a453c214800122e60c6425c917a80730c6415d402d869e2c6a000c05b08be0684020801702de10a400e8001229e3e142d38067007211348ae400188be1044226801714e6016c0d0804102de093c000802d00ce213403287ad1e0655f48aa402da28e3c047be91450bf602241684001849e005c539805b061a0684020816f003a01a46ee91471e023df48a291150bf600b404485c900b211d423b822700ea1f1445680ab2a8a4a6431180d90346193c39485590a221b9c43787bb001a1fdc07680eb0cd6199c0004075844e01642e487ad11460f94a91865d2292132498a406980b60684020801702de019c03280411e0609b4017912680cf4a444678eb080cb005c0b785fb061a0684020801d109a1eb401c8eb11eee3dfc11385c92a46228c264865d0cc619b418c93151f6900e642b87cb00720a8a02dc01702de0074215841d08ce099c147905b1ec24a4442b87cb089a0a8c82f405386b609ba028cb1915862c542d092e2809701f46bc403d806a009c00e80290752000c01e82cb108a22f40258b451d222cf2025c01d004e00a41d482cb108e227422486db065d00f601a801d00520ea4013835d07a200f402288e509de10f4449403d822e00f402980f8807b086408b8003006a009c00e8683038e06540c9890d11de311426f8114806b007401e8d4f017e0144025803d003a353c46c80350696016c92595eb262a0ebc4f385c3061a0c640df82ba80b70144025803d003a353c46c803506960ec402d89e706320c3411d81bf057610c4a5b81ec80b7046c08980d1036e04dc223828303622794186823b049a17d422992ec80a300f401a850e809700f401a850f007a23641a5801d1a9e01d4af58003006a02fc2b88d0313ce123c049823b0d4100f61a580db08560cd201ac34b02fa0d2c00e8d4f00aa236437d928d006a13bc2158a992e3e226c025803d09c9012e3e988d906964a3417a801d1a9e1bec02a8017004e0194161855500d2388201ed695061a15c201ad28d05ea54b400b92891c465e44202855505860c3411c81ad03963aa42948a74804f00f402d804b004e00d40288067042a09e400e853d2742509c04580990a7a4e8444b87e9112a222c43884f109de028c6118bdb19ae316404e8ca706e21102051d7dd118612041fb8dad199a59c45ec4099811600f402d804b004e00d402880670a7a4e8444a888b10e213fc27781ef16fe2c9cb388825090236b41fb888c811700f402d804b004e00d402880670a7a4e8444d88bd0fa62254445887109fe085413c801d034612a45bf8951104a36b41e58d3f2a0a4cac04c950c80cf144410a827913a613fc2788b7b19a65f74461848107ee33242b680cb112a226c25187d303124cac5f080710409014601e805b042a00d413c802709de012c00e8051148229140148ce919b613fc2a484f116f6334c46183f7199215b40659655113619143e98c5d265601c41128be105260412028c01d007a009c01a80a300ce016c10a827900961524278856d112a226c43887d3011602b4025821900a2045c01384ef0aa6051a033cc2d19be019c27340a3807a016c10a803504f2009c02580a317ca13fc2a584f116fe15b466b8895118602ec66640a3807a016c01a80270096007421d8895113621c43e9808b09e202b40528bd901462f6a052c4f10876225c3f4889510e2027405480a4815b331466780a3814636b2054c4f10876226c3e9889510e2085413c942709de02a446183f71b5a315c7088c20815308546618c2318b24cac6d697430162066204ec549042a0e8c04e40a585aa329c051c3f7118502763859373096e4ea2045c027007a016c412863d0a9220cc01e805b042a00d413c856d112a21c4063802703de132441293cf2a0a34fc6d686e70bce49d4200405b804e00f402d84f115ed016e025803d004e016c01a8b0104f2007427f814b11862bd41fb8afd0c7a152457c8acb00ce047455d92e31c1e2254067887115b611e4300966901bd016e02d8abb007a009c02584a909fe052a02dc03d006a2c0402d9507112a21c4384827915fa) (q (ReplayFast.packedGroup 6 0x3241dc809d030e04fc3e682ae80ab000ca8f800d1a0e048c004807d013a05643f187d3055d012e001800d013a009c3d0807716322e6c683951f00aa012a03bc023004e000c6808f07288a09b41a5805f22d9000e03b8003004e13fc6cd400380f6000c1b7807880f7141c001c077001a002400b809d16320abc3e887cd0fa620ac964889b00f61b0c04384ef066e0cbc2b480270a7626344f18003080d021e004800d00ee027458c82af0fa220ac3e692c900f621c471183f727ae33ea03dcb1900b63284090824080f3017c09c81ec80ef00240a580c9001a2e6c2648049053202742838b8300ee009c3d0807b07a246c4235883f07d201e49648863046a512c3e58b9d060a54ba03dc34b069a5e445b24077801a2e6c5c185070092002404e823506d22e745b28cf310362274a838e4501490036004809d0f32028c05484ef0ade225445092c910920034bd7802700ee2e0c9da8cf3047e5eb45b24077829602743cc84ef0ade226c3e980c901c201e446a80c712ca25a444a92c911322334441801717161aa4bdc93b511be0b343b086410c86021c03d826d0da21a0c056866100ee107421485d8815b1aa4b3d84d907fe04943d7407b8d5225944b4809d0f3215bc44a888b1132220c00b935326c61a0c2cf80770d0a19845ce84d90f4a1d4c3eb81d70a76148c5c840778fee1fbc3dc812509b50036051809d0f3202a4277856f11361f4c44a92c911322334441800906be0abc499892f015a2c3435481ff26a660a49b189092b5603a4330859f00f601dcbdc85e9276a0ffc3f788630c82033400640ad92ae028c004809d0f3202a4277856f11361f4c1578aeb12da009c44a92c900125eb411f93b5160d02a60518009013a02a41af850312ae516c4b6912b1136009c3e982af06c22baa054c0a30d8a002405480ad2a3e5e4409c805b2f062d92056c0a90296002406480a3013a5754895889511364b243e980e104c24ed45c140a98296028c3cc8009013a0d2c5c180a92baa56c444a92c910e24ed467993d704ca2d941fb93631c462e2a054c0a3296502965c883cd165d028e2f780090c7e027427e966e814302cc004409f965e2cb459994cd0295026e688835f17290236254803c8113063c0a5406b89e644aa027c08d06be0d540574009809e5fdc0278089002e5bb4026806b0f4a0ce4ba48009016e555ca1e964302be0bf2035c09b009e022421c80a106ce027400b804d2dda02940b780a301520f541e9876d03ce07a40f5806b058602b404f85ef0a9a074cace863d18a102b611c823b00e20a2414383932bf60be418784270fce2d7c1f1872f04da44ca035c071046e01ac1bf80ab8b6634f2054c09b009e02241b38439014215340388017005e0d5c035837908ce0f3a035c01d0812118caa583731dc9002602780170f4a584cba491b50e3a002403540a595be01f45aa40a395c601f45ac40a1956e01f4590409f98ea2b845dd8c5518f208540e9409b809e5fdc04f80890136005c0118eff014202940548ec5034a3ac411b80a28153013c0118dc9000223d478340a5802e00bc1ab80a31d8a0c5c00084632765028e76c8eff02de00740d4803b1e1211c47b28801058e3c02050c04f17722adc590810d2dda2eea04fc04f0872022204ec2150422052a04dc04f01362b74106820716a6273c5db409b809e5bb46378add18e21fcc6314089803a0224603801d013600a46028c0309fa25ca04dcac7042a3012044d6ed009f026c013801d0112301456e804f095202fc0118b5306ae0df2027c08915ba009c04e8bb7009e2d4c0848150809f0224013809b013e013a04cc05f008a1b347f2404f8a1a005c1b8823500be01148978c7302fe32bc04c804e813f14341a5834d00be313c380937b2f960c3c2ed868e8113026c013801d01122b1c04f83590412052c9bd97cb067612a41738ad915c6204c55b409fa552211c44e809f2f9a2ada04fc00309522b8c0e8814a8113026c04e802701120e04be688ef09fe152411a8b5909522ef2044c359046a028404f84a9169e02245ac40a1ae7e152c1248c68813f2ed40448bbc81370274013809f0136028457094af18ce028c12480350a962eea051c02701422b8400e8c0707025f342c584ef177601c409640a1842e17bc1ad84fd053e0e044a3855c8137027c04d809c813f009c04e8add18e217bc1ad959718c5026e04d809d004e0e5c4b68b4e8137009c7108023003a2d5c5708c0700fa0df41c082c906ea13bc04d8a5e813b009c56f8c6f0426027463a97af108e227443d890718ee000c5dc409d804e31bc3d08adf18ca032c1748b5509522ee4182823518ed026e050829b11e502660f694b7075502560648e7516ce31ec03e838c8127032431f881b25921f5445c89c7060e232c5cb40698b6e017cbcb849d0126107c1a185d303f2075400b88c92e9227141e983d5035e07a40f5876d08e601a40b89315008d024e08b8093036a06ec05f81748127017c00b8093022e0b0c3814093822e107c2db8319061a06fc13b89f08117448c25991328113152412440858b8a272202fc42d002e017c0268a0e80bf017c116807f883e22da03ac5d106fa2ae202fc42900ea0c6420f8dd9002e10a42f9807506320044b76823500fe02242268a3f061a4cd44728027083e02140fd805f0372122c0a787728113) (ReplayFast.packedGroup 6 0xc41768041008a539c05284b5084202c2018c371001300c40048061004e00b41ac96c880c30024018834b0036009c01a835b03da08fc0308041016a13bc026838f04e20f1c039863f059e206c44e80c115863af458a407397fa2c646888ebd01921ba444a4071804e0d6c1a68bf505c25adca658ca080c307b400d8caf0102020c06e80cd2fd60642004c03100120d2c030400980120004018834b0036032c08880b5195e01cc0478556801300c41a5800900c307b400d8d8111b20354026400980620d2c00d803500e213bc215804d001202dc0678239025605e403080d5018501860138bf52d6e4d2c03040cf806201c4215856280e300c400d834b02fe02d4bf5831b0aae04040684053896a02c2018c049010e00c418c800122660aec9e440318092009c05380311fca014c89184b500e1014e04382371ef2448422f81cb083a014a024c573005e02c40248001062e02bc2598084809300bc0528573016201241ab40c5805e029405884bf0109012625d8467014500c60628509009200c411d80011fca107489184bb052e3a1489682b12a7d03160248031016b01040bf83190692006c2348111057607b421897e7016a0ef2024c02f0063103c04389e708c6033c284800102ca00c423380c500925594b5480ff0dea11441808979006d00c60fa82910061033e00d89e708c65fac1b180df02ae05cc2ab81ed0036013416b80fb019d037e218925b03d901c60aa802700e20f0a004c0f50011000e1628002809f0b140274095858a025200fc2c5003d0036162800c805b0b1401640dd858a0d0206dc2e30011003e007800881b3609400440d7839e002206ac1ad0011034e28a8008806300c44ae40d18062102a067c031093d0336162951c819725ac00440c7938a0022062c0312621030e3798008817f00c483340bd806241ba05dc03120ed02de1418008816b0b6400440b3806241b2058c03120b502be0189062815b00c483940a9806241ea052c0311f85028e0189064813300c476c40878062415a042c03120d501fe0188f6080f700c483e4079806241c203bc03120c101c6a229345087a01b60a08b9480a73f9402981a502962cc459796f9165101861ad834d19010156495802680a70eec7f24033841a00ca024c031210e00c47e784bb213100ee5ca85ef172d00de82c8031802e00c40248231195e107c0294031803a01b40248231007600a40b7807100020c5c01b841f1c6e015488a8f0122a644d401892a50cc61cbc3fe85ad115e1b142579273119245344da85fb2a52451a01bc317003a01b40248231127625043318a8900c21cbc231807b006e17bc2d6407180e2107c0a14071803a01241188f6308c60074024823100e20de403b8f6280e301fc02480710d6a09ac09a403b80760c5c0008231058602fc00e84631c6e018403c85d5010e0214bfb83611a42095a042c06d039e00741188049010a08d41b8954b1dca2f1c7804085804e01b40e78317003a08c40008e3700f201842f1834b00323b9455c8cbf2b2e0212043d30d27e60d8c6904079809208c40c184b304b900ee024823100da07d41bc96bb0b520b0c00e8223007611c44008855009208c41f884631e3101c6024845f00f209ac038407b883e0f8c15c4065803a1d4c26b806480f30124787845f05b501de118824680e3107c190406d80da118c036841f009208c4038830b195d01c6036841f057601b411889250612091a036c05306120c2c7ba842900c3012400e82311ec5014e00e954b009208c41f0404b9d1e54fc29b4049809200742108071014e09a4216954b229d0126024835700960074014802302da05cc0bb834b004e01c41b18371007a0a740a28843100a20ac0308029047e435c0298c392a06304a025c421004601c41b6804b00da01548a797df0a4101b613480a68097008c1b6804b00ab0074aa5404b884201c4118825b07490036576800d15d101260248071014e10ac23381570842051a024c42d04d20074aa58463229d00fe3ce945280670964157402d8006002404e8027005a0d2cb488847107e21143ea92c9117a00cc05e814a806700240018027005a0d2c00b816f0046007401f823f048609140f6840d083e0de428d802f2112060c01983f1109a1eb41ff954b20ba105c27f969a807f0024013809d000600b41a59691107e4b249da863f11be366c38884ef09f21034a5b820b04a613ac581402d804e000c0068009003e052c0f9883f259200b401f93b5161100fe0048003004e007c0a581f3108a22f41ac80a70f3a0994959402d8006009c00f814b06b2029c04e802703e6211c44e83592b1e13bc0a48098803f0024001863f013a0324016801f2d22029c132883f25920b4a016c0c90c7e030413082630625000e0068009002e012401f84ef0856000c013816f0002012c036802d02960324a228235173a01dc02f8055195e07b444a88a1046e08fc96488491d620b3472c82eb0e420a9203bc235173a052c06484ef002e098402a8895259203f4166402d885613bc1ac837d005a35c2036cb1906fa2e6a025c4ef00d9000e01f80032dda143a01fc00d007e2e6cb76804a80ab1e4c04e856e807f012c006803f2dda2c6201fc04b2dda0024064804b0006012400683b9013a341c091805500b6160c65e807717fa18cc68b83cd1a1a07440c6803e80ef)))) (q (q (ReplayFast.packedGroup 5 0x860098015004e0024024805f093a07d400c88d9006a02e44cc835906b60bcc9a64019883e10a410d40158036004c004841f085200541ef86e12c9202c4057849b00ed00560048429083e014a009c0490a5a04f4004805f0036004c11d849d004e5e5c86483430a56174c9a3804d01b609c4bc282e500e2017c20f80a72246015c2d387c129a210a4650806b192d004e004804914d2046408880130a5a017c00d97eb006e000409581cd0fce00545108019012e505c02a40138012012402f841f00360a6405e8517015602cc054807b063a0c9439784b92b4202ec2fd8079094e0e14056400d896602ba004c00900424c0c00980410042003403189e680430034009804102ba4ca2009c0092dda0034004801300420c64bfb8d80804307b4006800100260084bf382bb086100860048013001a034c65780010576013a009c009001a0d841b6802f06ae00040f6959b24b615e40098d02801b0024010930300420024006951300450036004802107a607a4bfb81ed00360134b7697491b0208ec022804f0a1e00b492d800d009607d2016c0092fee5bb4010801b009a07b46c08045009e143c264823716be08fc1e9820304e25d242c180d52fce019c01c89f30a32206c964853b0006227445c803f094a0142006c2e700125fdcb76801b009a07b46c0804f0a1e08dc11f83d50ede0f4c0f482712e92496c276953b01b200b401d863f00660b3c006881706a60cc2027c70508624b4cbf380d4808b008400497f71b0208ec1ea876f07a607a40f381ed2dda5d24022830f162254fc1a2846124b6156408182ef0096340c8b5404580420aea01dc63f0296237c049809f299600ea018c7910062098c130804f01260252001c003013500fe31f8033011200fc0e140318c7e0ee492e803311be1cac19180f2805b016c001806d014d0086004836d005e279c01180a508c6119c2464009806200240308021000201cc012ccb906ca037a010c061001208d4018801b011e02d402082370476009c5af80250a0e011402e8075061e0084bc78ac9029e00b406b40759dba07d2022c009011e02d4020803116be009c11b801b009a018411a821f00ea049c2ac860e804b023c05a804100622d7c00481ed00c2006c382843125ee009496997e70142011205ac0311b02023e030800919720d940f6925b08621bc40624053814a014c05740618062002403080010ae601ce38083191b01018620e80090ae600c497b84f7008208dc5af8025008a117c0e540458296009c11b804100360134138823500ea27b406c8487005a2b24a6840318012143402280310e020c64018804502ba32ba022c0090a1a) (q (ReplayFast.packedGroup 4 0x9c025814b000e007ca22967f000a00e411a86b9001e011401d802b00ba0cca025c01d004e0df41ac804a808b00740138007008a59fa016c42b09de00740148099017e00b4657834b06e217bc027402d803a09b4026807d00950086010973f0059000e0018064807b000c01e40678006023202cc00300b10016001800480c7000c087406180060a2a02fc00306b9016e00187028017000c0054029800600a202bc00301cd0156001866e80a3000c14e404f8006224a026c0031ea9012e00189128093000c6ab401180060042022c003102100fe001888e8077000c1c3403980062cda01bc0031ab900d60018c1c8067000c59e403180062b3a016c003189500860018c2a8037000c5a2401980062b4a00ac0031865004e0018acc8013000c62140079682000e004842d0092004c00480030852017c51097f705be0f4c0f48a4b1a05000e02480130006002400080690092004cbfb93030805000e00980090092017c00d832503ea5e5c1a1823b047212742e9801500325d241e9804d018e26640f481eb0006001c03789a301220ddc29b8030803300240248018802b5fdc009c013085a0022009c0130012012402f841f002a08ec24e802108520c64187848b140d008600980150012012402f849d0476107c0108001061a0f5c24588d90115) (ReplayFast.packedGroup 3 0x400e8029004e0014008834b005e02fc005803d00a217bcbe68008801700740008005002200bc057837106ca07b492d8025007e0eac231815b0f8e028c0f881e903920152002c001002e010c00e8029004e010405f80051972055c01e80a50016014403f80630bde0022002c01d008200040578087000a012420a8e23006d001600080232f56106c97b80670842008c02b8041003a0154051808301020e64023955900a500060028067000210ac016802f000a4d04013801d00be13bc014800f003e5a4421e804e803f0074028802700c20d6c02480192cfe0084adf8034801f1434002c02d005e10ac00084ef003a))) (q (ReplayFast.packedGroup 2 0xbc6e440038002003c00e801700220dbc1b08023013201f400d85ef017e0de4006853b0005004602d84291b01003e00e8028801b00a40038d3f0065002e277821500b200a4277879d00fa0434ad88014800b0d7c77e40018002107c005802f06f202c404280050019002e0008005085a0042002c4290003) (q (ReplayFast.packedGroup 1 0x5fdc007801d000600c40a5809d000a0064281897300250016b76800080070004bfb801d00060104017800d00b6002c004800700fa0012006c0010006) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34801 : (runProg 6 (evenMask 217) (s34801,get4 s34801 0) p34801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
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
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h88 h90 h94 h100 h102 h104
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R Z7107 u94 94),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z4452,Z7764,(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),Z5192,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3718,Z7251,(R u100 Z176 100)⟩,⟨Z1051,(R Z4700 u120 120),Z1051,Z1051⟩,⟨Z2083,Z5596,Z2083,Z2083⟩,⟨Z2961,Z6623,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),(R Z3962 u120 120),(R Z7423 u94 94),(R u65 Z452 65)⟩,⟨Z1277,(R Z4858 u72 72),Z1277,Z1277⟩,⟨(R u42 Z2258 42),(R (R Z5857 u112 112) u120 120),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3121,(R (R Z6796 u24 24) u88 88),Z3121,Z3121⟩⟩,⟨⟨Z616,Z4142,Z7572,Z616⟩,⟨Z1464,(R (R Z5032 u103 103) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2527 113),Z6164,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R (R Z6954 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3557,Z7136,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4502 u120 120),Z7834,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5365 u103 103),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2777 u38 38),Z6456,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z247,Z3764,(R (R Z7293 u24 24) u88 88),Z247⟩,⟨Z1084,(R Z4738 u72 72),Z1084,Z1084⟩,⟨(R u42 Z2141 42),(R Z5650 u120 120),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3012 u106 106),Z6696,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4018 u72 72) u103 103),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u15 Z518 15)⟩,⟨(R u90 Z1338 90),Z4906,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2317,(R (R Z5976 u24 24) u88 88),Z2317,Z2317⟩,⟨(R u127 Z3163 127),(R Z6835 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,Z4187,Z7651,Z669⟩,⟨Z1509,Z5075,Z1509,Z1509⟩,⟨(R u49 Z2544 49),Z6220,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),(R Z6991 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,Z7175,(R u65 Z62 65)⟩,⟨(R u20 Z922 20),(R Z4541 u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1897,(R (R Z5412 u112 112) u120 120),Z1897,Z1897⟩,⟨(R u63 Z2821 63),(R Z6527 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z294 u72 72),Z3831,Z7324,(R Z294 u72 72)⟩,⟨(R Z1127 u94 94),(R (R Z4765 u72 72) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u42 Z2157 42),Z5707,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u127 Z3062 127),Z6731,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z569,Z4058,(R (R (R Z7520 u24 24) u88 88) u94 94),Z569⟩,⟨Z1388,(R Z4948 u112 112),Z1388,Z1388⟩,⟨Z2352,Z6040,Z2352,Z2352⟩,⟨Z3211,Z6876,Z3211,Z3211⟩⟩,⟨⟨Z715,(R Z4303 u120 120),(R Z7693 u94 94),Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5119 u103 103),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2576 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3352,Z7036,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R (R Z7209 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u20 Z978 20),(R (R Z4638 u103 103) u120 120),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5463,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2920 49),Z6563,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3876,Z7389,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1179 u88 88),(R Z4811 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2223,(R (R Z5747 u112 112) u120 120),Z2223,Z2223⟩,⟨Z3101,Z6759,Z3101,Z3101⟩⟩,⟨⟨Z595,(R Z4106 u112 112),(R (R Z7552 u24 24) u88 88),Z595⟩,⟨(R u90 Z1421 90),Z4985,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6104,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z6903 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4352,Z7735,(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5145 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R (R Z6363 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3434,Z7081,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3521,Z7116,(R u1 Z8 1)⟩,⟨(R u15 Z761 15),(R Z4460 u120 120),Z7768,(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5340,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2733 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3729,Z7255,(R u1 Z201 1)⟩,⟨Z1058,(R (R Z4710 u112 112) u120 120),Z1058,Z1058⟩,⟨(R u42 Z2090 42),(R Z5605 u120 120),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u42 Z2971 42),Z6660,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u42 Z472 42),(R Z3980 u72 72),Z7452,(R u42 Z472 42)⟩,⟨(R u90 Z1317 90),(R (R Z4881 u72 72) u103 103),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u100 Z2277 100),(R Z5864 u112 112),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u63 Z3127 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4148,Z7595,(R u15 Z622 15)⟩,⟨Z1473,(R Z5043 u112 112),Z1473,Z1473⟩,⟨(R u113 Z2531 113),(R (R Z6180 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3262 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,Z7161,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4512,Z7840,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5370 u120 120),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2788,Z6472,Z2788,Z2788⟩⟩,⟨⟨(R Z269 u38 38),Z3773,Z7305,(R Z269 u38 38)⟩,⟨Z1094,(R Z4745 u72 72),Z1094,Z1094⟩,⟨(R u42 Z2145 42),(R Z5659 u112 112),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3024 63),Z6706,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4032 u72 72),(R (R Z7506 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1343,(R Z4913 u103 103),Z1343,Z1343⟩,⟨Z2326,Z5992,Z2326,Z2326⟩,⟨Z3177,Z6842,Z3177,Z3177⟩⟩,⟨⟨Z690,Z4264,Z7674,Z690⟩,⟨Z1516,Z5082,Z1516,Z1516⟩,⟨(R u49 Z2548 49),Z6232,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6996,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,Z7180,(R u65 Z66 65)⟩,⟨(R u20 Z926 20),Z4545,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1923 u103 103),(R Z5416 u120 120),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u127 Z2850 127),Z6536,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,Z7341,(R u15 Z308 15)⟩,⟨Z1142,(R Z4786 u72 72),Z1142,Z1142⟩,⟨Z2189,(R (R Z5729 u103 103) u120 120),Z2189,Z2189⟩,⟨Z3085,(R Z6737 u94 94),Z3085,Z3085⟩⟩,⟨⟨Z580,Z4070,(R (R Z7525 u24 24) u88 88),Z580⟩,⟨Z1393,Z4953,Z1393,Z1393⟩,⟨(R u42 Z2360 42),(R (R Z6048 u24 24) u88 88),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3220,Z6881,Z3220,Z3220⟩⟩,⟨⟨(R Z721 u94 94),Z4309,(R Z7697 u94 94),(R Z721 u94 94)⟩,⟨(R Z1627 u24 24),Z5125,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2597 49),Z6336,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,Z7047,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R (R Z7213 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R u20 Z985 20),(R Z4648 u103 103),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5487 u103 103),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2929 49),Z6580,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R (R Z7399 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1247,(R (R Z4834 u72 72) u112 112),Z1247,Z1247⟩,⟨Z2238,(R Z5751 u120 120),Z2238,Z2238⟩,⟨Z3108,Z6764,Z3108,Z3108⟩⟩,⟨⟨Z603,(R Z4111 u120 120),(R (R Z7556 u24 24) u88 88),Z603⟩,⟨Z1427,Z4990,Z1427,Z1427⟩,⟨(R Z2476 u40 40),(R (R Z6116 u24 24) u88 88),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3245 63),Z6916,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4360 u120 120),Z7744,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5169 u103 103) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u20 Z2656 20),(R (R Z6370 u24 24) u88 88),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3452,(R (R Z7085 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,(R Z7123 u94 94),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),Z4470,Z7796,(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5349 u120 120),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2750,Z6404,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3739,Z7282,(R u65 Z226 65)⟩,⟨Z1071,(R Z4718 u112 112),Z1071,Z1071⟩,⟨(R Z2131 u106 106),(R Z5630 u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2987 u26 26),Z6672,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),(R Z3998 u72 72),(R (R Z7489 u24 24) u88 88),(R u90 Z488 90)⟩,⟨(R u90 Z1324 90),(R Z4897 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,(R (R Z5869 u112 112) u120 120),Z2295,Z2295⟩,⟨(R u63 Z3139 63),Z6815,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4170,Z7629,(R u79 Z646 79)⟩,⟨(R Z1495 u94 94),(R Z5048 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2535 113),Z6195,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),Z6972,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,Z7165,(R u1 Z38 1)⟩,⟨Z864,(R Z4524 u103 103),Z7845,Z864⟩,⟨(R u100 Z1868 100),(R (R Z5393 u103 103) u112 112),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u102 Z2798 102),(R Z6495 u94 94),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3814,(R (R Z7310 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1108,(R Z4749 u72 72),Z1108,Z1108⟩,⟨(R u42 Z2149 42),(R (R Z5683 u103 103) u112 112),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3037 63),(R (R Z6717 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4038 u72 72) u120 120),(R (R Z7510 u24 24) u88 88),(R u79 Z545 79)⟩,⟨Z1362,Z4919,Z1362,Z1362⟩,⟨Z2342,Z6011,Z2342,Z2342⟩,⟨Z3196,Z6847,Z3196,Z3196⟩⟩,⟨⟨Z694,(R Z4282 u103 103),Z7681,Z694⟩,⟨(R Z1525 u26 26),Z5086,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2568 113),Z6256,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3320,Z7000,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R (R Z7188 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),Z4549,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5446 u103 103),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2880 u40 40),Z6548,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3862,(R Z7351 u94 94),(R u79 Z340 79)⟩,⟨(R Z1153 u24 24),(R (R Z4796 u72 72) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2198,(R Z5739 u112 112),Z2198,Z2198⟩,⟨Z3092,Z6745,Z3092,Z3092⟩⟩,⟨⟨Z586,Z4077,(R (R Z7529 u24 24) u88 88),Z586⟩,⟨Z1401,Z4960,Z1401,Z1401⟩,⟨(R u102 Z2382 102),Z6068,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3227 u94 94),Z6888,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4318,(R Z7722 u94 94),(R u15 Z727 15)⟩,⟨(R Z1631 u24 24),(R Z5134 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2622 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3394,Z7052,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3680,Z7230,Z141⟩,⟨Z1023,(R Z4682 u120 120),Z1023,Z1023⟩,⟨(R u102 Z1970 102),(R Z5504 u112 112),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2943 113),Z6588,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3902,(R (R Z7406 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R Z1260 u26 26),(R Z4838 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u42 Z2243 42),(R (R Z5828 u103 103) u112 112),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3113,Z6777,Z3113,Z3113⟩⟩,⟨⟨Z607,Z4120,(R (R Z7560 u24 24) u88 88),Z607⟩,⟨(R u90 Z1436 90),Z5001,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2509 49),Z6136,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4368,Z7756,(R u79 Z747 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5183 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2681 100),(R (R Z6380 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3460,(R (R Z7091 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,Z7132,(R u65 Z24 65)⟩,⟨(R u79 Z785 79),Z4492,Z7811,(R u79 Z785 79)⟩,⟨(R u100 Z1853 100),(R Z5359 u112 112),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2764,Z6438,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z237 65),Z3760,Z7287,(R u65 Z237 65)⟩,⟨Z1076,Z4732,Z1076,Z1076⟩,⟨(R u42 Z2137 42),Z5641,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3002,Z6684,Z3002,Z3002⟩⟩,⟨⟨(R u90 Z499 90),(R Z4005 u72 72),(R (R Z7496 u24 24) u88 88),(R u90 Z499 90)⟩,⟨(R u90 Z1334 90),(R (R Z4901 u72 72) u120 120),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2312,Z5959,Z2312,Z2312⟩,⟨(R u127 Z3152 127),Z6826,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4178 u120 120),Z7646,(R u79 Z657 79)⟩,⟨Z1502,(R Z5053 u112 112),Z1502,Z1502⟩,⟨(R u113 Z2539 113),Z6203,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3270 63),(R Z6982 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3602,Z7171,(R u1 Z42 1)⟩,⟨(R u90 Z907 90),(R Z4537 u112 112),Z7851,(R u90 Z907 90)⟩,⟨(R Z1892 u38 38),Z5406,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2808 63),(R Z6515 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z290,Z3826,(R (R Z7315 u24 24) u88 88),Z290⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4756 u72 72),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u42 Z2153 42),(R Z5703 u112 112),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3051 127),Z6725,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4046 u72 72),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u79 Z556 79)⟩,⟨Z1370,Z4940,Z1370,Z1370⟩,⟨Z2347,Z6019,Z2347,Z2347⟩,⟨Z3200,Z6871,Z3200,Z3200⟩⟩,⟨⟨Z706,(R Z4298 u112 112),(R Z7688 u94 94),Z706⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5099 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),Z6280,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3325,Z7030,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R (R (R Z7204 u24 24) u88 88) u94 94),(R u1 Z92 1)⟩,⟨Z969,(R Z4628 u103 103),Z969,Z969⟩,⟨(R u102 Z1958 102),Z5458,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6556,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z364,Z3869,Z7371,Z364⟩,⟨Z1168,(R Z4801 u72 72),Z1168,Z1168⟩,⟨Z2212,(R Z5743 u112 112),Z2212,Z2212⟩,⟨Z3096,(R (R Z6750 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z590,(R Z4092 u103 103),(R (R Z7540 u24 24) u88 88),Z590⟩,⟨(R u20 Z1411 20),Z4965,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6087,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3233 63),Z6896,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4328,(R Z7728 u94 94),(R u15 Z732 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5140 u103 103),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2633 113),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,Z7067,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3701,Z7235,(R u20 Z153 20)⟩,⟨Z1031,Z4692,Z1031,Z1031⟩,⟨(R Z1998 u40 40),Z5508,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2953 113),Z6611,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3930,(R (R Z7410 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R u90 Z1267 90),(R Z4854 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2249,(R (R Z5834 u103 103) u112 112),Z2249,Z2249⟩,⟨Z3117,Z6791,Z3117,Z3117⟩⟩,⟨⟨Z612,Z4130,(R (R Z7564 u24 24) u88 88),Z612⟩,⟨Z1452,(R Z5008 u112 112),Z1452,Z1452⟩,⟨(R u49 Z2522 49),Z6152,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3254 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4428,Z7760,(R u79 Z751 79)⟩,⟨Z1782,(R Z5188 u112 112),Z1782,Z1782⟩,⟨(R u49 Z2705 49),(R (R Z6384 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3467,Z7097,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,Z7108,(R u1 Z4 1)⟩,⟨Z758,(R Z4454 u112 112),Z7765,Z758⟩,⟨(R u100 Z1799 100),(R Z5319 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2727 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3719,Z7252,(R u100 Z182 100)⟩,⟨Z1052,Z4704,Z1052,Z1052⟩,⟨(R u42 Z2084 42),Z5597,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2965,Z6624,Z2965,Z2965⟩⟩,⟨⟨Z455,Z3966,Z7424,Z455⟩,⟨Z1280,(R (R Z4877 u72 72) u103 103),Z1280,Z1280⟩,⟨Z2261,(R Z5858 u112 112),Z2261,Z2261⟩,⟨Z3122,(R (R Z6798 u24 24) u88 88),Z3122,Z3122⟩⟩,⟨⟨Z617,Z4144,(R Z7578 u94 94),Z617⟩,⟨Z1465,(R (R Z5033 u103 103) u120 120),Z1465,Z1465⟩,⟨(R u113 Z2528 113),Z6168,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3559,Z7148,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4504 u120 120),Z7836,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1858 100),Z5367,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2778 u38 38),Z6460,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z249,Z3765,(R Z7296 u94 94),Z249⟩,⟨Z1085,(R Z4739 u72 72),Z1085,Z1085⟩,⟨(R u42 Z2142 42),Z5652,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3018,Z6700,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4020 u72 72) u103 103),(R (R Z7502 u24 24) u88 88),(R u15 Z519 15)⟩,⟨(R (R u90 Z1339 90) u94 94),Z4908,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2318,Z5982,Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z6836 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,Z4188,Z7658,Z671⟩,⟨Z1510,Z5076,Z1510,Z1510⟩,⟨(R u49 Z2545 49),Z6222,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3291 127),Z6992,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,Z7176,(R u65 Z63 65)⟩,⟨(R u20 Z923 20),(R Z4542 u120 120),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u102 Z1905 102),(R Z5413 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2824 63),(R Z6528 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z300,Z3832,(R Z7332 u94 94),Z300⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z4766 u72 72),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u42 Z2158 42),(R Z5726 u103 103),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u127 Z3063 127),Z6733,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z573,Z4060,(R (R (R Z7521 u24 24) u88 88) u94 94),Z573⟩,⟨Z1389,(R Z4949 u120 120),Z1389,Z1389⟩,⟨(R u42 Z2354 42),Z6042,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3214,Z6877,Z3214,Z3214⟩⟩,⟨⟨(R Z718 u94 94),(R Z4304 u120 120),(R Z7694 u94 94),(R Z718 u94 94)⟩,⟨Z1606,Z5121,Z1606,Z1606⟩,⟨(R u113 Z2577 113),Z6311,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3359,(R (R Z7039 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R (R Z7210 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u20 Z979 20),(R (R Z4640 u103 103) u120 120),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5484 u103 103) u112 112),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2921 49),Z6564,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3878,Z7391,(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1180 u88 88),(R Z4812 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2230,(R Z5748 u112 112),Z2230,Z2230⟩,⟨Z3105,Z6760,Z3105,Z3105⟩⟩,⟨⟨Z599,(R Z4108 u112 112),(R (R Z7553 u24 24) u88 88),Z599⟩,⟨(R u90 Z1423 90),(R Z4987 u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6108,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),Z6905,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4354 u112 112),Z7739,(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5146,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R (R Z6364 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3436,(R (R Z7082 u24 24) u88 88),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3522,Z7117,(R u1 Z12 1)⟩,⟨(R u15 Z762 15),Z4464,Z7783,(R u15 Z762 15)⟩,⟨(R u100 Z1846 100),Z5341,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2739 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3733,Z7256,(R u1 Z213 1)⟩,⟨Z1059,(R (R Z4712 u112 112) u120 120),Z1059,Z1059⟩,⟨Z2099,Z5606,Z2099,Z2099⟩,⟨(R u42 Z2977 42),Z6667,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u42 Z474 42),(R Z3986 u72 72),Z7475,(R u42 Z474 42)⟩,⟨(R u90 Z1318 90),(R (R Z4890 u72 72) u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2278,(R Z5865 u112 112),Z2278,Z2278⟩,⟨(R u63 Z3128 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4158 u103 103),Z7596,(R u15 Z631 15)⟩,⟨Z1490,(R Z5044 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2532 113),Z6186,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),(R Z6960 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z7162,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4521 u103 103),Z7841,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5371,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u102 Z2789 102),Z6482,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3774,(R (R Z7307 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z1095,(R Z4746 u72 72),Z1095,Z1095⟩,⟨(R u42 Z2146 42),(R Z5660 u120 120),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3025 63),Z6712,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4034 u72 72) u112 112),(R (R Z7507 u24 24) u88 88),(R u79 Z539 79)⟩,⟨Z1344,Z4916,Z1344,Z1344⟩,⟨Z2327,Z5995,Z2327,Z2327⟩,⟨Z3186,Z6843,Z3186,Z3186⟩⟩,⟨⟨Z691,Z4266,Z7676,Z691⟩,⟨Z1520,Z5083,Z1520,Z1520⟩,⟨(R u49 Z2549 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,Z6997,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,Z7183,(R u65 Z67 65)⟩,⟨Z960,Z4546,Z960,Z960⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5417,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6539,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R Z7343 u94 94),(R u15 Z309 15)⟩,⟨Z1145,(R Z4788 u72 72),Z1145,Z1145⟩,⟨Z2191,(R Z5730 u103 103),Z2191,Z2191⟩,⟨Z3086,Z6738,Z3086,Z3086⟩⟩,⟨⟨Z581,Z4072,(R (R Z7526 u24 24) u88 88),Z581⟩,⟨Z1394,Z4954,Z1394,Z1394⟩,⟨(R u42 Z2361 42),Z6062,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3224,Z6882,Z3224,Z3224⟩⟩,⟨⟨(R Z722 u94 94),Z4310,(R Z7718 u94 94),(R Z722 u94 94)⟩,⟨(R Z1628 u24 24),Z5127,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2598 49),Z6338,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,Z7048,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R (R Z7214 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u20 Z986 20),Z4676,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u102 Z1967 102),(R Z5495 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2930 49),Z6583,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3883,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u1 Z420 1)⟩,⟨Z1248,(R (R Z4835 u72 72) u120 120),Z1248,Z1248⟩,⟨Z2240,Z5752,Z2240,Z2240⟩,⟨Z3109,(R (R Z6765 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨Z604,(R Z4112 u120 120),(R (R Z7557 u24 24) u88 88),Z604⟩,⟨Z1430,Z4991,Z1430,Z1430⟩,⟨Z2477,Z6131,Z2477,Z2477⟩,⟨(R u63 Z3247 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4362,Z7746,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5170 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,(R (R Z6371 u24 24) u88 88),Z2658,Z2658⟩,⟨Z3455,(R (R Z7087 u24 24) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R Z7127 u94 94),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),Z4472,Z7804,(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5350,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2753,Z6411,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3756,Z7283,(R u65 Z227 65)⟩,⟨Z1072,(R Z4720 u112 112),Z1072,Z1072⟩,⟨(R Z2133 u106 106),(R Z5631 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2992,Z6675,Z2992,Z2992⟩⟩,⟨⟨(R u90 Z491 90),(R Z4000 u72 72),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u90 Z491 90)⟩,⟨(R u90 Z1328 90),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2300,(R (R Z5870 u112 112) u120 120),Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z6818 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4172,(R Z7638 u94 94),(R u79 Z647 79)⟩,⟨(R Z1496 u94 94),Z5050,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2536 113),Z6196,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),Z6977,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7166,(R u1 Z39 1)⟩,⟨(R u20 Z876 20),Z4530,Z7847,(R u20 Z876 20)⟩,⟨Z1871,(R Z5395 u103 103),Z1871,Z1871⟩,⟨(R u102 Z2799 102),(R Z6496 u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z281,Z3816,(R (R Z7311 u24 24) u88 88),Z281⟩,⟨Z1109,(R Z4750 u72 72),Z1109,Z1109⟩,⟨(R u42 Z2150 42),(R Z5686 u103 103),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3045 127),Z6719,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4039 u72 72) u120 120),(R (R Z7511 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1364,Z4920,Z1364,Z1364⟩,⟨Z2343,Z6015,Z2343,Z2343⟩,⟨Z3197,Z6857,Z3197,Z3197⟩⟩,⟨⟨Z695,(R Z4284 u103 103),Z7682,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5087,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),Z6260,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3321,Z7024,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,Z7199,(R u65 Z71 65)⟩,⟨(R Z965 u84 84),Z4550,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1955 102),(R Z5450 u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2881 u24 24),Z6551,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3863,Z7356,(R u79 Z343 79)⟩,⟨(R Z1154 u24 24),(R Z4797 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2203,(R Z5740 u120 120),Z2203,Z2203⟩,⟨Z3093,Z6746,Z3093,Z3093⟩⟩,⟨⟨Z587,Z4078,(R (R Z7530 u24 24) u88 88),Z587⟩,⟨(R u20 Z1402 20),(R Z4962 u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u102 Z2383 102),Z6080,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3228 u94 94),Z6889,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4320,(R Z7723 u94 94),(R u15 Z728 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5135 u120 120),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2623 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,(R (R Z7054 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z146,Z3684,Z7232,Z146⟩,⟨Z1025,(R Z4684 u120 120),Z1025,Z1025⟩,⟨(R u102 Z1975 102),(R Z5505 u112 112),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2946 113),Z6591,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3914,(R (R Z7407 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1262 90),(R Z4848 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u42 Z2245 42),(R Z5831 u103 103),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3114,Z6778,Z3114,Z3114⟩⟩,⟨⟨Z608,Z4125,(R (R Z7561 u24 24) u88 88),Z608⟩,⟨Z1439,(R Z5004 u103 103),Z1439,Z1439⟩,⟨(R u49 Z2510 49),Z6139,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),Z6934,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4422,Z7757,(R u79 Z748 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5184 u120 120),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u100 Z2687 100),(R (R Z6381 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3462,(R (R Z7092 u24 24) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z7133,(R u65 Z25 65)⟩,⟨(R u79 Z787 79),Z4496,Z7814,(R u79 Z787 79)⟩,⟨(R u100 Z1854 100),(R Z5360 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2768,Z6448,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z238 65),Z3761,Z7289,(R u65 Z238 65)⟩,⟨Z1081,(R Z4733 u72 72),Z1081,Z1081⟩,⟨(R u42 Z2138 42),(R (R Z5647 u112 112) u120 120),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u90 Z3004 90),Z6688,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4006 u72 72),(R (R Z7497 u24 24) u88 88),(R u90 Z502 90)⟩,⟨(R (R u90 Z1335 90) u94 94),(R (R Z4902 u72 72) u120 120),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2313,Z5962,Z2313,Z2313⟩,⟨(R u127 Z3153 127),Z6827,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4180 u120 120),Z7647,(R u79 Z658 79)⟩,⟨Z1503,(R Z5054 u120 120),Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z6212,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R Z6987 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3604,Z7172,(R u1 Z43 1)⟩,⟨(R u90 Z908 90),(R Z4538 u112 112),Z7852,(R u90 Z908 90)⟩,⟨(R Z1893 u38 38),(R Z5408 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2811 63),(R Z6519 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3828,(R (R Z7316 u24 24) u88 88),(R u102 Z291 102)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z4757 u72 72),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u42 Z2154 42),(R Z5704 u112 112),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3056 127),Z6726,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4048 u72 72),(R (R (R Z7517 u24 24) u88 88) u94 94),(R u79 Z557 79)⟩,⟨Z1375,Z4941,Z1375,Z1375⟩,⟨Z2348,Z6023,Z2348,Z2348⟩,⟨Z3201,Z6872,Z3201,Z3201⟩⟩,⟨⟨Z708,(R Z4300 u112 112),(R Z7689 u94 94),Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5100,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),Z6288,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3326,Z7031,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R (R Z7205 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u20 Z972 20),(R Z4632 u103 103),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u102 Z1959 102),(R Z5460 u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6558,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z3873,Z7374,(R Z375 u40 40)⟩,⟨Z1174,(R Z4802 u72 72),Z1174,Z1174⟩,⟨Z2214,(R Z5744 u120 120),Z2214,Z2214⟩,⟨Z3097,Z6752,Z3097,Z3097⟩⟩,⟨⟨Z591,Z4098,(R (R Z7541 u24 24) u88 88),Z591⟩,⟨(R u20 Z1412 20),Z4979,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6088,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),Z6898,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4340 u103 103),(R Z7729 u94 94),(R u15 Z734 15)⟩,⟨(R Z1657 u88 88),Z5142,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R (R Z7068 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3708,Z7236,(R u20 Z155 20)⟩,⟨Z1032,(R Z4694 u112 112),Z1032,Z1032⟩,⟨(R Z1999 u40 40),Z5587,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2955 113),Z6612,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3950,Z7413,(R u65 Z447 65)⟩,⟨(R u90 Z1268 90),(R (R Z4855 u72 72) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2252,(R (R Z5835 u103 103) u120 120),Z2252,Z2252⟩,⟨Z3118,(R (R Z6793 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨Z613,Z4132,(R (R Z7565 u24 24) u88 88),Z613⟩,⟨Z1453,(R Z5009 u120 120),Z1453,Z1453⟩,⟨(R u49 Z2524 49),Z6155,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4440 u103 103),Z7761,(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),(R Z5189 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,Z7101,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,Z7112,(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z4456 u112 112),Z7766,(R u15 Z759 15)⟩,⟨(R u100 Z1800 100),(R Z5323 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2731 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3722,Z7253,(R (R Z188 u72 72) u84 84)⟩,⟨Z1053,Z4706,Z1053,Z1053⟩,⟨(R u42 Z2087 42),(R Z5600 u103 103),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z2966,Z6656,Z2966,Z2966⟩⟩,⟨⟨Z459,(R Z3976 u72 72),Z7432,Z459⟩,⟨Z1287,(R (R (R Z4879 u72 72) u103 103) u112 112),Z1287,Z1287⟩,⟨(R Z2267 u36 36),(R Z5859 u112 112),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3123,(R (R Z6800 u24 24) u88 88),Z3123,Z3123⟩⟩,⟨⟨Z618,Z4145,(R Z7582 u94 94),Z618⟩,⟨Z1470,(R Z5034 u103 103),Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6172,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3560,Z7158,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4508,Z7837,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1859 100),Z5368,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2779 u38 38),Z6464,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z258,Z3769,Z7299,Z258⟩,⟨Z1086,(R Z4740 u72 72),Z1086,Z1086⟩,⟨(R u42 Z2143 42),(R Z5655 u103 103),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3019 63),Z6702,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4028 u72 72),(R (R Z7503 u24 24) u88 88),(R u15 Z525 15)⟩,⟨(R (R u90 Z1340 90) u94 94),Z4909,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨Z2319,(R Z5987 u94 94),Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z6837 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,Z4254,Z7659,Z688⟩,⟨Z1514,Z5077,Z1514,Z1514⟩,⟨(R u49 Z2546 49),Z6227,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),Z6993,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R Z7177 u94 94),(R u65 Z64 65)⟩,⟨(R u20 Z924 20),(R Z4543 u120 120),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u102 Z1906 102),(R Z5414 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2826 63),(R Z6532 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3842,Z7338,(R u15 Z302 15)⟩,⟨Z1129,(R Z4767 u72 72),Z1129,Z1129⟩,⟨(R u42 Z2159 42),(R Z5727 u103 103),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3071,(R (R Z6734 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z576,Z4062,(R (R Z7522 u24 24) u88 88),Z576⟩,⟨Z1390,Z4950,Z1390,Z1390⟩,⟨(R u42 Z2355 42),(R (R Z6046 u24 24) u88 88),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3215,Z6878,Z3215,Z3215⟩⟩,⟨⟨Z719,Z4306,(R Z7695 u94 94),Z719⟩,⟨Z1618,(R Z5123 u112 112),Z1618,Z1618⟩,⟨Z2593,Z6312,Z2593,Z2593⟩,⟨Z3372,Z7041,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R (R Z7211 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u20 Z980 20),(R Z4644 u103 103),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5485 u103 103) u120 120),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2926 49),Z6568,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z406,Z3879,Z7393,Z406⟩,⟨Z1181,(R Z4826 u72 72),Z1181,Z1181⟩,⟨Z2236,(R Z5749 u112 112),Z2236,Z2236⟩,⟨Z3106,Z6761,Z3106,Z3106⟩⟩,⟨⟨Z601,(R Z4109 u120 120),(R (R Z7554 u24 24) u88 88),Z601⟩,⟨(R u90 Z1424 90),(R Z4988 u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6114 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6906 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4356 u112 112),Z7740,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5147,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,(R (R Z6367 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3437,(R (R Z7083 u24 24) u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R Z7118 u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),Z4466,Z7786,(R u15 Z763 15)⟩,⟨(R u100 Z1847 100),Z5347,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2744 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,Z7278,(R u65 Z221 65)⟩,⟨Z1065,(R Z4714 u112 112),Z1065,Z1065⟩,⟨Z2109,Z5607,Z2109,Z2109⟩,⟨(R u42 Z2979 42),Z6668,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R Z480 u26 26),(R Z3990 u72 72),Z7478,(R Z480 u26 26)⟩,⟨(R u90 Z1322 90),(R (R Z4891 u72 72) u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u100 Z2288 100),(R Z5866 u120 120),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3136 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4160 u103 103),Z7619,(R u15 Z634 15)⟩,⟨Z1491,Z5045,Z1491,Z1491⟩,⟨(R u113 Z2533 113),(R Z6190 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,Z6961,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,Z7163,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4522 u103 103),Z7843,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5372,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u102 Z2796 102),Z6487,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3810,(R (R Z7308 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1096,(R (R Z4747 u72 72) u112 112),Z1096,Z1096⟩,⟨(R u42 Z2147 42),Z5661,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3030 63),Z6713,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4036 u72 72) u112 112),(R (R Z7508 u24 24) u88 88),(R u79 Z543 79)⟩,⟨Z1355,(R Z4917 u112 112),Z1355,Z1355⟩,⟨Z2328,Z5999,Z2328,Z2328⟩,⟨Z3194,Z6844,Z3194,Z3194⟩⟩,⟨⟨Z692,Z4270,Z7677,Z692⟩,⟨(R Z1521 u26 26),(R Z5084 u112 112),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2550 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,Z6998,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,Z7185,(R u65 Z68 65)⟩,⟨Z961,Z4547,Z961,Z961⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5431,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2860,Z6540,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z314 15),Z3860,(R Z7345 u94 94),(R u15 Z314 15)⟩,⟨(R Z1150 u24 24),(R (R Z4791 u72 72) u103 103),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2192,(R Z5731 u103 103),Z2192,Z2192⟩,⟨Z3087,Z6742,Z3087,Z3087⟩⟩,⟨⟨Z584,Z4074,(R (R Z7527 u24 24) u88 88),Z584⟩,⟨(R u20 Z1399 20),Z4955,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2364,Z6063,Z2364,Z2364⟩,⟨(R Z3225 u94 94),Z6883,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),Z4311,(R Z7719 u94 94),(R Z723 u94 94)⟩,⟨Z1629,(R Z5130 u103 103),Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z6344,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,Z7049,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R Z7227 u94 94),(R u65 Z130 65)⟩,⟨(R u20 Z990 20),(R Z4678 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u102 Z1968 102),Z5497,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2932 49),Z6584,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3885,(R (R Z7401 u24 24) u88 88),(R u1 Z423 1)⟩,⟨(R Z1256 u26 26),(R Z4836 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2241,(R Z5823 u103 103),Z2241,Z2241⟩,⟨Z3111,Z6767,Z3111,Z3111⟩⟩,⟨⟨Z605,Z4114,(R (R Z7558 u24 24) u88 88),Z605⟩,⟨(R u90 Z1432 90),(R Z4998 u112 112),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2478 u40 40),Z6132,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3248 127),(R Z6921 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4364,Z7754,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5171 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u20 Z2660 20),(R (R Z6372 u24 24) u88 88),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3456,(R (R Z7089 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z7129,(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R Z4482 u103 103),Z7807,(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5351,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2755,Z6412,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3758,Z7284,(R u65 Z232 65)⟩,⟨Z1074,(R Z4724 u120 120),Z1074,Z1074⟩,⟨(R Z2134 u106 106),(R Z5639 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u90 Z2995 90),Z6676,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z496,(R Z4002 u72 72),(R (R Z7491 u24 24) u88 88),Z496⟩,⟨(R u90 Z1329 90),(R (R Z4899 u72 72) u112 112),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2303,(R Z5871 u112 112),Z2303,Z2303⟩,⟨Z3149,Z6824,Z3149,Z3149⟩⟩,⟨⟨(R u79 Z648 79),(R Z4174 u112 112),(R Z7640 u94 94),(R u79 Z648 79)⟩,⟨(R Z1497 u94 94),(R (R Z5051 u112 112) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2537 113),Z6199,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),Z6980,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z7167,(R u1 Z40 1)⟩,⟨(R u20 Z877 20),Z4534,Z7848,(R u20 Z877 20)⟩,⟨Z1885,(R Z5404 u112 112),Z1885,Z1885⟩,⟨(R Z2801 u120 120),(R Z6503 u94 94),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u102 Z282 102),Z3817,(R (R Z7312 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1112,(R Z4752 u72 72),Z1112,Z1112⟩,⟨(R u42 Z2151 42),(R Z5694 u112 112),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3049 127),(R Z6720 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4040 u72 72) u120 120),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u79 Z551 79)⟩,⟨Z1366,Z4937,Z1366,Z1366⟩,⟨Z2344,Z6016,Z2344,Z2344⟩,⟨Z3198,Z6862,Z3198,Z3198⟩⟩,⟨⟨Z702,Z4292,Z7686,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5094 u103 103),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z6272,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3323,Z7026,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R (R Z7202 u24 24) u88 88),Z88⟩,⟨(R Z966 u84 84),Z4551,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1956 102),Z5452,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6552,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3866,Z7360,(R (R Z349 u72 72) u103 103)⟩,⟨Z1155,(R Z4798 u72 72),Z1155,Z1155⟩,⟨Z2210,Z5741,Z2210,Z2210⟩,⟨Z3094,Z6747,Z3094,Z3094⟩⟩,⟨⟨Z588,Z4079,(R (R Z7531 u24 24) u88 88),Z588⟩,⟨(R u20 Z1403 20),(R Z4963 u120 120),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2384,Z6083,Z2384,Z2384⟩,⟨(R Z3229 u94 94),Z6891,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z730 15),Z4322,(R Z7726 u94 94),(R u15 Z730 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5136,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2624 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,Z7058,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3686,Z7233,(R u20 Z147 20)⟩,⟨Z1026,Z4686,Z1026,Z1026⟩,⟨Z1989,(R Z5506 u120 120),Z1989,Z1989⟩,⟨(R u113 Z2947 113),Z6600,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3915,(R (R Z7408 u24 24) u88 88),(R u65 Z440 65)⟩,⟨(R u90 Z1264 90),(R (R Z4851 u72 72) u103 103),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u42 Z2246 42),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3115,(R (R Z6779 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z610,Z4126,(R (R Z7562 u24 24) u88 88),Z610⟩,⟨(R Z1445 u84 84),Z5006,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2511 49),Z6148,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),(R Z6935 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4424,Z7758,(R u79 Z749 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5186,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z6382 u24 24) u88 88),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3463,(R (R Z7093 u24 24) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,Z7134,(R u65 Z26 65)⟩,⟨(R u79 Z790 79),(R Z4498 u112 112),Z7817,(R u79 Z790 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5361,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R Z2774 u38 38),(R Z6451 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3762,Z7291,(R u65 Z239 65)⟩,⟨Z1082,(R Z4735 u72 72),Z1082,Z1082⟩,⟨(R u42 Z2139 42),(R Z5648 u112 112),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u90 Z3006 90),Z6691,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4007 u72 72),(R (R Z7498 u24 24) u88 88),(R Z507 u106 106)⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z4903 u72 72),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨Z2315,Z5964,Z2315,Z2315⟩,⟨(R u127 Z3154 127),(R Z6829 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4184,Z7649,(R u79 Z659 79)⟩,⟨Z1504,(R Z5055 u120 120),Z1504,Z1504⟩,⟨(R u49 Z2542 49),Z6216,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),(R Z6989 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,Z7173,(R u1 Z44 1)⟩,⟨(R Z913 u84 84),(R Z4539 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1894 u38 38),(R Z5409 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),(R Z6520 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z292 102),Z3829,(R (R Z7317 u24 24) u88 88),(R u102 Z292 102)⟩,⟨(R Z1125 u88 88),(R (R Z4760 u72 72) u103 103),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u42 Z2155 42),(R Z5705 u120 120),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3057 127),Z6727,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z565,Z4050,(R (R (R Z7518 u24 24) u88 88) u94 94),Z565⟩,⟨Z1376,(R Z4944 u103 103),Z1376,Z1376⟩,⟨(R u42 Z2349 42),Z6024,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3208,Z6873,Z3208,Z3208⟩⟩,⟨⟨Z710,(R Z4301 u120 120),(R Z7691 u94 94),Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5101,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2574 113),Z6292,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3327,Z7032,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R (R Z7206 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u20 Z973 20),(R (R Z4634 u103 103) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u102 Z1960 102),(R Z5461 u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2912,Z6559,Z2912,Z2912⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3874,Z7375,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1176 u88 88),(R (R Z4809 u72 72) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2218,Z5745,Z2218,Z2218⟩,⟨Z3099,(R Z6753 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z593,Z4100,(R (R Z7543 u24 24) u88 88),Z593⟩,⟨Z1413,Z4980,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6094,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z6900,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4348,(R Z7730 u94 94),(R u15 Z735 15)⟩,⟨Z1659,Z5143,Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R (R Z6361 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,Z7072,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3710,Z7237,(R u20 Z158 20)⟩,⟨Z1046,(R Z4696 u112 112),Z1046,Z1046⟩,⟨(R Z2001 u40 40),(R Z5594 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),Z6615,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3954,Z7417,(R u65 Z449 65)⟩,⟨Z1273,(R (R Z4856 u72 72) u120 120),Z1273,Z1273⟩,⟨(R u42 Z2254 42),(R Z5853 u112 112),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3119,(R (R Z6794 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨Z614,Z4138,(R (R Z7566 u24 24) u88 88),Z614⟩,⟨Z1454,Z5010,Z1454,Z1454⟩,⟨(R u113 Z2525 113),Z6158,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4448,Z7762,(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),(R Z5190 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,Z7103,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,Z7115,(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R Z4458 u120 120),Z7767,(R u15 Z760 15)⟩,⟨(R Z1817 u103 103),Z5325,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2732 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3727,Z7254,(R u1 Z200 1)⟩,⟨Z1057,Z4708,Z1057,Z1057⟩,⟨(R u42 Z2089 42),(R Z5604 u112 112),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u42 Z2968 42),Z6659,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u42 Z463 42),(R Z3978 u72 72),Z7433,(R u42 Z463 42)⟩,⟨(R u90 Z1316 90),(R (R (R Z4880 u72 72) u103 103) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u100 Z2276 100),(R Z5860 u120 120),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3124,(R (R Z6801 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),Z4146,Z7589,(R u15 Z621 15)⟩,⟨Z1471,(R Z5035 u103 103),Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R (R Z6178 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,Z7159,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4510,Z7839,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1860 100),(R Z5369 u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u102 Z2787 102),Z6470,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z261,Z3771,Z7304,Z261⟩,⟨Z1093,(R (R Z4743 u72 72) u103 103),Z1093,Z1093⟩,⟨(R u42 Z2144 42),Z5657,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3023 63),Z6703,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4030 u72 72),(R (R Z7504 u24 24) u88 88),(R u15 Z530 15)⟩,⟨Z1341,Z4910,Z1341,Z1341⟩,⟨Z2321,Z5991,Z2321,Z2321⟩,⟨(R u127 Z3166 127),(R Z6838 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4262,Z7673,Z689⟩,⟨Z1515,(R Z5080 u103 103),Z1515,Z1515⟩,⟨(R u49 Z2547 49),Z6228,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3297 127),Z6995,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,Z7178,(R u65 Z65 65)⟩,⟨(R u20 Z925 20),(R Z4544 u120 120),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u102 Z1907 102),(R Z5415 u120 120),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2847 127),Z6535,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3847,Z7340,(R u15 Z305 15)⟩,⟨Z1141,(R Z4784 u72 72),Z1141,Z1141⟩,⟨(R u42 Z2162 42),(R (R Z5728 u103 103) u112 112),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3080,Z6736,Z3080,Z3080⟩⟩,⟨⟨Z579,Z4064,(R (R Z7523 u24 24) u88 88),Z579⟩,⟨Z1392,Z4951,Z1392,Z1392⟩,⟨Z2358,(R (R Z6047 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3217,Z6880,Z3217,Z3217⟩⟩,⟨⟨(R Z720 u94 94),Z4308,(R Z7696 u94 94),(R Z720 u94 94)⟩,⟨Z1619,(R Z5124 u120 120),Z1619,Z1619⟩,⟨Z2594,Z6328,Z2594,Z2594⟩,⟨Z3375,Z7043,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R (R Z7212 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u20 Z984 20),(R Z4646 u103 103),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5486 u103 103),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2927 49),Z6571,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,Z7395,(R u1 Z414 1)⟩,⟨Z1235,(R Z4827 u72 72),Z1235,Z1235⟩,⟨Z2237,(R Z5750 u120 120),Z2237,Z2237⟩,⟨Z3107,Z6762,Z3107,Z3107⟩⟩,⟨⟨Z602,(R Z4110 u120 120),(R (R Z7555 u24 24) u88 88),Z602⟩,⟨Z1426,Z4989,Z1426,Z1426⟩,⟨(R Z2475 u40 40),(R (R Z6115 u24 24) u88 88),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3244 63),Z6907,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4358 u120 120),Z7742,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5168 u103 103) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u20 Z2654 20),(R (R Z6368 u24 24) u88 88),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3451,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R Z7122 u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z764 15),Z4468,Z7793,(R u15 Z764 15)⟩,⟨(R u100 Z1848 100),(R Z5348 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2745 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3738,Z7279,(R u65 Z225 65)⟩,⟨Z1070,(R Z4716 u112 112),Z1070,Z1070⟩,⟨(R Z2130 u106 106),(R (R Z5628 u103 103) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u42 Z2982 42),Z6670,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z486,(R Z3992 u72 72),Z7485,Z486⟩,⟨(R u90 Z1323 90),(R Z4892 u72 72),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2291 u106 106) u112 112),Z5868,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u63 Z3137 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4168,Z7622,(R u79 Z645 79)⟩,⟨(R Z1494 u94 94),(R Z5047 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6191 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R Z6971 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z7164,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4523 u103 103),Z7844,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1864 100),(R Z5392 u103 103),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2797,Z6488,Z2797,Z2797⟩⟩,⟨⟨(R Z272 u38 38),Z3813,(R (R (R Z7309 u24 24) u88 88) u94 94),(R Z272 u38 38)⟩,⟨(R Z1100 u24 24),(R (R Z4748 u72 72) u120 120),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u42 Z2148 42),Z5662,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u63 Z3036 63),Z6714,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4037 u72 72) u120 120),(R (R Z7509 u24 24) u88 88),(R u79 Z544 79)⟩,⟨Z1356,(R Z4918 u120 120),Z1356,Z1356⟩,⟨Z2339,Z6008,Z2339,Z2339⟩,⟨Z3195,Z6846,Z3195,Z3195⟩⟩,⟨⟨Z693,Z4272,Z7679,Z693⟩,⟨(R Z1522 u26 26),(R Z5085 u120 120),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2551 49),Z6248,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3319,Z6999,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,Z7186,(R u65 Z69 65)⟩,⟨Z962,Z4548,Z962,Z962⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5439 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2870,Z6547,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z320 15),Z3861,(R Z7349 u94 94),(R u15 Z320 15)⟩,⟨(R Z1151 u24 24),(R (R Z4795 u72 72) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2197,Z5738,Z2197,Z2197⟩,⟨Z3091,Z6744,Z3091,Z3091⟩⟩,⟨⟨Z585,Z4076,(R (R Z7528 u24 24) u88 88),Z585⟩,⟨Z1400,(R Z4958 u103 103),Z1400,Z1400⟩,⟨(R u42 Z2367 42),Z6064,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R Z3226 u94 94),(R (R Z6887 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4312,(R Z7720 u94 94),(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),Z5133,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2621 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3393,Z7050,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z139,Z3670,Z7228,Z139⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4680 u112 112),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u102 Z1969 102),(R (R Z5503 u112 112) u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2940 113),Z6587,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R (R Z7405 u24 24) u88 88),(R u1 Z426 1)⟩,⟨(R Z1259 u26 26),(R Z4837 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2242,(R (R Z5824 u103 103) u112 112),Z2242,Z2242⟩,⟨Z3112,Z6776,Z3112,Z3112⟩⟩,⟨⟨Z606,Z4116,(R (R Z7559 u24 24) u88 88),Z606⟩,⟨(R u90 Z1433 90),Z5000,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2479 u40 40),Z6135,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3249 127),Z6922,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4366,Z7755,(R u79 Z746 79)⟩,⟨Z1712,(R Z5179 u112 112),Z1712,Z1712⟩,⟨(R u20 Z2665 20),(R (R Z6378 u24 24) u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3458,(R (R Z7090 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,Z7131,(R u65 Z23 65)⟩,⟨(R u15 Z768 15),(R Z4484 u103 103),Z7808,(R u15 Z768 15)⟩,⟨(R u100 Z1852 100),Z5352,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2757,Z6432,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z233 65),Z3759,Z7286,(R u65 Z233 65)⟩,⟨Z1075,(R Z4728 u120 120),Z1075,Z1075⟩,⟨Z2135,(R Z5640 u120 120),Z2135,Z2135⟩,⟨(R u90 Z2998 90),Z6683,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4004 u72 72),(R (R Z7495 u24 24) u88 88),(R u90 Z497 90)⟩,⟨(R u90 Z1330 90),(R (R Z4900 u72 72) u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2304,(R Z5872 u120 120),Z2304,Z2304⟩,⟨(R u127 Z3151 127),Z6825,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4176 u112 112),(R Z7641 u94 94),(R u79 Z656 79)⟩,⟨Z1499,(R Z5052 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2538 113),Z6200,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),Z6981,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3598,Z7169,(R u1 Z41 1)⟩,⟨(R Z889 u26 26),Z4536,Z7850,(R Z889 u26 26)⟩,⟨Z1886,(R Z5405 u120 120),Z1886,Z1886⟩,⟨Z2806,(R Z6512 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u102 Z283 102),Z3823,(R (R Z7314 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1121,(R Z4753 u72 72),Z1121,Z1121⟩,⟨(R u42 Z2152 42),(R Z5698 u112 112),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3050 127),Z6721,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4044 u72 72),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u79 Z555 79)⟩,⟨Z1369,Z4939,Z1369,Z1369⟩,⟨Z2345,Z6018,Z2345,Z2345⟩,⟨Z3199,Z6870,Z3199,Z3199⟩⟩,⟨⟨Z704,Z4294,Z7687,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5098 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2571 113),Z6276,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3324,Z7027,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R (R Z7203 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R Z967 u84 84),Z4552,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1957 102),(R Z5456 u103 103),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6555,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z354,Z3868,Z7361,Z354⟩,⟨Z1167,(R Z4800 u72 72),Z1167,Z1167⟩,⟨Z2211,Z5742,Z2211,Z2211⟩,⟨Z3095,Z6748,Z3095,Z3095⟩⟩,⟨⟨Z589,Z4080,(R (R Z7534 u24 24) u88 88),Z589⟩,⟨Z1404,Z4964,Z1404,Z1404⟩,⟨(R u102 Z2394 102),Z6084,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3232 63),Z6895,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4326,(R Z7727 u94 94),(R u15 Z731 15)⟩,⟨(R Z1655 u94 94),Z5137,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2632 113),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,Z7062,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3688,Z7234,(R u20 Z149 20)⟩,⟨Z1027,Z4688,Z1027,Z1027⟩,⟨Z1990,(R Z5507 u120 120),Z1990,Z1990⟩,⟨(R u113 Z2952 113),Z6607,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3926,(R (R Z7409 u24 24) u88 88),(R u65 Z441 65)⟩,⟨(R u90 Z1265 90),(R Z4853 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2248,(R (R Z5833 u103 103) u112 112),Z2248,Z2248⟩,⟨Z3116,Z6790,Z3116,Z3116⟩⟩,⟨⟨Z611,Z4127,(R (R Z7563 u24 24) u88 88),Z611⟩,⟨Z1447,Z5007,Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z6151,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4426,Z7759,(R u79 Z750 79)⟩,⟨Z1765,(R (R Z5187 u112 112) u120 120),Z1765,Z1765⟩,⟨Z2700,(R (R Z6383 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3465,(R (R Z7094 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,Z7135,(R u65 Z27 65)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z4500 u112 112),Z7833,(R (R Z810 u72 72) u112 112)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5362,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R Z2776 u38 38),Z6455,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z244,Z3763,Z7292,Z244⟩,⟨Z1083,(R Z4736 u72 72),Z1083,Z1083⟩,⟨(R u42 Z2140 42),(R Z5649 u112 112),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u90 Z3009 90),Z6695,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z512,(R Z4008 u72 72),(R (R Z7500 u24 24) u88 88),Z512⟩,⟨(R (R u90 Z1337 90) u94 94),Z4905,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2316,(R (R Z5974 u24 24) u88 88),Z2316,Z2316⟩,⟨(R u127 Z3162 127),(R Z6833 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4186,Z7650,(R u79 Z660 79)⟩,⟨Z1508,Z5056,Z1508,Z1508⟩,⟨(R u49 Z2543 49),Z6219,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),(R Z6990 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R (R Z7174 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z917,(R Z4540 u112 112),Z917,Z917⟩,⟨(R Z1896 u38 38),Z5411,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6522 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3830,(R (R Z7319 u24 24) u88 88),(R u102 Z293 102)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z4764 u72 72) u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u42 Z2156 42),(R Z5706 u120 120),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3061 127),Z6730,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z567,Z4052,(R (R (R Z7519 u24 24) u88 88) u94 94),Z567⟩,⟨Z1382,Z4946,Z1382,Z1382⟩,⟨Z2351,Z6036,Z2351,Z2351⟩,⟨Z3209,Z6875,Z3209,Z3209⟩⟩,⟨⟨Z712,(R Z4302 u120 120),(R Z7692 u94 94),Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5116,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3351,Z7033,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R (R Z7207 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u20 Z974 20),(R (R Z4636 u103 103) u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5462,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2914 49),Z6561,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3875,Z7387,(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1177 u88 88),(R (R Z4810 u72 72) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2219,Z5746,Z2219,Z2219⟩,⟨Z3100,Z6754,Z3100,Z3100⟩⟩,⟨⟨Z594,Z4104,(R (R Z7545 u24 24) u88 88),Z594⟩,⟨(R u20 Z1414 20),(R Z4983 u103 103),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6103,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),Z6902,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4350,Z7733,(R u15 Z736 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5144 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3432,Z7078,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3716,(R Z7245 u94 94),(R Z163 u36 36)⟩,⟨Z1048,(R Z4698 u120 120),Z1048,Z1048⟩,⟨(R Z2002 u40 40),(R Z5595 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),Z6619,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3958 u112 112),Z7422,(R u65 Z450 65)⟩,⟨Z1274,(R Z4857 u72 72),Z1274,Z1274⟩,⟨(R u42 Z2255 42),Z5856,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3120,(R (R (R Z6795 u24 24) u88 88) u94 94),Z3120,Z3120⟩⟩,⟨⟨Z615,Z4140,(R Z7567 u94 94),Z615⟩,⟨Z1456,Z5011,Z1456,Z1456⟩,⟨(R u113 Z2526 113),Z6163,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4450,Z7763,(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),(R Z5191 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2717 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3493,Z7106,Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34801 ok34801)
