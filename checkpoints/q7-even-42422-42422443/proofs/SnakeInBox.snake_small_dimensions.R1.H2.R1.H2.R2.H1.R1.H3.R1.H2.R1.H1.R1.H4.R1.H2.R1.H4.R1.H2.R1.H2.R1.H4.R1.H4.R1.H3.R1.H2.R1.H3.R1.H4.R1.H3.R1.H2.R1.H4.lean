import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s26260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441009) (lf 57349) (lf 57349)) (node (lf 303139) (lf 10201464856) (lf 303139) (lf 303139)) (node (lf 133605092909203) (lf 105015306240036) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 990873288056438804) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476770955) (lf 1008913529116033048) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 16912449582) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 990885382885965866) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653533) (lf 118754235842596) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1243006692703223812) (lf 14631067738) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 532543) (lf 123152819290176) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 107764958167108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 909835981346619448) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 117653516058640) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646789) (lf 105012755988492) (lf 1646789) (lf 1646789)) (node (lf 1941733) (lf 1099000919389798492) (lf 1941733) (lf 1941733)) (lf 3195205))) (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 7379517370382741323804) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8191327264458147414166) (lf 118760074313764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643491687329514818043960) (lf 3758407716) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1206980094371930116) (lf 1116999920441557020) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 135252682399894) (lf 9150485880549023481910) (lf 135252682399894) (lf 135252682399894)) (node (lf 15101304989) (lf 122607492726834) (lf 15101304989) (lf 15101304989)) (node (lf 974943) (lf 882808885621522470) (lf 974943) (lf 974943))) (node (node (lf 5838659603) (lf 1117010366271782998) (lf 5838659603) (lf 5838659603)) (node (lf 1614019) (lf 8265123239698251857992) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 108858631249990) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 120953259130936) (lf 3359007) (lf 3359007))) (node (node (lf 103914386137229) (lf 1117010363385823248) (lf 103914386137229) (lf 103914386137229)) (node (lf 14698504331) (lf 990896930777956364) (lf 14698504331) (lf 14698504331)) (node (lf 1657395039200706664) (lf 76969572335628) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3293515))) (node (node (node (lf 1155205) (lf 119859854393379) (lf 1155205) (lf 1155205)) (node (lf 15906201741) (lf 109961632350236) (lf 15906201741) (lf 15906201741)) (node (lf 12691792317210438467608) (lf 122606955348006) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8255332411) (lf 1098976173398310948) (lf 8255332411) (lf 8255332411))) (node (node (lf 5301985295) (lf 1008906383028650038) (lf 5301985295) (lf 5301985295)) (node (lf 67623924949035) (lf 12482773050) (lf 67623924949035) (lf 67623924949035)) (node (lf 12986944728738600517664) (lf 14966128696) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445859000902036996286) (lf 9003074050948594499626) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 48932092846101) (lf 900803493189845008) (lf 48932092846101) (lf 48932092846101)) (node (lf 47833655336967) (lf 123159664394326) (lf 47833655336967) (lf 47833655336967)) (node (lf 13282196222757368004680) (lf 1062960569982378058) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162411) (lf 8117513251714218213436) (lf 3162411) (lf 3162411))) (node (node (lf 778255) (lf 10200924184) (lf 778255) (lf 778255)) (node (lf 1941725) (lf 1004400583371014164) (lf 1941725) (lf 1941725)) (node (lf 16846315731) (lf 945832893065134092) (lf 16846315731) (lf 16846315731)) (lf 3440987))) (node (node (node (lf 13355901063) (lf 138549404860432) (lf 13355901063) (lf 13355901063)) (node (lf 11289920815357025861650) (lf 9298167905236374257692) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 118760074313766) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558077) (lf 103361072824356) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5570256915) (lf 119857706909760) (lf 5570256915) (lf 5570256915)) (node (lf 68723839311901) (lf 13422362688) (lf 68723839311901) (lf 68723839311901)) (node (lf 876579) (lf 1062954528037240892) (lf 876579) (lf 876579)) (node (lf 3162371) (lf 9003074055346641010738) (lf 3162371) (lf 3162371))) (node (node (lf 3959644171) (lf 100059853537296) (lf 3959644171) (lf 3959644171)) (node (lf 8486466154191170060422) (lf 9150593984532266614870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250155) (lf 1004423677678944344) (lf 16846250155) (lf 16846250155)) (node (lf 3309881) (lf 7969903275824812474438) (lf 3309881) (lf 3309881))) (node (node (lf 8191210140627507527822) (lf 927825091357048856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893165199) (lf 990896931314827284) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028069) (lf 9003074034455920082956) (lf 139104933028069) (lf 139104933028069)) (lf 3228003)))) (node (node (node (node (lf 90119) (lf 3539313) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 9150548914451132366872) (lf 1400995) (lf 1400995)) (node (lf 1089990970752647314) (lf 103360468844580) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393833) (lf 7453331363877431509012) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11476885643) (lf 1116999920173121560) (lf 11476885643) (lf 11476885643)) (node (lf 31339772698647) (lf 837769593765707830) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605853) (lf 105015306289202) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 129749620686884) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268876947) (lf 15033983072) (lf 10268876947) (lf 10268876947)) (node (lf 1564859) (lf 138546787516480) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 1062957271447494724) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 972888576092618808) (lf 3490065) (lf 3490065))) (node (node (lf 51129237020685) (lf 138546787123216) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829979639883) (lf 860280996711710732) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 134153237332072) (lf 7584210991) (lf 7584210991)) (lf 3342661))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 10994520702000933650442) (lf 7600896313666168111132) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1777753) (lf 120952655151140) (lf 1777753) (lf 1777753)) (node (lf 141303956283609) (lf 882798990016725028) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537246853) (lf 1335342) (lf 10537246853) (lf 10537246853)) (node (lf 66524816023577) (lf 117659958689846) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 107756703440952) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 972885277557686310) (lf 2105591) (lf 2105591))) (node (node (lf 10268893331) (lf 123156241973344) (lf 10268893331) (lf 10268893331)) (node (lf 1613893) (lf 117661569302606) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1062972120894373958) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 1099008059235991608) (lf 3490079) (lf 3490079))) (node (node (lf 8117288054694580748428) (lf 136347495825424) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663173) (lf 76972794044428) (lf 1663173) (lf 1663173)) (node (lf 7852679219) (lf 990868890009763852) (lf 7852679219) (lf 7852679219)) (lf 3490127))) (node (node (node (lf 13221601413) (lf 100066497314832) (lf 13221601413) (lf 13221601413)) (node (lf 15906349197) (lf 113260167282716) (lf 15906349197) (lf 15906349197)) (node (lf 119311441666201) (lf 14965735462) (lf 119311441666201) (lf 119311441666201)) (node (lf 16980599019) (lf 111055640920100) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971784716) (lf 102265520652346) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 102816351084699) (lf 109963645616186) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305049) (lf 134155384815672) (lf 15101305049) (lf 15101305049)) (node (lf 8658067553) (lf 97863514652722) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330573028833030774806) (lf 1008889885857349648) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 98531217821735768226848834) (lf 123159932829786) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960523) (lf 1099000918181838922) (lf 7449960523) (lf 7449960523)) (node (lf 3522863) (lf 990895279094595644) (lf 3522863) (lf 3522863))) (node (node (lf 1319055) (lf 7600878297068635340824) (lf 1319055) (lf 1319055)) (node (lf 14832672909) (lf 882786897200971796) (lf 14832672909) (lf 14832672909)) (node (lf 2007157) (lf 1062926485121597452) (lf 2007157) (lf 2007157)) (lf 3277149))) (node (node (node (lf 1646725) (lf 878301993096364056) (lf 1646725) (lf 1646725)) (node (lf 12550824083) (lf 12214255662) (lf 12550824083) (lf 12550824083)) (node (lf 50033349713947) (lf 12818645030) (lf 50033349713947) (lf 50033349713947)) (node (lf 68726792364093) (lf 945863679390810148) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013707411) (lf 136352529055808) (lf 12013707411) (lf 12013707411)) (node (lf 1423205656265465884) (lf 13825065024) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1892581) (lf 909834889686761540) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 972880879511109688) (lf 3227907) (lf 3227907))) (node (node (lf 12550643867) (lf 1008906378532012048) (lf 12550643867) (lf 12550643867)) (node (lf 57729259987013) (lf 1135043453861691504) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930667) (lf 1062968272133914712) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506491) (lf 972888577166475338) (lf 3506491) (lf 3506491))) (node (node (lf 4362346525) (lf 83570400428056) (lf 4362346525) (lf 4362346525)) (node (lf 1843401) (lf 81370840555540) (lf 1843401) (lf 1843401)) (node (lf 1135043461982863588) (lf 882786895388770324) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3178857)))) (node (node (node (node (lf 286739) (lf 3277173) (lf 286739) (lf 286739)) (node (lf 1315106069256880132) (lf 1008889886931681304) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 65426915254355) (lf 108864469516324) (lf 65426915254355) (lf 65426915254355)) (node (lf 70926621122665) (lf 7969876226739257507860) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1155085) (lf 837759151358033948) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 927841584031465526) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492374438441861148) (lf 1004410480989077554) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513899808129212) (lf 103358120001574) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10268876933) (lf 1597552) (lf 10268876933) (lf 10268876933)) (node (lf 96718788228421268288241696) (lf 117661166649416) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 1099000917779185732) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 1098989367538040888) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280084) (lf 13825064976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175256455500754599946) (lf 882782499154460684) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 666609713080860684) (lf 16040911055) (lf 16040911055)) (lf 3293511))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 15772115115) (lf 9150422815860589019164) (lf 15772115115) (lf 15772115115)) (node (lf 66526426882121) (lf 14966128676) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905708437720) (lf 846774590507466788) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1140973579) (lf 123158389325870) (lf 1140973579) (lf 1140973579)) (node (lf 1405189058732695576) (lf 138550679928886) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 778319) (lf 108858027065400) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 1099008059235991590) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 1135030264486920288) (lf 12282159251) (lf 12282159251)) (node (lf 11953940559313576148996) (lf 136353267253326) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 972888576562495562) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 8117450201319434911804) (lf 3227941) (lf 3227941))) (node (node (lf 8117414157133615890572) (lf 702645109048705048) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14832722117) (lf 1098983321835044876) (lf 14832722117) (lf 14832722117)) (node (lf 8255332403) (lf 801717703244398604) (lf 8255332403) (lf 8255332403)) (lf 3293523))) (node (node (node (lf 2617434119) (lf 1335312) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 117658213859356) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 136903761928345) (lf 122608700391462) (lf 136903761928345) (lf 136903761928345)) (node (lf 16846315707) (lf 6979780644) (lf 16846315707) (lf 16846315707))) (node (node (lf 149535729000460) (lf 102265521045562) (lf 149535729000460) (lf 149535729000460)) (node (lf 9224227824150620029098) (lf 9298086856935755857978) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272225) (lf 909832140706365500) (lf 15101272225) (lf 15101272225)) (node (lf 8658034753) (lf 7305793456577180106802) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805780629) (lf 85766202163216) (lf 10805780629) (lf 10805780629)) (node (lf 118211393167559) (lf 15033303136) (lf 118211393167559) (lf 118211393167559)) (node (lf 109412288176133265261412394) (lf 1004423677276291154) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3309875) (lf 7969903274725300846660) (lf 3309875) (lf 3309875))) (node (node (lf 1269903) (lf 819738702581776408) (lf 1269903) (lf 1269903)) (node (lf 61028197556295) (lf 909832138022010900) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681444) (lf 7969876222341210996748) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3375457))) (node (node (node (lf 1006739467) (lf 900809545872900120) (lf 1006739467) (lf 1006739467)) (node (lf 16443220147) (lf 136347495432238) (lf 16443220147) (lf 16443220147)) (node (lf 121510733439131) (lf 134153237332006) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245805) (lf 1098986069003108388) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013756563) (lf 1117002669690388552) (lf 12013756563) (lf 12013756563)) (node (lf 12685107357) (lf 1135020364117164096) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 945863680263340100) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 891820483057057848) (lf 3293443) (lf 3293443))) (node (node (lf 12550627467) (lf 900822184887795728) (lf 12550627467) (lf 12550627467)) (node (lf 1477237858288345158) (lf 12818571302) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 1639378441600868458) (lf 1099000919121363032) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3375425) (lf 9003002018643323879512) (lf 3375425) (lf 3375425))) (node (node (lf 6509830169) (lf 7896107267041817853976) (lf 6509830169) (lf 6509830169)) (node (lf 50033618214931) (lf 1062972117538930708) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 1098959680723779604) (lf 8121147447) (lf 8121147447)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 900805692213280796) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311441748167) (lf 111057050353700) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926621024313) (lf 9002920916466635718676) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 9887580933094851559428) (lf 13087506460) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135801968418967) (lf 1116992771199598646) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709890977949) (lf 972882534818578482) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056879) (lf 115454224302118) (lf 1056879) (lf 1056879))) (node (node (lf 1677910023) (lf 16913031292) (lf 1677910023) (lf 1677910023)) (node (lf 565315) (lf 138551887888456) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1004418178912763974) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 990910671452045368) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230805) (lf 917520) (lf 121506572230805) (lf 121506572230805)) (node (lf 14698537163) (lf 909804096918732812) (lf 14698537163) (lf 14698537163)) (node (lf 13577380161132323242088) (lf 7969660049559096819724) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 1400973) (lf 1008892084880932892) (lf 1400973) (lf 1400973)) (node (lf 53332287234073) (lf 134153237332004) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389615731) (lf 945853783786012708) (lf 8389615731) (lf 8389615731))) (node (node (lf 3154239499) (lf 100066497396790) (lf 3154239499) (lf 3154239499)) (node (lf 33539064422427) (lf 1116992771199991862) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827023) (lf 122610042732600) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 93465468141610) (lf 2023663) (lf 2023663))) (node (node (lf 14429905047) (lf 1135043458626453624) (lf 14429905047) (lf 14429905047)) (node (lf 1026930679425286276) (lf 8265123242996786741326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 111063493050442) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 891816087292264508) (lf 3162407) (lf 3162407))) (node (node (lf 221199) (lf 9150287705672744402968) (lf 221199) (lf 221199)) (node (lf 15906463885) (lf 122605478903828) (lf 15906463885) (lf 15906463885)) (node (lf 16443662547) (lf 846753699786588172) (lf 16443662547) (lf 16443662547)) (lf 3539287))) (node (node (node (lf 1171591) (lf 119859854393360) (lf 1171591) (lf 1171591)) (node (lf 32439284424723) (lf 136349911810076) (lf 32439284424723) (lf 32439284424723)) (node (lf 1117012018962432152) (lf 111057050353702) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9298289549712696230074) (lf 891816085010481188) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422724115) (lf 1335360) (lf 3422724115) (lf 3422724115)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 972882535489667132) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 7748524321546269409330) (lf 17249050873) (lf 17249050873))) (node (node (lf 972865490711134356) (lf 85769423388688) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 118211393151111) (lf 16912449648) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726059) (lf 1098993770618060882) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 9002983993249698086980) (lf 3506487) (lf 3506487))) (node (node (lf 1564823) (lf 8043618169236979400728) (lf 1564823) (lf 1564823)) (node (lf 13893198023) (lf 1004418175557320724) (lf 13893198023) (lf 13893198023)) (node (lf 1675407239156768868) (lf 8117540246923703418892) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3490145))) (node (node (node (lf 2885804043) (lf 963859940656201752) (lf 2885804043) (lf 2885804043)) (node (lf 16376103090) (lf 14630469678) (lf 16376103090) (lf 16376103090)) (node (lf 9224371956933029675210) (lf 1004410480452206634) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180221) (lf 972888576092618788) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1220629) (lf 113262784806990) (lf 1220629) (lf 1220629)) (node (lf 2072765) (lf 917568) (lf 2072765) (lf 2072765)) (node (lf 1990891) (lf 1004421477313478724) (lf 1990891) (lf 1990891)) (node (lf 3408135) (lf 990899676335603768) (lf 3408135) (lf 3408135))) (node (node (lf 1286173) (lf 1135009369000722448) (lf 1286173) (lf 1286173)) (node (lf 14564270279) (lf 14966128703) (lf 14564270279) (lf 14564270279)) (node (lf 16980484331) (lf 1062970465587028060) (lf 16980484331) (lf 16980484331)) (node (lf 3506497) (lf 9003074078436385194076) (lf 3506497) (lf 3506497))) (node (node (lf 10805813401) (lf 9150512885654113337368) (lf 10805813401) (lf 10805813401)) (node (lf 12470512453668770955282) (lf 14965588004) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130775) (lf 7305712375291212873748) (lf 16712130775) (lf 16712130775)) (lf 3342701))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 319523) (lf 136349643374616) (lf 319523) (lf 319523)) (node (lf 1089990970954113218) (lf 122607492284452) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 81370840236052) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624254603) (lf 89620399128600) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796967) (lf 837769590544482358) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 105014769811498) (lf 1810525) (lf 1810525)) (node (lf 141304224653501) (lf 1062968266563715108) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1243008891726479364) (lf 14631329882) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 516155) (lf 1117015860944044096) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 107759119622212) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 972886377069330488) (lf 3375377) (lf 3375377))) (node (node (lf 33537319477261) (lf 123151745286160) (lf 33537319477261) (lf 33537319477261)) (node (lf 14564270277) (lf 76972189581324) (lf 14564270277) (lf 14564270277)) (node (lf 2072813) (lf 129755190755432) (lf 2072813) (lf 2072813)) (lf 3227973))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 100066027552796) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571222) (lf 118753631862820) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445145505848) (lf 103358119854116) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537246859) (lf 1134996726765027356) (lf 10537246859) (lf 10537246859)) (node (lf 35737953558553) (lf 113261912113206) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218653) (lf 1062972119552196658) (lf 139103322218653) (lf 139103322218653)) (node (lf 909407) (lf 990895278289027110) (lf 909407) (lf 909407))) (node (node (lf 3691175943) (lf 1135024764781297750) (lf 3691175943) (lf 3691175943)) (node (lf 1630403) (lf 9150566955237920948296) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 122608834904134) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 1062970465587003448) (lf 3408159) (lf 3408159))) (node (node (lf 121506572181645) (lf 1008926169741606928) (lf 121506572181645) (lf 121506572181645)) (node (lf 15772246155) (lf 990868890211549196) (lf 15772246155) (lf 15772246155)) (node (lf 1990771) (lf 882782497342259212) (lf 1990771) (lf 1990771)) (lf 3342667))) (node (node (node (lf 1220741) (lf 89620398407696) (lf 1220741) (lf 1220741)) (node (lf 1548429) (lf 8265042150715703230492) (lf 1548429) (lf 1548429)) (node (lf 136904298930391) (lf 105015306240038) (lf 136904298930391) (lf 136904298930391)) (node (lf 8255266875) (lf 103358120001572) (lf 8255266875) (lf 8255266875))) (node (node (lf 13892706443) (lf 1116992774085738550) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665754) (lf 1008908577555349562) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095537184) (lf 129755190755384) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105473) (lf 882803388063350834) (lf 2105473) (lf 2105473))) (node (node (lf 10330428900450345598996) (lf 927825091356721168) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 56630687948871) (lf 14362214486) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 1062972121162809418) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 8117540273311982485564) (lf 3244331) (lf 3244331))) (node (node (lf 86441664369572614215221262) (lf 1116976278525034520) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1810573) (lf 860290892853379092) (lf 1810573) (lf 1810573)) (node (lf 16846315699) (lf 972854491232010252) (lf 16846315699) (lf 16846315699)) (lf 3539291))) (node (node (node (lf 1253511) (lf 138551552344080) (lf 1253511) (lf 1253511)) (node (lf 12550856883) (lf 1134992876326748188) (lf 12550856883) (lf 12550856883)) (node (lf 67626206978131) (lf 122610042732582) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329366109) (lf 1062952873400696868) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570453523) (lf 123156241842240) (lf 5570453523) (lf 5570453523)) (node (lf 1423172670715281436) (lf 1008916274136809536) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 942147) (lf 891820491177246788) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 882808885621522488) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 900819985864507408) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 1008926170815397978) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 118760074444888) (lf 15772246187) (lf 15772246187)) (node (lf 3359035) (lf 8117540278809540624454) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 10201071640) (lf 1318945) (lf 1318945)) (node (lf 8781650092016033906830) (lf 990873288258060308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582645) (lf 801722100888141844) (lf 16980582645) (lf 16980582645)) (lf 3260771)))) (node (node (node (node (lf 155655) (lf 3178869) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 8265123213309972791320) (lf 1466531) (lf 1466531)) (node (lf 8929206034056095482002) (lf 107764957872164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393817) (lf 7969840197942238478356) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 13624369291) (lf 1134996726496591896) (lf 13624369291) (lf 13624369291)) (node (lf 65424767508519) (lf 9150422830154240180278) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057693) (lf 97862910672946) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131228) (lf 134148204068900) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537312403) (lf 917539) (lf 10537312403) (lf 10537312403)) (node (lf 1564855) (lf 1135043453861691456) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 1062972120760156228) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 990902974870536248) (lf 3522833) (lf 3522833))) (node (node (lf 51131384569877) (lf 13422362640) (lf 51131384569877) (lf 51131384569877)) (node (lf 50033081278475) (lf 860285394758287372) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960527) (lf 134155384815720) (lf 7449960527) (lf 7449960527)) (lf 3162439))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 10994736874783047434250) (lf 102265050841116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53332287348809) (lf 122610311200804) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315284696) (lf 909820588183601188) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537246853) (lf 1597486) (lf 10537246853) (lf 10537246853)) (node (lf 1405158271937331224) (lf 123157516910646) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 794719) (lf 107764957872184) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 972886377069330470) (lf 2105583) (lf 2105583))) (node (node (lf 10268893319) (lf 123158389456992) (lf 10268893319) (lf 10268893319)) (node (lf 1459221259681833026) (lf 119860592590926) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7986798631) (lf 945866978798223434) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 7305793462074738245692) (lf 3522847) (lf 3522847))) (node (node (lf 8117414157133615939732) (lf 1135043453861691408) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1810635) (lf 122604942589964) (lf 1810635) (lf 1810635)) (node (lf 7986896979) (lf 76972793561100) (lf 7986896979) (lf 7986896979)) (lf 3162451))) (node (node (node (lf 13221666949) (lf 107214597963792) (lf 13221666949) (lf 13221666949)) (node (lf 129754989936780) (lf 7896134290838605381660) (lf 129754989936780) (lf 129754989936780)) (node (lf 136903762043033) (lf 105015977410598) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980599003) (lf 115454224302116) (lf 16980599003) (lf 16980599003))) (node (node (lf 149534722342924) (lf 12483584058) (lf 149534722342924) (lf 149534722342924)) (node (lf 138001260109995) (lf 8265042167208377647162) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821469) (lf 882810542942093372) (lf 17248821469) (lf 17248821469)) (node (lf 8658067521) (lf 1062947375842525234) (lf 8658067521) (lf 8658067521))) (node (node (lf 10268893333) (lf 83570400100368) (lf 10268893333) (lf 10268893333)) (node (lf 98531217785703672605851654) (lf 14630649946) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255266891) (lf 972892981051457618) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 1098981670956892220) (lf 3162419) (lf 3162419))) (node (node (lf 1564833) (lf 100065759117336) (lf 1564833) (lf 1564833)) (node (lf 15906414733) (lf 1004410478975811604) (lf 15906414733) (lf 15906414733)) (node (lf 68727597867123) (lf 1098955282677432332) (lf 68727597867123) (lf 68727597867123)) (lf 3293533))) (node (node (node (lf 1646745) (lf 837759151089598488) (lf 1646745) (lf 1646745)) (node (lf 16308986035) (lf 1116992771199516718) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961242) (lf 6980100134) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 972885277557686308) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161191059) (lf 138549404860480) (lf 14161191059) (lf 14161191059)) (node (lf 1548475) (lf 981897974504865856) (lf 1548475) (lf 1548475)) (node (lf 1925349) (lf 909834883244310596) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 103361072824376) (lf 3252619) (lf 3252619))) (node (node (lf 14698127515) (lf 100063074762768) (lf 14698127515) (lf 14698127515)) (node (lf 57730333745223) (lf 122605479125012) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930661) (lf 1062968266563772504) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522875) (lf 9003074068540780544074) (lf 3522875) (lf 3522875))) (node (node (lf 6509830173) (lf 1116976278525181976) (lf 6509830173) (lf 6509830173)) (node (lf 15034073288) (lf 122605479460884) (lf 15034073288) (lf 15034073288)) (node (lf 2023543) (lf 909808493555646484) (lf 2023543) (lf 2023543)) (lf 3211625)))) (node (node (node (node (lf 548883) (lf 3309941) (lf 548883) (lf 548883)) (node (lf 1315106069256880132) (lf 9150593950447406153752) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 103367511432038939215151174) (lf 108858027065380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528306077785) (lf 8117450179329202356244) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944059559947) (lf 89620667170844) (lf 15944059559947) (lf 15944059559947)) (node (lf 65424633258007) (lf 12214337590) (lf 65424633258007) (lf 65424633258007)) (node (lf 1567320846287716380) (lf 891817741525762098) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9335178535360133824700) (lf 107756703383590) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537312389) (lf 16643981347) (lf 10537312389) (lf 10537312389)) (node (lf 11806492703664705601568) (lf 123158724870216) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 909835989198389318) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 972892974139195448) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736280076) (lf 1008919572671741968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328513094792527882) (lf 1004410478438940684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407344877774) (lf 666609714423037964) (lf 131407344877774) (lf 131407344877774)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15771984011) (lf 900805692213428252) (lf 15771984011) (lf 15771984011)) (node (lf 48934106505241) (lf 129755190755364) (lf 48934106505241) (lf 48934106505241)) (node (lf 140754200477912) (lf 882803388063301668) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1140973575) (lf 136352529055790) (lf 1140973575) (lf 1140973575)) (node (lf 1531963) (lf 8265123229802647207990) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 111063492804664) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 9002812842170206535722) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 136350381572208) (lf 14429642899) (lf 14429642899)) (node (lf 1459221259480481796) (lf 138552290541646) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 135255904018630) (lf 1004421477716131914) (lf 135255904018630) (lf 135255904018630)) (node (lf 3260709) (lf 882808888037507132) (lf 3260709) (lf 3260709))) (node (node (lf 270351) (lf 7379400274593406222360) (lf 270351) (lf 270351)) (node (lf 13624713357) (lf 1098955282677751820) (lf 13624713357) (lf 13624713357)) (node (lf 7718199347) (lf 7231925394598193938444) (lf 7718199347) (lf 7718199347)) (lf 3359063))) (node (node (node (lf 4764917767) (lf 1597456) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 119857237147676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1117015867454570696) (lf 108864469516326) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846250203) (lf 129749620293668) (lf 16846250203) (lf 16846250203))) (node (node (lf 1204243) (lf 1116994973108994106) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 123157785346106) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005191840) (lf 909830485197799484) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8657969249) (lf 7748515314347014651954) (lf 8657969249) (lf 8657969249))) (node (node (lf 119307817394325) (lf 900805692213133328) (lf 119307817394325) (lf 119307817394325)) (node (lf 127008023060679) (lf 136354475212896) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 122609640210514) (lf 16040960235) (lf 16040960235)) (node (lf 3326259) (lf 7969939303522319876164) (lf 3326259) (lf 3326259))) (node (node (lf 1564827) (lf 9150404799263056248856) (lf 1564827) (lf 1564827)) (node (lf 43435743043599) (lf 909808494965243924) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675407239156768882) (lf 8117450174931155845132) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3408225))) (node (node (node (lf 1812045835) (lf 927848735823216664) (lf 1812045835) (lf 1812045835)) (node (lf 16443138197) (lf 13422362670) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139035) (lf 134155384815654) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 972886377069330468) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161240211) (lf 13826023502) (lf 14161240211) (lf 14161240211)) (node (lf 16980091067) (lf 14362001472) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 1004418178778546244) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 909834881834975288) (lf 3318163) (lf 3318163))) (node (node (lf 14698111115) (lf 12482723856) (lf 14698111115) (lf 14698111115)) (node (lf 13490512069) (lf 107764958093380) (lf 13490512069) (lf 13490512069)) (node (lf 1639378441399517284) (lf 120959097700444) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3408193) (lf 1062968266563846232) (lf 3408193) (lf 3408193))) (node (node (lf 4362346513) (lf 8265042148516679974936) (lf 4362346513) (lf 4362346513)) (node (lf 12470512453668972421186) (lf 1099000914557960212) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986667575) (lf 81367618863124) (lf 7986667575) (lf 7986667575)) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 56628003266567) (lf 10469359644) (lf 56628003266567) (lf 56628003266567)) (node (lf 135804116164807) (lf 122609103093796) (lf 135804116164807) (lf 135804116164807)) (node (lf 66527500640313) (lf 8117540251321749930004) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1206973497100812292) (lf 963859940924637212) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 104465887019158) (lf 1135007169977516086) (lf 104465887019158) (lf 104465887019158)) (node (lf 16980353243) (lf 990896933328093234) (lf 16980353243) (lf 16980353243)) (node (lf 1056863) (lf 118753161838630) (lf 1056863) (lf 1056863))) (node (node (lf 3691192343) (lf 981902377450422358) (lf 3691192343) (lf 3691192343)) (node (lf 581699) (lf 8043744296414825070664) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 972886377539240006) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 118754235842616) (lf 3473693) (lf 3473693))) (node (node (lf 88521223348365) (lf 16643981328) (lf 88521223348365) (lf 88521223348365)) (node (lf 15772278987) (lf 945832893937762316) (lf 15772278987) (lf 15772278987)) (node (lf 1657386792662171752) (lf 8117234002149041668108) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3195211))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 1941675) (lf 85769423683612) (lf 1941675) (lf 1941675)) (node (lf 66526963769369) (lf 134148203995172) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389615707) (lf 972875381952888868) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301723147) (lf 107214598045750) (lf 5301723147) (lf 5301723147)) (node (lf 67624059232299) (lf 9298276005921082507318) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843297) (lf 120952453587000) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 1062942977796014122) (lf 2023647) (lf 2023647))) (node (node (lf 7896026202252887867526) (lf 702645106632753168) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630279) (lf 981897975981359182) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820872) (lf 111057654505546) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211559) (lf 7969903270327254335548) (lf 3211559) (lf 3211559))) (node (node (lf 778267) (lf 9297861658262689251352) (lf 778267) (lf 778267)) (node (lf 1810629) (lf 105013292875796) (lf 1810629) (lf 1810629)) (node (lf 16443662515) (lf 882782497342423052) (lf 16443662515) (lf 16443662515)) (lf 3211609))) (node (node (node (lf 1237127) (lf 123156241842192) (lf 1237127) (lf 1237127)) (node (lf 11289668611578869858322) (lf 138548935098396) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9150593986187843141784) (lf 122609103093798) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2072701) (lf 945859281344233508) (lf 2072701) (lf 2072701))) (node (node (lf 5570207763) (lf 548928) (lf 5570207763) (lf 5570207763)) (node (lf 35738222026781) (lf 9298167921729048674362) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 990896933999181884) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 9002902918560800620594) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269787) (lf 1116978477548142608) (lf 1269787) (lf 1269787)) (node (lf 8486466157489772093634) (lf 138555109113976) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 1099000918718709842) (lf 16040943819) (lf 16040943819)) (node (lf 3178809) (lf 1062957271447568452) (lf 3178809) (lf 3178809))) (node (node (lf 1826967) (lf 9150422813661565763608) (lf 1826967) (lf 1826967)) (node (lf 16040714443) (lf 972882532805312532) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028083) (lf 972854492306014220) (lf 139104933028083) (lf 139104933028083)) (lf 3514795))) (node (node (node (lf 5033517067) (lf 963877532842246168) (lf 5033517067) (lf 5033517067)) (node (lf 16376021140) (lf 15033172014) (lf 16376021140) (lf 16376021140)) (node (lf 8191345281055680184474) (lf 891817740988891178) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719085) (lf 972892974139195428) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182728842672787832836) (lf 1117005970372755534) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980091037) (lf 16643981376) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 990899682979577924) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 107759119401016) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 109955995140112) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646791) (lf 860268902083624972) (lf 1646791) (lf 1646791)) (node (lf 1941739) (lf 1062972122370768988) (lf 1941739) (lf 1941739)) (node (lf 3522881) (lf 1099008059235991656) (lf 3522881) (lf 3522881))) (node (node (lf 15100813469) (lf 117657945423896) (lf 15100813469) (lf 15100813469)) (node (lf 102158438020456222074355730) (lf 105014769303588) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130743) (lf 882786895388934164) (lf 16712130743) (lf 16712130743)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 352291) (lf 138548666662936) (lf 352291) (lf 352291)) (node (lf 981902380672499858) (lf 12818251812) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 1062930883168108564) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476787339) (lf 107212585173016) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796951) (lf 7379535399074901999670) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057755) (lf 122606955855914) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 1098997064119549988) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1243008891927830532) (lf 15033172003) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 516151) (lf 1135030259721961536) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 122608700686404) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 108858631045176) (lf 3408145) (lf 3408145))) (node (node (lf 51129505521677) (lf 7516717072) (lf 51129505521677) (lf 51129505521677)) (node (lf 1777865) (lf 105012756004876) (lf 1777865) (lf 1777865)) (node (lf 1957999) (lf 129749620686943) (lf 1957999) (lf 1957999)) (lf 3260741))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 32438747488267) (lf 9150404801462079504412) (lf 32438747488267) (lf 32438747488267)) (node (lf 9076798002144061472918) (lf 122610042732580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955257345633878072) (lf 118753161691172) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537246859) (lf 107214597963822) (lf 10537246859) (lf 10537246859)) (node (lf 66524816023607) (lf 8265069186607118663734) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353181) (lf 105015977410616) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 891820483057057830) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838659591) (lf 1008926176385433690) (lf 5838659591) (lf 5838659591)) (node (lf 1663171) (lf 9150593976835685220424) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1062958376529264710) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 1098999263142838328) (lf 3440927) (lf 3440927))) (node (node (lf 121508719730837) (lf 1117015860944044048) (lf 121508719730837) (lf 121508719730837)) (node (lf 129207314800843) (lf 1004423672578670604) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986913395) (lf 891789696731217932) (lf 7986913395) (lf 7986913395)) (lf 3359055))) (node (node (node (lf 1613957) (lf 89620666875920) (lf 1613957) (lf 1613957)) (node (lf 1941693) (lf 9150485866255372320796) (lf 1941693) (lf 1941693)) (node (lf 123709622509721) (lf 122607492284454) (lf 123709622509721) (lf 123709622509721)) (node (lf 8255135803) (lf 107756703383588) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706439) (lf 1116999922186387510) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550600218) (lf 102262098100282) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695200) (lf 129757338239032) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 891810587452309554) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330573015638421454868) (lf 10200743952) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 47834057990151) (lf 136353804124246) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 1098989372571549770) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 972880880585080892) (lf 3359023) (lf 3359023))) (node (node (lf 1319067) (lf 6863008534118911098904) (lf 1319067) (lf 1319067)) (node (lf 1941645) (lf 1004406080929234964) (lf 1941645) (lf 1941645)) (node (lf 16309182643) (lf 990868890009927692) (lf 16309182643) (lf 16309182643)) (lf 3178845))) (node (node (node (lf 1646727) (lf 878287699444989976) (lf 1646727) (lf 1646727)) (node (lf 12282388627) (lf 9298275991627431346204) (lf 12282388627) (lf 12282388627)) (node (lf 67626206978123) (lf 120959097602086) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366077) (lf 891820483057057828) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10134659219) (lf 10939662400) (lf 10134659219) (lf 10134659219)) (node (lf 1423205656265465914) (lf 1117002666804314176) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 942115) (lf 891820484734795844) (lf 942115) (lf 942115)) (node (lf 3195139) (lf 909830483788398648) (lf 3195139) (lf 3195139))) (node (node (lf 10537361555) (lf 927841584031383568) (lf 10537361555) (lf 10537361555)) (node (lf 1646665) (lf 9150593986731289870426) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 118754235899992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391803) (lf 972886378143219782) (lf 3391803) (lf 3391803))) (node (node (lf 2214830105) (lf 981868287690801176) (lf 2214830105) (lf 2214830105)) (node (lf 1695945) (lf 1004423673115541524) (lf 1695945) (lf 1695945)) (node (lf 16712114405) (lf 81367618846740) (lf 16712114405) (lf 16712114405)) (lf 3309923)))) (node (node (node (node (lf 548871) (lf 3195253) (lf 548871) (lf 548871)) (node (lf 160531180961796) (lf 9150566928849641881624) (lf 160531180961796) (lf 160531180961796)) (node (lf 1761367) (lf 107758515421220) (lf 1761367) (lf 1761367)) (node (lf 66528440295513) (lf 8117414150532183326740) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13624500363) (lf 1135014318682636312) (lf 13624500363) (lf 13624500363)) (node (lf 65424767508503) (lf 9297996782744185028662) (lf 65424767508503) (lf 65424767508503)) (node (lf 1567320846489067610) (lf 882810542271004722) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445872513900345131196) (lf 1099008059235991588) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86321931657349) (lf 1335408) (lf 86321931657349) (lf 86321931657349)) (node (lf 70922862567481) (lf 113263120072776) (lf 70922862567481) (lf 70922862567481)) (node (lf 7852630117) (lf 1098986074036666436) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 111057654333496) (lf 3178773) (lf 3178773))) (node (node (lf 51131384569869) (lf 1117002666804314128) (lf 51131384569869) (lf 51131384569869)) (node (lf 58829979607051) (lf 105012756152332) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449731119) (lf 1099008059235991647) (lf 7449731119) (lf 7449731119)) (lf 3211591))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 10994736881380117200906) (lf 8264979100320919928860) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526963769431) (lf 12818645028) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754200477940) (lf 972870983906312228) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1286285) (lf 117660831105070) (lf 1286285) (lf 1286285)) (node (lf 1405189058732695606) (lf 12214730806) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 778331) (lf 107758515421240) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 118754235842598) (lf 2105567) (lf 2105567))) (node (node (lf 12282175639) (lf 1117015863829921888) (lf 12282175639) (lf 12282175639)) (node (lf 1459205866317692932) (lf 123159127523406) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 6912794663) (lf 1004418179181199434) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 7748515319844572790844) (lf 3178789) (lf 3178789))) (node (node (lf 8117414157133615939724) (lf 6715317487938654404632) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1941707) (lf 1062954524816015372) (lf 1941707) (lf 1941707)) (node (lf 7986896947) (lf 76969572352012) (lf 7986896947) (lf 7986896947)) (lf 3227987))) (node (node (node (lf 1105927) (lf 102265520603152) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 8265069172313467502620) (lf 25841409253391) (lf 25841409253391)) (node (lf 136904298930377) (lf 107764957872166) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980598971) (lf 118753161838628) (lf 16980598971) (lf 16980598971))) (node (node (lf 1224996691971784716) (lf 13087752250) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138001260109979) (lf 9150485882748046737466) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304993) (lf 882808887433527356) (lf 15101304993) (lf 15101304993)) (node (lf 8658034801) (lf 7231970451485188653106) (lf 8658034801) (lf 8658034801))) (node (node (lf 119307280507029) (lf 1116976278524854288) (lf 119307280507029) (lf 119307280507029)) (node (lf 98531217821732469624815622) (lf 136354072559706) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8255266859) (lf 1004421478253002834) (lf 8255266859) (lf 8255266859)) (node (lf 3227955) (lf 9003074060844199149628) (lf 3227955) (lf 3227955))) (node (node (lf 1826977) (lf 7896026202248525037592) (lf 1826977) (lf 1826977)) (node (lf 1062970471896088716) (lf 891794096455729172) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727597867109) (lf 7969840193544191967244) (lf 68727597867109) (lf 68727597867109)) (lf 3342685))) (node (node (node (lf 109961364422788) (lf 89620398735384) (lf 109961364422788) (lf 109961364422788)) (node (lf 8929061901273685835922) (lf 12482723886) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 129755190755366) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 107759119400996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013723795) (lf 13423370312) (lf 12013723795) (lf 12013723795)) (node (lf 12685107357) (lf 1008919572671742016) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 1004413780731969604) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 1062952873400696888) (lf 3260675) (lf 3260675))) (node (node (lf 12550627475) (lf 1116992771199516688) (lf 12550627475) (lf 12550627475)) (node (lf 57730333745221) (lf 12818571300) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429788193594314408036) (lf 1062972122102333528) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277117) (lf 9003074072938827055186) (lf 3277117) (lf 3277117))) (node (node (lf 2214797329) (lf 1134990677303099416) (lf 2214797329) (lf 2214797329)) (node (lf 1728595) (lf 1062954525352886292) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 972858889278357524) (lf 8121147507) (lf 8121147507)) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 1116976278525575192) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 103367511432038939215151126) (lf 122608834625572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077753) (lf 882786897804951572) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944059559941) (lf 927831143905607708) (lf 15944059559941) (lf 15944059559941)) (node (lf 93696104730989123407855638) (lf 1008906378532094006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305051) (lf 909832140035276850) (lf 15101305051) (lf 15101305051)) (node (lf 9445872510601273245884) (lf 108856349229094) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 702645114753925252) (lf 16644595832) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11806492703664705568800) (lf 13422690376) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 909835982755938374) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 990907372917112888) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 14362001424) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328519691862294538) (lf 891789698409218060) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129856946281) (lf 6936642381429482881036) (lf 62129856946281) (lf 62129856946281)) (lf 3457353))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 927827290380304412) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526426882073) (lf 129749620613156) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754200461528) (lf 891810587452260388) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 3154255887) (lf 138551552344110) (lf 3154255887) (lf 3154255887)) (node (lf 33539064487979) (lf 1008906379606097974) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 122609103093816) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 882798990016839722) (lf 2056415) (lf 2056415))) (node (node (lf 12282159239) (lf 136352529055856) (lf 12282159239) (lf 12282159239)) (node (lf 15369576645) (lf 8043744299713359953998) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642343) (lf 990902975072010314) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309861) (lf 8707746011679214305340) (lf 3309861) (lf 3309861))) (node (node (lf 778273) (lf 85772107743256) (lf 778273) (lf 778273)) (node (lf 15906611403) (lf 105013292859412) (lf 15906611403) (lf 15906611403)) (node (lf 16577896691) (lf 7305712370893166362636) (lf 16577896691) (lf 16577896691)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 117658683621392) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 123155772080156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1008925627905540248) (lf 122608834625574) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16846250171) (lf 134148203675684) (lf 16846250171) (lf 16846250171))) (node (node (lf 1543675923) (lf 1135009371618508858) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150619963546) (lf 12483166266) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 945860937725395004) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 7969876243231931924530) (lf 8657969217) (lf 8657969217))) (node (node (lf 14563877013) (lf 10469212176) (lf 14563877013) (lf 14563877013)) (node (lf 118210990497927) (lf 138553498501216) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846266603) (lf 1062964968028889170) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 8117540277710028996676) (lf 3359031) (lf 3359031))) (node (node (lf 1826971) (lf 9297978751853001097240) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339945998) (lf 1004413777510744084) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1675405039932162148) (lf 882782499758440460) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3440993))) (node (node (node (lf 2885787659) (lf 10200834072) (lf 2885787659) (lf 2885787659)) (node (lf 16443220117) (lf 13825065006) (lf 16443220117) (lf 16443220117)) (node (lf 138003407855819) (lf 882810541734133802) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 108858631045156) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161436819) (lf 963883583041880142) (lf 14161436819) (lf 14161436819)) (node (lf 139100906021021) (lf 14630469696) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 972885284470063172) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 945863679390810168) (lf 3326211) (lf 3326211))) (node (node (lf 14698373275) (lf 102262098051088) (lf 14698373275) (lf 14698373275)) (node (lf 119310502125765) (lf 118760074371160) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639378441600868452) (lf 122610311299164) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3440961) (lf 9003074076237361938520) (lf 3440961) (lf 3440961))) (node (node (lf 6509830161) (lf 9150485864056349065240) (lf 6509830161) (lf 6509830161)) (node (lf 12470404365078690807826) (lf 12818104356) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130803) (lf 882786895388786708) (lf 16712130803) (lf 16712130803)) (lf 3260781)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 56628540137479) (lf 6863008536317934354460) (lf 56628540137479) (lf 56628540137479)) (node (lf 118211661586583) (lf 115461539381284) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943320) (lf 9003001981259928535060) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1206980094371930122) (lf 1008895937198424092) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 135252682399922) (lf 109963377180726) (lf 135252682399922) (lf 135252682399922)) (node (lf 14832853149) (lf 1004423675128807474) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 120952453529638) (lf 1007711) (lf 1007711))) (node (node (lf 5838675991) (lf 981902379597906006) (lf 5838675991) (lf 5838675991)) (node (lf 614467) (lf 8265105225299742343240) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1004421477447696454) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 1062968266563715128) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638229) (lf 16912449552) (lf 103914654638229) (lf 103914654638229)) (node (lf 13893197963) (lf 972882532268441612) (lf 13893197963) (lf 13893197963)) (node (lf 1657395039200723052) (lf 9002677717688710758412) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244363))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 12684976269) (lf 1116978477548437532) (lf 12684976269) (lf 12684976269)) (node (lf 66526426767385) (lf 134155384815652) (lf 66526426767385) (lf 66526426767385)) (node (lf 8389615675) (lf 990889780730806308) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154239495) (lf 13087719478) (lf 3154239495) (lf 3154239495)) (node (lf 67624059232283) (lf 900822184887844922) (lf 67624059232283) (lf 67624059232283)) (node (lf 70925010313249) (lf 120959097602104) (lf 70925010313249) (lf 70925010313249)) (node (lf 2023615) (lf 7969876238833885413418) (lf 2023615) (lf 2023615))) (node (node (lf 1253401) (lf 819738698689216528) (lf 1253401) (lf 1253401)) (node (lf 47834058006599) (lf 9298167932724164952142) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860044900) (lf 122609103339594) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309863) (lf 8707773033276978577468) (lf 3309863) (lf 3309863))) (node (node (lf 188431) (lf 819738698689396760) (lf 188431) (lf 188431)) (node (lf 1941701) (lf 122605478920212) (lf 1941701) (lf 1941701)) (node (lf 16577880275) (lf 891789696731381772) (lf 16577880275) (lf 16577880275)) (lf 3277145))) (node (node (node (lf 1630343) (lf 10939662352) (lf 1630343) (lf 1630343)) (node (lf 11289920815357227327522) (lf 1008892085954936860) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1117015867454455960) (lf 115461539381286) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 68727732084845) (lf 972880879511109668) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3422740499) (lf 1597504) (lf 3422740499) (lf 3422740499)) (node (lf 68723839311931) (lf 1135009369001164858) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 105015977771068) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 9002920932959310135346) (lf 17249018081) (lf 17249018081))) (node (node (lf 3959660571) (lf 1134992876326060048) (lf 3959660571) (lf 3959660571)) (node (lf 7896134315035445444742) (lf 8265123247394833252438) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943787) (lf 990910678095855704) (lf 16040943787) (lf 16040943787)) (node (lf 3211577) (lf 1098986069003403332) (lf 3211577) (lf 3211577))) (node (node (lf 1564815) (lf 9297996766251510611992) (lf 1564815) (lf 1564815)) (node (lf 13893197967) (lf 972858889748545556) (lf 13893197967) (lf 13893197967)) (node (lf 16712114419) (lf 9002983962463372509196) (lf 16712114419) (lf 16712114419)) (lf 3539297))) (node (node (node (lf 9597722763) (lf 981891931351760920) (lf 9597722763) (lf 9597722763)) (node (lf 134153036513428) (lf 917550) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029675162) (lf 972882534281707562) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 990907372917112868) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182728842672787832836) (lf 14362001475) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980091037) (lf 16912449600) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 990899676537126980) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 1062957271447273528) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025429) (lf 113254932676624) (lf 33537051025429) (lf 33537051025429)) (node (lf 14564270279) (lf 666609717040283660) (lf 14564270279) (lf 14564270279)) (node (lf 16980484325) (lf 1098999268176199772) (lf 16980484325) (lf 16980484325)) (lf 3547567)) (node (node (lf 15100813465) (lf 119856968712216) (lf 15100813465) (lf 15100813465)) (node (lf 133605361377491) (lf 93464864047140) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 909808493555810324) (lf 16577880279) (lf 16577880279)) (lf 3375473))))) (node (node (node (node (node (lf 286725) (lf 3506545) (lf 286725) (lf 286725)) (node (lf 417827) (lf 8265105198911463276568) (lf 417827) (lf 417827)) (node (lf 1089988771729391762) (lf 105015977410596) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 7231970434992514236436) (lf 2039929) (lf 2039929))) (node (node (lf 13624270987) (lf 1116982327987077144) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508531) (lf 102266795671606) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555816989) (lf 1062972119015325738) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527037) (lf 1098999263142838308) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86321931657363) (lf 15033172035) (lf 86321931657363) (lf 86321931657363)) (node (lf 516143) (lf 136347495825472) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 1062957277017636932) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 1062958370958917688) (lf 3457297) (lf 3457297))) (node (node (lf 33537050976269) (lf 136347495432208) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663051) (lf 122604942049292) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 129757338239080) (lf 7584211023) (lf 7584211023)) (lf 3293509))) (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 7379535384781250838556) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798001593970114710) (lf 120959097602084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554777) (lf 93462246801444) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1155211) (lf 113262784528430) (lf 1155211) (lf 1155211)) (node (lf 66524279136281) (lf 9150512902146787754038) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520860) (lf 103360468844600) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 909834881834975270) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 1117012567442522202) (lf 5838921751) (lf 5838921751)) (node (lf 1728707) (lf 9298167929425630068808) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1062958370959122502) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 129749620686904) (lf 3473695) (lf 3473695))) (node (node (lf 6936696433977169445004) (lf 1135030259721961488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8634058124478159274122) (lf 105012756545548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 972854491231846412) (lf 7852679251) (lf 7852679251)) (lf 3440975))) (node (node (node (lf 10000375941) (lf 13086605328) (lf 10000375941) (lf 10000375941)) (node (lf 1941645) (lf 9298059818845317169180) (lf 1941645) (lf 1941645)) (node (lf 136903762043081) (lf 12818251814) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599027) (lf 108856349229092) (lf 16980599027) (lf 16980599027))) (node (node (lf 113259295359110) (lf 1135007172595253302) (lf 113259295359110) (lf 113259295359110)) (node (lf 103916399648923) (lf 1116994970222854202) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450662432) (lf 134153237332024) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067569) (lf 972875381952938034) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252200188107210772) (lf 963853888912556048) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 56630687883271) (lf 138552827412566) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742763) (lf 1098989367538212938) (lf 7315742763) (lf 7315742763)) (node (lf 3506479) (lf 9002983988851651575868) (lf 3506479) (lf 3506479))) (node (node (lf 1319063) (lf 7379517368183718068248) (lf 1319063) (lf 1319063)) (node (lf 15906611397) (lf 882810540257738772) (lf 15906611397) (lf 15906611397)) (node (lf 9224480056519836713138) (lf 76972793724940) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3244381))) (node (node (node (lf 1253509) (lf 819744752580083736) (lf 1253509) (lf 1253509)) (node (lf 16308953267) (lf 100059853537326) (lf 16308953267) (lf 16308953267)) (node (lf 67626072694859) (lf 122610311200806) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329235005) (lf 909834881834975268) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10403094675) (lf 136350381572160) (lf 10403094675) (lf 10403094675)) (node (lf 1423205656064114716) (lf 1135017065582231616) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 106994141370981130044981282) (lf 1004411581708681284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 945859281344233528) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 12214255632) (lf 10537361547) (lf 10537361547)) (node (lf 48933166964805) (lf 1135030259722092640) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 122610042863704) (lf 1941613) (lf 1941613)) (node (lf 3473723) (lf 9003074066341757288518) (lf 3473723) (lf 3473723))) (node (node (lf 2214830097) (lf 1008889885857677336) (lf 2214830097) (lf 2214830097)) (node (lf 1843407) (lf 105013293416468) (lf 1843407) (lf 1843407)) (node (lf 16980549861) (lf 846758097832935444) (lf 16980549861) (lf 16980549861)) (lf 3342691)))) (node (node (node (node (lf 155659) (lf 3228021) (lf 155659) (lf 155659)) (node (lf 160535408844834) (lf 9298140881439586730008) (lf 160535408844834) (lf 160535408844834)) (node (lf 48934106587207) (lf 122608700391460) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440295481) (lf 8707709960891962720276) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7453250302387237781643) (lf 819744752848519196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30239992635415) (lf 900819985864589366) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567305453124927516) (lf 882803389875388466) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445872513900345000124) (lf 882798990016725030) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537345173) (lf 917571) (lf 10537345173) (lf 10537345173)) (node (lf 11806208975238779568160) (lf 8043708267617806041160) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 1098986069003329604) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 1062960569982206008) (lf 3277077) (lf 3277077))) (node (node (lf 85835946946058649289785356) (lf 1135017065582231568) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12175328519692063694914) (lf 882810539720867852) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 1099008066416705644) (lf 16040943823) (lf 16040943823)) (lf 3227975))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 837755300114546716) (lf 12550758539) (lf 12550758539)) (node (lf 53332287348761) (lf 6980100132) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058410315284696) (lf 97860293378084) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1171471) (lf 119859854393390) (lf 1171471) (lf 1171471)) (node (lf 1405189058262908952) (lf 136351656640566) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 778327) (lf 122608700391480) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 1098997064119549990) (lf 2105535) (lf 2105535))) (node (node (lf 14429659287) (lf 1117015865977405536) (lf 14429659287) (lf 14429659287)) (node (lf 11953940559313576148996) (lf 13825343566) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 972888583004946506) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 7969876248729490063420) (lf 3195173) (lf 3195173))) (node (node (lf 8117414155484147122316) (lf 6862891440528599253016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663117) (lf 1062926485121916940) (lf 1663117) (lf 1663117)) (node (lf 8255332435) (lf 882782497342275596) (lf 8255332435) (lf 8255332435)) (lf 3277139))) (node (node (node (lf 2617368583) (lf 10939269136) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810471) (lf 9298086840443081441308) (lf 61026049810471) (lf 61026049810471)) (node (lf 136904298930329) (lf 107758515421222) (lf 136904298930329) (lf 136904298930329)) (node (lf 16846315739) (lf 120952453529636) (lf 16846315739) (lf 16846315739))) (node (node (lf 149535729000462) (lf 1008908582051905594) (lf 149535729000462) (lf 149535729000462)) (node (lf 7010609527555859234970) (lf 9298059835337991585850) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17248821465) (lf 891817742196850748) (lf 17248821465) (lf 17248821465)) (node (lf 8658034785) (lf 9002857882564526833714) (lf 8658034785) (lf 8658034785))) (node (node (lf 14563877015) (lf 837755296490422288) (lf 14563877015) (lf 14563877015)) (node (lf 98531217821735768159698950) (lf 138553095848026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181262891) (lf 990907379560972370) (lf 7181262891) (lf 7181262891)) (node (lf 3277107) (lf 7969885260326791331908) (lf 3277107) (lf 3277107))) (node (node (lf 1269911) (lf 8264961083723387158552) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 1004411578487455764) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 8707709956493916209164) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3318163))) (node (node (node (lf 1138699) (lf 107212584779800) (lf 1138699) (lf 1138699)) (node (lf 12685041813) (lf 524334) (lf 12685041813) (lf 12685041813)) (node (lf 138003542139091) (lf 129757338239014) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 1062957271447273508) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161207443) (lf 1008916278633300040) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 1117005965339246656) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 945863686705791044) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 1098981670956531768) (lf 3285391) (lf 3285391))) (node (node (lf 14698111123) (lf 102258876825616) (lf 14698111123) (lf 14698111123)) (node (lf 1477229061188665412) (lf 14965792806) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1639371844329750628) (lf 1098997069152944216) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3350935) (lf 990910672257384536) (lf 3350935) (lf 3350935))) (node (node (lf 4362346521) (lf 109961363914776) (lf 4362346521) (lf 4362346521)) (node (lf 63228026216531) (lf 1062930883168428052) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 990873288056274964) (lf 8121147479) (lf 8121147479)) (lf 3506539)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 30239724199943) (lf 9298275989428408090648) (lf 30239724199943) (lf 30239724199943)) (node (lf 103367511432038939215052822) (lf 111063492804644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528305946681) (lf 9002893894868871446548) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9887580933094851559428) (lf 10940022812) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93696104730989123407757334) (lf 100063074844726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 1004413779524010034) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056887) (lf 111055640920102) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 16912769148) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 136352864600136) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1004413780866187334) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 1062964968028782648) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186389) (lf 15033171984) (lf 103914386186389) (lf 103914386186389)) (node (lf 99740291233317385788735498) (lf 909832137485139980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926084186217) (lf 7231790286609372577804) (lf 70926084186217) (lf 70926084186217)) (lf 3539273))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 1548459) (lf 10469507100) (lf 1548459) (lf 1548459)) (node (lf 66526963769417) (lf 129757338239012) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056315) (lf 909824986230177828) (lf 2056315) (lf 2056315))) (node (node (lf 5301739535) (lf 837769597188259894) (lf 5301739535) (lf 5301739535)) (node (lf 67624059232307) (lf 9150593966940080570422) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827031) (lf 118760074313784) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 972870983906426922) (lf 2056383) (lf 2056383))) (node (node (lf 14429642887) (lf 138549404860528) (lf 14429642887) (lf 14429642887)) (node (lf 13490495621) (lf 8265105228598277226574) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642341) (lf 1004423676739420234) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 8117459208518689669180) (lf 3326245) (lf 3326245))) (node (node (lf 221207) (lf 8264843990133075312664) (lf 221207) (lf 221207)) (node (lf 14832722061) (lf 81370236092436) (lf 14832722061) (lf 14832722061)) (node (lf 16846332147) (lf 9002812825677532119052) (lf 16846332147) (lf 16846332147)) (lf 3490135))) (node (node (node (lf 9666409167489918418951) (lf 117660831105040) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 1466419) (lf 10469900316) (lf 1466419) (lf 1466419)) (node (lf 1117015867454570648) (lf 111063492804646) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16846119099) (lf 882808885621522468) (lf 16846119099) (lf 16846119099))) (node (node (lf 1812111379) (lf 113260637044800) (lf 1812111379) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 136351925076026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 1004418178241675324) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 9002893911361545863218) (lf 8657838145) (lf 8657838145))) (node (node (lf 14563942553) (lf 1008892084880637968) (lf 14563942553) (lf 14563942553)) (node (lf 127008023109831) (lf 16643981424) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 1062972121699680338) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 972885278631592004) (lf 3424567) (lf 3424567))) (node (node (lf 1237135) (lf 837753097870065688) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339913230) (lf 945837291984273428) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1675407238955417700) (lf 7969885229540465754124) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3473761))) (node (node (node (lf 5033271307) (lf 13087473688) (lf 5033271307) (lf 5033271307)) (node (lf 12617924756) (lf 14362001454) (lf 12617924756) (lf 12617924756)) (node (lf 120410684874907) (lf 882798991828877354) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180253) (lf 1062958370958917668) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7748434236364146507923) (lf 1008919579315667022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548445) (lf 15033172032) (lf 1548445) (lf 1548445)) (node (lf 1892515) (lf 972885278027612228) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 972885277557686328) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 1116994970222805008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13490512069) (lf 120959097626716) (lf 13490512069) (lf 13490512069)) (node (lf 16980484331) (lf 1062970471157170268) (lf 16980484331) (lf 16980484331)) (node (lf 3473729) (lf 1098999263142936668) (lf 3473729) (lf 3473729))) (node (node (lf 6510092321) (lf 113259898847256) (lf 6510092321) (lf 6510092321)) (node (lf 12470512451469747699730) (lf 6375653412) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130791) (lf 7231925398996240449556) (lf 16712130791) (lf 16712130791)) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 819740898383806492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9076798002144061571270) (lf 122609640030244) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950812216) (lf 9003074038853966594068) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1206980094170578948) (lf 89620667564060) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1107989974220161174) (lf 8265042165009354391606) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980386013) (lf 105015306682418) (lf 16980386013) (lf 16980386013)) (node (lf 974959) (lf 129749620293670) (lf 974959) (lf 974959))) (node (node (lf 3691175955) (lf 1008923975214694486) (lf 3691175955) (lf 3691175955)) (node (lf 680003) (lf 9150548940839411433544) (lf 680003) (lf 680003)) (node (lf 134156258156740) (lf 1004423676470984774) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522845) (lf 1098997064119550008) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682645) (lf 1008923970718318608) (lf 121506840682645) (lf 121506840682645)) (node (lf 15772377291) (lf 972854491702034444) (lf 15772377291) (lf 15772377291)) (node (lf 1657395039200723048) (lf 801717702841630732) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3260747))) (node (node (node (lf 4630814725) (lf 1597475) (lf 4630814725) (lf 4630814725)) (node (lf 15906349227) (lf 7600959364060951412764) (lf 15906349227) (lf 15906349227)) (node (lf 12691900407449987498056) (lf 105014769303590) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8255332443) (lf 97863514603556) (lf 8255332443) (lf 8255332443))) (node (node (lf 5301723143) (lf 981891933365026870) (lf 5301723143) (lf 5301723143)) (node (lf 32439015923739) (lf 927843783054721082) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695256) (lf 12818645048) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1958079) (lf 8117540263416377835562) (lf 1958079) (lf 1958079))) (node (node (lf 31338296188949) (lf 83567178874896) (lf 31338296188949) (lf 31338296188949)) (node (lf 56630687899719) (lf 119861129461846) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282160193960349040712) (lf 1062960575552520266) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326247) (lf 7969939299124273365052) (lf 3326247) (lf 3326247))) (node (node (lf 778263) (lf 83567179055128) (lf 778263) (lf 778263)) (node (lf 1613965) (lf 1004396185324437524) (lf 1613965) (lf 1613965)) (node (lf 16577880243) (lf 909804095509299212) (lf 16577880243) (lf 16577880243)) (lf 3391835))) (node (node (node (lf 13355835527) (lf 136350381572112) (lf 13355835527) (lf 13355835527)) (node (lf 11289920813158002606098) (lf 9150593952646429409308) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 122609640030246) (lf 1794139) (lf 1794139)) (node (lf 68727732019261) (lf 990895278289027108) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3422773267) (lf 117658683621440) (lf 3422773267) (lf 3422773267)) (node (lf 68723570860061) (lf 9298276008120105762874) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 122608163815484) (lf 942187) (lf 942187)) (node (lf 141304157634784) (lf 9003001997752602951730) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 6107144219) (lf 376848) (lf 6107144219) (lf 6107144219)) (node (lf 8486430125394151096454) (lf 9150566962934502342742) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250187) (lf 990910671653404760) (lf 16846250187) (lf 16846250187)) (node (lf 3277113) (lf 9003074065242245660740) (lf 3277113) (lf 3277113))) (node (node (lf 1826959) (lf 900803493190172696) (lf 1826959) (lf 1826959)) (node (lf 16040714439) (lf 1004421474092253204) (lf 16040714439) (lf 16040714439)) (node (lf 16980549875) (lf 1098955282677825548) (lf 16980549875) (lf 16980549875)) (lf 3162467))) (node (node (node (lf 10403029131) (lf 1008895936929988632) (lf 10403029131) (lf 10403029131)) (node (lf 16376103060) (lf 16643981358) (lf 16376103060) (lf 16376103060)) (node (lf 9224371956933029609626) (lf 972870984376451114) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719037) (lf 990910671452045348) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1243008891927830546) (lf 14362894422) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1564735) (lf 1008926169741606976) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 1004423676336767044) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 1098986069003108408) (lf 3293453) (lf 3293453))) (node (node (lf 51129237069845) (lf 524304) (lf 51129237069845) (lf 51129237069845)) (node (lf 14564270277) (lf 1004384090159480844) (lf 14564270277) (lf 14564270277)) (node (lf 16980484325) (lf 1098999263142862940) (lf 16980484325) (lf 16980484325)) (lf 3178821)) (node (node (lf 123156108116120) (lf 123155503644696) (lf 123156108116120) (lf 123156108116120)) (node (lf 120410953375891) (lf 122606955348004) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 972858889278521364) (lf 16577880247) (lf 16577880247)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p26260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4b414d481b903a206a808c6a90d621a2a807c319007a04047f38330880f1714203500d82ce028c0d3500b896e18041a98424880f03d4203500989561b5c26186ef06250b4e18482d2a00f03ac2045005896e12cc22b5003896a12dc201425f840e097a56bca5915ae0b6c57d5001864e03ac2034fff8c9a0b4a7d4c327080d1d167d487449ffb02d412a4ffb8a5616b414884e704421bdc3f342d586120b527fcc16903593fde28485409feb081403a822c963b10f458e4b25886a10bc2198b249fe71ac435386329fe31b1c3364fef825e108a7f6c03906653fae102807b04590cce28783329fa7143c2a38319040a01d401c8fd28f0f1f3c3c347118f9e1c427f3c7890e271dbc3894fd583ea02d4383c7d7100a1c1c0674fd18b120c1c05a82528fff1674414882b0ffd3f3636583109f9312ac36984c49bff14346ff4fc58a22151c1028075042a08ac7d3872c86c70c8c25c84b706c51d2e411874a9ce339c428a85111ebd39c6737850d1ce13c7e07a840a852b0c1414a46e386021b8a789c42f14093ade41987448e3320ac38c4e9b8c92191c28047d98b12167a3a0c2fd0d251ce625581f70dc61314377c7790dd71f6c3ec46e383ee0c520d8c64502c60b0a0d7c1af038a06c231ac4e70dde15ca318c0d90205084e285821289df14b402a834c800f001c78d44e58c6a1aa431843b18fe61cc2016c6630ae5001e7e48f1f09e213bc27684e9196e001c010802900de0ec426e84df09ca169c2d48f131d8e1bac77b8e4d005a3c2404680831d6e370c01b8fd50e5a1b8c39c8741045a0acc74d826d0502088402a8f0306ee0d8420e841b054100b600386eb005a3bda379c78b0efd1bae1948fc90dd6147a1d8c3b11e3a1bae28180070a363bdc7e6832b0f0e1bcc39a8e4d0dd63e021d8c3b11c9937fe33285728fe313bc274837b06bd0ec62b380071f92147c01683b08ddf1fc441187de87633c2474d80070106370c01b808d1d6e151c2b38fc90a3e0804010850309de13a42948f810e5a1b8c3ef84e706363c0c1bb839d06bd001e7e48f1f0a0613c427780071c9a08047e88ef70a36011478e80331fce37fc01d8feb1d3614a47e2872d0e661b8c37787df10223fa478c83b1063a151427343b187623c227f5c5a70b523c4c07a8ec69fd3198c2eb4fe7800e13c42778fc91e3e39347e88ef7008a00cc06982010a0613ac0748ec70b52083c39686e30e9609841598fe7046a3ada7f3ce4d04023f2478f800709e213bc7e88ef7008a00cc0748ec70b52140c28d8f1d041e1cb437180eb1e261f7c18f854709ce14a474d420f8402083a10ac201006e08527f2c5450add3f8e09e806c9fa3393401f8fd09fc30c641994fdf8a8e15ba108c1f902b1001e1088e4d006e370c3758f1d000e090c77446eb8a36393401f8ef6800f1bac75b821100ba3c0c2938e9b009a008c72685470006080c7e48f1f0a0613c4276820f0e5a1b8c39c87410e960884116800705020acc1368ec68dd7084474d82030a06393401f8ef70a363c74375820e865f0cbc2b98fdd8f061fce40b87f284233f747268e9b0406140c1084fc584063f127eec023009a01747818fdf1dee146c78e872d0dc61f7c3a087391d36080c293831b1f923c7c28184f109da08841408fdd1d6e151c27385a91d8e09b4159822d00ea01ec6e183b31e113f7e39a86f30f0e0c6c281836906613f7637585811e391bae7e48f1f0a06159c375851e9fb719942eb46eb8e621bac3f982371dd20ea433280e71e113f26726851d1dee00fc10085031f9208427e6c3651f993f663c386f31faf1cd47c04fc98e6a1bcc3c38e4d0a3a3bdc01f8fc89fab140c7c04fd18402140c7e882149fa708b43a086e30efe0cca7e8c3190a061cd4379878706653f162818fc49f9f181409c829e9f9b3f342818fc90f0e1bcc39a8f811c993f3665b8cb9007200f46e18dff1f7f01fc7df47998f321b8c7e5c72d1f013f2618c850306653f1e3cc88230efd3f161088e4c805b146c78e8545063a147478f850309da01bc016802907763c6433180e70fe21b8c3cc839508be11842048f129f87062404f4fc18f32208c3964fbf8042006403e8fbd00d90cae18c832a9f7b05440a581e09f77144c01e83329f73036c0814fb78a2a08527dac6050272108a7d9c1eb0386130c39088330fa13ec618f85a701b60fe2382c66d019e20a441587049f5f040c7d6c7330e1f1fec387481f8f32208c37d473f8c4615d638b87db103d15c62ba84d70ae1039e2a2857281cb039c07281e08d2b0a942a046938d261a9c34a46f78dee1cfa39ec73d0f231f3c3c84f9b9f361d027d5c6a50b3e20c47d4c8330ff93e9641187988f171b8c3c54007800e00147d24e2b8a8e15147154fa790461d027cfc5471f3d1fae09781e08f5f1bbc3d746e78dce1faa7d2c2b50b5209823a7c6ef0e9d1e36373878c9f471e7440b87ac9f430c8419c4f9f8fe215ca7cec5730f323e6e41187f09f331b1c2cf473b904a1cea3d0c6f30f413e5e41187388e9b1d343a1c8170e853e560688f938fae3e4640287069f1f04cc09b80329f1b04d40988032825704ac09480329f1702d4067431386020c4a7c4c99b132e10b44ca4f8786c20f941b14f85838e073c0d64f83839207440d64f81840208427bfc6af0d4e08bc16a432d86320cb27bec1f70621) (q (ReplayFast.packedGroup 6 0xa6a864c0ad05e23fe2863c0ad034d431609c8424a18704bc21247d389861f4c3364fb78d923eda860c327064a11ea85fc169035542f62f98294a13b0e840b9847ea0e7161c38187090f4a201c84e47a7a0e61e9a85dc1270be620da7f4cfe9019d1c6e067871b032142e638e8768a16f0c0c3b186f50586045c12b829ea10b0f5c1ea8527210a0e5285ac09b21671c043c450b18a8242be3738780a11b0c2484650ad808620f401950ab8e2a1dd418a50a9825a0562853c16b093206b2852c71d0ef1428e8378330a0ef057483b50a182ca059c019507785be41da84fc11b029142761eb836b0b3d426e2dc9000a1333e4439247fd8ffa167284bc6a90d621a4284ac2350495424e36582dd20b942462fe86c0a11f16341ea508d8ca20b4c2dfc5bf0d81422e2c68252a1131504373872ea10f1de437584c6a10b1e8439350838072027a840c561046941fe32a82d4892f192c24b86909f971b847e5505385c2414a83ec0b5019941ee24586c9098941961709064a0f3057483bc63d058941d628e8fa08fd712dc3f547958f2a1f5a839c7b5082d41460b59050a0e307dc81e5029a052167282dc6d520b541be39b8788a0db3e4c263506b9d6e1c0a38bc1fd09a50c461888717029141a67c682a0a0cf03041eb506583d2122c81e50638cae1202830c12d053d40ee2c3903aa0bf02d482ec3132086033282dd0471012167282cc12d0541415e1cc847a9f6f3edc2625055823a0522829c6cb062541461cc847ea09f1444826d031076215ca825c39d011d41261cc869982ea195c23f45a18d7210922cdc5a10d32166a823c1e9208b1b5418950438e121de2820c6d7062540fe3758746a07b1b5c18986ef098940ee05b83d4a073200c2cf50378b0e0cf41eb48098ef62022814cffd098d1c5e38b87789ffb1bac4034ffb906a033a7f4c7a50e053f6e06788350b3d1c6e7c8871a9f9b18ec2354fb78cde1f4e40887d29f671c1c8194f958f0e1c9a7c3c7e10fa13df637a87d0907b016402d81e090771bc439348399f2a40ca41bc1c30fc920d638588089067144c8144831816e033a415c4ab1f650cbe18c832e9053080c7fd48258a1a3fa2411c5151fb500b6286802c8e730c0439c481d860e3ff240bc3011f990cce18c8332900b00ec7db47db8a2a3e02109c201042518c601e863084b7081c12d420d8402083218ac3010629094e1838252845b0814116422b840a08aa1cbc31d072d1f3e0f98f8a898b12ac262434986360d221a6c31b06990a5e18282968443080c110421f8406087a12ac30704a90e4e18e839284a30c1c1284229840a08a2130c20704c10976103825c8f530c047be431186020c42187c301061d1df61918f8687ef0c7c1fb434b86360d2a1a7c31b069d0fce18f83f287f70c7c1fd43f5863e0fd21eac4b107a91c863be87208ef71df43bd476b8efa1daa3a4c77d0e911c2e3be870a83871f6c0e1471d8fb61c723b7c7db0f511c263ed87088e2f1f6c38b40158ede005239bc76f0e6d1c063b787008ea71dbc3a946f18f9e1bc23e5c7cf0f951bfe3e786fe8f631f3c3d84803900a200a3cac8050f291ed640e87b4902320ac41447bf90561efa3b2c82b0ec91f8641987e08deb20cc37a47b390661eca3d2c8330f491d8e41987628eab20cc3aa47fb8ff620423e4c7fb0f911ef63fd87bc8edb1fec3b6475f8ff61d7a3e3c8170f8d1e7640b879c8dfb205c37e47bb904a1eea3aec8250eb91cae411872a8dc3208c37047ab90461eaa352c8390d491fbe41e86a48fcf20d435247e590761a923f1c8370d491f8641886a48aa31fbc2a844e78fc6139a3efc7e109cd1cae3ef84e68e531f9c27347278fca139a0e1c72903851c9639381c28e431cac0e146f98e4a070a37ac7210385015e37c8056802b1bd400a46f18de20052376c6ed00291ba637480148dcb1b9400a46e18dc2005281ac3d9074d0b0e18182c2858b0c0c162446b895a11aa209c4af082510562578414882f12bc20b43d789620f5a1c8c31d07210e5618e8394871f0c741c743f9863e0fe2261c4ab098512fe25584be898312ac260501f83ee407a80bc309202d0ce619083389fdf12dc7f74fff86123ffa803c327200d40ce0fa8fc88dc71b5c3714feb8a9e3faa78fc5c51e3d3eee18c8fbaa063144410a47f180ba1fc20d8c303036113be18d84ee87c712e41f14479896a11e21d3c325074d0a76185829c85430c2c1504403864e100a16bc30905ad0b4618482d0859f0c24167440b864e102a202c32708090d861918360884f12dc2134425896e1092211c4b708450a6e185829a853f0c2c14f426d841609b211ac20904690d7e191835e86b70c8c1ad435d86460d72204c3270811107e25b841e884312dc21044d38966134a240c4b5090111f625a847c88f712d423d447f896a11fa80ec4492039400e19390029f6b12dc7da4fcf86163f3a817c1470faa1c5640e87148e471c8c0e1502d807a0cc2815c1031fce0cc23dbc7db0f6d1d5e40e8756a04f409c2ea50298baa0cc4813c787102540963888812a047082c326864704d90cc618c8330a0430c2c2fd812d053d407e25586d709853dfe0b88f7e880f0c9c203501d825e402a80dc1e905b640660ae81908e3f1df438f500983ee402280bc64d05a1131e25584c68673011419c5015896e12cc22950138616) (ReplayFast.packedGroup 6 0x3e0439786e7227d454e0408234a28701d404d513398ba1ca2871c309214b158c0468234a113151c3954d638a9e0e4a663c43b16b926fe28389be98db142c844821298cb10bc5b2499f886a10ec4cf49a19342253421789a498af12c406081c2927b24f4152893e937f16a44df4c4d8de21cd25facbf5189a35bc30a8d62989b186c30b8d8897eb32dc65f8613198d2e162888f810762039a05cd0a5189a02e46328bf522662e1401b91430e5a1cd43988fa50dfe1fcc1de83a918da315c288915301ce01dc871809ea2872fd48998b85214a313481883bd18d944ce85283bf189942965fa8c71807e31a628b8c619fb23f8262ec7371f01186639b820e8173120c30c80b917ea0eec1e083c3075631346368b8518ae145c01f9153206201dc39687350e623e9437f87f3072a027c2b9815f03d20b848298c53a14a0642625c077188f1cd437f809e9887103c5a24c3f8a162eee01f836d22392dc62938348960f106456cc05d06c12a5e03d854f0729209603b809e8c3345a45fa803b01720c2c54b87350e661c443fd81010c322b646388c4702820a8c1548c61155e17944124ad9817245842ea82a9188d299e16d82e115b1209630c8bf500762a5c39a8787226a3f84626461997ea186463285170a2231341e38c6c8c332fd401d8a6718e214547c08a6718e245845fa916900761cd439987110ff6040c4128618952f44645fa4a6797ea00ec1288c4d0a2e3f5c5fa85170076236e3c38fe08c33236c63642518a3a0e0419c40b984a202e48b6425197ea31a4285825100763e0439a871122d2040c5c282510312319430c83bb189926fe30985d48c332e145fa8c690a16094401d8f810e6a1e1c18c86191fda31b230cc0b9048a312a05cc619017226fc11c8c3e8c332fd4634850b04a200ec7c087350e2245a45c28187020502e65fa8c690a16094401d8f810e6a1c448b481030c3231c45fa8c690a16094401d8f810e6a0b7c05c49bf97ea31a4285825100763e04399876d0e5a3e9c1718feb030e062c62b915b1709186616c8bf518d2142c128803b1f021ccc3fd87350e2203e42e4916104fa459c62e8fb9030e208c5c2824718d909461288bba856f1ccc3fd85d084a3311c6348b070c363184307861922ea09cc621827518962dc418482ff061605544df8a67054e2a0c15b82b504a22a5a533c30905fe275c15b82b504a227a24dfc30b14ce0a9c4df4b07a2662c1c6298a70a2670c246298ac6960f45d41398c43188e2fd4634850b041e1ccc3af82ad050e09d462582b7056a2c1c629c6af0d7a18cc6238bf518d2142c10787330ebe0ac409e872f0dce450c0218c4d226644fc629917780ba01b2583cc3f18d22dc417f823b160e31b42cb8250a2eb2fd4634850b188e083c399875f0d5e1af4638862d0c2a29c41588b07130e162405a881d03da45ce3a391718e12033a8b5c1030e1e1ccc88c48db8312062c8b540b98e2245a45fa803b04022dc418482ff0616040408181e515fa2b045378a9311b6178c0ae811b15f60a5c3ac81c3017a02e4378516f8b7217a28b6c243189545ae6258249170945862d49161188545a606d80d918ba310c8b3c3090616459607a85c504d9458e121827ea2c30c2418585a30b4e09b407a8c5ca2a7151c8a98c3ea2bf453404d515d80060014116874d04c1456e1db8c64a2b340c439887f30a2215ba8abcb07054e2a5a128c58904a21d243f75025820240942ea515580ea027a8a9c3090a86151411a808d18ad454615a914f8a8e3fd28a6c6fd0e61452e28e8338a29300ec8a3c101228b3eb47c051438d5e1af48a0c62d226e18ca89fc3690a4e3fda89ec419200143de01f90f6a27716cc07183f6a273050408051378a3a44d61c18338a2670d941be8ff70a4e314a898c0430a3a44be1c18fa0a25b3e04895c5d50ff61cca894c5a90ba9449e2dc9006a24b16242ce50fb886a43ea891c3030c7a1f82890c1c903a2431a82ec6d503e6417288fc03f223b3f64195511b8802109a2dfc5c30b7d19be31e866ea23300ec106511783fa04bc26986a9084944563868100a11f030484741b98372033a889c36d1fed44460ba865708f91f4e36487d2a21f1b74317510d8dba440a885d043062944260ae91078c7a0b0a179c49f0db6160c1798690a20b1b2424284c4a20707ec26951018dae43fe0fa84c6a1fb122c0c950fb823a17bc20a50f984ae172413e50f78a2e0cc287acf8d0066099414f50ed84d20b4a5b0c5870b392a262448b54950b2a1429c8a88852f0a9c08d85f1052d2c965928f270c2e3dea592c6130c363ca258ec4351681281e58e8a1313e610c45034b1d964a2c745b050e7a1ce280a4f8d0ed13e143ce21c8437137143c60c5818d1b3143b621c90eca1df161c3f04fb78272109a58fc63b1f6d27c68778b1f087627c2877c42d085e27d2876c43708562822875c5ef0c3d03be07980ef03c143a621c8b16a1cf10dc4f750e580860452871c489072943860b482ed034d437e184816903c143760b482d4a1b705ac1cf847ea097030c82550bd824e42f286cc2c521af1d943b950b1a1620cc2820c1f7208143560b48ffea1a7128c0fd8ff8a1a307cc7e886d51d6e1dc418a47fd8fc21ff2867cf930199426684c80cc9efb12ac217811d1efa131a83dc1eb20f542e685c8190a19b010c03650cb8262))) (q (q (ReplayFast.packedGroup 6 0x354c8f28d0523b62eac25984b7141a359c22a836507720d0c1e08d86868701dc01c831f0a1e1514198877f0f0e3e9439d839506860fbc43a8726a3cb0eec1dc4a05940a476c5d54a05896a400c25b840523aa2fac2dc8d8b01a613b425983b9140a196c2538179141a359c01a80fb0e1e1e147dd91351a09283621486ad0d7618cc50651db87860ee2528c4b709720d948e74a0f8a1e3f843c187f301cd02ee05d80bf0dc128165028a0d0bc6283a506c38b096612dc22b8a0d1acd283e35684b3096e1aec6c58cc10c5a115c6b3861714052836501842d13fd27f625b84b523a1279625b84b509720d6c1ae84f300420e9a1dccd750d6a1ab435d84b5077218b44f2868f05f627f45078a0d090e26e2507ccc10d5a1aec1dc862d1b16185c8028d6693fb12cc4ff49e59aea12cc52884b513f90ee66ba83b913b312cc25a89fd13fe121c4da43b99aea1ad435681cd03aa12d48f28cdf035a06ac13991d505a6354c4ec8691077234f423089fc93b312d48ed89e513b20b7450751e5896a0bec4fe91db896629464ff8485140923f61be91ce871723f41c58d05077623f625a84b7167e12cc5a086b50d5a07340ea8d7523ce121c8f28a5111fa34f42308d53200647542dc81a9078a1a2a47ecd75096e12d459f84b31682121c52891e723ca07340ea83af05fa06b21c5c38b075634f21c5c483096a12dc59f84b3168212e459488fd07162d0c2c383c10786361c5d58fed00721e2438091db0da602640f58ffd0989479e25b84b5090a2cfa8f2c4b7168d478e01f8c30a3c33f9c07e444188821eee3dd87809077036c2d3883aa3bf475c6a951dda0720c528edc6d320663ff67fe859ea07340e43bb51d9886210dc5a051d5896e12d48ea51d78b72400a8eac0eb0809474e3038456a3a30c9c78f51cf80ba0d728e6c6db0946440a8e5ca5b2393121452951c78cae05d416a51c585c20b7c4eb456f8a1e15ba4d0c5b10c7a09824cfc2ef1ffd1d9626883ea868f0db42849190843703bc7d44125933e268205ec055043d015e3958075040a3e9c7fa822b063e1eac37083f907ee049405e821b068e06c43b280569faf137c1fc45af8b5e16cc1614faf8dfe3f5a3d8cfaf20611d463d88750a387061c7dc51c18c9611e229dc6130a7546fe39b903081c301dc04d4073863e038403986e0a37b11742fc84548e7701dc2a283928dcb1cec37251bb881a181c22c51b98e2604028dac6b10d52179c3464fb78c0a3eda7cec0770a8a3e741c950d385ea434a8d6c22f02e20b3a8aec0e304c246b47c0474f8e9e1364107872d1f4e1d2c8da474f84ba45743a78733041946de39d872ea36b097412d84df001e08b28d9c03f0a2e3f828d8c15508b9297e21e8a5ea35f1b5c26251ad8e961cb28d5cc71049146a61be806ca34f1cdc8d25145a28a040a8d0c0e32341469628b803f1f0146862d983f8a133315c3f2509385060aba410c77b104109261db8c0b04923012546c7fb0fe92a1e02091768ea709843a98728901f1b4418a4079840601e402780148ab30c241858a83151a0b8450e4249980202e41418b81101e143c619855917f62a1c15a8249180d2a1e184830b150d203e60080b905062e04184830b101e2ed4849813d15262a1c1548aaf213209d42f18c0705ba2ac284ccc0101720a0c0238c3904f216a42ea81a1101604543a580d304bd424e05c828316da424c06f80dd05fe0c2c5348a9312ce02d40f99098a1272ed405c828306120c2c8d08c390b52097c3a5880b0bae29a44b38a93150e02d40f99092a3430c241858a9313962a1c13a810f180e0b6c511480f9802036401e880f020233ee38787851fc1203e01e80b905062e04020880f0172013402e8c110a5a30b41b4833104421bde37b8788901f05047f1838518410ede1db91a118162e044078c3904e609c45da8cfb048e2ed4603823917f630cc2a3803d06123f843c487830e261fcc081857305c2454e16f8ac0901f0edc5c091a7076e459c60e91a11702302c4079179234a2ed2407d1a709f2454c5fd854722ce30742d391a9176a09bc60386650bae203c3f98dfea353459c60e91a58b4e469440985d70cca090c60351a7848e30ca8d0c3b71816142461643b7a2fe46841db51a58f0e3eea6acc2f704fd15be7f08fdd0add33ee0698d5890470a9c1548a92876f208c5c78bc7048e341c1db824319950ede01d916719de3e0439687350e623e9c38887f31f72062c67d83b719d2469411c8c74a34b151c2b982df1fd5208e13991790b4609bc8d08b8f041e1ccc3fd8ccb1a1a091c4118d06a3470b742e84c5d98ba20524dec2a5055226f28a9c30922a5468601f8c60a33f01748b6519d8c2a17528cdc01b004601b246dc8db0e691566184855922a546662a3802ca32f01dc2308394a32b06248aa519398ba1fe28c8c61b0a8141be8378212972f151c2a28c8321c634e25c4cb8921c62e5a8c7c5270a7d46362dc8fa8a31719a45c251898b7214028c3ca8f054e2b928c2c4f90469356606d83090616459c13685bb1ab1460e06c80db1802459c60e518180ea01dc63a90e319d145fe8bf850b0a12302a8bfcd010a2e30b28bec7570df145ee373853c8fdb18643f64d4fa2ce353a8bcc309061645d6074826ca2db010c0aa838500d945a608e90eb0aeb15d40a35161a24a1d1440e515b807e) (ReplayFast.packedGroup 6 0x14247f087850ff617540aa84b3096e474a3d0c07919da34443e08615195d0046230831d232e1e7c3d087af0e4e00441fc49138a5231423e0d1d519e6118435686bb0c5a1a1a14bc015017601e435686bb0c560a5c6768d1119f2184c343846123aa33ca343c4b516990a5e35d80bb0d5a18ac00a80790a1200e47f087890e6e1a1c14b86130426309237cc4b309720faa343c0791ae21aec356862b052e186c66443ef9ab611845a4842d167d0a5e14b8d4923aa12d46ad846116990a5e01c8509096612d47f087850ff62d345a984850bb1005605d8015006e30aa00acd8123aa35442d3807908c6141c69b8077063a024435684b70d7612d414b83cd1af615142c5862b1ac2184c5a28b4d12260fc4207872907de00522c5c6ad0d760dfc2a8c62d20290a5e14b83bd19fd0a5e283829688c714a463343ef87de347a05dc0790df21f0c05d8cff0072142414bcfe1052e30aa1f7c04d096e12e41bd835c87ab12cc25b8155070a115205dc091079a02ec03b91d707aa1184679850900723f843c48701013e05e40c6848919ae1a1c8f343d5896a02440e681d507aa283452943d581221f041e640bba3ae34b4676850900723f843bf87ab134202ec8d08273192d02ee69b91d71a5a350c01c85091fc21dfc18f84b3096e12e42318a0f16822cb448283ef07e202ec58e8d3311fa345c29383450e561b842c5807507aa1dbc2a848fd896e12e447e4b1d896612dc5a0836d081e2c4c1bd8d16941f34dc04881cd03aa1214243858314b6283613a81ac934302442b383cc8f8714740258d868f8312cc25a8b490916160c5a746f9a3ae02440e681d517ca2f540d48bd90c6311843188bf10a0a15148cb87a30e6e08545dc46318c6206341228bc48c6312d452943438a160852199c46123410a5e01b906e847f4554859833281fb03f425984b7047e2d1207ec4b3096e05fa03cc07901fa094468240fd81fa0a5c1c283428b9f0154296834a81fb0a5c1a1807923ae354c25984b71ace03f45a0840f06f6348a07ecd6701fa1ab425b86bb085e10ec3198b44868703f409e84b3096e11545888b13085e359a14bc0fd027a12cc25b8365068611546b3423f885e2d4a03cc0791a0a08fc6b38a0d052e0ea469e4297852e0eec6ba429781fa11846a991d517d60504660423f81fa04f425984b706fe115203cd1e301fa04f425984b700f2181c8028d6702ff10ec58e40799b1601e42d38513204e3f8203cc17f1b16144c7f087850ff61dfc3a5878901fa2de425b84a9096a354c1938f1f194247ac2d487130a260c6431880d90bae17540f2815f1342098412f848908d60b7c08d87c10f861d5c3b58721052e01e483c417f9b16144c7f087850ff61e24389877f0e960c6407e8b79096e12d411f8d53064e3c7c65082070b52173c6ba91d517d618c406c85d503ca05fc12f86f90916175a37cc4b3096e12a425a84b916ba2ce409390fb01761ed437c4a0d81fa1ab425984b70d7612d46b3862b141a31945af4a0d896612dc25a8a0e8b9f362c3c287fb0f121c4c28985cf0cb62832507c435198d283625b84b5064e3c7c65084b323aa129c5f581790c61173e6c584b7096a0c9c78f8ca10b5203f409e84b30b9e181c59f84571f850e2e08e81f1085e1b2481784c2847f362c2898fe10efe1eac2d380fd07e604f435686bb1f8618b480240fd941a34f411f8545071634145078d7523de354c230823d01fa362c2d383f9001e00141ca8bab9f8e0cca07ed1ef1aa6283c6ba8a0d1a7a11841c58d05047e08f48d08ca101fa09cc5f5423d8a8a1eb43d7879d0f0a0e54001833281fb0e2c6828a0f1aea47bc6a98a0d1a7a118411f8545007a036c199877f0f123e943899197072a03f45d5807b0316321411e8cdea3df08fc1c58d05096e12d41938f1f194247545f5803d01b246e41994a0f896612d450784a702f20e2c68283c3175600e45068d3d00ee08fc19991ed8f121c0404f4a0f87862eac32d838b1a0a00e45068d3d141e08fa7ecc5730fee1e1c199438b87763f646a9838b1b1608fc2b38a0d1a7a1ad435684b51aea1a2c23091df8cc62d3a7ecc4b7096a1014801801b09da361e1c08fa08717477c28e838b226a359a1c5c38b081e348c618c4b709723f621a1ca5106ce348a11fc23f17560f146c3423f9b0e283469e8343047e0f046ba91d71aa611846188beb02aa12d42598b4907161ab435d8d67085a18cc5a64fd980ba0ddc1ae4c31812207340ea84b501f206240d4846114a508fe6c38d8b047e35d41e38d051862145401b8fe1006e14547ec4fc3896612d45a486ad0d76359c315842d169908fe6c38fc3190a47b45068d3d1b1601dc1de8d050a263f843c48701013e063411f8cdea3db00e41de8d049f87362c5068d3d1f8600dc6184fc39f861cc43ed8c309f87153c03b86fd0f3a465c6a991d517d600d47e151eba3aa2faa8f4c4f90815283625b84b5141a354c25c91e9074e00a420251b9a3721e228f4ca0d1aa613e48014a0d941a0ebc5d551e7896612d452d8b4f090e2d528f2c7f70f0e3fb2506ca0d1861478625a84b90ac702342b183a6941b0eb46c38a0d063e3fb48edd1bf0f1128361d48d04940b00d406d831f23c23fb243ac689094d0ee632d84a6868728346b384b3096e11541dc8d3d06860de469143b987560ee21a1c38b140a)) (q (ReplayFast.packedGroup 6 0x1aec89b85508c1323f4294852718a9162e25b84b9239d0ee6008807916fe2ee42c58bf10a160ee41e5871a87730ee41e58bca8b1700445bf861100f200445bf858b077218c22c5cbb904021a1c31f8bf30c1201e42c5850b063a1c9c3c38721179600fc198472180220efc5bf463f977200445bf80790c6218fc285803f2146084a38dd11f179518fe1dc863f0a3a2f2a343c5450a8e2f548f08bbe8c7f0d941dc8bcb009301247d04631877e2f2a308c3af17a9182625b84b50b4e16a45ec91d117811386270832a8a970dac1b48cf88a9307d441c453f840a1414844436381c616cc3a9401180220eb41b143d5831a027a1b1c3d506c62ee21eac3d506c600448f0807917fe0eac615853f0752303a29fc54700ea141418c803907de30f48ea8c1f1fda1dfc3c487830f561c043f98273013e15cc6018489234113868578ff6897b0db48898465a15e0cc21f7c31923ca46621eac363186d0e4e2d385d486c7004403c836307262fc428583d5006e3e0439a878706620ea468543d586ca2794694836b07aa35b21c9c393002201e41f783a917950fbe01b850b23b60cc41dcca5106d22f3a1c9c01106c60ee48f0803700f2142c04884b30972092c1d583a907de0e4c39a878707d60d941988cff233209d468844158912104e2458b4887df00dc2859192877300441b191e100f20ea464380370a1631e446d8393806e0fba1b1c3ad00210d2e8f68fe0868b1d2c12e401583ce1c6a008c011002a0d141a583b906c601dc2a280790a0a119432d85730fee1e1c1c98413082911960088015068a0d2c03c850506c60ee403b85450726104c25984b5094e05e404f87010f1210561dd8c0f01be0f546124393896612d439a87310dfe0e4a209c07906960d8c1f7c5051f010ee61b180790696141460d8f8123aa34b439a878707720eec67643b9863e3fb21c9c7f3013e15cc1c4c17907710d8e01b80390776303a1a5d1d51aae01e4662834b04e630dc651834301c616cc396874b04be0a0c637434b998a47546ab80791b1e141c2d38615186e44ac1a14345802200541e3807906960d8c1a28509181d0d8e01c8c0e868b004400a834b06c61e2403c870107120f1c8ea823b06890e2625984b50d0a129c0bc809f00ee306a1b1c34b078e3f84607434ba3aa00dc03c850b18c201e4285820106960f1c6768cf31226324418e85b306861cb4395854f047631e21a5c3c700f227f4139823b068a0804285803706861cb439a87871fc233b46888cf3122631e418e85a70a9e1caa1a2cc0f187a307c60d8bff0632142401c85a71fc208142a7877f0e5604862948bf881bf0db419840bf83ee1b5c18a86ef203d00560088bd5002a0eec5e5803900f214241b4833107822fc403b87830fe612cc25a80bf02f2129c32d80e6817f2f2c01c80790a120da405dd1ed066100565e7801518622f2a00ac01117aa0f045f8854500222f5400a8bcf177a080c03c858b007214247f08787063a1c9c31f8a51177a080c2c580390a123f843c3831d0e4e1dfc7d2807707261e04373853f177a162c5b584a90b2a165c3c086e70efe3e5c2a085ed0fca1dbc1eb80bf0182087a00acbcf039a07540488015034e0eec5e586ad0d7623f402e80bb06c62fcc27484f50d1218cc2f44015802a0eec5e5401580f204845ef80770a1200e41b683310efe3e941ca8545002a2fc205dc07917be0db45e786ad0d7612d42e486130c560dec591401597be01e435684b30d7612d4253868517e618ac3098b4c8023024403c81cd03aa02ec00a8be517aa06a400883ef01be048647e8bce81bf2fcc5f28bcb0a0e00e47f0877f1f4a01dc04881cd03aa06a4214834b072a152c2a484e107220c7425b84b506d20f4c09080df070a2c6a06fc3690a0e00e47f0877f068a037c370412197ca02440e681d5035218c206fc1210b16141c01c8fe10f021b9c3c287c916d612dc25484b517b20c9c78f8bc101be0e242f78ff6871310543dc87b50e421f8c0c284bd091d0d2e2c5850700723f843c287fb0efe1e2c18e8b6b096e12a425a846108ca2f641938f1f1782081c2d491290c121844395854907121f943db8687082610541b4805306951a1e25984b709722cdc2438a4a8b1714a45de43ef97e62f9403c86ad09661aec1f74297852e2d32008cbf300f21ab425986bb00220fbe5ef862b0c260dfe343829796a6121c52c40118a0e0a5c5ec85a706fe0fbc5e7852700210fbe25b84b906b61484008c011077a15145f84297896e12d4801840509da006c89740158176005414b83ef0b161ab435d862b0d6a1ab425984b5169a2d4c2428b5b077a1a2a1f7c01501760a5c3d091d50b1612cc25b84b50f820fbc6b847c180f21ad435684b50c26353423083bd0d16477c6b647a180f235243e087a10c2a32d23e0c6ad0d76162c31547a180f21e842c58d328f43475469687a1162e0dac6188d168f4312dc1b98c431a2d0a5e00a80bb00f20a5c8ea87a10632142401c87c1141a34b46a485a71fc21dfc507872b0402306a507c52918b5283601c80790a12283401c91971f8e3f82506c0790a12475425984b702aa23f47f08d190f021b9c1c2845b0c0e44fa1f8c3f1068a1b823e0c01501761e8401c80790a123f843e08c3d0f121cdc01c8212934302dc0fa906d019d1f0626f80bb002a0a5c3d0803900f2) (ReplayFast.packedGroup 6 0x11140ac4f7d83de07944a84f7185d60b5278fc1f7098d3c6e2bf85009e0703d4204405f80be109a663c0f904f531ce1758cc696ff0bdc087827e92db01546394961808201b249ec96d127a0aa4153896092db261c4a682a312d9275e09e8c4116fe10f45894125827a04924d6c9b1054a26b24e2c9d7054a2712434c86f054a21a26cccded006e3662755c6c5160923a67818f1b06d23bda462c8e90546231273bc8e70546230a6c7c2eb04c646b2133c5df04ce09e23cac22f011d001e22e800686e31e541b848ef887610f447748f191e224b421c88869b1700fc01d8e109b0f28e456182df16092b4616d8ad09b0303ac08a4a2785ba289a4e8c9d1054a27a255ccab922ad314621a8b10958b2b14219843d16892b166288a028abb157411a4a3b941e27c22c9c4e90b25281e5848a3b05be2b124f8c9f1140d189669186249af714a4755459389d6164a64bc07f00fa078202fc05f06bd105e2f7833d192e105a6bac1f9021e06ac033806302ca059c019820b04ed22ee2168127117535c621689fa96ff2dfc5a94d6d805204526b3c43b15ed358630a8f709ab7082410588e11886232245dc48702be20aa437c86f054e22ea6abc4f509f2164a2bac11b0be215d21b1c7690585081e10383629aa7098c1694d4d84160a72413d1230c7a0b7c413866c9a932cfc16f815d21711ede2c887b69a8709ac1694d3d8bba443a699c5c921d5028629c80a09a5b011c08a4d298d561ae42ee862c9a470c9c191841e9a33082c19385c50a01345e133829e81430a94050469784ce4182312cf8f0849188631286970c41342e0f589509a0b126c23f47a78182049c19e85f30f4d15d62ba861e99bf1b3c2634cd78052008c0634cc984c63f3a663c26d04f51e9e3d383d695730aa41518ab8998b0e148e64cc184c6267a65ac1cf053d32be08d8a0c994711fc23c816f1f51328636984c6992f06f41eb4c87885e2d0a642c65d0fc131ce296834e98df04e41504c67a36e083a632c4430c65318e21c90fe817b14b405e481783d20b8440b4c618f7e1dca62fc0371f5e450a04ec0371f5e027262dcfc10729315e24084a698ab2d5c57c82a51559314621889fa862307bc1884c49808a01b2622c05b084d310e0ba82d68e7f17c439f8bbe98832dfc8734c3d8be2046c41b4c378d9e07c421d84c6983f3a2473b83691cdd2fce00c8bf298371aac35c85e50c591e563ca84c698070cf420b47a9a03e1bbc3d44bff8c2a3dd2311c38509920faa050c5f10c450276050800301392fe640d880097e700840364bf180ba0d7a37bc6f706612fae081800f013d206640c861e86c70c7c1b144bd8a1212f25f2c5b322b91ec601b87b08437475c10d4bdf886a45a25ecc1f11ef90cbe287832e942717f45094bd58a0e46721eac07507a92f3e01e8fe0963f121458f4bcb8b1245825e2c50922b52f060f590fc977f07b484f4bbd83e6417a3d0c1f50f41154628485508ecb0e143b243478a520d1a5ddc03523852ee601c8fe0970f0c1c62b4a89890e2a225bfc43b21d12de60f9907c96df07d481e4b6b826a0a825afc5fd22352d362229116967f0b7c88442f38c9a0bca591c49d21b52c760f49052963707ec8534a53893a414246ac3191fd9201610088048f531b5c3d4489194a6224446a82db1145224616e82e11121294e46488eb05be224a528c0751497151c1154a1389fe13f47c7803306aa1092507c605218928362f8829487fb193c1fe49e580c20d724dfc1cf038e06a21fec16b07fa127423e493b893a1022490c52f06bd244e02f81e090f702e465f8c83193e0ad4141874e90f321e443d8500907307a40f981ef1275202e490842f12591f0605b87b9a2e21de23dbc58f0a011e8605a90cf20651ce636b87388f2302dc2c383d68ea716ec2f447278db218aa390c64d04c60bbc16981cf0535184615282a3142516ae2d4825e8aa30da481644a9962210bc589446981b64522233c03b22890f4e7f1914687a3472c52a434d896612e41c283ea80a70f445fc850b0c22014c6288369069a4472029c053226e318a1e8c05318c62fe4285861118e6312430a915b0aa2314206fc4611fae465a029c05301be1c8462840df869a1424029861106d612dc19887850ff6037c62f840f16210d3601f8bf880a70e0462885090e4e316c308836b096e12d40298b870786319c19587850ff6037c62f840f08c22cfa06fc4b7096a0d32029c38118a21424308872718b60dac5b780fd096612dc25484b50972004401a80df0efe1e143c587ab0ff6014c62f834d864e3c7c8eb8c45137e31ca029c0db081e2d0459f8b29069a0fdc234846707a60f4402985ab132a2d0c0fa86d3106d1c9e1d583af170e004463391e1188218441b583a918a2142401e8331075e1e245c3870123291c86022861106d610a435686bb20ea18ac58b8c730c26318a343c7910e6918fe1de8d7a8c23118c62a460980763e02231c37b0b15048606d913881fb14a43438c5f189218fc09083b900222e1c023860918c6186c35d86ad0c66135426e8bbb12260ecc50780fd18e6184440588150f561cdc7c0800507f211841e4846281fb14747d080fd0e3701ac50146878c7e47541dc463f83b6073430480f902b214a46318c4902821aec35686330c36280a318c4b3096e1152308c4d509ba46722a8c3830d5a)))) (q (q (ReplayFast.packedGroup 6 0x83439687350e663e9c37f876d045208b4127824d0a9a1d3c10b828b05121bc403980d304da16ec68682e30306070c3f2830d0cc20b92171c2e7012e0b8c33081f3106d1d3e1db8cab06121abc18586bd1a021d3c1398d1e8e9f024416c83090396074c1858bc7034e061c50e425b981602e412d8cab0506083c26b874e84b7302c05c872d0e9632ac1418345000a096a81cd14f1aa33e9c39690309a6f0c24185916504de33bc06d8bc69a3f34343168615151533fe2d68836993b00d40c3809e98d309cc8bc8d0d0b46470a618c283191930ae0f781f312911e9e2c687a6974b151c2b9463f840a01d4370458b9856162c67f83bf0c7d162e28b803f00f23e0439a878706620d941b4858b1a3d18fe6348cff0c7e0ea469b463f98d233fc5d285110c7d2e965d2807718d233fc01b82011f021cd46188d1f0636004464e86f100aa014a634cba5006e31a262ec51518ba40e264ec0db01b232744fe8d5087f3169c1fc5201807e00f46f147d3891607ac3e946efa2561bbc55a51ff82d607ec24c81aa883f17e420f417384ea05620b7c17302dd47de8fb866aa3fb42e424745578c9e155c23f51fb8c9e14041d2847ea3f305d432b82d2a3ef20bc3bd8312a3eb13c427f85e88aaf0c9428c855682df05bc019473f854e1cfa8f9c1d10901418e0ba9062a3e312b42558b488c9f193c3298500a3df14543339038a3db012c7d051eb896212b45954d6d803235b28f2c4b109562cb2001c4b1095a000a2abc5570a01478e3c68b70960f0df4583407b896212b403d854f072d477e25884ad095e12ac5ae83511671476e8db9193091947562fc862aa3a7008c08a51d186fa472e021815500d9470e30b85c080071e3c3c5879d0efe0e440018330a33b12c4256919c87e712b425785a707e5123625684ab0cc612328dbc4b1095a15141c74b71896212bc5b8519d80ee0e428ccc189091d465e25684af01b60fd28cac39123273e943e2516981d600ca7ebc321066a3f5a8b0c5b304bd41be252906e880b11c420484050bfa430a8aec54507290d16141820d0e9e1cb426f8344a2b70c2c2fd86c08e7f10f439f459d8fc2197c2ce51578bf218b26ebcdd11bae0da46ed512d8c0210922e0c515225916f62e085bd0d8145362fe86c10b82109a65cc5b70b6a1b0265bccb9196e0782836c6d720d9451e36a906d83ee41b28a2c5f70bea14023ecc6d50f9e20d43ec50ab862a06f43ba8715225d2efe0f982a321562efa78dc5791e35442e0f9910aa27304b40fe85fb20420564139910e9fb707cc05b86d50b0e3f6a885d10b019d44be0f68148a2571b4c87f51298db21a2a30ec6cd21fe1f543eb881b1006187434f859ea23f0aa4371511d8bf2109288dc2ed21b9445e2ab83a6a21314c436050fd8a363e8287dc431082d43b636e844f09a543a60f990a6900302b440050e78b121ed286dc1f306254356818914d22a92ade05684a110030bdc08781ae8f8307cc36a87c106251d162c4859d0e8a09523dac6cd156d105e2c386cd0a72167c40088070f6a105a857d10b01992fe629c8bf89f5b00ec7c08fad01f5105e3b78416a0bb02dc82e50878b7609b25fccbf90b3d41be17e90678b061a4a6c3c5e308d30be4349405380a601e2082c51708d103fe082800501fd3136626820c95e3036c06c8ed2957f023485290ed006528d651a8abf05be2bc2531c2dd14c528b65168d8696131b4c3648b08964f2c9c57182e114852fe65fc861ca03f08bc8574f7d8a2e421a0d1c1a320dd31462b38c509d571b3c7554d1783da3df2657c5ff1a2d31be1538cae988b163483346978bfe1a5a5afc60518dd2c8e0998b5e9243194c591491f85ea43521f8c31b07e121e602e8c4487bf0f7c490480b82fe407c5a94435886a202c443443590f221fc21a891e90f310ec216887896232c4c58b842d162105de04482c901e205da867cf2f10de3972643cc8716a12bd657b8a37090e2bd2862c51b067142e63e38782a16729b453782db143542be0b88f70a14710c45a145998b322ad2643cc87140120268518ab48b3320242cc50a7a08a428e40490049ac701ec6b1500f81b6403a84fc27f20be09e2844c50b1ef5421e28785091d1141f628585110a2e3d6a83cc5a90bad41be0238d80a073169c2eb47278bc61c9a4e4c2a513913c0e2e28f029f8f14447c04c518a1e39c24e7cac5139d310636a9039208d2a461538a90935b26b47e346218da2188418a49ad855226b255bc5390b3d273e4f78c51162d23160fb81ef10fd18463088ab70552273a434c8691189275e62089d713fd2ad636a831490df145c88f486990d20aa44374a11956a0a8c508506da10e1b8a82fc0e90229414e4eb8c4113cd40a636990289acf2bec6b389e290cf0aa41528866a0a307dc81ec6d7098e1bbc82045998daa1662817c5e30c59407e5a2842f140540562948c6c9ae32024822417f82fe35c44ff50058daa167256dca43087626ca516cadb05ba0b845164adb95b60b6c5304fc7944a0a8c4dc4ab78c222ada56fc9db05462a2a532c4291f8d231646288889463299416e82e11461299653282db15bd31ce639827e9577285c1518abaa007253c4c44821839e075c047812a8c4320843104fed80aa08824a7c94f12a20b7c4b74fd7a0161402755c6d11d553f1e31289f0929f0b74170894e9f87) (q (ReplayFast.packedGroup 6 0xc942c2858707c623ca3d4c17f015a2c7c0b5890302d223343d4858312312c7e190832507991ea60fb82dd0f51267e05a88aa82ff02b40bf438b887610bc1c589150bf223fa2bac323064e046c08e8c30871710a42178d2311fd078e242873882ff43044818f85035e06b407c810f03c607ec43b88dd10a624242ba88cd02fe2464242838b05520a8c48a88bd04c602f21c5c323064e0e2c47f8421085202fa0bfc90910ee0c8c1938cc1133e193445e827305461a3c35486d9084e244448a817f0ddd1ea61908325163d15d60d681fb1212078c860890306420c942ba87a912322c7e1e68567163d1ea62ba81ad03f6242446e81af021e21dc860890320de0c9419385e3122a10ec15487a91dce11847724575835a07ec48488dd0dae06bc087887703c603e4191832705ba246483785c90bc6245421d82a90aea2f7c618c8bd1f6e23fa610c43715f5302e097844b02b1186636084750c3119de34086770d812ffe2f284e497cb0a845edc5310c0a2b623cac1710f290dc63698539086e0dc250ec5310bf22b621a9c32306a6462450e45538aa615543604add8b0215ec2804a6385ee06ba2e3c6a70b8d28be2f2851e940f281c5318a2f05c22b72531c2db14c52f1e17b827c957f42941758abe977716e42044b9d8d721aac31945e1a0fa3df473785051cd9176e2ed85e10a012e3e74086151d092dd65ff8f72826704cc2114b7391aa00e485a4a1d8bf2108a50ac75304ed100619183530266108c20085009177143c19548299ca2184c72a417d814635b206bc17d01ae040a40ac03d20551e4609785f90896108a3a7c1eb090e1312394c1f519bd11b62368f028de314a48c846e587b2279230cc5bd081115b62fd90588a9b410c0654467823645f463743cb85b6411a1a2c2a31011093e2b98f9b1fd5077605681ac801b003464c91671a96093c6ae81dd19b20d145ed8273184235bc8f78515078f186440a43459842003464c91671a96093c6ae81dd19b2062c06d803b22d507760e9800d1932459c35b824f08fa35740e586af09a6352c0ec81dd06161af4138826f184235bc5ed8cb70c5e145401d80db18ba452423384890916208c5b2424f8a9a0eec009400d9842003412783450a9a004c1e383c904950d161a283cb006e2e721e5c00d19b2093c63e82b50a9a004c05c81d90d6e077435781cb03a60f2c3488cb7015a15b22d5c25704f10d160e5800d19b2093c63e82b5017207640ee81d3068a32da127c24f006e08e45ce424f86124294697823b1ad215140068cd90a22462c7c08d5d0e6a1cc437f87f3049e37fc6b7424f8a22153400983c9173a01dc64e85ab17b500361228243173a30845ba80b905fe35a4818872d1f4e08dc63e80751f8a453c127800c8cc335448a845ab80ee1514818904d0e5a1cd47d286ff072a027c22f82df224e2f946a5456d8506156210ec74b040616a406c872b0dc208742d5454d98e23082295c4b72121138e2df826c861b169c06d9024858f0b1c13642e795722852172c5171771034602191688197032c0d980d085a7073c16942e3816e3fa43c842bf85b6411c0ae90d885571b3c45d428b8ca2350a12fc5fb0c65096e2c486d31ffa44aa115cf031f6d08a60719160843f142c10742179e06449c13c413f8a2e142c77d40dd8a1e14242898f7a817b17ec14f409784ca0a6a039d0a1034d015e372821e801b00dc10687350dfe1cb47d38a51057e0b04126800d05220a3c04f85470a2200dc10687310fe61cd437f904f0136079c7ef81c30d8e1f92006c5470a2200dc10687350dfe027c8268037041a1cb47d38a51049a151c28887310fe61d2c7cb87370406317c7ef81e70d8e015c110800d00a233fc394405789ba14ac12f87e501ba070a009c30b05fe02e45b98c0b00e6332c11b8243048a0bdc17c8c75171e341c8c0813f1a1a004c655800b8a8e40c43968fa7045a1cc43f987330ebe1cd437f874b1f8a09341278511006e002a009c13f1a1a302c0398ccb04862e3c1228d0720621cb4288823718ea151c01b80b904060c241858c8d22ca34dc677831f0b4e015a005c547057e0b042d4828304be004c00580dd105202f404b81e903ca0aaa04bc09703e6287a09fc073199608dc63a82451a0e151c1218b8f2302302c818872d1f4e08b439887f30e661d7c3a580b91f8a09341278511006e0be41018b7305fe0c2c1388275191a2f1c65582bf05820364141825f09c616b43708051017a060409f8fac817b070c3bc87e5017a2a6c822856c817b1b2c36282ac80e7302c05c830900e631d4852823b047233a46838b8f0a8a14448189181006e413439a865b0cca1bfc6868c9d013e2f1c0bc82df04e615646188caa80e7302c05c820306120c2c03982b5191a45941db8cef230200dc18f80bd1a1a09cc2dd8cab178e09b40c380db0036008c106872d0e6a1b843888055024203ec6718cf5027a46a205ec073056a32341db8c0b006e0c2c184916519de14543ed85a70e661fec3af8cab017a085c30a8d00842f468c15640bd981601cc15a8c8d076e0c2c184916519de00dc3ed87350e222eec5e38cab18d233d405c872d1f2e3e9c2d38515063e460410180bd0e56086411540bd8172136c113821f017a01348e88ce280e70c2c184825b191a4594677831f18160edc01b91810172080c5b982ff1956) (ReplayFast.packedGroup 6 0x120c48a8919094212548108899120622f41f3815f0c760c140938853122223cc0f386c7016e161c14a469587d221dc21988ec822f10a447f8c8d09fa1d343df8695022d1d3619184291a461ae419283270842075c1f181cf0d62120457883050bd613f464687590e9a1f8c66f8869125e249c49c893519fe12ac31d87e50dd61d3a434c1e506460c941f183050876249447b892b126212b40af85870c7630f406088b08fc72204444887d10e623d444686cf0c761d3c44290ef0fa11d3621484fd10ee10a4646874c8eb3127c3ac47bf90ee1ea61c589088eb310a427e88770eb210ec48447598852323448a4411921210bc43b403180621044391c483121223740fb89111f921f5c7c888ab1f16214a208c4a11131045e25088a0806300c408b843111da0fa40188117085a242208bc11711fd00c608b88ff0e4600c446e82e105b623341798918806300c420883270eb2103c1b3886f1cb51d661918c711cb11c8e01884830f52245446e82db05c2233448c864d0db2178c2c1868c88230c8419183271e5a103c79543c798a6436a14ac4ad03861c8c3f287bf0821045e2148323064a0c9c7db8d230842323427e85eb0d621ae408b81cf03ae12041f1886915e20a543ac83c71112249c47d87e3114207940af8b8711651f8e2148c8d09fa22241c584a1125d0f1e2148d230bd60c8c1938fb7191a13f42108869022e2bc414a8757060a0f1c1918429064e10840eb83251a461ae41f181cf0d6212042f5890311e62464256863b0d8a1f8c432c58712211a5621484fd0d2a128443248f98b1223e2578c323064e3edc45e43c788520c8c1938421039e0c9469186b1090213f46468fb7117a245443b8903060a0e2c2568909239a226442981e502be267c23341218c761b2c336403182420f1c0d284290062007c1918327022a09bc27e88ff16de2bc45b78323064e10c41b38e351db236d476d85170b4e409c5dc4b6f86420c8c1938ed3081e3b42578caf1081e21bc71a4af190de38e227ec323064e32621e3c121078e09ea1fdd0d7167d0f1e1fd887705b213f401883c7090610a4096815903fa1ea6429890916de23721fdc38b12120fec3a6c9150d2b10f41f488ec87f70e2c484842909fa00c488785fb078f0bac136412184ea09c4190832707f61a5420783c71c6636cc6fb8ec3006e2bc4090870d0e1e1eac39983f709b218221e3c3fb0d2a48041b383c710de378a1e3c367078e38bc0908fe706591a5619083231da238d46fc8ec52402145c5e78fe702410fee1908323064e3b4c71c8ed9078f0d9c437438d83aa1b0219fc5fb0539098607182b504c21d347f5433382d20b3a002c33f064600141c6803f0a2e0ccc7c087350f0e0b9419083230786375a1c6ce7306d23a021a0c4af095a0fea19fc3211cd6343419383211ea60f1c07185b31cd608041928f5106463d3c00283170d2a362c7c0872d0f5646841fb833f06820e34395469586421a547ac83231e9e3bdc7358ea918ce1ea234ac321078e39ac28a8ef7041e0c9c1908f530b661ccc3fd8bd51ead0f4e1008694878f0c847358ed507a60f1c7ac4695806e01dc7e543c7864e0c847a985a70a2a3bdc34a83c70ba91a5619086151ead0e361c686e087a70c84735800506ca09cc6c58e110d2a0c841938f5301b6009c00f83d28d2b0c8468643f1840214442a2913286670c84192832706661a547a883f11ea51ea602a852d04420a0c1398ed48d2b0c9c34a8c711cf51a560028323064a1a547b083691ed11a5619983f188c20c94193890319b243043d484791232071435384d319550cce002832106463d547b183691edd08f61e783ea800b347c1f88da7064a39e434a8b8f000a00f46f683c31cfe341c19987ad047a1e747418a97048238b25c7cd1f07e2369c34a8b8f078639fc68383251cf20cb43bf8fa50f560ccc54b800f1c5a45741208e8286670c9c73d83251cf2341c19983f91c7609cc7424b8f9a3e0fc46d383271cf60c9473c8695004e37b406d832d0f121e0c38987f3020604040bc813d12c20fa41e283c31d063df473f8545195615ca1f8c3231a3e39cc1938e7b064a39e434a803900ee0fc46f680db065a1e243c087130e021b9c080809b193a23747408509227e463c36682a9062206f488543f19a3e1a5401c83251cf20cb43c287fb0efe01dc1938e7b07e23a1428985a70baa20fe5c78e4c87e31eac1918e73064e39ec139883f11da38ec1f291a122760fc44794d1f90de1a52686c50b1ead1a561908e6b06463d3c46e8f571dee3aa4293850b041e1cb43978f970dce1a5467a4d07864a0c9c73c84611cf50b4e131829d05361ac41694d018dba1c5a67fc589116533d62968fec99df1ac43464ce989363362235c1f501991046208846a99c704bc67148f586460c9c25584af096223dc43988f5088a3262671c323064e11142104cdf99be24bc369893499bf1b34367892a99b30c9419391c09997161c8144cab9132122c4844c99825e1082646c5f91a4531f6131827888930c8c193812f0892108263ac1fd21d931a616f866e963f02b41e647a982d643020bfc8990f5224240bf8b1f156e21da58fc1ed10a505fe429817f02b605a4466830302d6240c25680ad035e07444888bdf163e159c4cf8c690aea043c43b4c698386201c80288dc8f531ea446e4bdf8646))) (q (q (ReplayFast.packedGroup 6 0xae410582790b92245c3d987731022225c09088cb05ae24023d9c6cb21b62c74422475d85460a9444342b9841609dc07c8279115208243ae88eb126e21842c486d503e60ae486d87790e3a1ecc451815d031e02441258567214d1ece3ae8861126e23ac36a820b04ee09e415c90db0eea1c540f980f9021e222c8fa833f118e046c1518142857323ac0f988a9016a0acc183820b1122043c44591f5067e231c08d82a321a22ad415a82b90ef2322c0e1475d91b2082c13c85c904ee03e436582dd0eba1ecc417877b21b60c4c42281ef021e210a3d9c20b04ee03e413c85c90eba0b74365863d041219ac2b3824b015a024445482dd0d962ef4422475d85ba1b2c31e820903d22c740ae87790ee61c74408818f09ee19aa34fc20b118e09dc087869e8e93082c19f4721918a238c0f8886c8def00e48aa469f91720b8444746438416082416882cf0d6232d227dc567049513de2b38316886b082c7e784ff09e213ec27b9013067e10d215ec2bd0fc10b067c8883085230b041478291106d10be471886d085e237a320c1f31569187e16e90da8b9b20bc3bd8b1c8243122409043338416082417883328b3b043c13b42d782ea0b5a2bac20b04120bbc80b45378876051a1ebc6d1221503560f28b3f09161da46a486eb0282035219ec33d0f4a1ecc1eb869f1805089e1139100828f17c408d87150eae206c0a38c6f0c3e03e487c44fd8dee33d2261c6270c521b02242cbdb20b11126294850b0a81105e2fb85328357090c0d5432789161ce2192c1eb03d2079c4c142d78416082432b82d6864707a40f3884e843b1b548ee40bf8a260cc2018cdc706d236f200fc44f22710016488801f043a001200fc417006223740fb8ca10fae3e441918325000a161442383e3015e033a002c417006223740fb8ca10fae200c7c8903d05b21f4425586d5017e0c9c00f8791000a0c042b6815504fe178c22484c30f9e215c24288628987105c01888dd03ee32843eb88030fa240f425586d5017e0c9c00f8791060222b445a84858be61672224c8a51faa212a20bc031000a02fc00f844f1211007e00f887687170f8c1f5432184460c5e048824a803f1f8c00f40278db240ba00fc027003e3f8a17ac7cf20d62072155c75d0e5d089e7c987ce837f1b74226863282ff17ec15040d58d92130a05fc0bf1132112405f81bf05ea12940bf40bf81aa2334193832520c6237448a822705520aac0188903090e02fa155c3211211089e0df838b037e33a419089150892089c18b890310a62264484899f05561c8445e4227844e105c43b444981aa233220bc44911fd0e2e2528858844f0c8448a803110a624444768909044e22aa190c32119c60fa419183271f6e21dc43988ec86430c841f388f28643245401883e9122223b420b88fe844f14e412d41bf81aa245419283270a6e233448c90630d8a240c256863b062e089c47981bf1081089e48c8327064a03544669063120618ec48a86c5044e0c5c193832501aa23348318903095a14dc48a83e91222190c4764227862e2464193832501aa233483189030c7612b448a86c50a6e00c44848485044e1f4443287e0862f0c1c45542278d9e12fa0c9c6b10d1d035606a8193044d035606a8898844f245432086c50c7a0c0c29b8909095606fa10ec86511f2229a0dfc0311156214c488912b0b123e1a0c9cab707d221f206ac38b123205e4181891506460c94193863d0d8a03542418cab0912240c29b88531222430423c83e7039e074435888f3133e2f7c21384b10fca23fc1f4876f206e23b206ac0d503d2237206ac4fd01aa23d44798537122a1b1445582df0c7a0574181803106420c942c687ef0fca1f9c38f86eb1022064c2618c6901220014484856709920f3206ac4fd0a6e0b7c48a86c50c7a057418183171156214c48881e7016a162441581bf0fde209c38f87490ed617340c986951fa2095459f8075006a0354113821d222913f629b89150d8a18f40ae830303ca15d445584fd11e620ac05a8852905700c4415884187ce242227ec4b109f919163b18b3f04ae09ea320c919071733a418189150716240c25686450c820fa429b88ed1082244243ec027003e01b2439c91510a6244445e88698d9a14e439f485986420c942c18b1e90831b34321c5870a723eaa320c8f307ce0e2a31ac1ef156914de48a8323064e21ca1c5c91119be196c181891500620c5c4348841124a0e2c25588af10b216240fa912b04b61f4481485350a6e1f8432086430c6921a64848cdf10d2214a439c5ef0be230c2423c589108d21a632284ad06062454018912b0fa221cc2f7886890e700c489587d1095a2454191832711fe3edc45e85f110d31f842c488aa87170c8c19385ef0be20e2a3f1c385006200123d4c1f50e0d1d36175826304ed1a5616f901889fb163484c4411815a298a1c5c91d1f6e22fa018c429082213f41c5842906460c9c2088421038e00c469186a909a613f43d48880882310a401884110e9a340434a47bf8dba134a3a6c8ff0f7e0fa434ac74d1211104647f869508211efe4768431122900c61e1803084c316cc130475983f2069c3a7c1cf02b10e2e1c588768e9b1d3c035874d11fd1d3e25d841111fd1c8e365910a806300c4391474d885623b214ac33d1889045e36a859e80630fa408b86950062127c12b88ed0862) (ReplayFast.packedGroup 6 0x21841bf885110ba076c03c81df096e07340ea84b919f232dc0ee885f00c601ac1ae8c251a3a12d61b4886e83bb21841bf81dd096612d442d4851896612dc405806b10a1218620a85e30d690dfe0ee84b306fd217e0ee89d890bb094435a485b85522bd235ac6ad0d6a120c20a885b0d1510560ee841523cd216e0ee84150b06479a20ac1dd096612d420a91c914a9105625984b50829216601d8c6c90a312cc25b91d9162110c62188b4083bb0bdc24181cd03aa0772427c5a70b5233cc4fe8c90909b12848864845816e422a3a3c0ad035d1ca65138a328c8747144d782dd13610fde2f285dd0a010b5e4e0843b14fd0a4e06d83f6852309b413891c684ab007412a829105f22182148c255003a0bdc17c8291114624dc00e82d9109a411a148c01d05f223aa12ac293003a0b641f3825510b6213c838848b05ee211212ac25503e62174428425584aa24a400e82d905ee216444f4255915202d48b8801d05b21de482288e3003a0b643bc9045115202d42c4874704aa3f443b486c7095622a405a8307003a0bdc175889305ae23243218729167e0a4445c485d83ea07b44718ab710d921460fa81e71139213642f88a88b3f1b4c2cf4767816a212a352c489109913de05a91731fa10b0654b8fa51f3d0a4e27b890d0526007416c82c1112a1f0444944f785262114160c2f700390a4e428801d05f2243442e817910ca232447588d70c8612c4363863d03ce22a405a8589060e219c16084f70ece1c943528293167d219e25888a9016a0c1c43388b902360b043924867896222a405a830704163f3c46f82c1023a1c92432c01d121a0b6445486d510c7436c42fc7790e121f3a42ec2eb00391ca6454830704163f3c3a488df11ce10b42f78f870e512166245907111c90186030891282eb05d432b82eb1aa5215e30f81a890ab031401942ef85de208411891b50a01214e05480a30b3921360af8fcd18c2205a425c1f51f65212635c86ab0c59211e1008c4c908707b4420cffb0f6914be2979108800b001455f45db800a176a415c00515b920860028f1a81a300140684557800a155a3f1c00523f5193e002864e82df00140b74073800a01ca3dbc00521411ece00291448ebb00144104721800a41a2377c0051ae91a7e00287b68c43001487a461f800a42b22fac0051d3517060028f8c82570014095459d800a3e3a019c005006514060028500805b137c01645378b52170227bc20b0f6622e221ac20b20250e360e9838c885f07cc18a43d78d96187a090c2e10241045e2c48116866707dc37743238dae3c7a163c0f1058d0af63258d048573144c5dc421d8a16182210dc1f71855025e0988096828f1b5c58440a18da20282017c5b9043500962fa8d3c803b214446c890d03e60ccc01782b9004a00740a388e50b3a10d415e4147843a00bc10582b91152009400e81470b3a20ac443885f126607b42c48323156a39dc7e7806d198a115a0a3c21d08521b44105859d07ae10bc42181ef05522ad43ba881b028e21247e788551a6609e2217c3d7085e167429b81f309ee0aa4420887e8a6f00bc15c8025003a10d6662806c885f07cc3f188a887af1674454885d110602d415483d6843b087401782b9239a22a448685890b3a1c8441582bd085e217c443892d016a0c8c3718e77086a1882217c6d51056167401782b9239a082c1049017108e1d7455a87750eae10bc34f8537108510be21788a8908f167401782b9239a082c104901711522104467885b10fe2304154843521a20ad476348418d3e210c383c2a9087641b234fc8a90b1202d419186e30c361886383912a857b20ac2ce87210416082415c901711c62324427886d11ce1a7c31082bd117120ae15c820b0bc609e2310c43b186e0a9c0a387d4857b238c45480b509561624183820b1f9e10d43a488df2256239c5ec85ef057a1f42217c8cf10b621fc86882b518dd087601782b9239a082c10490170b3a1c8410e88d111ca13dc310421d805e0ae48e6821d1152238c427886d04b610ec21788e70fcf17e4393421d91521c842c484f70439188610582091d920ad475c44f78572082c13c85c90bc6188421a84f68b3b00bc105859c8c4322a43f38621055221fc421825b11051f9e454892d10be096c49944f790ce1d74461402f912e214446c802f1219125e36d8496805f079c0178333a08a0ccc454402f805e0b6c46c402f8416082415c9017005e00743f384f7116d1f9e0f387e68fc716243f147e79152082c10482b9202e232446882790b12178c46982a50fc70c8c55a47b3a02621b234fc6d70da62392321c8c902ba224a31dc589214d13de13b901302290cce2c483238eee200c3bc87091152082480284f716f10b5e31b863b0c7a356a15cc8a9060e082c0178209003a09dc13c82b90d3e23ac42788e5119202d42c486c705ae0b44167864306662384893863702b622e444984ad064642ec46f81150f2247d234fc2b9041609e413b88a90f661f8c41585890daa082c1048891059e056c168863704f209dc16b91270c8622a4183802f003a04548fa869f0f221f9c42081e905c2218449180b5217521064548307108a226c05a81f3217520ae44f82e1126d1f9e25784ad12351f8e07c820b0666043c42688d110d647d40f9833f116e0a8c08d8ab50eea1c540a147b385721ecc19988ca8f67)) (q (ReplayFast.packedGroup 6 0x28ac52d82dd146d267e7aa886f1cfd25ae509900b1055259e35886b30a6517fe14e85ff0bd125366cc80351b4d24064378f568b1f071c0d3434583de0d12039c01d00e50a462dd8290847f00e411f43a58b1e0e922e1c5c31201251e1c090c4927313b4204487180d2019412a8032878f079c1e3435386a6447202bc20300ad119e4388a6487a70c741e94305860a119a1a2c5890689101607984048c433534310493783f240344404935807a46e419648f184f60b1c13f48ef85360a8410586b490ff3534390487191e223bc43f843710e124ce726886f1ded229615482a513a9184630888a492630a8c555492f953e27cc1518ae2925b03c40f0443188622d4a495c10902b124a65aa8ad305ba2bda493cc2115c124962ce842292470b6c567491d8872278a48dc0890469246625d8b1100a710dc029491794420b84547452b8a560dfa48ace5d18e23cba2a9c16b0aa5244e35986909223042c08980328aa7074c1c681690aa52436088810900650fc618e83f0921305bc23d4903839e023c2e04901859a03c413648ff8a3217a247ec51911ed23ee2458a40911b115c44648f984c6418247bc5bf0bd1187e30f912d0a0123d601f8da091e700f46c848ed8c0214ca475c4e909ea17a2473c4eb067111ce23984a691cb2d7c22c48e3825600cc072815891c3190c4dd48df91be27d44e382a513bd04ee2fc813a91bf461c15182a91541237602590fc91b30e6c2b244019426100459148d78a26145c6288e8c83b31af40ec842491a31ac446848d3910e2fca468c5650d69233e32b8c428aa7154c32c48cd8a52149c74a48cb9bb618546ee48c99946100a463c5fb004d23162148a3a918323046d1465192fe251415189668aab155432885008a5714ac30085009187230c732836b1cd9230e1b683671ce923066d283691b55224e4498b0a917f25fc4cd82a512cd229654a88a5160507c60f8893e917b2c945ba48b99b86184c6e348b795f228041518aac916b2d4c5ad848b14b122ce297835e8d6b180c2ff8500824b049435a48b182de11fa2f8c5f11399157e2af837e915f1fec5ea48ad87ee09ea455ce451ca20da472348a79d0239ac1b48e728d07369c0a08d908cf319e4341837e914b0a9c4f348a3810a031a450cee306da3ba244dc89b11423d2c30b8f449143185430d8f46913f29ac15189c2913b2274799836b1e5522761b3836d1e71054e3d9862c829b05340a981e091373bbc77586131dd122664b582a31309225e34686b1004d22562fd862c91272a6c15389ec8d1b178c36c868c91231ac4353862c911f09a4019488d82760782445c1f90fd522261358278910f053c0ab81e0910b1edc0f0488381d200ca2eac30904d2175401948818256084243ec963131a0a944bd487790ce1cd2439c59d084d21b60b7847c90d7074c0e581a890cf00d438886ff17d52196623820c85cf2ae44e882e690c32bbc1518aa690bf3c540c48dc090bb144428a8e1e90b344448524857806e3ebc01b80e08f7b1ef421f484f8a8a316a005c07500150e9e2af83a68fbf19a42b8424f8a8e093a386c0371709037e06d8189006a037c386810289cf01dc0e643f98a1a151418e84610b4e1f7c273879d0f5e0fe2425c16f0742023a41ecda11c9e06246f2417182e205b60b68032901b10e4836465381860faa237d1c71e050e961d2865323e60f8a20dc41b08de11c41bf801107bd1f4e36d849f09a51ca60fe812f1f851be680986e196be101a360c19503c118be2fc844b0c5d1aee04481e08d5b18f416f87d28cef17e4223863280c31444107401180220182297c0110a5d18c600888568987004426145538022154a30cc0110c3118ae008867689c70044271461f802245322eac011192d16f600885bc8b7f004465c458b8022456a29dc0111f7912e600885be896f004486f40ef802203ba259c0110c3d118e008908c88af004441e43b980223efa072c01101c90dfe00886c083c300440f0434d83f226fc0ac40fda2ca0ea434c40798dba110c8ea401180220d9437c4011869a01e41c2834d002212cc25b845300f30dfc612401188ae181c00886ad0d7601e431980fd0a1205541dc803d2161115e35686bb0c6218ca1a6c34d002201e41b68463182a0dfe4378010869b12cc25b834d10160d340088367096612dc370434d88521ab435d863280231ca4008834d19f10736818803722bd004600884291a22213c0e686ad096612dc35d84b900f218ac283861308ae17545a98b31101a1b9c7c4853b016e212a029c42b1689004639480110b162e4a008c01100a61ca467c84b3096e01e422b837f10161b860358b1086ff1ca467c807908ae03f43038859181d014e394837f002200d4029437f80ee01d41bf4053a3ae1ca467980db11fa339c029805500f2080c18f86e10e5a087460744498a161fb4224458b839a0f0c2c5485b86ca21ba428c5a70a7d1ca60e683bb0b15115e1b2836d08ad1ad64a48947085a253206fcfa50f56037a29dc0fd0a75175e0c488148a9747a41d344578a9612dc25c91cf19cd103e20784ee87f3457400783f8882b145483c437f99da478463c41df841e1ccc39887fb0fe6175c26f8dfe83bb1ca452341db8a122f3a0eacfbb007a46e20e6c6b503aa073420a84b3096e01ac2f1845283ab1ad40e68415096612dc2f18456839b) (ReplayFast.packedGroup 6 0x30651f80c114312a3633184d9151a039a4fecadb1489171e35485c6936726cc17089de8ac3158487889fc8ac3382c6e681891e8512e625c856106fd14b6293852d1d5924ae2948220825304a44954405969a101464c4b0b8a5e0d82342c51113c11a06342868095c701dc8ae44778a8e11da558c40704f508ae1158fce9543289c13c438d8cfa19cc1c64a9195fa2ac41528b5a95072b8454e82a5162d235e46b8e70948734a460d869e944f14748f64555803a155250ac4810d6625aa4facb5f0ada114a2a5ca4320a228ca218c431084d11de28685731fba3eea079c0f3011611dc2a549e79e42380c0c48dc68ba3186c6b045078a0e17424f0c9e11d12143474549e18a16141c2828e8c93573e047e38aa08437165464241f1843607c22f8c21b0be207b44c140f783ae03dc42a46c9935626922f8c21b03e2279a263c6c9098d17be2f785f08657142419541ef83de07cc4a241f183ea07c24eec07d018d26c64bf906d132d20e641c89b0939327244f04973895612bc2588b3684b7091412d42cf8c3612f20b6c2cf235a05b24b5c37f0a66193a492ca1504fd096e1de825a84c33d0c79f8dcd1e76037c705425b870a091c11d825b12d6160c1e0806b00d214642f4875322de16d413b825504c225cc49283e9101525ce7c283e915c509861b283ad04c125ae12d838504aa2e742ee882b12970dec20b47ed8a161fb42a0425b870a1394035825a81cb35b4072811491db0f9453a48999132252a340c5790d02289a430ca9110c1077e33281de811302244fa45918b2223b2369c4bb0da5220e36e8a828cc319544ee45d58416220a005c661001510062768400800b08240024575841617520efc50d03bd0bbe2ba82ee86a7111c1a945578a32155a499c6d90c59096e034909f077a09fc13c80e90476160c1e283e9075a0f941e0838506ca159c12a8f831f0a303c4b5880b126625cc585861504b530c60568d2c95230aa45484a7180ea219244fc89f14e125ce5a9899b16ae25cc5984865806e21923dbc7b7035930ae25081ae984b07ec0394c2190de368260acf4f19ea3aa2218c6a90861288e0fa8d0a8aab155416a4979944629641528a3692bb3c9478c86131e41253e801894f12f20b6c4ae4c0f82ce023a4c3c1fd01d925de4bb8986980714e45034beb8bf218925efc19d032e115a5eccf371e920da47984bd5984e06245da4bbd9e6231c472f44e18a1213825c9c37d08b62e3e1f391ce970f01741bd83de924b35b46c08924970b08bc134887096eb0f9c1ae41eb83d6131a5b7c1fb0942432248dc1fb035a3fe448d4a6b894210422e8c6130ba1271e0cc80169247028c054803283bb077449189c705660b7c0ee47e58b121f924d5c48b13551b4e75586c90da62da242ac0c310a925ce0fa8cca83271aa40c94261a19e09844378a6a91db0d5c476419f8862108a0ccc19f033207824aac97f12aa0b6c4b942b78a2a0adc7c04b47889a110c1ae492392462b9a588c12f08461aa4588499f9f6a202a333c16b08f50e2e1d6838a84b7202c12d89151616199c4cf4b118d621ae4295405380a62c42591c3c118e9098673d8e2d1cf2098471d473d8e7a33d258fc00f19392c2e7428a4790de3d62218c6b10d721af4295405380a610c2237c46f22c9096e5408a47133a2d5412d8b5892ef25dc16d895a85a3098c47c86b105a12bbe8288afa91c3185c30d8dde88c72bdc55582a516a50ff649083fd0a010ec623188e10761195e8b286571e051aee35a9058810b021435d43b188c62bba030c57107620182541c5f918c90a9e1538a82961311645af88de955f2abc1518afa95eb1b2c8fb45618596158251ecb5f08a9287e4c682a9128126b64d68a1f13620a9c51e4a3b962e27bc1548ae08adf151c2b7490383ae240a4f6c86f1c9d223e80f888f05a104ce13691650265100e2de840293bb08c47b848e184621402321c27922ea09fa072c0c701c910ee5168643087628c2321c64311c227b416d89dc946328c451d4af185620aac7c045618ac219624f2c86f1dc50d6e5af835b13ca14c41504aefa0fe1402571c4231015005e00b91d2926b036449a47bd8dc245922ecc0ed04d9174e3c286130f7913662ec84d90ba522e645c8dca95bb16248144ad194aa2bdc16d8ad2947728ec56382df16152b3e57e848b146d299e7ab8c711d0126be53389af22a62bf2467c8cf046e47e255fd0230d1d2af65708b1905c22902533ca67135d2a7e54f8a34957300dc80a4aa982362aa255ac44722392a9e73d85b31c752a8628a8f7a953f0b845684a9b9c5209847334a6b9daa3d4c7a882611d7929962a981a6948f2d547898b4694571b4c3638b54831728ac6e9818b1b2d28ee5188a3c945706340c38e128b1f073c2c74a2182de1202468c6b911a124b601980ed81da24b2461c6bd0d5e18ca453c8c3114d097e36e825e91d31af4357862c86cf0d9c47443a78ce6192c1d383cc8c3f20d45b0455f9aae16fa2adc55b0abd12a625489ee8b43168430f436794423bec1b38f04944f15fc0a94a2186d60db477849d1807e2742509c6d90d1d26d65118a37136a295c1a28a1a93fb37640c38e1a93eb0b244ecd18504d9275617c88968c4317ec31048f398e200e447949d1806e00ec6cb49cd830e219a4e3c2e11579270e10480f522ca26ee1178032935f))))) (q (q (q (ReplayFast.packedGroup 6 0x21ca240d167061223a42f1894f0713301c5e1810519a90376014801301ba0aac16fc15504ed0aae35786bd0c66003430d836d00d62632103c2ab21250376185893d11d2096c5f9801d0d7e1af413b85dd12ea0174299882a8053004c06e917f15b60c24048824b214a081c0148c2d19ba34e42ac8be68053004c56d8039017214a4014800d06da0b3c4378c0480532b6c1848091049642940148ce1180e334430082df19b500a600980dd22fe2b6c1848091049642941e683090122092c8528207145213240e581d3034e1adc18584bd22ce16ec240826d094e00a432d82350a86188c1e78388945330cc69f8bed0ab3061c61b44bd81220c2412590a5040e09da1c4cf9d209e305a103c0390172081c6618d83186614a443782cf06d200348cf8d24840f00e405c820719ba32946038cd10a5218041678cdb001a0b7e2648388840f09cc05c84bd02aa28a41038b97185a34e465f904f186e0a0c32d817905be1562514c043180232544378c3706ca05e4511d19b022912f61398039017200341248529040e0b3c644424998e230b2103c0b90a5200e418c82030492305c03b8545062e0cc419780bb0efe0b7c7d2872b040e45742d18c1d08be401a18bc36d06d200348cf8c108493010c437836506da0da40068155049230dc0bc8017239509268bb8d1281bb004c05c80dd076e092401f82f1174e2e2c5d68bb1049614a42d4822307e22e2206ec013062e288c06e8b97185a362466e8665209d037613f8013007212f4021815501ba31c460344bd817214a40068bf5097903761848013214a037451486651872351461b8179213d28a60098309214a00e4514886f065e151460b4a2980260d941b4830900da2fcc02e82351822150c8274a2398e230ca50cc7350f0e0b92496c7350f0e2352427c4192319212e51a8a4f05ba28a23a4c50d15191cf608e8aa88e4307a44074541856a093a27fc2f9049513e6293836b0a8100ae17584fe804300ac010440189f21002360c7490e411806288884e886b10d435d4405888a10121dcc2f1077117c61bd892c86ef01141bb41f18c022862078c5f1097607c2044c0f1011116860cd82f10d8107de0fb8a22876300741d844ff803a223a1d3c671074d0086010884a83b307642d0440189fe10022e7c73d0b9d24fe24f90668bb7176c89447218bf61c823dbc01d03f21eda0f2c1e503ce07a449f452b8afa17d4295442188461084298835e988b01141c1806c8b3f033c41a859e930b09fc4bac90d219925667f98b9d0ac921766f8885d18e2385a496c3d917e121766f883a91c320eec70e83bd1c3e0efc6ce885d109d118623082c0909f01dc818884f0a8a30dc244904e90e725644ba82db13091d96203828313791ad6221911c839307440e481a88b1704d414d44b78b161dfa1a5cc7100250bc61df809115b5044e1c181550086466c08a82f702aa010c1c1806d00b2016c8cd811517e60ddc89a84f109da452c089845d08aa0d2c4488873096e0bc420444b38cc62e92089c383229644d427681552336010c08a806d00b601645f984f103f612dc08986430bf623921a5d1bd02250bc65298764825700e41a54103807a33ec081410783f2043c083815903f2095417890e1201a02a4095420b932e41c44bf414d84aa12ca083c169061209540a6810703f205a417890c6829b114422783ea820f041c086814c811b082c871808d12590e568da86b4871340c439a86ff0e5a3e9401b854500ee0e54827809f08be0e225edc4d71f01240e0e481d702b1196627a84f30fa6134c24a865891a3240c46882a0974b00dc15b84df209d0dde02e837700d9146e28d913495272f6c14e49bd9c8226f439a8787152646cc76b4a9395260efc6db4a9395263b847208511137a1cc43f9872d1f4a0ea41dd8edd1dbe01dc0738c3709124572549c3bd1526091c6db4a939dae08ec75989bd0e6a2a4c1228ece9527390401f86ff07aa0f0476f49bd9c8226f46db8037041926f672083bf234a3b5a48fc04302aa3602429c189186d1d0e81891590e5e136c8bd46fd80ea1d0c37e87f3229e027c16f8ba48117022c46946418a562c2a2a6c54d0c811d1e81f8fd08e830074429858e853f12943a380ad0b0612943a08273123e0bf414f824b0e1b42941e6429f8b0602b417e8a9320de012c05684a504e614747d083a922620dcc17e824b0446425c7c2842502ce196c2f1810f053e202c386861105ce24f489587d11d6e3f4444fc89f137a29ba386cf1d1c9a3c243868dc298871aa467740c983e60322003c9d7000d03fe39a871101fd1d1e17e87468ac70f9c2b144a3a1723f820a6c8550299059e2c182fd0946473426880ad035a059c86986db0d22192484a4c3d91221a2a61bc0371896085243fc85510a221fa414c8290c36185c745411382261c8432148518d722f6c1f1458b863e2142226c44d037e2ffc3d9413b8b1604ea60dc11d086644ba21ec1ed087a1b4415490ab22150cf605b8831067a1c0a607c52907f108b62a3822c817700e405d43fb87f62c7259bcd71022d21ce2fc887295b746ac0094abf9dee31c472649139c9e31c477c46ab8d56244a370c06d10f2273c22c800c88df1b842374a93894a06ba51fcabf04f9031e02c80c68a5b14b46bd8f6494330d5c21240f783a203da434cafb15262be44bf886913c5) (q (ReplayFast.packedGroup 6 0x27542f1857f0af2054a108ca6f014201ac539842b14ee17e409784290e4e2a048328a1b021e084216bca6d014229bc16e90b31502178c5bf40a194de29f44af82ef0b3604f40508a7b05ae0cca050c3e90141166e4e0806b01410bbe0508a6f14fe0aa403589c085a30be434b82d105de23e2050c0a114fe29cc5378a7512be29f429c8fda814329fc53980a1086e0f9c53d40a194e629fc1f38a7b14fa14e44af86cf21fe1f743bd87d710061f5440d8a6f223e414430e859b0142270416c85c90ace19945348a81188623e45bf90b28c8329bc53690b305ba059c54043ff80660ffc4364631887218ae1518a9c8c4724c44ff457d877e160c24f86db05f21a4431182f30afa0fa47d080190c9219d484a4623893e183a109c2131355186674c8dad1be63a5c06f8e9c8c1f160c234457d8afa127c28e84688bbf3c3472886011e4d14ae82c806c8017002c29545d9801617620a6c00b0299175e00588d28b7f002c5ef408b8016022a042c00b010916f600586408b63002c585455f8016285225cc00b0971156e00588fc81cb002c0724559801625aa29fc00b138d066600581988a77002c58844038016100a076c00b01d914be005855a89fb002c2af44e3801619e226cc00b11ed130e005888c897b002c47144b78016221a240c00b11651196005888a8837002c20d40118016004222bc00b0a5d104e005863087a3002c26143b7801618621c9c00b0c550e2600584e286ff002c2df437d80161faa1a5c00b0a7503be00580ee868f002c22b432f80160dfa0f0c00b03c10c5e25489ff08662d020cac00b032a24440cd801086170f445448413169d0c2607c827c85ff3ea4178c00b1aae16f202fc1d700bd0b7e0f680ce859f0e1444042bf84ae31ba15ac5df0bce1402157c00b010a238a155c00b03f22212152c00b00ce238a149c74d1b1e243212ec2eb05a500be0058419005d08a61cc83e28413113c2f441e584aa24da0e9c2091375072e37d86ff1f4e1cd45ed8ff4835b379c0d68e070396383c1df83a90776365470486011c19072e1de8e07035b31c46f341ab860e1f920d3c00b130e466a0b8c829107d03767478feb1d4d02e6031806702e10036006882313960a944f1400d955e280a005c00d0776072c0e9800b017206ac43540b9801a1abc35e91410172069c006804521fa07941df80dd180a330c65986011719037600681a70172011487e81e5077e08a406e83390a0606b4005825d18722e045ea861514b1097612e8d3f10a62eb212ec25d1a8a18045d8425d843a1ccc3fd86150cc61362114c00b176a08a45f641ad834e452c00640b9834e00348a5800b17c235cc65e8c27043a1ccc3fd850b1afa185413d83931a9d002e0d3800d01721adc18486af05fe0c2c1788a2723da2374474850309da1a2c8bc81ad04ba309c65e8d7317422ddc6be8c9b1aee18545d2800b050619743a18a8b15320afc512425d835a00340d38a270d5e1adc46e868b11d2012c0e586bd04ba134c0aa891f0dc1097600681a7144e23a445a91b117e906b617881cb03a60bdc0d6422984522dea124d1ed09da44f2116c9fd21e6297c4db422997c218045e841e5875200320eac861139227e20d3c381001903766c18ba71ae630b43008d388037079468b88388027018c0338032801b004c124800d06963012006c01b048a2b6c06e801b046e01ac09e80b90a52004c284831906120c2c01c82cf034e00340aa834b16da30cc5fd8bb50b2e165403a85472306075461c827118020a0c11482af0a72183c54280bb0bae209c197422980ea02e429482ff0eb61d847d3853f0c7e1c4437f822d0b5a16c4027805101f6450c0ae81e7106d069e6388039186615bc5fd40dd803609140098adb007202e4294830906160b3c006834b1866037461c88e90c2a00a41b2836918220c5c5c9919b17e609ec5da841913b23eec60e84b717f503760098adb007202e429482cf001a142400d827504e22ed46008283034e0374608836909f903761be80dd08b1069e00d8271180209d45da800d017214a4009860700520d941b48c1101ba2e3c22a40dd881a106460e82290b661d44149405791d617c2014c5092161006e00980290476006c1238c05197e2e3401f8a190425006e8bf801300363374616803f1f021cb439a874b0f0e015c17283b680af320c05c8c9f10f60a0c15a84df04b9006e8bf80290026037400d8adb027a02e401c805702aa0034059c34706da119202bc27704b6459c0e581d30122069c1c48583061228c460181dc8037006c06e813d017214a4014856700260c6418481cb03a60c2c35e88e91186113c56d842902aa024401c81a705be459c2dd826d004e034c1c48a2d03ee281c8958add0fae3e4406780b10166015a06ec02901ba0aac56d8277118645b404881cb03a6005c1e081ac85570374014801301720c24185827704b6237c86682e706d2017429c8ccf192631ec14182b515150376014830906161af48b380dd04b6466c13685bb04fe010c37040dd86120c2c47488c30b7609b41c2919a803700a418486bf0d5e072c18586bd15b6024406e82ab0902181c47485bb0bc609b400d802304e6299425e80b9180e2ae41b2806c897b0c244a74481861624f2155d16715b6024400983090396074c185813d055605540d3848100d621f41c489770a72) (ReplayFast.packedGroup 6 0x3cc1d5842b99d610ac60642b78a0e0f9426b80f3056e0fcc28384a3096212b40da81c10d3612ac59c8993093a06bc16c8aed0f72436a26bc3e90a0d128e5e483e9096212ac1f28a4d017e17240c3869d0d36062425884ab19fa33343448b3d0cda20bc3bd8b1d15d9126624c816b03f606a223ac7e30d3e13cc0f883e30862117423a83d08923467440f8824856f0adc283443f8782342215bc0f306f60ada1cbc373144d0ade05f82b70f8633921a0c4ad095606343348490856f0adc1cb83411a110e5e15b8d0316e20e5c1d68cea872f1e3c3ce87930e6e12c42568077072e135c35b43419a062dc43c987370a0a1ada15bc7c3017d03ce05f80f316fa10fc5c883bd144e2ebc1d4836506e62e645ca8ba9056e46da071c5b301c60d021c7c36d0a120cc2079cba901e62e541f9838f172103ce0798379017e12bc25582511722076c3bf87ab232e2e6c20c91cf07ce2d02079cb9f07e62e445d4836d01e62e54246c37b0a0d10fe6388b8287e7094405f438f86d203ce3208550817f02fc079857f07e62ebc1c783bb07522e8c8ed8b9887e70efc05fc3f301e615fc1c780bf1722342467e91db075e33aa195c05b00b2168205fc4a307e615fc05f8d79185200fc26f83af1a6902fe2bf838f017e00f421f850c817f0cac28980bf007e123205fc57f071e10fc05f8bef1ad6467c69345138afe0e3c6c28c2f007e10fa246c57f071e30d46118bb7091a45b43e2805d17ee1e2c26d8c12865715fc195850d98e230d2195c38f087e0cac01f8c2e89470fcc07984a3007e2e0a21fc513087d128e1c7851301e615fc5d78ba3087f128c24640818106020421f44df975646da1f9c0f30afe0f0c1d58baf17222e648db8fa50efe46cc5c1437590ee2012124c37504910ade8f1879a81e70adc1c780f307e60eac01c850d1fc21e2439b854d09bd141e25884ab16260f9c58644dfa34a30621f9c0390a1a3f843c287c9091a1e2439b903118510ade079838f09be19e41d483bb056e03e431a42b7871e03cc26f867907760ea469a848d0f96204c3e487f50cc60fcc15b8d3b1a6200b601685068c6b306469a8bd3091a18d440243f38cf2137c079838f0d5e34ac1f987ad0f8e12341dd8d348d5f0ea433cc4df19d603cc1c78c0d075633f424691bf0f99137e1c780f309621cec3d1873709be174e8188c0c8ae30f9c59544df877612c439d879f0f9212342158c2889b712c4257896c8693095448f815517e616fc06842b781e60e3c33184830a1a1abc04884b1056e0d2426d83a90cf1136e25883a923da13b489e8f9d1a290d262bf8ce500220f3215bc6630a1a174c6068663006e1a8c25881b5038212bc818904f0e5a1cc426d84df0f161fcc15b8349069e15c400488410399174e1d485d28cf33e745e945d38962174c7ce8c188ba712c401b8f9d1a76131c62c42b980ee12c425691950cf103ce2bf80f31a120ea46a08d85186a0d0c3968fa5233903ce2bf838f007203cc6b585d31b0903ce1c785130d5e15fc35e8d2705723554008854d1a81004620c83d906ba25cc07984d100210ae61c783f30f5e1e1415c46bd8afe361401c80bf071d1ade10a8c0c8d5f12c425583e90d0f0f945964681875a4674675443f98ee01ec675432b895e12ac309836d087e1eec19545d3895e12ac2e94679895a12ac8cc454d8a9a467205fc369017e19063798b708ba70db42e980be8aff091c2bf838e8c6b1cdc3e6457f848a08ec1e083ad077a18d42bf8c71172115fe01b8c7118ee33ac2bf87da8c6b2e0c6068bfd181230a4289862d80ea18760c6812a8b370da45b8438f98760e3c6c683bd1a1e0eb46a383c517660b968ce8fa50efe0b922bfcfc100f50e3e1c78c3a8af300e428783308a9b3e943bf8bb8871f0e3c5d9854d1a1e0eec1d48d7f0c02351a2a6c38f176624b41c790311765022e043808a898f149c25884af00aa3e04343834e885712c439d91bf0f450e3e1c783bf1a1d0e3e1c783af1a8d0e3e25884ad0a8a0e3c8d387a2883711147f790c303fa1b7420d8c74882310e421589fa83271a042f18193004d0c3e22884e485bf07cc85742ab84aa019c03182aa85af158c125421180220d720f2c10f05ee06f63ac804103c90286050821113820b5c53782a314d2231c5408a7d12be097453682dd037a15fc53d41bd814208444e082d714de0a8c53488c7150229f412e8a6d0c7a1b544af83d70ee6204416e81bd0b9219b424187790dd617ec5b581ed1152122c2639105143610a453c84111fe6427448841bd81420b5c10889c114de0a8c53485fb0c5a139436e842920a229ea0a4c1ed0faa1f5c38a8f91029206f416f42d794de257c10889c103da0b5c18787790e12153441885788a9b08444e0895f14f6203453981ed05ae0c3c3bc870911da257c10889c103da20c216bc2d70ef21c243ba871512be08444e081ed14fa166c53d8641019e15340de8091028603e40c38a1b03f643822cdca7d0daa0b5c3bb88030ef21bac4af8211138207b4050880d206629cc241825b1b0e2a0416e91050cd229b453c8b61209229d216bc211138218d453e421194fa084453d82d7156e286a16bc0a1089e29bc454859b1502009416b459b92be0b842bfc7c10af30f9c53a42d793aa1c9c2fb88208423028453788a90422414416b81071436419454082ef8db2))) (q (q (ReplayFast.packedGroup 6 0x2fc0ca80e3872e02fc00480471b0200466788273191e038c00887ac832b090400481a1003a065215cc397017d0ade23d91de8483000c004822b877e33920a6c009008e02fc11585b92002095407580330346053402e840483470954023822b0346360426981950d521892115c1fd03f636020e0c3c3001106d61bd8a86821b31c4086416b8006002425884ad095e0ebc8d9877f1f4a1eac1fa800f01a60e44019805d1a29059625784ab088243da086cc2f00060db461f848d1825015e6b5824118fd00463ce80f28007000c0048011048e0fcc086401182ca0fcc02b800302ca0da469d91b70f361e34008410d821a34220b2c3af001103ce00483c5075e34248db8cea8007000c1f98009078a0ebc684805799d646dc3cd878d00ad026603e807f0bad000e04c85090006166a04cc86f185d000e004878b00061dfc87b83af1831015e26d8c4e8023166c26d8c6a801305ac1d5805700222fa404c8057002200245ee81b506da141a008c1b502ca002402b809901e61a8c25883e7002212642838a4915d208ac597401182ca0f9c0da8011001205ac04c80f30d4612c42568563161e2bac59d81c10457061c0c48c4106da357a0e0c09901e623543c287c9095a12ac247823f190106ee151910a836b0fa40b2401180220eb40b54011801203cc04c8039095a12ac6bc8d6b1b0a06d48fe838e801305ac0798099007212b425581c1001206ec0c4848f0f8a1f243d58785232e23541968365075a05ac69380111aa906ee02b822b1799002602b81bb17d203cc04c84b1095a12bc2558189091e1f143e687c90f161c043c28bb909aa0d3c004908284570e140b284cf02d602fc1ec805d07be1fc45a3848106fe47ac32585e8838330a402b8be30132145c30480f3013200e446d41bb81321424079803906d21904198416b81e605ac0dd919d1f4a1dfc02b8099236607045db41bb82d6015c04c80f3095a12ac69a8bd30312123c3e4878523663062017c419239e0f84017416b82ca12540b284b1095a15c20b2c4ad09562d2407980bf0b921a7434d84ab02d6120c1d583c1093605945aa81bb030e19b4417877b163a2bda0b2c165095629520ddc05701e6026401c8bd309be2fba0dac057036a03ca0b5c16b073247920dacbef031235e20b5c16501320ca405f85c90d3a1a6c25583cd0d32159c2c18a2d02d606d45b38b010b9a19aa0dac6a320b602fc2e486a30d3a1a6c2558b050ffe19aa0b5c6a30956255c52e90e91471059602b8165078205aa0b2c4ad0956059424e8b4882cb47941f2805701320ca4256869b095626fc1e683dd07b20e641a08b2116c6268c0b2911d141e2d9455985390e7e0aac5054165895a4794255839916c60f94590834107b20f741ed8057137e02fc2e486a30d421a6c21481b502ca06ec5fc8b64837717e431483b7084d06d621484ad0956268c34d846514162bfc5df822b156505ae12281ae821b0da46c2405787420adc02b80f901320ca405f85c90d3a06ec0da869b095610ac2dc9001087e131c1f28255021a05ac1e6848305720b641e3866d105a20bc38e877b03220c4c51c43c783761a6c2558a61134e0f1c58242b9874202fc15c827323f10ae61d0842b00ae0264194816b079a131c05f85b920020adc1f28255021a10fc255841b145a03cc04c80390922334a0b5c0bf085610fc1d0805707821a6426382550b7209d404c8329056e40041f2810d09560ae2086c0eb0b7212740b5810d079a146413a85571f0a3e0c1ab8474898f0adc8f2443f8742015c04c83290936160c1e6410d88ca043442a442b80ae0adc1d09063017e12ac21591c10cce09d415cca2d057110ae1d0805720c60adc255849d14aa106e1d0849b09060adc07c80bf0b921a740dd81b50d3612ac20d81910e321c743b9882d0cda2d9c8238b0488370e8424e849b056e12ac51643a1856e47c21b7cfa301c50b96042824a85af17e420d42b7896212b41f382b7092a2caa15bc0bf04ea0f9c25884ad1656015c04c8329079a0f9c258869916360ae415b858310950ae604c80f319a60b9460442b78b062a7a02bc36f07ce0dbc1d683ab017e09d416b849716360ae415b83a118ea015a1d0c017110623ac1f4835e856f0eb41b780bf04ea0b5c58d82b907560adc5a68016856f0eac1d6836f074202fc13a82b70962125c8fc82b91f9e27dc57489af15460a8c65343a1817e09d400e84b1095a12bc5a6890d07422cd21b7c4b109562cb41cc91f0868312b425784ab12e60e645ae42b9896212bc59442b784e602fa04cc3f30131070661482b91831026668180991a1203cc0e087330ba507063e480991a1203cc15b8ce5181a141401b81c0856f0d0404cc43f19fa03cc21582b70132339460680370a1607062638c4e813310a41b2833b06de1e5c385850d02aa2f2401a8189036a07041d6868119d61e8c03b8701019e0262286c05d0a1a33c420c8b7508a91436340879f0f5e465c8e58bc8885703cc21587c50f9a3e9439b86810ba63422215c2b719ee0dac672850d068310fc67e82b706ca03cc05f8d090682333421585f10a2619d433f8456885703cc2158d088a2732b405f84b109560f642f891cf06b6313c4758883154a09c41418c8e8a1b10fc0798cfd095a12ac1228ccd031a123a26bca1d0c65128e28c867b0aee19c42de443f887e) (ReplayFast.packedGroup 6 0x2a09dc13b065d0e5600e839488cb09544ba445b8d4e19620b6c01d02d9098e131829a888716fc00b42d18c060b42220c5c904f502ce28480b2887f07ec2508ff8885707cc0f689e8884f088c27d441b83fe07821a4c6dd1129099e13388208353425413783490b8d011e0a5804680b723cc20a83bb0836106402d844f11e610541d4913509da44dc448844b194613c4275842709d2176c03c830b02ae06a41c189f511e101e603c803b006e366a03ccda9006a37ba02dc8f3082a106c20c83a9226a44dc42484ed070610ac622805b02fe01e422a84d111e20d1a03cc07907d510ae1158c44884f23cc20a841b0a36106220dc41b085223cc1208414883723cc1c084148833366401d894c8557095415583ea882b27446d180351bd110164eb8beb09510fd64f8845b03390bc6178840881df335c07741ab83561caa1f9c0d902050fc6288874287bf01141bb8bf308cd0f1e1c083c687b72e7420b43c7a29609fc02290fd003a0f1c1df8a2302a2052c03182e512e90f1e0568045078e018c1dd87b6878f011487e806d07b60f1c6e743db808e011403680590332452c1ed81e103f60f7c44d80111e863d1c6e684b31cb90f7e022919b008e0ddc7d084ed229646f422a845d084e22442048a5307d50f6e0878bf302d201147d084eb21fa42521e3c0451f42140c87e914b1cc609fc1e383c907523cf21e4c179186d0f1e0318016876705541c28043056e01b21d0c063097908ae02e822a873b0fac1ce83e2872f38444e68dd0855721541554391828245221b9c67106e50e3622e89d703390dfe0fb83251471070612a81c0833b06744a38abe833b067455f41ab8bda18e42e586c500f620620cec3bb07520efc0d54197832e06740f0437d888621321bcd08f01410dbe178900086831b443658b68854f01042ba421b8076462a0b5c2a7068103f62f789d30be6282206fc1f50b3d015e02b80df077e368206fc3bb077e037c1a780571b8a370410d825106dd037e1a780570702251c8a5836f01be05ac39987fb077e371433184151b623c0c2038b5f01f905ae01d821281bf251c1df8dc880af0e044a3834f22960dbc1dd80570a2a0ea406f8f2310a63c3a06fc34f100a1cd4433834f100a1cc43f9872d1f4a145401a8091031206044f38cbb1d3a3c2c294854509ce0fc439d8fe5209e1694418859702d61c0a02bc3bb128e394c1d480df0702452c1b780911ca2393c41e8e490cc601dc19c84ed00ae466c204845f22ba464c24940578702452c048894700ae296c52090111266296429c8a5681bf094406f43758a2230da06fc0df06de0eec1d4834f06ea0d3c01a809101b6169c1bc87b10c3206244f3852907e23c2a1bcce4f1ca238847248203181d0dd6048885f06ea392a06fc34f128e3c5c1dd83a91e46037c787436f9caa0eec79283bf1b960ea478883bd0c023ca21a7c34f06de0eec6fd434f869e0de46c98de51c020ef47028601075237f21bcc3bf069d0dce33d832e86df0ca41a7435984aa13a427986ba869f37946388dfa854f271415482a686832b7c563433d823a07b419e432da0d620c2195c1c50e9d0c1600b90cc8573096c12542b782aa016402d853e85570ea41f1427d871a11ca135c2eb04d609f2120d14b09c908ae02c83e2843700ec40287350e221cb43d58c5d1f6212247dc405f884e0f8402f41db87ba031a0e1c87912c1070634f80c68357393478c8f1d1b86180478441a18852267a0cdc38513e906567c9912a8007000c0d5416b8006086a0b2c003106d053600187fc821b000c18240f38006209a071c003224502fe00190b68107000c39240818006070a03fc0030de901f600187ee80f7000c3f0405783f206a44df81d10555012636c8c3c808f016c866403f8c964272017c3e1082d004621484e513ad002658988fb1631000e02380490a1200440018c23007e1e640088009075e34c403d91b700ad000e024804700060024017807d179a45b40aa832b002d01f60248003008e00bc609821d0e6a1e1c02381db009100be00483850132095402080bf00ba0ebc0da916d006604f40ab83c501a600bc03f803d00fa306426f8c3480ff002412a8041176e05ac5eb402f870a00ba03ec509229101260238011000600246b28d21185e0de402e80410a2e45b4036825501322fa409e803301a64522023c003017e011c89b8ce5181a0174079916d0f462f2439b821d1a05011e00880bf19ee147400880030012346c0238cf6802301fc004807d036a04f46178011009200f425784ab06da11041c7407f80120ebc004807d0022012401e81b5027a05941b68d3b09be091c6c2407d800601f4024836d1a4101f600180110092304c0b28141196101260018009045601240088c0d1a0608743968fa501e501260048049017d00460018009017e04340088bc9179a012628e804786e60122008c10d001201f40cd801102a235b2008c0090336090405f80e3001207141208047017e07f412a81c100fe00cc0758011144e0ecc15b407f848202fc1cb8241017e00442dc900106aa0d641f5407d821a065412a8009008e10a403e8241017e0ae400885b9200203ac0a6803306b24792008c011017d01f600480bf00fa020c03f837d04e6426c0d083c9010233c41b78c8e834312c425684af095611ec59a83e716b90656004817d0482)) (q (ReplayFast.packedGroup 6 0x24c0db815d02be283456a8b4b04ae233a049c6d1017e205c3bc871d05c226640f983010102032408f81271686024c0c78bc101f21ca45a84093827a242c487809501261bb4423870f1c8604041a7819104ea122c0b8844516a1032608c8123140202fe0968aac8153266405080b5060e0954487860705de2be45ac81f3074a02fc3658ad5062a0b7405487790ee22ab4384876301920bdc52b83fb02ba41dc5bc82590102089404a8123051e211c71040c99dd6390c10f850b0e5e1b9c29e85250a46038a05fc3a504aa0bbc5ac8607014209741758aad017e295c1708eeb1c86087c285872f0dce3a4410c853c817f0bac1d2899903e609541778b590d960c543b88eb70ef21c243ba87150142041c0b48a010cc202fc58a825b089a032459781371686321c82a4137888e19dc1a88ab5083e3dfc09b80d10e8102fe1b28c1b095e220c5a140a98c7a0b740f986cb062a1dc42fd80bf16d605740b08a5705ee02a472188651b710e9612a81630362295c1778b5913320e0c05041b182c6295c5ab8c5505521b44500812d825a266405081b116b2404c131825709690e56053824a83631a5c1ac825505f20b444108ad505b6436c3bc87710e123adc3b180c9165e0d6482c8b5f20261be41ca825700d62b641d281b11695032605a88450446092c04880c8896b0fec56a44b38ada124c258c8b714020aa45ab85fb02c6097452b8ad502ba0b6c11388c716b1089e0f9863d07ae02fc3b8416395f20bdc4cc80a102c622dc55b81bd16a210a4113416385ee266405080b509622b540f9819b14020a7c1548b5916ae1b2c25983d70c7a17ec3bc877116d61bac05f80a902c62d2c58d8b5118c62c5412d82b9093a0f1c386419b956e066c0de44b185ee12c2259c2d905c20b7452b8ad5096312c408781070e9a3152258c2d3116d12be5a8880d162912962948028872701742d8437386e6138c1c98a3e85fb178c252889105fa284a039c10f03f2018c033807288c7162405043c9844e02820dec10f03790d3605b858701bd0d2e1d783e2815302a40518620864717245e342fb821e0d3215dc0810ed107a60f48487235d0a5e57b89ff05522d4a001c3e907ce000c08b80a10b12033405a82bb16be0a5a15dcafb15c2210c4f14297852e280c5a28b31067a2c5a14bc2a913de27ec87d89f6822f266c4a282a912fd000e06680031316266c1f3835b13220bec87d899480070f9c066829703e61b5424980cf1f221ddc8228709100e1c0c3d28eb70142162408b8fd1224a141482c85eb0006197c15d824f20762cc43da8b0c85f71114507429792fe0a5c05b82fa852f25fc55b8a3703ce0a5c17dc3e715d10a5e57d8ae10b0e2102066c00d08c60334050400d801a315445f806b150607d405080b50b12033c4208f9115f61f5c00688bf00d62a0c03380630dae07d425d8255064613142148919086e120c0f288b5052e192c84e83fe852b0bec25286ee819b315400688bf016a2adc4bc81e70696033438488071f221ddc38187a50b1207f41e483e90fa60f9c541844521ce2d1414a8b308793003455b897915220fa458e8f99150614e457d434b8b1222fc05a81e701220d2c548838307d22bec4208a82870702d40f387b916390d2e2be849f06430bcc2c1870d09fd094e75b832104a50b1e1758888856f2b941708a44855f0adc8e54083819e3e44041416592fa250c151896481ff087c8d291191c2902668c68ab08067057431e8164801f40b43c48701030e32740078814804701b411583ea802f3a3407f803301320e0c2568017008a09548e58022813312b401983a91ed6378401980ff07763de41c180172396214c42e40339ebe03fc00b83832396217446b8f7b043a1cd43c38bce8047026442e80d30065005e7bd8eb10046005c42e805d1ece03fc1c1821d0e5a1e2c15783bf1ebe0da41638bc4855f008c00b8eb100ba3d9c02c80ff027a12dc1df8f2910ba235c7af8609020a1cb47b68f9719ea0a0414189bd0b8a23c2011c0231ebe0ea415742c7a37613ba157c01710ba378415781891ed601dc43242af87763de200bc0171ebe008e02e8f67096a3dea00bc0ff02aa008c61880ff02aa005c2568de107920ea47b540ff895e0eec2578f7b1eea12cc1b58f6706ee04f42588de11d1a3de4157885d043a062407f42af895e3dec7ba84b306d63d9c23a837709ca09541c1810f058e0d2c15780b91e9a1a4c51842c787c21fc48f642af870612bc7bd8f7509660dac7b3804717ca0ddc0a88eb10a5211d479483a91ed60c7409e825500ba12c46f08e8d095a0114100834b055e3b041a1854f0e5a1ccc395875f0b46424c16389bc89673a342588de11ef611d455c8eb089630efc257ce8d1ebe21bc7ba836d1ef50e0e746806b1ef60e0c7af838506f611d45e28f6687073ca41b2838306ee3dd423a8f671ef612b427c87e90f163e5c75884ef081e33d420687651ed912b6288908888030cdc2008fd68957111c272449985aa259c2aa42ed85da0b4a178c6d90bc618ba077c0ef05e1124e05a80a0892308dc13f448f8b761762246d00915f512061ec83cc81a7034c8cd813d229111d659288bd033911ce1b6819c85a30b4447c433d88660cf2010c5f70c65006600c8020880317f4200441591e610521a0c6d50681119e27e850081cb005c072400b8aee) (ReplayFast.packedGroup 6 0x1364639411987ce0d7c27a835b0232127c2f48c7282330f9c1ae835f09e614c427a835b079a40d408c84212222073c0e3845b08f9046620e83b70db602f4639410786f6275a080c4a707562882071c9391f41037e1238dbb1c8a08ec75a82451dc6037c1a18efa81bf1cd437f803707aa0f0477c40cb84d2193480f80128193426c2038278817f0e6c1f140bda2de17a42da842281530bdc12540a5816a10bc16f82530ee102562c480b501bd01fe3a985fe80f7009c17e807f15a62bdc4cb81f316aa0f5c3bc87090372009c056807f15a62d544948af7132e0f5c3b88763220e095c03d87750e2a009c005809501f2029417b89ff1f0a02f405440a595a618f41eb87710ec60b14111877310221b5424181a509f619ba04acaf7132e0f5c3b88763220e095c3b988110c7a002c531848306463fc203dcaf7132e01fc5698b5507ae1dc43b187790e1224a4013800b0daa07cc0fc810f00f6302c5558b410be6118c071407ba042095c0dc9106804f2bdc005807f15a6265c52a83cb0ef21c24065802714aa01fc5698af70016265c1e587710ec602945aa8b3f04ae18f456881f300f62bd42e4827880f702440138a5500fe2b4c57b800b07961dc43b180a516aa109c83b402794aa01fc5698af70016265c1e587710ec602945aa8b3f04ae1de438e863d0ee6204456881f3004e120c34a8ff101f21102013caf7132e01fc5688ad314aa002c1e587710ec602945aa9077048a1de459f863d0ee620443b7870903e6009c05f80950b92048457a8b490ad615a403d83990196024412883cc80f7002c36a8301132e2414483807a817f09d444840ab879a0e641f54027815609d401340ab8016265c57b807f15a62b440528a5507961dc43b18b5520ee088c1228b3f04ae1de431e877310221dbc36a81f3060224144838255012a17240908af5169215ac2b480ab00f72cb42c3905d016e310403d80750b5a4212055c5dd0bca0e6434f847f194615941e881cf03e222b204ac3cb0c8a1dc2013caf7132e01fc5698a5500160f2c0528b55048a1de438e81f301f21a54185848914aa265c57b800b00fe2b4c1e587790e3a057456881f301f2063c04a87710ec602945aa907700ea024484e8b3f04ae1dbc3ba8715120a241c12a802713fe4084486810902222aac02682590dd21e7454b903b165a0e6423c83cd07ca139452182490555009e07c8a550ec62cfc12b815d03e604f405485fb044e3f3c05b8687004d02a609e81f31556188c08d8142814b2bdc005807f15a629541e587710ec61de438e8ad10bc6057417c85830c1e1a3424186372036047c16140939fa2028203fc00b15ee1b544cb8255014202d412e8aab037627fc0838a5507060bbc5aa40279682047418b8144801b187c418400b95f20e940548b570016009c00690a300d62c52006c0a916ae1b4405287751036002c5a190eb0b921d5c013800d14ae024c05f8b59217a0be42d540618db20be40914027804e02a45ab402794020c040068a57014a1dd43bc875700c201fc5ac400b801a295c0058a01004e2d5c052807f004e2d5c05287750eae1de4005830116b201865008999001a295c0f380c905f20184556811b02020202013c5f90156009c5ac40ab8cb602ac4418b508017003452b800b0f2217e41f682f116b202ac3528b51169606fc16b40ab96b200341938a56801726640068a5703ce2d5c36880a50ef21bac3b7800b038a07f45a8811916960c9c0f584c516b210dc241864b162a02ac23f4119826e2d42005cb57014a1de40068a5702322d44005832716b1002e5ab86d10dd62d440068a5703d610dc0058b14826f1bac00681e914ad046622281190fa62d6208ccb57001a024c52b40a5801a1c8452b400d93322be40f9800d16b21b2c0528a01156e2d444008483098a1f5c7c88493019d029657c8999014a2c5408c8b5108720f22096c4550339046657c80a5162a26640068b590d9604640968b430866047409b82ed15aa0b742598310826f029458a843315f226640068b590d962efc556412d86fa046657c80a5162a266421e8b56801b029458a816705fa2d445ab843715f241b4828800d05b20182052c1191402043c17b80a500e5046608c83e916a1046657c899907ca2cbc05b84bb027a12c4383906d16ae0464643411f84ae0c22005caf9052a295c5ab86d11332028405a858303621ce483682df0dc6120c2438429085a02443bc8b4b16861dbc00583cd01570f94597838706f1002e80e812f04aa0cdc19a83fd0c9e295c84e83ff091610041aa8b59073e126c80e82bd039e071432584250d521ae4005909702e61a2a052c0a501560954167411995f2058c25584470fce220c5a8811f16b2111c12a81e3169601a408c411f888e2ffa08cc49d12420d4c2ce8ff32139018657c80a1060e26640f980b500c228040938b570552203c3bc829f14ae047c08c8080824f1b64091c5e3112e22441e0868e80c30d6457c865b04aa0b441338ad513aa06c40cd8a5705b63bb40308e42823f056c0ae8cc115a9046608e8b5f1685040624989988127266440b807f1402124c049407f8eea1d5c3bc82e1133207cc18080c900fe2ab42498081023a2d0c6648605044e2b5203fc77103e60c0408d849300fd03260ae815f15aa2d2c175817523f20afc5564093902e1dd43ab86d1017e)))) (q (q (ReplayFast.packedGroup 6 0x2ea0f9c1e705c5076e01b8c6c83b3111438b40a58daa02920cac6b3032905b6481816c83a3160c2a941cf85d60a2a0e5c5670d09021e04381da837b2c8c00041958d6209f20b6c0630529017e0eb805e8287262c589833315c104be329839c80a70654235403b864a00ea000c25b000100ee0fb81f306fd00be123823b048a037c63889131c4e36843168e428033110c8664001828600bc12280531fe606f42c1824704760f041d6800106560b542b3827708de26bc01d82608003050c017824500c600640298ff300ce0f041d68227037a160c11d856704e605b418589af00023d0a029c1430b0215ec21a802f00a603340ce405380a600bc0a185830032160409780bc8287160c2c082450286249400c8245028609dc2dd81f10b0616042bd8247047600bc7f981e907b611bc0e582a116be0d6c0e7858f02d20b6c2b0905706163afc73f8a711bb1072e00c802f2296050c123805b1fe6091413b85bb2336160c11d829104da0acc88d84a7061607440b485611eaa3afc73f8dd903961bda0a1c0190af600bc866805d02860f6c1034143a19a01742c0857b008e23bc02180f10032160c01785670dbe45bc0cf8142803300642c1802f09ca1b7c0788bf30b0215ec122856704fe0a3c023804300ba23bc0ec814382860fd4173889f15ba184200cc02f048a091c1e08063075a251c17d858304760a3c329879500320c2c4d78bbc805f084401782df0bba074422a42df805e2fcc16f8245051d0b7e108884900b201741c54211805e11720e8c1f10b220faa017c15505be0bb4122856d089608ec0ab802f096e02e42478276805f146413b85bb03e207440e4802e83a307441088cd7093209b2176c2450b060b7c28c8155124908961cc822485bf09140aa827e85b70ed462b42d78f5244aa168c8b911c2232a167c95d0ba23ddc30b8f6e858b260c4b482a312910b0e1e38e56829303c48a38ca1136205244f1428b851619840dc42558b6e19540dc40bf8372072405f41f383e6255a052c5890149058e12a816282030954080401384aa004a15fc25508cd0ad612a82b4857b095420242a984aa290a152c25512450a5612a82a48527095448840b984aa02e2147c255130909ae12a890c84cf095443f425984aa2342129c2550861092612a855e81ef095407b422784aa22c2112c2551211086612a8558841b095442a420b84aa14ea0cfc255033d076612a81d882a709540a9420784aa0fda0fcc255082507c612a882a81a3095406841eb84aa193a0b7c25502dd07a612a87b283c709543ae41c984aa1a7a0dfc2550be906ee12a85c083730954280412d82d204b20dbc19d10160fa44e740e5808603920daca2700ad06ce42c856283630284005807b0ece082a059c03d016501b62798361017d00060d9804302ea0f1c0d8800106ca22741b688a100ba3a8430d806d048e09cc09e8121040e3b32000c9e50a16186c61f8ea10de240543f480011f2e24ac14182731d9906ce0ba83c71cae388c1b685291c86186c270403b82ea0f1c0d6803b036606d472141b3835a05d41e381b103663b8c30d8141043a1ccc3af8ea121263b3411d846e836730fc0ba41b1987e3cd201dc3c702ea06c401d8175035a0f1c06d81b3036b395c01e80b31c4506ce28583908077390c0d683c71dc605d445090f70f121cdc01d813f1f0106c67968c3f1cb503ce0c480f2832323543bf80390a120c64102856f08ee14d40c841ab8506015449541a586323e542bc419b8a16141473141939ca221bc77d401d803a096c2b3858917961d144bd8941036618ec1a2880912c6287c169806112e20b744c7401d84b6007436a86c70d9a2b9c0c98ae4832316542b481aa831f14744924175878e3ccc6388e6082e709540208239111d05a618b84110951059e24a909c82c7019c0fe83a082c311645af80cc82bf1164881414584aa0a4a065c2550172032c7ff414384aa27c45f9859d03b104e629385291d4904de4fa80cc82434694106821f006e3752062c45d00220672024ce3f077a38cc1e28d9f075a38dc03b8509078238f4122861d1c61009e1c080c504820eec63a83a907d6009c09091370091048622583bb04aa011489a913701ee13b40904027826e009c139830e826f009c062d1ed02aa2ffa013c02704a21392013c251077631d422883eb004e01261d4844b226a212427483e304561df2013c3bb18ea095409e860703a2240c2258451077e101c1de83eb0ca60ea402d81c908f6031489a913700ae2614281804905b20c2c09b802715e104de7438e7d061a37ba013d071004d048e28a84ac82432244464411f96be101c8658fa8823b27bc3158ae0823309ac639410786f60174866833b020e067408c811d04fe0b6407882971476002c1b88aee823b04745c3837b00ba095425181190dbe156a08ec1b506f601740838119023a0f641e6811f06c20dec08e83e1090606748cd812302420b9a091c1391f6a32bc20484711276106a090c611127a1d9c44f411f8906067402e90cd067613a427a8357023e09fc16c800b01e20a5c51d83710919047e2f4867d0ce616c208ec37b07d504661bd8bf300ba466c86681b507ce1fc41af835b09ea31cc27a85e90db60e9c22b410786f62fcc02e919b219a06d45c3810707ce1fc41af835b0a62046408e86db048a249208ec4f506e6) (q (ReplayFast.packedGroup 6 0x115402f8229036f0c2c0d841b584fe0b640d9c17b0347120c0d84083860e02d4041419fa0a2218c162418195e20c4c3bc86eb0e121f3c0c040038006002a036c1d700d9038e31e80e2804b1b74010802517fe06e40f882eb039e08c412581c507861efa071c0e30b923fc2057c0af120610a416b419393d626e450b83fb13b5063600091bd08aa0f4432b82cb0386092a0c4ceab06821b4c5814185a0b228f20a1c0cd0285060e1e681b3049504ce099827e830326a44ad89a50d923f220bec6b10d4e08620bdc0010209057648e8ae0826b02d416b4131826204d4152858e8267421c13b411392fe278c579833d15d104363a3912a8127024c005410589020faa074c045226e09fc4248279004e011c8cf91ed01d2417c0bf82ab087e13b4321408182aa006203ec5650a3e06e2029c0b500a501ce37783c300e500ce31e815d060600cc146828701020d8a019c63d060601f4019876b050a2cfa019c1e7006503ee031826a81df127c2c182f90db61aac07781d90d22192484b893f07ce0fa4031835d0a660ad2077c2f901f613442c190970db6125c1f383e9024e116408280ef038504162be832081f70be42c184970afa03ec2b18239079903ee36d82f90b061a44324893f056a0be409384e90db6134c0e387170b061a443238649212e0bcc1f488ef09fe029c066812709d21b6c07d8133033e068c13b40fb88b206da07ac71f00f9033e44988a5157502de1c280eb02e2139413f899b05b20f941f48b3116a602dc0fa80cf1f221ddc8208afa81d701dc1c2836501d60e0407a86170c3621bc7ae40f59202185452340eb80ee0e1412d836501d60e044808d8b18da405410984dd0e6622bc75740eb870203ac1b280f510de385207ac365187e11246fa40eb80ee05041c284e50e3503460168329032501de07d802d01a20d3c01e838504b60d94729850f06621dfc3c0878b0dce01ac7108e510a523fdc303837b1c8e13bc20681b6806b1fcc287803d0a8e3f4c7ef8035047e1bf48a185730b2e060403b821081a30d94016806b01ea03ec45d877f0f1601942878385033a0dec7238e21081e392c075817d01a103ee42d802c81eb00b412d836510de394a075c043005a392c6d080d11b0201bc0fb40e78d9a0d3430d89a081c72cfc34a8257198d03864ce800b15fa1f0459940d983c20a6424740b1816a07b4086409f9c6639a454d82c2813b07ec85f409b8a1e3f62042c1bb053501de05a80b1149501c604b811480ab0b0c72d900f035901460ff80e4809f061c38886ff163e03ea01fc13d035a09dc72f83c702ea0874396878b1e6230fc0828f431e8203d4427918d1e6e2f6420684ef1d4500c60188c20807300e447a40379e1a0da4780402d802e005606f8efd1c8a04fc01f80711b7600dc00a834f030e06240c08ee3046e3ad40168ec301b240c439687350e623e9437f87f300a23bcc070873b1fca013c1e9805505c501461d58ef8805b005c722813f01be3bf401f80711b7600541a78189005a3bd477c846d002e391409f80df1dfa00fc0388dbb005a3bd400a834f030e3b8c11b8eb50a8e35447fa82b320621cc43f987350dfe1cb47d28f9722ca0a040c080371de6038439d8fe5009e33d4171402d802e391409f80df1dfa00fc0388dbb002a0d3c0c3817b03023bec06d802c809f01d439687351f4e3e9437f8a510e76026c2c6832d103900b618f8ee3046e3ad42a38e45006e080465482151d2640e439685290e5618fc2d7804f00a20aea00ac0171c8a04fc06f8efd007e01c46dd808507660eac0ce80151dc6060c00b8dbb1de601dc06f8efd0a8a0c74722813f1df608047498529042a413c0e691590e5a1b1c3c58fa50e561cec57185a3016e20c4171845f200e41cc0164015802e037c77e803f010a0eac7798545090603e4722813f00e236ec16c82371d6a3a4c10a8c5f0e5a3e9c7fa8a5102ba093400a40859c8a04fc06f8efd00e236ec77c818d1dc608dc75a8547031a3b8c827866304ea3bfa038c23904863ad477183af07863bcc77c821b0cd20d3c2308541049e0b0477a8ec30566117c07591650b8a2d7c205403f802e00fc6dd83c30486037c722813f1df60ebc7718efd1df219a47228ef301ce1fe439b821e807f005c01f8ef9010a08dc771801701be3bf43348e45006e04fc77d8215013a1cd439987310dfe1db43f9809f0fbe01c42cb910b05d10216722803701be3bf486a8eb4807f391406f8efd07560dd4779402d881e3bd200bc05702260ea41c081b50776005c01681711caa393c3a48e48805b0e0402b83bb002e0efc0da84e5008a080401682d11b8e36b46e58dbf1b8a14a433183f903be37041e380eb00322d6c071803f002500b64a383810776005c0ce81b5039640c4396872f1f4a1b9c0168f21059e3c2c1f884f906ea215c0f9873a805b40c439887f30e661fec30085df1e22198c0164017928e005c1d48f0e802f251c729838100ae0efc6e48077002e0554182817910c9005e4a38e5300ae0efc6e4803707020eec7918a27002e011c793850b008a067423a8e9f0a5209840a8806303b60dac29b8215186e215c765872d0e5e06142ea8fa50dce021429e8ebb05c6358a130c9471e4e3a7c29480570702289c23a819d1ca60efc6e4803706ee3c1c1b58c6c806b062401a9154842318f438241f782f2) (ReplayFast.packedGroup 6 0x277c83889f2800b00340358005001a06f40708000800b00140068037000a00340a8814b01f600c41378060806f05440aa81090296139413a801300630ee4172400d801a0fa4006836510de096c0328077070a00141c085e1041e1cbc373803102f20a4c056806f10ca37446d786f11ba900c600683e500a20012006c0a1060e0014866919b17e6011c02c805d00e603bc1f38031012600dc0cb8199015a07ec58d8b6f042e034c2bd858104a6273c22c84d3033a1b0c06782e7127a07540b585890c7a0032069c0ad1636085c5b780a903062764550400d8ace15ec2c0800d029a094c0f680fc812700c40398005219a01640238b6b16be1aa401b819902bd00de1828004806301cc1f38005219a017402c804d008e2fcc8cd80a10086181c36086b50dba30c422183050a7e0dbc881817903f610a407483470242060c0ad872d0e66159c2bd8581075a3e5c3af8153057e148420b8585012600b4018813f10de30dc01b4093812602fc44c842b05ea020c144822081270ac4156811b012625ec0b287a7130102fe80288070e121f3c328407397e6466c00290cd014200040088073017e02b4054838d13ae088c173893d021a184205fd0e5000901ce1f58001008e010c2c5826704c609bc1d7839b212900461f5800100ba016402182a9055608ac20b834b145e0eac1cd80bf0022054c16381a909c9001600283e9000a0e04002806b01fe1cbc373800504b6178403b80a101e201cc1f280d305ce24f430881d5016a025407382e309f20b5a069c00506ca21bc039837b01fe1cb47cb838505022d7c4058c14818f04946b3843b10c501ce07880a101fe1ccc3af8735000a0d94437838504b601dc075860706f60f6c1038543018e10540698f5b1c2a01cc6ea91590562013c59b40c784720ebc4ac40739eae050470a400580e60014063802701c1031e0398005008a466c5f980e101171b0483a811900ad01f634b806700c60d642959013012e1ac435c82710026022c03e409383da020a046c13102fd01ce0028a6b01de024c13f82770b7601cc394801f124a23fc010c40707ce018c2c98021014e27740d380128043018c03381fd07ce03bc12581831146023424a84cb0992058c0bb84b90f2a036200fc1fd04fe1b74227801f0bca0cac0948b9d026600841d840738202001453583e7012603bc3038883239e031c43780d300e5031e06383c504720372063c00514d6024c13f827707ce2fcc06380251106473c8cd86dd05fe17942dd81830af607c40f485330b0a31c42b380051106028407780df024601e40c589b48247181c00d80ff0e661d7c140825d055a002c4d790a6804b1324266802504be123a06ec00514d60f9c441919b012602845f980ff0e5a3e5c7d3824b00820ebc4b086c1009a04cc159802509a20d1c0ad8c71003600b406e800b0ca2044c04187d9051224aa049c005048a08dc049812301c104e60fe84c90756078c0ac41238dba113c5178c750c660eac4ac81e88127024c080c00501c331c4001802c812700141f380a123360bac16c80ef00ae09c419f8093001621bc58c802d018b1b1c06240d382721fb2062c65110c62b82049c00511060cfc63880a101de00b403cc00b01c2194408986c710c5015e02b827a80e72af40ba405790921b741a48388807f112c25b83e1239d0046000817b079a105c1cd8206800b00148a58010804728c450383711459004600280a100ae0ea4003802700c604f41df83bb14c600ec02283eb0002048c13d827f08d20b6417581890f7a08941858079030203141674007808a0fac8cd8bf30046099c35c82a9127a184417383df026900160038005002201cc0538013012e00fa039c3eb0002092c0628903007e018c0a29059214a2142008c005000e00441388061a02600fe63880cd00590016003806300ce00440508001145e01842b6809304ee01cc069832b1fe6001404883c3075e05cc113830b007e253c50387a114590016000824b000a270c08083cc81a715b41f582a900ce0004225862907a2189c20385c3096e194c10683dd07c209a41249081094e0c2c125803f0122253c50385491459024e00885dd07d60aa40008a2f000e019c16c8243046e0bdc138805f1fe6034a02fc3eb089618a41e8805f082e05f405f840301ed017e1f583e102f6065425b4007802203fc39a83eb23362fcc02f809304ee16ec22e814700820ebc011826703920334003414793ae31c41cb89148127017c00880ff0e5a3e5c17b82f904e211740838c71005a024c462822d20a6033c83286108127299c7548f4f03563b5202fc3eb0552017c0498041075e008a049c27707d60aa40308001145e092c111806d04ba0b240e7807b082e16440a3817b025a05a424184bf0fa23adc049865080db2fcc8cd89d9046a42940bf8b5f045601b202fc3eb0022466c154805f1fe6000416c8243046e034e46c82070366105a02fc001145e18a41e8862708aa06142c8820704aa07ac297813304860bdc43a83cc802300042f083eb04f609fc8b184911ab20bac17c801100be0314195904b0026025c06980cd069d031663881370059017e031806705b222442b69165020208940db40118922458c13d80a100be00440628117052e04d4005405f9ab209fc17c800107d61394154889111b206d4000851f03d20b641f584171a32))) (q (q (ReplayFast.packedGroup 6 0x1a9c7bf8167042e082c8e7816b019a0774092401380060554009401f823603ec331813e802f2b94431898c8027000c13a817104de00ac809807f162d000e015800304fe09dc00985e3003e0004010844b0c52189c203801700ce018c0a781570a56015401d4017889609dc09e8017007e12142e183928043000c009827f0bc609dc0f2832b1fe6019c0318053135e024c7b84013800609fc13b85bb014204f401580270026196c077829f0bce032c010842902ae008c22989f5091e09b466b80c30382164415a81bf00be150c1e780010bc2021c1f088d9029615cc11c87f7082a05dc7ce804f01d10086000802b00a62b5c4aa800b15a202d404a82d7124e186c052401380c6019c001827f04ee16ec015801300e6053c0ab802100460154035803b84ee123c890803a80ab024c153824a8077123c516894f015e281a011c157029e09dc2dd817501220fac0118369019e2f941f084b701721762011c12504ee16ec039813d00aa1be40664021800609fc13b85bb002601cc013802b156e1ca40108208802f05d4048805506d2033a009c027000609dc050802b03ca014c038801303ba1d3400b401383ca018c033816b067601dc0118269014e004a011c03b004501de000802b049604140498483145a253c3b38a06802f0004050802b16320334593801501ba005c24583c313d901c6001827f120609dc2dd81fd02c642a42ec822f1efe1c5c1e0839480a7014c092405f8286002a013c00304a209fa00bc0a100560d3c098818701b9000e01582d9046e090c17b82f90006005c138802700ce01c403b80670bba17941f582a900bd01de0158245046e090c00182d9004e019c038807702d6068c082407780560b6417b82f90006090c11b806700e200240d84071827231d200bc4e50852113c03d9051159e06c2001c2f905ee090c122813d0056000c03b806700c6005c13891372026178403888eb012e2c1c5f880f7096e05bc43a80cd011d025e09b815e811f0d3c08b802d029a0fca038c27100e1005e03b8003005627d4122827b00ee10a400182eb048608dc0508307027a00ac8b28017026e10540b98145069e046c07d8119002a04c408f81910619005e066801680ef000c1758243046e091409e807704e2404c038807f819a01f60a28473005901de033813d005605cc0b88077082a147c03e8097086a09641d1801280fb09ec8b280cd023e0d3c18680fa80ef005c066806b812e416424280130d7204ba001c2f905d6090c11b8245027a00ac394806b000609c48a588eb20262b64038806f819a057a001c13d04f61ef4001807d019a13241a7811b002a04c408f814d1409000e001801680d707f43948243046e04f40158903065605b409481592152023c035806f04e201c4372816a80e303341a78117126a00b2037c02b02e231cc27a8b1715b203341b3406b80560ce4276851d18e501a601d800b163200242a5904520121de43b8877315961c743b1881101c5019613a84e480a7031c0d68175012202cc07f402b84b6014c1c28b9d09ca01fc0358065005601a40858293054a092c119894b040d01a61f480b6805701a403280a104b6014c03b807f00d600ac0468651015a002c5318c2509061d9c03d402b84b6014c1c28ff300fe09dc0158077024e0d94037402b80d201945c2802a80df09dc3de89af018e06b40a0805480a70e14029806f014601dc050825b00d601fc438809700e101be1f4825b00fe014c03b80a100d605e41b2837b070201c450785e1012e21c4037880b021202ec090405384b6014a002c005013d05de00288c0809300140244171800a05c20b9c00513c105ae00288a682cb0014341415f800a22aa0a6c0051079052e0028c1e829300147154147800a38920a2c0051ca104fe0028e4e826300146d04125800a390a091c0051bd904860028e6a823f0014725411b800a394a08cc0051c4d045e0028e2e821b00147164109800a369a080c0051c4103fe0028e2281fb001474240fb800a3952076c0051ce503ae0028e8281d300146f540e5800a39ea067c0051cb1031e0028e5c812300141614071815a0ae4111809107d203c2029c06900d6014c03880770142033c07780b783fe0f94072409185ce13dc49e40538702178403b80a100d601fc05b8277018e024411c80e901de11bc0668117052e002c0d0805281d301dc0678265014e21c2067c01b127a26b40678f8b1f221f5c1f4907b0c21031e13b807701420ae45c280c701de1ef40668117052e002c0d08134818f001413b838100ca0e14050836507ca0fa445181ff01da123c4388b5f00de031c72e8e6b1bda369c0c380ba818f062406340e7800a05c463e8a3081c3063c13f40df810a033203fc23704860e1403b806b00fe010c13a84e5015201c4066407f846e090c05482f905b20fa403f8385173a02dc1bd841701b2081c1cf81b680ff00141f480b704e201ac11b824305f20e1403b836500fe17840668b5f053a16d4405811f1d023a0c7128da71c5a39ac55382030a52151c0d2407f80ee147403f80cc806700ec51c8ac3160a260c54a80b50065015600281750336015206ec00b12a6029451940c1963203044a987231465007600e80a081b32564103407987ce01e2049c26903a50226005814900f501ce00080ef11fd018604481cf13b10146066838c801b) (ReplayFast.packedGroup 6 0x245c63780b10eaa25ec3b8880e801f00140038001000600ac007825f02390046002802b000e002c00080ef16321b1c0508589060e000c1218237048a0bdc00d801101f209d413788d7002600540ce80390262046408d80fb022e01d41f7865d0b5204ac7e988330d2a182c07a401380ca28ea008c245046e090c0028007082a004400a819d069e046408d88bb0f121c043bf8fa70f0604c400980d10c2600d2008c01f0021003617b82eb0019007e121841505b20014015800101de001c58c80a10006181c12f8013018a002a008c0070006003e0158a3a801b00ac00080ef000e2c6413d825715c22b241fd8a40800b00ac00080ef000e2c640018005001a011c157800f161200b40a2801d0a1200ba007c02b000203bc0038b19048a09d4137801f05360332006c0050056000c00080ef000e2c6400684c9001e091c008801d824a04fc334811a8023001c001802b1611003e01588e5019a00b40a2812502620d3c284800e801b00140158003000e000412182f701de13241f388e5019a053406040058056000c5f9919b000e002c00080a10c0e1b74441800d0102011c06482af060a30c40bf8b1b07ce060c88b801d0ace08ec2bd858102a609cc1038049000a14840088145007200a2008c00b0b1202fc1418a8e801b181c0158003000e00844b0805d001a00b40a288cd09c1003600880030056466c5f9802100821b040998001000e028407784c9001a027455e40218002001c050802b01de2c642648a6313162b841c18a4080230004001802b2336181c00380a105b2090c175805b00ae004c3138271053a003600580ef018a2c62003c00700220f1c0158001001a09044a3807d0032289c01083bf094202a4473891a804303bc07380cc803303bc070401180560004003800d0482000c1218237048a0bac17b8011009609bc5f980df00f9004612080ef23360ddc624807d009a03345af858b04ae09c40b8817303260594562809901d6048c086841901da14b407e80e5075205241028075063620ea006c0030002001c004c00900560ca40b0802c8013251c022802b17e6466c04586c1022a0abc04080d2800f001c000802b00fa05ac00480cd07ce0d6a004c6dd09ad001e0038003005600248cf816102bd0026004802b0006466c13f800d005a057c0a28125069e0174427850912c2047c09880db030e040a006c02b0006001c0b040098056000c5f980070012010c137919f010a01ba004c02b000609142f08243046e001c050841508b22d7c066802d0262046408d854700ea026c5b9812b070621a2003c001110600ac004802b00062fcc8cd800111061b740508011001a159c0038043055e0c14360857b0b020f9c0fd81f902a607a427e81d10b0a044c05f800a800f004400680070006000444180a11856006c00c856707ce044c328800b0daa3e2c41a912480330b4c00d856701de0f9c08989af0c76002a008c0030056466c61880030056258402c8bf300821b04000888323361344261815b0992001c36e80a104fe04cc13b8627013a0b3400d832f0ca20f9c2c2808302261cf417a828913950036003802b00062fcc8cd80010dba092c0068011055e034c18240118006000436e802b23362fcc003824b001a28bc441827f0266026413b86270bba0b2c19781c1004a060a006c5fb05a605fc5b5855d210204ea003c02b0002220c0038009971e057a003c0030056466c000801905d6015c1388627053a000c00082d911060284077807880030024000802b00060284006805105022d7c1fa89f1028e0fac0038107079e173c076400d8012000401940098006008c000c02b000600445f980a1000200240218047219a1b0402e911d057a00fc0964009800200ac00180111fe60034093919b0142014c0138133001208e486e8abc8013002c093860700b6004c4978009035e120c3b3894512f60a8c4b140099632002c00487670041009e093802b05a602340ee40018056000c00884e522962ffc5ce800d17e6466c00080a100fa05ac02e8961219a092c13b802700c20fac2c88169007d009e169806d06b50046006802b00062fcc8cd80270022472a013c02b0062466c13b827f0266063415483ea801b00ac001800101420b64121823705f200340c48027006e002c58c80170b1205c42e4827504e200ec066811b005a04c408c8145033a0d3c7e9823f0c1a03ca01dc02b05022d7c54989f101da051c11e85ce806f009c00680338056000c050807d000e041c0b540078752001a013c027001b0be417b82eb046e090c16c802b00060284303803709ca0194138914b00b60cfc019803b0012004c006892f0c620572019c4e50b92000403e816b020a120c1f583ab006603641ab8168807701a45704037805602042148003011200dc21482f905ee0bac12182d900020284001802b08aa00ec2e491370066120c055830a806703c401988991f163e443eb84c114222c02019ca2b0b12067c019876713122544356896e807f002c03d81350ca100ee17c82f705d60b6400180a104f6455c12b86c3033e278c03d8ac1146e035457e4037805600c62fd8184804f000c011c02b08b9004e01680d1094a0402001c013000600ac0de80368043254c170897a8027004c0018111021e00ac0aa806308ca011c0a88031000203bc87e857b0b0223bc1f383c10e2e)) (q (ReplayFast.packedGroup 3 0x2dbc566400380560284000800500120904003800b01de2c6436382d90006289c0b88016800700ac00280090482000c006827106522fcc02280df00590026002800100060022002c0a10056001c0058589000203bc58c8003000a00440098015001e04940ce801b01f606744e78047219a02f402c853f0a32007200dc00b0cca2c5c570861303de166200ac013000a0004001802b109a0c12009c011000a003c00a819d069e049401e827f028a0e3c3c4871301ae1e04373850904ee095c0038001000600ac8cd81010a52444c009817923fe205406d8bbb023d004e015800101de001c58c80a10006006c0ee89b30e9a) (ReplayFast.packedGroup 0 0xac00080ef000e2c6400280090482000c1e38019144e05c457282b705ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26260 : (runProg 6 (evenMask 217) (s26260,get4 s26260 0) p26260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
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
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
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
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h68 h82 h84 h86 h88 h90 h102 h104 h106
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u104 (R u88 (R u68 Z398 68) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3828,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5039 u42 42) u106 106) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2125,(R Z6182 u82 82),Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R Z7114 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4108,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,(R (R (R Z5493 u42 42) u87 87) u106 106),Z1341,Z1341⟩,⟨Z2347,Z6335,Z2347,Z2347⟩,⟨Z3217,(R (R Z7284 u82 82) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4654 u42 42) u106 106),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5747 u96 96) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6558 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R Z7652 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z682,(R (R Z4853 u72 72) u96 96),Z682,Z682⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z6034 u82 82),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6700,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u20 20),Z5117,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2237,(R Z6214 u82 82),Z2237,Z2237⟩,⟨Z3095,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3095,Z3095⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4184,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5615,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u102 Z2389 102),(R Z6440 u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3242 63),(R Z7343 u83 83),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4686,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5779,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R Z6591 u116 116),Z2594,Z2594⟩,⟨Z3460,(R (R Z7682 u92 92) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z714,(R Z4892 u72 72),Z714,Z714⟩,⟨(R u102 Z1906 102),Z6086,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6905 u82 82) u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3668⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3954,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1112 86),(R (R Z5150 u42 42) u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2264 u42 42),(R Z6236 u83 83),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u63 Z3137 63),(R Z7226 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4454,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1465,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1465,Z1465⟩,⟨(R Z2476 u40 40),(R (R Z6484 u92 92) u116 116),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3263 127),Z7488,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z581,(R Z4741 u72 72),Z581,Z581⟩,⟨Z1774,(R (R Z5839 u42 42) u106 106),Z1774,Z1774⟩,⟨(R Z2671 u20 20),Z6623,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3517,Z7719,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4959 u42 42) u87 87) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6120,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6976 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4046 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1260 u26 26),Z5189,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2300,(R Z6274 u83 83),Z2300,Z2300⟩,⟨Z3190,(R (R Z7245 u82 82) u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u1 Z424 1),(R Z4534 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1516,(R (R (R Z5710 u42 42) u96 96) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2520 49),Z6526,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3317,Z7632,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4827 u72 72) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1815,Z5858,Z1815,Z1815⟩,⟨(R u113 Z2744 113),Z6676,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3586,Z7771,Z3586,Z3586⟩⟩,⟨⟨(R u79 Z757 79),(R Z5004 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2010 104),Z6154,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3002,Z7036,Z3002,Z3002⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3832,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5045,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2134 u106 106),(R Z6191 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3073,Z7120,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z237 65),Z4116,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1349,(R Z5595 u120 120),Z1349,Z1349⟩,⟨Z2358,(R Z6402 u92 92),Z2358,Z2358⟩,⟨Z3222,(R (R Z7290 u82 82) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4660 u42 42) u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5751 u96 96) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),Z6563,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,(R Z7662 u92 92),Z3397,Z3397⟩⟩,⟨⟨Z689,(R (R Z4858 u72 72) u96 96),Z689,Z689⟩,⟨Z1885,Z6042,Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R Z6706 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1044 u22 22),Z5130,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2242,(R Z6219 u82 82),Z2242,Z2242⟩,⟨Z3109,(R Z7192 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4342 u42 42) u87 87) u106 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1413,(R (R Z5632 u42 42) u106 106),Z1413,Z1413⟩,⟨Z2401,(R Z6453 u92 92),Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R Z7357 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4710 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1712,(R (R Z5817 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2598 49),Z6596,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R Z7687 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z719,(R (R Z4901 u72 72) u120 120),Z719,Z719⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6091 u116 116),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2921 49),(R Z6913 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3998 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1122 86),(R (R Z5165 u42 42) u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2277,(R (R Z6248 u83 83) u92 92),Z2277,Z2277⟩,⟨(R u127 Z3152 127),(R (R Z7230 u82 82) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4470 u96 96),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1490,(R (R Z5665 u42 42) u106 106),Z1490,Z1490⟩,⟨(R u104 Z2491 104),(R Z6492 u92 92),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3267 63),(R (R Z7575 u92 92) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z590 u4 4),(R Z4747 u72 72),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1786,(R (R Z5843 u42 42) u106 106),Z1786,Z1786⟩,⟨(R u49 Z2712 49),Z6628,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3543,(R Z7727 u116 116),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z744 79),Z4983,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1968 102),Z6131,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2965,(R Z6980 u92 92),Z2965,Z2965⟩,Z3746⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4072,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R u90 Z1267 90),(R (R (R Z5436 u42 42) u87 87) u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2313,(R (R Z6282 u83 83) u116 116),Z2313,Z2313⟩,⟨Z3197,(R Z7251 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z440 65),(R Z4548 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z5725 u42 42) u96 96) u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),Z6538,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3321,(R Z7638 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z647 79),(R Z4834 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1821,(R Z5872 u120 120),Z1821,Z1821⟩,⟨Z2755,Z6682,Z2755,Z2755⟩,⟨Z3595,(R Z7809 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5009 u96 96) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z6159 u116 116),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R Z3012 u106 106),(R Z7043 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3847,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5051 u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2192,(R Z6198 u82 82),Z2192,Z2192⟩,⟨Z3082,Z7132,Z3082,Z3082⟩⟩,⟨⟨Z247,Z4142,Z247,Z247⟩,⟨Z1356,(R Z5600 u96 96),Z1356,Z1356⟩,⟨(R Z2372 u38 38),Z6412,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3227,(R (R Z7332 u83 83) u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u90 Z499 90),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1629,(R (R Z5768 u42 42) u106 106),Z1629,Z1629⟩,⟨(R u49 Z2548 49),Z6568,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3418,(R Z7666 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z694,(R (R (R Z4876 u42 42) u72 72) u106 106),Z694,Z694⟩,⟨(R Z1893 u38 38),Z6063,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6884 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1058 86),Z5136,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2250,(R (R Z6224 u82 82) u116 116),Z2250,Z2250⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7216 u82 82),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4356 u87 87),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5637 u42 42) u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6459 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7397 u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4720,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1736 u42 42),(R (R Z5821 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2634 113),Z6611,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,Z7693,Z3491,Z3491⟩⟩,⟨⟨Z723,(R Z4910 u96 96),Z723,Z723⟩,⟨(R u102 Z1955 102),Z6098,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2930 49),(R Z6959 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4022 u42 42) u72 72) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1151 u24 24),(R (R Z5172 u42 42) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2288,(R Z6256 u83 83),Z2288,Z2288⟩,⟨(R u127 Z3163 127),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R Z4502 u120 120),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1495,Z5686,Z1495,Z1495⟩,⟨(R u104 Z2498 104),Z6502,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3271 63),Z7588,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u68 Z602 68),(R (R Z4757 u72 72) u96 96),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1796,(R (R (R Z5847 u42 42) u106 106) u120 120),Z1796,Z1796⟩,⟨Z2724,Z6660,Z2724,Z2724⟩,⟨Z3560,Z7743,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z748 79),(R Z4988 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1989,Z6138,Z1989,Z1989⟩,⟨(R Z2987 u26 26),Z6996,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4082,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1321 90),(R (R Z5462 u87 87) u96 96),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2328,(R Z6290 u83 83),Z2328,Z2328⟩,⟨Z3208,(R Z7256 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z449 65),Z4582,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1534 86),(R Z5731 u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2529 113),Z6547,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,(R Z7643 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z658 79),(R Z4839 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1843 u4 4) u40 40),(R Z5891 u83 83),(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6688,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3614,Z7845,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z765 15),Z5015,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2096,Z6164,Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R Z7052 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5092 u87 87),Z935,Z935⟩,⟨Z2217,(R Z6203 u82 82),Z2217,Z2217⟩,⟨Z3089,Z7151,Z3089,Z3089⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4164 u42 42) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1383,(R Z5606 u96 96),Z1383,Z1383⟩,⟨Z2378,Z6430,Z2378,Z2378⟩,⟨(R u63 Z3234 63),(R (R Z7337 u83 83) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4672 u42 42) u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5773 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),Z6580,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R Z7678 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z704,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z704,Z704⟩,⟨(R u102 Z1899 102),Z6071,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2881 u24 24),Z6896,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5144 u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2260,(R Z6230 u82 82),Z2260,Z2260⟩,⟨(R u63 Z3125 63),(R Z7221 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4426 u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1455,(R Z5650 u120 120),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6476 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z7431 u92 92) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4732,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1762 u106 106),Z5828,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2664,(R Z6618 u116 116),Z2664,Z2664⟩,⟨Z3498,(R Z7702 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z732 15),Z4919,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1960 102),(R Z6104 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2946 113),(R Z6971 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4032 u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1247,(R (R Z5176 u42 42) u106 106),Z1247,Z1247⟩,⟨(R Z2292 u106 106),(R Z6263 u83 83),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3175,(R Z7239 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4526 u42 42) u96 96) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1500,(R (R Z5692 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u49 Z2511 49),Z6514,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),Z7599,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4765 u72 72) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1809,(R (R (R Z5851 u42 42) u106 106) u120 120),Z1809,Z1809⟩,⟨(R u113 Z2733 113),Z6670,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,Z7762,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z752 79),Z4997,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2004 104),Z6148,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7027,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4098,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R (R Z5489 u42 42) u87 87) u106 106),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2342,Z6312,Z2342,Z2342⟩,⟨Z3212,(R Z7267 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z459,(R Z4640 u120 120),Z459,Z459⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2534 113),Z6552,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3342,(R Z7648 u92 92),Z3342,Z3342⟩⟩,⟨⟨Z671,(R Z4848 u72 72),Z671,Z671⟩,⟨(R u104 Z1849 104),(R Z5942 u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u86 Z2788 86),Z6695,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3618,Z7851,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z785 79),Z5034,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2108 u42 42),(R (R Z6172 u82 82) u83 83),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3050 127),Z7098,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5040 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2130 u106 106),(R Z6184 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),(R (R Z7115 u92 92) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4110 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,(R Z5587 u96 96),Z1343,Z1343⟩,⟨Z2348,(R Z6338 u116 116),Z2348,Z2348⟩,⟨Z3218,(R Z7285 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4656 u42 42) u106 106),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5748 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,(R Z6559 u116 116),Z2541,Z2541⟩,⟨Z3392,(R Z7655 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z685,(R (R Z4855 u72 72) u96 96),Z685,Z685⟩,⟨(R u68 Z1859 68),(R Z6035 u82 82),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6702 u116 116),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5120 u42 42) u106 106),Z1023,Z1023⟩,⟨Z2238,(R Z6215 u82 82),Z2238,Z2238⟩,⟨Z3096,(R (R Z7177 u82 82) u83 83),Z3096,Z3096⟩⟩,⟨⟨(R u86 Z281 86),Z4186,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1400,(R (R Z5625 u42 42) u106 106),Z1400,Z1400⟩,⟨Z2390,Z6444,Z2390,Z2390⟩,⟨(R u63 Z3244 63),(R Z7349 u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4690,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5781,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6592 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3462,(R Z7683 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z715,(R Z4894 u72 72),Z715,Z715⟩,⟨(R u102 Z1907 102),Z6087,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2912,(R Z6907 u82 82),Z2912,Z2912⟩,Z3670⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3974 u72 72),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5153,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2274,(R Z6242 u83 83),Z2274,Z2274⟩,⟨(R u63 Z3139 63),(R (R Z7227 u82 82) u92 92),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4462,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1470,(R Z5659 u96 96),Z1470,Z1470⟩,⟨Z2477,(R Z6486 u92 92),Z2477,Z2477⟩,⟨Z3264,(R Z7568 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R Z586 u4 4),(R Z4743 u72 72),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1782,(R (R (R Z5840 u42 42) u106 106) u120 120),Z1782,Z1782⟩,⟨Z2700,Z6624,Z2700,Z2700⟩,⟨Z3521,Z7723,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z741 15),(R Z4964 u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6126,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6977 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R Z4048 u72 72),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨(R u90 Z1262 90),(R Z5191 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2301,(R Z6276 u83 83),Z2301,Z2301⟩,⟨Z3194,(R Z7246 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z426 1),(R Z4538 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5713 u96 96),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2521 49),Z6534,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3318,(R Z7633 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),(R Z4828 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1817,(R Z5863 u120 120),Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z6678 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3589,Z7787,Z3589,Z3589⟩⟩,⟨⟨Z758,(R (R (R Z5005 u42 42) u96 96) u106 106),Z758,Z758⟩,⟨Z2029,Z6155,Z2029,Z2029⟩,⟨(R u90 Z3004 90),(R Z7040 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3842,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5047,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2135,(R Z6194 u82 82),Z2135,Z2135⟩,⟨Z3074,Z7123,Z3074,Z3074⟩⟩,⟨⟨(R u65 Z238 65),Z4118,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1350,Z5596,Z1350,Z1350⟩,⟨Z2364,(R Z6403 u92 92),Z2364,Z2364⟩,⟨Z3224,(R (R Z7291 u82 82) u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u90 Z491 90),(R (R (R Z4661 u42 42) u106 106) u120 120),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5752 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),Z6564,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3399,(R Z7663 u92 92),Z3399,Z3399⟩⟩,⟨⟨Z690,(R (R (R Z4861 u42 42) u72 72) u106 106),Z690,Z690⟩,⟨Z1886,Z6050,Z1886,Z1886⟩,⟨(R u63 Z2820 63),(R Z6708 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u22 22),(R (R Z5131 u42 42) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2247,(R Z6220 u82 82),Z2247,Z2247⟩,⟨(R Z3118 u116 116),(R Z7194 u82 82),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4344 u42 42) u87 87) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5634 u42 42) u106 106),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6454 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7365 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4712 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5818 u42 42) u106 106),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2609 49),Z6607,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3467,Z7688,Z3467,Z3467⟩⟩,⟨⟨Z720,(R Z4903 u72 72),Z720,Z720⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6092 u116 116),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2926 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4000 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5166,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2278,(R Z6250 u83 83),Z2278,Z2278⟩,⟨(R u127 Z3153 127),(R (R Z7232 u82 82) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R (R Z4486 u42 42) u106 106),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1491,Z5668,Z1491,Z1491⟩,⟨(R u104 Z2494 104),Z6494,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3268 63),(R Z7576 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4748 u72 72) u120 120),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1788,(R (R (R Z5844 u42 42) u106 106) u120 120),Z1788,Z1788⟩,⟨(R u49 Z2717 49),Z6654,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3553,(R Z7731 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4984 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1969 102),Z6132,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2966,(R Z6981 u92 92),Z2966,Z2966⟩,Z3747⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4074,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨(R u90 Z1268 90),(R Z5441 u87 87),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2318,(R (R Z6283 u83 83) u116 116),Z2318,Z2318⟩,⟨Z3199,(R Z7252 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z441 65),(R Z4550 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5727 u96 96),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2526 113),Z6539,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3322,(R (R Z7640 u92 92) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4835 u72 72) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1826,Z5882,Z1826,Z1826⟩,⟨Z2764,Z6683,Z2764,Z2764⟩,⟨Z3596,Z7817,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z762 15),(R Z5010 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z6160 u116 116),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨Z3018,(R Z7045 u82 82),Z3018,Z3018⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3848,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5052,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2210,(R Z6199 u82 82),Z2210,Z2210⟩,⟨Z3085,Z7133,Z3085,Z3085⟩⟩,⟨⟨Z249,(R Z4146 u96 96),Z249,Z249⟩,⟨Z1357,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1357,Z1357⟩,⟨(R (R Z2373 u38 38) u42 42),Z6414,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3228,(R (R Z7333 u83 83) u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4665 u42 42) u106 106),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1630 u24 24),(R (R Z5770 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2549 49),Z6570,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,(R Z7673 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z695,(R Z4879 u72 72),Z695,Z695⟩,⟨(R Z1894 u38 38),Z6064,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6889 u92 92),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1059 86),(R Z5138 u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2251,(R Z6226 u82 82),Z2251,Z2251⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7217 u82 82),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4364 u87 87),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1447,Z5643,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6462 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z7422,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4722 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5822 u42 42) u106 106),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6612,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3493,(R Z7694 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z728 15),Z4911,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1957 102),Z6099,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2932 49),Z6961,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4024 u42 42) u72 72) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1153 u24 24),(R (R Z5173 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2289 u106 106),(R Z6258 u83 83),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3164 127),(R (R Z7236 u82 82) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z406,Z4506,Z406,Z406⟩,⟨Z1496,(R (R Z5689 u42 42) u106 106),Z1496,Z1496⟩,⟨Z2503,Z6503,Z2503,Z2503⟩,⟨(R u63 Z3272 63),Z7591,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z604,(R Z4758 u72 72),Z604,Z604⟩,⟨Z1799,(R (R Z5848 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2727 113),(R Z6664 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3561,Z7754,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z749 79),Z4989,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1990,Z6139,Z1990,Z1990⟩,⟨(R (R Z2988 u26 26) u42 42),Z6997,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4092,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1324 90),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2331,(R Z6292 u83 83),Z2331,Z2331⟩,⟨Z3209,(R Z7260 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4624 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1535 86),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2530 113),Z6548,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R Z7644 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4842 u42 42) u72 72) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z1845 104),Z5915,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6690 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3615,(R Z7846 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z766 15),Z5017,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2104 u42 42),Z6168,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3037 63),(R (R Z7056 u83 83) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R (R (R Z5095 u42 42) u87 87) u106 106),Z936,Z936⟩,⟨Z2229,(R Z6204 u82 82),Z2229,Z2229⟩,⟨Z3091,Z7163,Z3091,Z3091⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4166,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5607 u96 96),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u102 Z2382 102),Z6434,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3235 63),(R (R Z7338 u83 83) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4674,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5774,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),Z6583,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3455,(R (R Z7679 u92 92) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z708,(R (R (R Z4887 u42 42) u72 72) u106 106),Z708,Z708⟩,⟨(R u102 Z1900 102),Z6079,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6897,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5145 u96 96) u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2261,(R Z6231 u82 82),Z2261,Z2261⟩,⟨(R u63 Z3127 63),(R Z7222 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4428 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1456,Z5652,Z1456,Z1456⟩,⟨Z2454,(R Z6477 u92 92),Z2454,Z2454⟩,⟨(R u127 Z3258 127),(R Z7432 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z562,(R Z4733 u72 72),Z562,Z562⟩,⟨Z1765,(R Z5829 u120 120),Z1765,Z1765⟩,⟨Z2668,(R Z6619 u116 116),Z2668,Z2668⟩,⟨Z3500,Z7707,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z734 15),Z4920,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6106 u83 83),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2947 113),(R Z6972 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4034 u72 72),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1256 u26 26),(R (R Z5177 u42 42) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2293,(R Z6264 u83 83),Z2293,Z2293⟩,⟨Z3177,(R Z7242 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4527 u42 42) u96 96) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1503,Z5704,Z1503,Z1503⟩,⟨(R u49 Z2514 49),Z6518,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),Z7604,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z618,(R Z4766 u72 72),Z618,Z618⟩,⟨Z1812,(R (R Z5852 u42 42) u106 106),Z1812,Z1812⟩,⟨(R u113 Z2738 113),Z6672,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3581,(R Z7766 u116 116),Z3581,Z3581⟩⟩,⟨⟨(R u79 Z753 79),Z5000,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2006 104),Z6150,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2992,(R Z7028 u116 116),Z2992,Z2992⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4100,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R (R Z5490 u42 42) u87 87) u106 106),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2343,Z6314,Z2343,Z2343⟩,⟨Z3214,(R Z7278 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z480 u26 26),Z4644,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1545 90),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2536 113),Z6554,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,(R (R Z7649 u92 92) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z676,(R (R Z4849 u72 72) u96 96),Z676,Z676⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6030,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6696,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3619,(R Z7852 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5036 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2109,(R Z6174 u82 82),Z2109,Z2109⟩,⟨(R u127 Z3051 127),(R Z7108 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5041 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2131 u106 106),(R (R Z6186 u82 82) u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),(R Z7116 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4112 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,Z5588,Z1344,Z1344⟩,⟨Z2351,(R Z6340 u116 116),Z2351,Z2351⟩,⟨Z3220,(R Z7286 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4657 u42 42) u106 106),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5749 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6560 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3393,(R (R Z7657 u92 92) u116 116),Z3393,Z3393⟩⟩,⟨⟨Z686,(R (R (R Z4856 u72 72) u96 96) u120 120),Z686,Z686⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z6038 u83 83),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2806,(R Z6703 u116 116),Z2806,Z2806⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1037,Z5125,Z1037,Z1037⟩,⟨Z2240,(R Z6216 u82 82),Z2240,Z2240⟩,⟨Z3097,(R (R Z7183 u82 82) u83 83),Z3097,Z3097⟩⟩,⟨⟨(R u102 Z282 102),(R Z4320 u87 87),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1401,Z5628,Z1401,Z1401⟩,⟨(R u102 Z2394 102),(R Z6450 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3247 63),(R Z7353 u83 83),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4696,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5784,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),Z6594,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3463,(R Z7684 u92 92),Z3463,Z3463⟩⟩,⟨⟨Z716,(R Z4899 u72 72),Z716,Z716⟩,⟨Z1911,Z6088,Z1911,Z1911⟩,⟨(R u49 Z2914 49),(R Z6908 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3978 u72 72),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5155,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2275,(R Z6244 u83 83),Z2275,Z2275⟩,⟨(R u63 Z3140 63),(R (R Z7228 u82 82) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4464,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1471,(R (R Z5660 u96 96) u120 120),Z1471,Z1471⟩,⟨(R Z2478 u40 40),(R Z6488 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3265 63),(R Z7569 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z587 u4 4),(R (R (R Z4744 u42 42) u72 72) u106 106),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1783,(R (R Z5841 u42 42) u106 106),Z1783,Z1783⟩,⟨(R u49 Z2706 49),Z6626,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R Z7724 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z742 79),Z4979,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6128,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2958 113),(R Z6978 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3742⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4052,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u90 Z1264 90),Z5192,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2303,(R Z6278 u83 83),Z2303,Z2303⟩,⟨Z3195,(R Z7248 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4542 u96 96) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5715 u96 96),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2522 49),Z6535,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3319,(R Z7635 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z645 79),(R Z4830 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1818,Z5864,Z1818,Z1818⟩,⟨Z2750,(R Z6679 u116 116),Z2750,Z2750⟩,⟨Z3591,(R Z7788 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z759 15),(R Z5007 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6156,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u90 Z3006 90),(R (R Z7041 u82 82) u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3843,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5049,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2189,(R Z6195 u82 82),Z2189,Z2189⟩,⟨Z3079,Z7124,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z239 65),Z4120,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1351,Z5597,Z1351,Z1351⟩,⟨(R (R Z2369 u38 38) u42 42),Z6410,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3225,(R Z7292 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z496,(R (R (R Z4662 u42 42) u106 106) u120 120),Z496,Z496⟩,⟨Z1619,(R (R Z5761 u42 42) u106 106),Z1619,Z1619⟩,⟨(R u49 Z2546 49),Z6566,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,(R (R Z7664 u92 92) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z691,(R Z4866 u72 72),Z691,Z691⟩,⟨Z1891,(R Z6054 u92 92),Z1891,Z1891⟩,⟨(R u63 Z2826 63),Z6711,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1048 u22 22),Z5134,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2248,(R (R Z6222 u82 82) u116 116),Z2248,Z2248⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7197 u82 82),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4348 u87 87),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R (R Z5635 u42 42) u106 106) u120 120),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6455 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z7389 u83 83) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4714,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5819 u42 42) u106 106),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2610 49),Z6608,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,Z7691,Z3488,Z3488⟩⟩,⟨⟨Z721,Z4908,Z721,Z721⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6094,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2927 49),(R (R Z6920 u83 83) u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3701⟩⟩,⟨⟨⟨Z88,(R Z4002 u72 72),Z88,Z88⟩,⟨Z1141,Z5168,Z1141,Z1141⟩,⟨Z2285,(R Z6254 u83 83),Z2285,Z2285⟩,⟨(R u127 Z3154 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4488 u42 42) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1492,Z5670,Z1492,Z1492⟩,⟨(R u104 Z2495 104),Z6495,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3269 63),Z7578,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z595,(R Z4749 u72 72),Z595,Z595⟩,⟨Z1789,(R (R Z5845 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2718 49),Z6656,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3557,Z7732,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z746 79),Z4985,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1975 102),Z6135,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2976,Z6987,Z2976,Z2976⟩,Z3749⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R Z4078 u96 96),(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1287,(R (R (R Z5447 u42 42) u87 87) u106 106),Z1287,Z1287⟩,⟨Z2326,(R Z6286 u83 83),Z2326,Z2326⟩,⟨Z3200,(R (R Z7254 u82 82) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4564 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1532 90),(R Z5728 u96 96),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2527 113),Z6540,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3323,(R Z7641 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z656 79),(R Z4836 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1832,(R Z5887 u82 82),Z1832,Z1832⟩,⟨(R Z2775 u22 22),Z6684,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3602,Z7842,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z763 15),(R Z5011 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨(R u63 Z3019 63),(R Z7048 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5054 u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2212,(R Z6200 u82 82),Z2212,Z2212⟩,⟨Z3086,(R Z7134 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z258,Z4158,Z258,Z258⟩,⟨Z1364,(R Z5604 u96 96),Z1364,Z1364⟩,⟨(R u102 Z2376 102),Z6418,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3229,(R (R Z7334 u83 83) u92 92),Z3229,Z3229⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4668 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1631 u24 24),(R (R (R Z5771 u42 42) u106 106) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2550 49),Z6571,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,(R Z7674 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z702,(R (R (R Z4883 u42 42) u72 72) u106 106),Z702,Z702⟩,⟨(R Z1896 u38 38),Z6067,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2860,Z6890,Z2860,Z2860⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1075 u87 87),(R Z5140 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2252,(R Z6227 u82 82),Z2252,Z2252⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7218 u82 82),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4368 u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1452,(R Z5647 u120 120),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6464 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7424 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4724 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1750 102),Z5823,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2652,Z6615,Z2652,Z2652⟩,⟨Z3495,Z7695,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4914 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1958 102),(R Z6102 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2940 113),Z6962,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4026 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R (R Z5174 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2290 u106 106),(R Z6260 u83 83),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u127 Z3165 127),(R (R Z7237 u82 82) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4510,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1497,(R (R (R Z5690 u42 42) u106 106) u120 120),Z1497,Z1497⟩,⟨(R u49 Z2509 49),Z6510,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z7592,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u68 Z606 68),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1800,(R (R Z5849 u42 42) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2731 113),Z6667,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3572,Z7759,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z750 79),Z4990,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2001 u40 40),Z6140,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6998 u116 116),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4093 u42 42) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1333 90),(R (R (R Z5481 u42 42) u87 87) u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2338,Z6310,Z2338,Z2338⟩,⟨Z3210,(R (R Z7262 u82 82) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z452 65),Z4628,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1536,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2531 113),Z6550,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R Z7646 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4846 u72 72) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1846,Z5935,Z1846,Z1846⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6692 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3616,Z7848,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z767 15),Z5019,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2105 u42 42),(R (R Z6170 u82 82) u83 83),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3045 127),(R Z7058 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z5115,Z937,Z937⟩,⟨Z2230,(R Z6210 u82 82),Z2230,Z2230⟩,⟨Z3092,Z7169,Z3092,Z3092⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4174,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5610 u42 42) u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u102 Z2383 102),Z6436,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3239 63),(R (R Z7339 u83 83) u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4676,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5775,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z6584,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R Z7680 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z709,(R (R (R Z4888 u42 42) u72 72) u106 106),Z709,Z709⟩,⟨(R u102 Z1901 102),Z6082,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6900,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1110 86),(R Z5146 u96 96),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2262,(R Z6232 u82 82),Z2262,Z2262⟩,⟨(R u63 Z3128 63),(R Z7223 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4444 u42 42) u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1457,(R Z5653 u96 96),Z1457,Z1457⟩,⟨Z2470,(R Z6478 u92 92),Z2470,Z2470⟩,⟨(R u127 Z3259 127),Z7448,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z565,(R Z4738 u72 72),Z565,Z565⟩,⟨Z1770,Z5834,Z1770,Z1770⟩,⟨(R Z2669 u20 20),(R Z6620 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3505,Z7710,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z735 15),(R Z4953 u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6108 u83 83),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6973 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4038 u72 72) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1257 u26 26),(R Z5187 u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2294 u106 106),(R Z6270 u83 83),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3182,(R Z7243 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1504,(R Z5706 u120 120),Z1504,Z1504⟩,⟨(R u49 Z2515 49),(R Z6522 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),Z7611,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4767 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1813,Z5853,Z1813,Z1813⟩,⟨(R u113 Z2739 113),Z6674,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3582,(R Z7767 u116 116),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z754 79),Z5001,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2007 104),Z6151,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u90 Z2995 90),Z7030,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4104,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2344,Z6330,Z2344,Z2344⟩,⟨Z3215,(R Z7279 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4651 u42 42) u106 106),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u86 Z1546 86),(R (R (R Z5737 u42 42) u96 96) u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2537 113),Z6555,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R Z7650 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z677,(R (R Z4851 u72 72) u96 96),Z677,Z677⟩,⟨(R u68 Z1853 68),Z6031,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u102 Z2796 102),Z6698,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3620⟩,⟨⟨(R u79 Z791 79),(R (R Z5037 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2121,(R Z6175 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3056 127),(R Z7110 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3831,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5043,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2133 u106 106),(R Z6190 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,Z7118,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z233 65),Z4114,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1345,(R (R Z5591 u42 42) u106 106),Z1345,Z1345⟩,⟨Z2352,Z6344,Z2352,Z2352⟩,⟨Z3221,(R Z7289 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z486,(R (R Z4659 u42 42) u106 106),Z486,Z486⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5750 u96 96) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z6562,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,(R Z7658 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z688,(R (R Z4857 u72 72) u96 96),Z688,Z688⟩,⟨Z1871,(R Z6040 u83 83),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6704 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,Z5128,Z1038,Z1038⟩,⟨Z2241,(R Z6218 u82 82),Z2241,Z2241⟩,⟨Z3100,(R (R Z7190 u82 82) u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4340 u87 87),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1404,Z5630,Z1404,Z1404⟩,⟨(R Z2397 u106 106),(R Z6451 u92 92),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3248 127),(R Z7354 u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4704,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5785,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6595,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,(R (R Z7685 u92 92) u116 116),Z3464,Z3464⟩⟩,⟨⟨Z718,(R Z4900 u72 72),Z718,Z718⟩,⟨Z1923,(R Z6090 u116 116),Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R Z6912 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3992 u72 72) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5156,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2276,(R (R Z6246 u83 83) u92 92),Z2276,Z2276⟩,⟨(R u127 Z3151 127),(R (R Z7229 u82 82) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4466,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1479,(R Z5661 u96 96),Z1479,Z1479⟩,⟨(R Z2479 u40 40),(R Z6490 u92 92),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3266 63),(R Z7573 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z588,(R Z4745 u72 72),Z588,Z588⟩,⟨Z1785,(R (R Z5842 u42 42) u106 106),Z1785,Z1785⟩,⟨(R u49 Z2707 49),Z6627,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3542,Z7726,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z743 79),Z4981,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1967 102),Z6130,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2961,(R (R Z6979 u92 92) u116 116),Z2961,Z2961⟩,Z3745⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4070,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u90 Z1265 90),(R (R Z5432 u87 87) u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2312,(R Z6280 u83 83),Z2312,Z2312⟩,⟨Z3196,(R Z7249 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z437 65),(R Z4546 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5716 u96 96),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z7637 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1820,(R Z5870 u120 120),Z1820,Z1820⟩,⟨Z2753,(R Z6680 u116 116),Z2753,Z2753⟩,⟨Z3594,Z7796,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z760 15),(R Z5008 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6158 u116 116),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u90 Z3009 90),(R Z7042 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3845,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5050,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2191,(R Z6196 u82 82),Z2191,Z2191⟩,⟨Z3080,Z7126,Z3080,Z3080⟩⟩,⟨⟨Z244,Z4138,Z244,Z244⟩,⟨Z1355,(R Z5598 u96 96),Z1355,Z1355⟩,⟨(R (R Z2370 u38 38) u42 42),Z6411,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3226,(R Z7297 u83 83),Z3226,Z3226⟩⟩,⟨⟨(R u90 Z497 90),(R (R (R Z4663 u42 42) u106 106) u120 120),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1627 u24 24),Z5763,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),Z6567,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,(R Z7665 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z692,(R Z4867 u72 72),Z692,Z692⟩,⟨(R Z1892 u38 38),Z6062,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),Z6712,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1057 86),(R Z5135 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2249,(R (R Z6223 u82 82) u116 116),Z2249,Z2249⟩,⟨(R Z3120 u92 92),(R (R Z7215 u82 82) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z300,(R Z4352 u87 87),Z300,Z300⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5636 u42 42) u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6456 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7391 u83 83),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4716,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1735 u38 38),(R (R (R Z5820 u42 42) u106 106) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2632 113),Z6610,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,Z7692,Z3489,Z3489⟩⟩,⟨⟨Z722,Z4909,Z722,Z722⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6095,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2929 49),(R Z6922 u83 83),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4006 u72 72) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1142,Z5171,Z1142,Z1142⟩,⟨Z2287,(R Z6255 u83 83),Z2287,Z2287⟩,⟨(R u127 Z3162 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4498,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1494,Z5671,Z1494,Z1494⟩,⟨(R u104 Z2497 104),Z6498,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3270 63),Z7587,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u68 Z600 68),(R Z4756 u72 72),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨Z1791,(R (R Z5846 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u49 Z2719 49),Z6658,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3559,Z7736,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z747 79),Z4987,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R Z2986 u42 42),Z6990,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3756⟩⟩,⟨⟨⟨Z194,(R Z4080 u96 96),Z194,Z194⟩,⟨(R u90 Z1320 90),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2327,(R Z6288 u83 83),Z2327,Z2327⟩,⟨Z3201,(R Z7255 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z447 65),Z4574,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1533 90),(R Z5730 u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2528 113),Z6546,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,(R Z7642 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4838 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1840 u4 4) u40 40),(R Z5890 u83 83),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6686,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3613,(R Z7843 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5014 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2095,Z6163,Z2095,Z2095⟩,⟨(R u63 Z3024 63),(R Z7049 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,Z5056,Z934,Z934⟩,⟨Z2214,(R Z6202 u82 82),Z2214,Z2214⟩,⟨Z3087,Z7136,Z3087,Z3087⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4162 u42 42) u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1366,(R (R Z5605 u96 96) u120 120),Z1366,Z1366⟩,⟨Z2377,Z6420,Z2377,Z2377⟩,⟨(R u63 Z3233 63),(R (R Z7335 u83 83) u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,(R (R Z4670 u42 42) u106 106),Z512,Z512⟩,⟨Z1659,(R (R Z5772 u42 42) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2551 49),Z6572,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,(R Z7676 u92 92),Z3437,Z3437⟩⟩,⟨⟨Z703,(R (R (R Z4885 u42 42) u72 72) u106 106),Z703,Z703⟩,⟨Z1897,Z6070,Z1897,Z1897⟩,⟨Z2870,Z6891,Z2870,Z2870⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2259,(R Z6228 u82 82),Z2259,Z2259⟩,⟨Z3124,(R Z7219 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z309 15),Z4422,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1454,Z5648,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6474 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7429 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4726 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1751 102),Z5824,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2658,Z6616,Z2658,Z2658⟩,⟨Z3496,Z7701,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z731 15),Z4917,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1959 102),(R Z6103 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2943 113),Z6970,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3722⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z4028 u72 72),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1235,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1235,Z1235⟩,⟨(R Z2291 u106 106),(R Z6262 u83 83),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3166 127),(R Z7238 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4522 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1499,(R (R Z5691 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z6512,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),Z7596,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u68 Z609 68),(R Z4764 u72 72),(R u68 Z609 68),(R u68 Z609 68)⟩,⟨Z1808,(R (R (R Z5850 u42 42) u106 106) u120 120),Z1808,Z1808⟩,⟨(R u113 Z2732 113),Z6668,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,(R Z7760 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z751 79),(R Z4991 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u40 40),Z6147,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2990 u26 26) u42 42),Z7004,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4096 u42 42) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R (R Z5488 u42 42) u87 87) u106 106),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2339,Z6311,Z2339,Z2339⟩,⟨Z3211,(R Z7263 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z455,Z4636,Z455,Z455⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2533 113),Z6551,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3328,(R Z7647 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z669,(R Z4847 u72 72),Z669,Z669⟩,⟨(R u68 Z1848 68),Z5939,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u102 Z2787 102),Z6694,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3617,(R Z7850 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5029 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2107 u42 42),(R (R Z6171 u82 82) u83 83),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3049 127),Z7097,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R Z5116 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2236,(R Z6212 u82 82),Z2236,Z2236⟩,⟨Z3094,Z7172,Z3094,Z3094⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4178 u120 120),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1390 u92 92),Z5613,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2388 102),(R Z6438 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3241 63),(R (R Z7341 u83 83) u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4678,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5777,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6588,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3458,(R Z7681 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z710,(R Z4890 u72 72),Z710,Z710⟩,⟨(R u102 Z1905 102),Z6083,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6904 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3946 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1111 86),Z5149,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2263 u42 42),(R Z6234 u83 83),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3136 63),(R (R Z7224 u82 82) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4452,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1464,(R Z5655 u96 96),Z1464,Z1464⟩,⟨(R Z2475 u40 40),(R (R Z6482 u92 92) u116 116),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3261 127),Z7479,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z577,(R (R Z4740 u72 72) u96 96),Z577,Z577⟩,⟨Z1773,(R (R Z5838 u42 42) u106 106),Z1773,Z1773⟩,⟨(R Z2670 u20 20),Z6622,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3506,Z7718,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4955 u87 87) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6112,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2953 113),(R Z6974 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4042 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1259 u26 26),Z5188,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,(R Z6272 u83 83),Z2295,Z2295⟩,⟨Z3186,(R Z7244 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u1 Z423 1),(R Z4530 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1510,Z5707,Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z6524 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7629,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1814,Z5855,Z1814,Z1814⟩,⟨(R u113 Z2743 113),Z6675,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3585,Z7768,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z755 79),(R Z5002 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2009 104),Z6152,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u90 Z2998 90),(R Z7035 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4106,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R (R Z5492 u42 42) u87 87) u106 106),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2345,Z6331,Z2345,Z2345⟩,⟨Z3216,(R Z7283 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4652 u42 42) u106 106),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1553,(R Z5743 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2538 113),Z6556,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R Z7651 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z678,(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),Z678,Z678⟩,⟨(R u104 Z1855 104),Z6032,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u86 Z2797 86),Z6699,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3632⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z5038 u42 42) u106 106),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2122,(R Z6176 u82 82),Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R Z7113 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26260 ok26260)
