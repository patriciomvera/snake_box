import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s36438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 7305676342096147333132) (lf 57349)) (node (lf 188431) (lf 1008885487811067920) (lf 1099005860212703312) (lf 188431)) (node (lf 116561454579844) (lf 14227767348) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925315) (lf 945837291984273428) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454789) (lf 3522875) (lf 7231925398996240449556) (lf 92918464454789)) (node (lf 10920940896786848227336) (lf 4832264216) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 100948774286038799349235726) (lf 116562057658446) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16913350828) (lf 1004406082942500914) (lf 16913350828) (lf 16913350828))) (node (node (lf 26939175854089) (lf 3260777) (lf 7231952432688632627242) (lf 26939175854089)) (node (lf 26941055115281) (lf 100066027552796) (lf 26941055115281) (lf 26941055115281)) (node (lf 12544308438262509879364) (lf 9298239990318203011150) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121147495) (lf 1099000917779185732) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 1597512) (lf 9003001997752602951730) (lf 13745439023113)) (node (lf 94300641405253634983526424) (lf 9298275998224501112872) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510321755) (lf 1044940126038065160) (lf 6510321755) (lf 6510321755)) (node (lf 16980598973) (lf 765686706665242632) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1089541) (lf 3408153) (lf 7305739392490930634764) (lf 1089541)) (node (lf 8191210140627507527822) (lf 927820693310603280) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 963883583311200390) (lf 1080980466318344244) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257863) (lf 882796792805621798) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 3260747) (lf 7305793440084505690132) (lf 10403029131)) (node (lf 90068884478223274941366282) (lf 589848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412361) (lf 136353804124246) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855513644349823500462) (lf 1004406083345154104) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 3408249) (lf 828760191729549360) (lf 1543675923)) (node (lf 133603213598867) (lf 1008892084880998428) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443416725) (lf 9150593986731289870426) (lf 16443416725) (lf 16443416725)) (node (lf 70926621122665) (lf 990902975072010314) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107389979) (lf 1008923977362178134) (lf 8560181064089500958776) (lf 6107389979)) (node (lf 138001260109995) (lf 138550008840236) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820701) (lf 860288693293219852) (lf 6241820701) (lf 6241820701)) (node (lf 1007711) (lf 8560090965708674318344) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1613957) (lf 3522847) (lf 8117450174931155845132) (lf 1613957)) (node (lf 1409192) (lf 8043744265628499492880) (lf 1409192) (lf 1409192)) (node (lf 1663051) (lf 138550679928886) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 882798991828877354) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1946263557) (lf 3277139) (lf 9002956945263654748180) (lf 1946263557)) (node (lf 26941055131661) (lf 954876376337989656) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 1080977167783411784) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16846332147) (lf 1044936275599810616) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004465171) (lf 3506559) (lf 891820483057057840) (lf 29139004465171)) (node (lf 11363716797751741530132) (lf 774711499716657192) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101255893) (lf 127556167467103) (lf 15101255893) (lf 15101255893)) (node (lf 136905641238713) (lf 1044950569250971730) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129505521685) (lf 7822122127965194256400) (lf 909830484191166524) (lf 51129505521685)) (node (lf 68723570810909) (lf 9298167914032467279916) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135028616763703452) (lf 945860934504169484) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1958111) (lf 891787498379329544) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355901063) (lf 3309873) (lf 8560036929110215540756) (lf 13355901063)) (node (lf 819750800968704134) (lf 92362466721816) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 6241787979) (lf 136351925076026) (lf 6241787979) (lf 6241787979)) (node (lf 1958123) (lf 108864469516336) (lf 1958123) (lf 1958123))) (node (node (lf 5301739535) (lf 3473755) (lf 828753596270444582) (lf 5301739535)) (node (lf 91277957943849737030778894) (lf 8264898035527627112476) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056162730178) (lf 1135043453861691464) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187077582389332) (lf 891820491177246788) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 116558702747794) (lf 13087604776) (lf 134148203872304) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 117659019165736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 1004400582565707784) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315707) (lf 8559919828922833928200) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572181645) (lf 6715389541134645952528) (lf 8117513256112264724548) (lf 121506572181645)) (node (lf 1564855) (lf 138550143057966) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450596896) (lf 122605479002132) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17248952545) (lf 6936642381429482881036) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 846753699786522636) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 9150404794865009737744) (lf 1319063) (lf 1319063)) (node (lf 43435608825863) (lf 16107044916) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047258181) (lf 1044940126843371540) (lf 7047258181) (lf 7047258181))) (node (node (lf 92368171745412) (lf 3178821) (lf 7231952420594004721684) (lf 92368171745412)) (node (lf 101716168335497) (lf 119852807651352) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813078204559) (lf 131955220676686) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 891817741525762098) (lf 7584210991) (lf 7584210991))) (node (node (lf 44533509398537) (lf 3408241) (lf 7305757423382114566186) (lf 44533509398537)) (node (lf 11215841098488869093392) (lf 10469572636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916741) (lf 8265123246295321624660) (lf 14295916741) (lf 14295916741)) (node (lf 16712130803) (lf 122608834707526) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330320810210796666888) (lf 14631329882) (lf 846777890384609336) (lf 10330320810210796666888)) (node (lf 136351858475176) (lf 954857684640104492) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605909) (lf 666609717040283660) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050813) (lf 7305676339897124077576) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1409392645) (lf 3522841) (lf 8117396131735627300876) (lf 1409392645)) (node (lf 6509830173) (lf 1080943082922901520) (lf 6509830173) (lf 6509830173)) (node (lf 44535120453701) (lf 1080987063388209204) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 105014501179430) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3359055) (lf 8560172037099036901396) (lf 13624270987)) (node (lf 129204361732267) (lf 14630469656) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750412305) (lf 136354072559706) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323012656) (lf 891817741928415288) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 5570453523) (lf 3506553) (lf 882806686598234160) (lf 5570453523)) (node (lf 133053390676114) (lf 8265069172313467502620) (lf 133053390676114) (lf 133053390676114)) (node (lf 134704470204565) (lf 105013293342740) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445950943288) (lf 1044957722653294666) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 79168327057424) (lf 990893079265935416) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 1008900880974020652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890977949) (lf 1004406080392364044) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 7305739390291907379208) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 8560181039900245147660) (lf 2617319431)) (node (lf 1368103) (lf 8265123208911926280208) (lf 1368103) (lf 1368103)) (node (lf 6107521035) (lf 1116992771199664182) (lf 6107521035) (lf 6107521035)) (node (lf 136905372803303) (lf 909820589593149482) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95118293049483) (lf 3391829) (lf 828753594659766310) (lf 95118293049483)) (node (lf 12684992683) (lf 1135020364117164056) (lf 12684992683) (lf 12684992683)) (node (lf 50033618214931) (lf 1008922871206674504) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 882808887433527356) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 9664225296) (lf 990899676335603760) (lf 46732801155093)) (node (lf 65424767508519) (lf 783718698971414568) (lf 65424767508519) (lf 65424767508519)) (node (lf 136354475983060) (lf 860268901815189512) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712016057) (lf 1044957723861254236) (lf 16712016057) (lf 16712016057))) (node (node (lf 51131384569877) (lf 6346436645261274316816) (lf 1098981670956695612) (lf 51131384569877)) (node (lf 139100906021037) (lf 1135002771930906670) (lf 139100906021037) (lf 139100906021037)) (node (lf 778331) (lf 1004423672578670604) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 909801896888844296) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13745036271623) (lf 3326259) (lf 801722100888240148) (lf 13745036271623)) (node (lf 1035927981531652230) (lf 92363808899096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6241738765) (lf 963872580610621498) (lf 6241738765) (lf 6241738765)) (node (lf 16040943819) (lf 122609103093808) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3375457) (lf 882796791798988838) (lf 9731956875)) (node (lf 131403384938639) (lf 7822194192156302082076) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056095482002) (lf 8043744299713359953998) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676543674628493180980) (lf 1004413780731969604) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237015) (lf 107213927022636) (lf 1099005860212703280) (lf 1237015)) (node (lf 1515577) (lf 136350717116456) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 1004406080123928584) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 7305577260705321746440) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117288054694580748428) (lf 7600833256674315042832) (lf 9003002007648207601732) (lf 8117288054694580748428)) (node (lf 581699) (lf 9150512897748741242926) (lf 581699) (lf 581699)) (node (lf 843877) (lf 846758100181942292) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 8117234002149041668108) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 945832893065068556) (lf 1597573)) (node (lf 1269911) (lf 113259361976336) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 116553870278708) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986815079) (lf 860280998456541222) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 3342661) (lf 8117396136133673811988) (lf 1006739467)) (node (lf 15637881001) (lf 100060390408216) (lf 15637881001) (lf 15637881001)) (node (lf 999912930287337614) (lf 119860995244116) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194343) (lf 105015306485810) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520417976457) (lf 3506545) (lf 882798990822244394) (lf 88520417976457)) (node (lf 32439284441139) (lf 123155772080156) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330785941) (lf 9298167936022699835476) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880279) (lf 1044943972181205062) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428900450345582600) (lf 16107044899) (lf 7305793459875714990136) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 11543314476) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 860280996711710732) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980353213) (lf 846751500763267080) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 7305757406889440149516) (lf 10000343173)) (node (lf 10805813393) (lf 7896134284241535614992) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453641) (lf 12214403126) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1044957720237375526) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3490127) (lf 9002902902068126203924) (lf 7453250302387237781643)) (node (lf 129205167055019) (lf 16912449560) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436416017) (lf 138553498501216) (lf 5436416017) (lf 5436416017)) (node (lf 140753663541480) (lf 1004413779926663224) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161191059) (lf 3391869) (lf 990893079265738800) (lf 14161191059)) (node (lf 64325255864371) (lf 9298113862040845713436) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248672278) (lf 105015306608690) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710125199416) (lf 122609640030288) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12550627467) (lf 963849490866044944) (lf 9002956965054864048184) (lf 12550627467)) (node (lf 33539064504365) (lf 9298086849239174463532) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218709) (lf 891817738975625228) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105535) (lf 7305757404690416893960) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 990868890010124300) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 9150593946049359642640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 8265123229802647207990) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549880550) (lf 105015306240048) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 702640716170477700) (lf 3408215) (lf 91264834207782) (lf 702640716170477700)) (node (lf 11611234445) (lf 1117010363385823256) (lf 11611234445) (lf 11611234445)) (node (lf 102158438020455122562727954) (lf 981902372551442504) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9224480056519836713138) (lf 909830485197799484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371656237074) (lf 107214597963800) (lf 1044943972181000240) (lf 83418980840616371656237074)) (node (lf 93696104730989123407855638) (lf 954855485616848936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16644833494) (lf 1004393985495842824) (lf 16644833494) (lf 16644833494)) (node (lf 8389615675) (lf 6272523563778688778248) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 92368640737296) (lf 9002902928456405270596) (lf 85837127663781805736280084)) (node (lf 138551150198956) (lf 11677532206) (lf 138551150198956) (lf 138551150198956)) (node (lf 1827035) (lf 1098983321835044876) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 1044909887320621064) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 40133852274697) (lf 3424567) (lf 891794094777827348) (lf 40133852274697)) (node (lf 57727649128487) (lf 1134999473395925016) (lf 57727649128487) (lf 57727649128487)) (node (lf 6241689613) (lf 13825065032) (lf 6241689613) (lf 6241689613)) (node (lf 15772246187) (lf 14965932080) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3490145) (lf 909818389563260966) (lf 11745222795)) (node (lf 1071961176664227982) (lf 95667980976156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 9298122896727891165262) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664576213) (lf 1004418178778546244) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838675991) (lf 1135014320024813612) (lf 9002839868166017318962) (lf 5838675991)) (node (lf 31339772715033) (lf 1008898681950765096) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855819) (lf 891817738707189768) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619388) (lf 9002677715489687502856) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8117414157133615890572) (lf 783705503489703952) (lf 1044943972181082182) (lf 8117414157133615890572)) (node (lf 1630403) (lf 981884780365135924) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 1004410478975811604) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 6789149493632830849036) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 801717704855011340) (lf 1204363)) (node (lf 1237135) (lf 123154966773776) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 131948912115764) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 1004403883113906214) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033287691) (lf 3375433) (lf 7453331363877431509012) (lf 5033287691)) (node (lf 1400875) (lf 1116992771199516696) (lf 1400875) (lf 1400875)) (node (lf 5436465225) (lf 138552693194836) (lf 5436465225) (lf 5436465225)) (node (lf 16040943791) (lf 1098976173398417458) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170764) (lf 3309941) (lf 909820588586516522) (lf 87970662170764)) (node (lf 92487031319405306755432466) (lf 927827290380369948) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443482325) (lf 9150566962934502342742) (lf 16443482325) (lf 16443482325)) (node (lf 16577650871) (lf 111057050402890) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 16913031292) (lf 8117450199120411656248) (lf 3959660571)) (node (lf 103916399648939) (lf 119858310889516) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402717) (lf 122604942131212) (lf 8389402717) (lf 8389402717)) (node (lf 1056879) (lf 990866690986606600) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1155205) (lf 3359007) (lf 7305793435686459179020) (lf 1155205)) (node (lf 319523) (lf 8265096187314162008080) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 119858981978166) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 860288695306485802) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1140957189) (lf 3342673) (lf 1044916484390387732) (lf 1140957189)) (node (lf 1053944578930204810) (lf 119852807815192) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 62128917192777) (lf 954876376337989704) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986896947) (lf 1004418177973239864) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 3539325) (lf 909830483788398640) (lf 14161240211)) (node (lf 33538930286613) (lf 9150593952646429409308) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134423) (lf 122608834625599) (lf 14430134423) (lf 14430134423)) (node (lf 16712130745) (lf 127558314950736) (lf 16712130745) (lf 16712130745))) (node (node (lf 1286173) (lf 702640710196887568) (lf 882808886426894396) (lf 1286173)) (node (lf 68723570860077) (lf 9298122878036193493036) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232520916) (lf 909804096918732812) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056383) (lf 882780299124572168) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355786375) (lf 3457325) (lf 747678905225494548) (lf 13355786375)) (node (lf 100616656707719) (lf 85766739034136) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 113262180548666) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136355549880488) (lf 105015977410608) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 774704907479523460) (lf 3539287) (lf 1098969576328527910) (lf 774704907479523460)) (node (lf 12684992653) (lf 1135030259721961496) (lf 12684992653) (lf 12684992653)) (node (lf 133605361361107) (lf 1008926169741606984) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 1004418178241675324) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117108525670547) (lf 116561319460888) (lf 1098989367538040880) (lf 117108525670547)) (node (lf 101717107859607) (lf 102265856147496) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278171) (lf 105012487651336) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599019) (lf 7231754255613330292744) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186389) (lf 9150341744470226436112) (lf 945863679390908484) (lf 103914386186389)) (node (lf 516155) (lf 119858445107246) (lf 516155) (lf 516155)) (node (lf 12987084341976450695248) (lf 1004393986301149204) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050865) (lf 9003056017858387312648) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 79791760605869319544422404) (lf 3211577) (lf 1044916484390125588) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 11677319192) (lf 31339370061833) (lf 31339370061833)) (node (lf 1495245659191148556) (lf 15033172040) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16980517037) (lf 134155384815664) (lf 16980517037) (lf 16980517037))) (node (node (lf 13892968591) (lf 3309923) (lf 9003056034351061729318) (lf 13892968591)) (node (lf 62125695688749) (lf 981870486713958428) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327672045637) (lf 9298140911126400680014) (lf 64327672045637) (lf 64327672045637)) (node (lf 136355885498580) (lf 1044942872669577284) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 12282159239) (lf 13087719478) (lf 9002893911361545863218) (lf 12282159239)) (node (lf 66524279119913) (lf 9298113868637915480104) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029609626) (lf 74773166686216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025498824769596) (lf 7305658325498614562824) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 778273) (lf 79169669464080) (lf 945866977925791818) (lf 778273)) (node (lf 5704851525) (lf 12482723892) (lf 5704851525) (lf 5704851525)) (node (lf 1925351) (lf 909808494965243924) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 8560036924712169029644) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 765688907835981836) (lf 155653)) (node (lf 778263) (lf 1080943082922737680) (lf 9003002015344788996178) (lf 778263)) (node (lf 116561454579844) (lf 14362001460) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990851) (lf 1004418175557320724) (lf 1990851) (lf 1990851))) (node (node (lf 756683911430455428) (lf 3277117) (lf 801722102901522452) (lf 756683911430455428)) (node (lf 12416524455) (lf 113254932578328) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465358) (lf 117661569302606) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16913399980) (lf 882810542271004722) (lf 16913399980) (lf 16913399980))) (node (node (lf 26939175837705) (lf 3309929) (lf 828755795293700138) (lf 26939175837705)) (node (lf 62125695672361) (lf 8264961085922410414108) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308438262509879316) (lf 8265105231896812109908) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147479) (lf 909835982755938374) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 13826023502) (lf 9003056040948131495986) (lf 18143619751945)) (node (lf 136901614297257) (lf 95669054717996) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 1044909887320743944) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050869) (lf 6789167505832317108232) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 872488965) (lf 3424537) (lf 7453313345080875483148) (lf 872488965)) (node (lf 1318945) (lf 954842291477479440) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 1008923970718318644) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257831) (lf 1004410480183771174) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3375437) (lf 882786896194338836) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 13825064984) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843434569) (lf 138552827412566) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 882810542673657912) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 3424633) (lf 97861903990832) (lf 1812111379)) (node (lf 102266796662930) (lf 1080949679992668188) (lf 102266796662930) (lf 102266796662930)) (node (lf 134705007206597) (lf 9150666044325327929434) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077753) (lf 1004423676739420234) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85232590957988797898440714) (lf 702640708586242064) (lf 909828285167910968) (lf 85232590957988797898440714)) (node (lf 138001260109979) (lf 927836086473392172) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369885) (lf 1004403881369075724) (lf 8389369885) (lf 8389369885)) (node (lf 974959) (lf 9002812823478508863496) (lf 974959) (lf 974959)))) (node (node (node (lf 1105927) (lf 3162407) (lf 8560172032700990390284) (lf 1105927)) (node (lf 11544100996) (lf 8265105194513416765456) (lf 11544100996) (lf 11544100996)) (node (lf 6107553867) (lf 954863182198407222) (lf 6107553867) (lf 6107553867)) (node (lf 108807751456828358694338600) (lf 1004410480452206634) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3020136461) (lf 3293523) (lf 9003001981259928535060) (lf 3020136461)) (node (lf 33538124898317) (lf 963883575726948376) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 1117005965339246664) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1098983324787834936) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004497941) (lf 3539327) (lf 909834881834975280) (lf 29139004497941)) (node (lf 11363716799950966136852) (lf 8264916056523206393896) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16711868629) (lf 860264503768612872) (lf 16711868629) (lf 16711868629)) (node (lf 16712114361) (lf 1099000918718709842) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537319477261) (lf 7895909104260166680592) (lf 945859281344397372) (lf 33537319477261)) (node (lf 68723570745373) (lf 9298276000423524368428) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232471708) (lf 945832893937762316) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1958079) (lf 7748524298456525225992) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13356032135) (lf 3326257) (lf 9002758786880050085908) (lf 13356032135)) (node (lf 1035927981531660455) (lf 819747494782369816) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5436432397) (lf 138550948364346) (lf 5436432397) (lf 5436432397)) (node (lf 2056427) (lf 108858027065392) (lf 2056427) (lf 2056427))) (node (node (lf 5301723147) (lf 3490139) (lf 8560118003799113007142) (lf 5301723147)) (node (lf 96218744414351) (lf 774704901304713244) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 7896161339924160348238) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187077582389300) (lf 891820484734795844) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 116558232961156) (lf 878297596391964716) (lf 1044950569250865200) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 119858042454056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 860288693024784392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 666607514862911496) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730837) (lf 6862963493724590800912) (lf 8560235113882099269700) (lf 121508719730837)) (node (lf 1564847) (lf 954858784151896110) (lf 1564847) (lf 1564847)) (node (lf 17248821469) (lf 1004400583371014164) (lf 17248821469) (lf 17248821469)) (node (lf 1157563659344281824) (lf 7231790286609372577804) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 882782497342357516) (lf 1106053)) (node (lf 1319055) (lf 102264245534736) (lf 1319055) (lf 1319055)) (node (lf 56630687899719) (lf 16643981364) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852564549) (lf 1044916484390510612) (lf 7852564549) (lf 7852564549))) (node (node (lf 92368641532038) (lf 3195205) (lf 7453313349478921994260) (lf 92368641532038)) (node (lf 128105521160359) (lf 131948911951896) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532717199) (lf 136353267253326) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960527) (lf 1004411580500721714) (lf 7449960527) (lf 7449960527))) (node (node (lf 82209907356971112272592904) (lf 3441009) (lf 846770193803214890) (lf 82209907356971112272592904)) (node (lf 91882494582086001678942224) (lf 113260167282716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16443416787) (lf 9150566961834990714964) (lf 16443416787) (lf 16443416787)) (node (lf 16712130791) (lf 1004418178912763974) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450345598996) (lf 15033172003) (lf 8117414170323392626744) (lf 10330428900450345598996)) (node (lf 136351858475176) (lf 1135001672419278892) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398294557) (lf 1004384090159480844) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980549853) (lf 765686708812726280) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630618117) (lf 3244315) (lf 8560117989505461846028) (lf 4630618117)) (node (lf 2214797329) (lf 1116971880478736400) (lf 2214797329) (lf 2214797329)) (node (lf 57729259987013) (lf 1135030259721961524) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 122606687223846) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3408207) (lf 9002893894868871446548) (lf 11476885643)) (node (lf 102815948431499) (lf 15033171992) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434513) (lf 138553095848026) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991730552880) (lf 891813887665029176) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10134659219) (lf 3187075) (lf 891813885987192880) (lf 10134659219)) (node (lf 1089973376620322962) (lf 8855364982673246896156) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9003002017000365523092) (lf 122606687084582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259515448) (lf 1098989372571549770) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698127515) (lf 9663873040) (lf 1044936275599687736) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 1080958476085690412) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766869) (lf 882810539720867852) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105591) (lf 828737103596027912) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 909804095912099852) (lf 4764803079)) (node (lf 88858040197222780681601030) (lf 8855419019271705673744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50033081278475) (lf 1135007169977581622) (lf 50033081278475) (lf 50033081278475)) (node (lf 132506789404841) (lf 93464864358442) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95117487743109) (lf 3424597) (lf 846767993437683750) (lf 95117487743109)) (node (lf 11611234445) (lf 981901273039798296) (lf 11611234445) (lf 11611234445)) (node (lf 102158438020456222141603906) (lf 1080980466318344264) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 1004410481660166204) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801187861) (lf 13087408144) (lf 1044942872669356080) (lf 46732801187861)) (node (lf 30239992635415) (lf 819747494782468136) (lf 30239992635415) (lf 30239992635415)) (node (lf 15034138836) (lf 666607518017028104) (lf 15034138836) (lf 15034138836)) (node (lf 9445854497302812360888) (lf 1098999263142862940) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51131384569869) (lf 6420223621556246741008) (lf 891820483728162884) (lf 51131384569869)) (node (lf 139100906021021) (lf 6863008546213539004462) (lf 139100906021021) (lf 139100906021021)) (node (lf 778327) (lf 1044940126306500620) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 8560199052099731406856) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 40133852209159) (lf 3391797) (lf 828743699055116308) (lf 40133852209159)) (node (lf 1384489) (lf 927833887449874456) (lf 1384489) (lf 1384489)) (node (lf 6241787973) (lf 1080966172667084858) (lf 6241787973) (lf 6241787973)) (node (lf 16040943787) (lf 5369225264) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3408225) (lf 7748515307749944885286) (lf 9731956871)) (node (lf 855780147877691534) (lf 8264916049926136627228) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 8265105228598277226574) (lf 1744981) (lf 1744981)) (node (lf 112434676557187076642734132) (lf 107758515519556) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1677910035) (lf 927848737165393964) (lf 6936804531906789441586) (lf 1677910035)) (node (lf 31339772813353) (lf 138549740404776) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733439131) (lf 882810539452432392) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 666607517010395144) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615939732) (lf 8264916043329066860560) (lf 9003056050843736145988) (lf 8117414157133615939732)) (node (lf 614467) (lf 12214255668) (lf 614467) (lf 614467)) (node (lf 942181) (lf 1004406080929234964) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 9002677717688710758412) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 990868890009862156) (lf 1138823)) (node (lf 1269903) (lf 116557896908816) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 117653516124212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 1004396186532397094) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3162439) (lf 8560117993903508357140) (lf 2885787659)) (node (lf 15637749897) (lf 927841584031383576) (lf 15637749897) (lf 15637749897)) (node (lf 1071978770998050958) (lf 123159530176596) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194319) (lf 97862910869554) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 3539313) (lf 8560172049193664806954) (lf 720655664502898824)) (node (lf 63225878437907) (lf 131951865233436) (lf 63225878437907) (lf 63225878437907)) (node (lf 134704470319301) (lf 9150666041026793046100) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 1098987173548294214) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 16107044931) (lf 7453367412465659838520) (lf 1269787)) (node (lf 33539064422427) (lf 113261241024556) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321749) (lf 765688908842614796) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345000124) (lf 882780298319101960) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1122437) (lf 3473693) (lf 846753701128798220) (lf 1122437)) (node (lf 15100813469) (lf 8265069165716397735952) (lf 15100813469) (lf 15100813469)) (node (lf 57729259986953) (lf 113261912113206) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500754985) (lf 1098983323579875366) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155085) (lf 3539279) (lf 909808493958610964) (lf 1155085)) (node (lf 837765199746654346) (lf 113254932742168) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7584096337) (lf 136355548954736) (lf 7584096337) (lf 7584096337)) (node (lf 1990771) (lf 105015709139000) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 3416479) (lf 1044936275599491120) (lf 12013723795)) (node (lf 33538661834773) (lf 8265105201110486532124) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248573974) (lf 105015709261880) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554793) (lf 120952655151184) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111115) (lf 981863889643962384) (lf 9003002001051137835064) (lf 14698111115)) (node (lf 33539064504349) (lf 9150539918246993887276) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890928797) (lf 891789698409218060) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056439) (lf 846751502105542664) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 1044912086343876620) (lf 9597689991)) (node (lf 100617059377319) (lf 9150666003643397701648) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416439435) (lf 9298167919530025418806) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664621465768) (lf 122607492284464) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 774698310208405636) (lf 3424599) (lf 945847186716229670) (lf 774698310208405636)) (node (lf 12684992653) (lf 1008926169741606936) (lf 12684992653) (lf 12684992653)) (node (lf 102158438020456222074355730) (lf 1008923970718318664) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 1004413780195098684) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 1597464) (lf 1098987168514752560) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 981877083783725096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16644833492) (lf 860280996443275272) (lf 16644833492) (lf 16644833492)) (node (lf 8255266875) (lf 630578717843881992) (lf 8255266875) (lf 8255266875))) (node (node (lf 85837127663781805736280076) (lf 756683907067609104) (lf 909834882237677636) (lf 85837127663781805736280076)) (node (lf 138551150198940) (lf 113261375242286) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827031) (lf 1098955282677751820) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 1098953083654373384) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 40134926016521) (lf 3506487) (lf 81369229557780) (lf 40134926016521)) (node (lf 31338833174537) (lf 11543085080) (lf 31338833174537) (lf 31338833174537)) (node (lf 1495245659191197764) (lf 14227767368) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16980517099) (lf 122609640030256) (lf 16980517099) (lf 16980517099))) (node (node (lf 13892706443) (lf 3514795) (lf 1044926379995037734) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 10469408796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 8265123242996786741326) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028053) (lf 990899676537126980) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838921751) (lf 13087653934) (lf 846774591849726002) (lf 5838921751)) (node (lf 66524279136297) (lf 1134999473396187176) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 891787499385962504) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 6789149491433807593480) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270363) (lf 95667175669776) (lf 1098987168514834502) (lf 270363)) (node (lf 1663171) (lf 1008906378532012084) (lf 1663171) (lf 1663171)) (node (lf 843811) (lf 891817739512496148) (lf 843811) (lf 843811)) (node (lf 3326211) (lf 6936723446222775697420) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597579) (lf 3293461) (lf 9002812825677532119052) (lf 1597579)) (node (lf 1826967) (lf 131951059927056) (lf 1826967) (lf 1826967)) (node (lf 127007486173319) (lf 138546787188788) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 860290894061338662) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033385995) (lf 3424585) (lf 846758099175309332) (lf 5033385995)) (node (lf 32438747504683) (lf 12482723864) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510223439) (lf 119861129461846) (lf 6510223439) (lf 6510223439)) (node (lf 16040911055) (lf 1098976173398679602) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970662170760) (lf 3342709) (lf 945849385739747370) (lf 87970662170760)) (node (lf 102816619585683) (lf 954848888547246108) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832803989) (lf 8855446079352376918102) (lf 14832803989) (lf 14832803989)) (node (lf 9150697582724241866934) (lf 122609103142986) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107144219) (lf 136352529055816) (lf 8560172056890246201400) (lf 6107144219)) (node (lf 138001394393267) (lf 123156845821996) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510321693) (lf 860285394758287372) (lf 6510321693) (lf 6510321693)) (node (lf 1056863) (lf 1044909887320358920) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 7453367388276404027404) (lf 13221601413)) (node (lf 352291) (lf 8855391997673941401616) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 123157516910646) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 860290894329774122) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 24740957921293) (lf 3162451) (lf 1098959680724140052) (lf 24740957921293)) (node (lf 1053944579064422538) (lf 123151745351704) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 53331750363153) (lf 963883575726948424) (lf 53331750363153) (lf 53331750363153)) (node (lf 8255332403) (lf 990896933730746424) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161436819) (lf 3359103) (lf 103359462211632) (lf 14161436819)) (node (lf 64325524332597) (lf 9298167905236374257692) (lf 64325524332597) (lf 64325524332597)) (node (lf 16577650887) (lf 111063492976714) (lf 16577650887) (lf 16577650887)) (node (lf 141303956283625) (lf 134153237332048) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537051025429) (lf 6862891436130552741904) (lf 8560172059089269456956) (lf 33537051025429)) (node (lf 68723570860061) (lf 8265123224305089069100) (lf 68723570860061) (lf 68723570860061)) (node (lf 1008927827197329564) (lf 1004413776973873164) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2023663) (lf 7748515291257270468616) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 7231871355800711905300) (lf 11208351879)) (node (lf 127005875314855) (lf 954848888546885656) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 116560715481146) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925227) (lf 107764957872176) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3359067) (lf 9002812839971183280166) (lf 1171471)) (node (lf 1433647) (lf 1117024657037197336) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 1080983764853276744) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 990895278490615868) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117108525670533) (lf 117660831105048) (lf 115454224498736) (lf 117108525670533)) (node (lf 100617327796375) (lf 11274879016) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626206978123) (lf 74773166424072) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599003) (lf 7305541231908302716936) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230805) (lf 9297915697060171284496) (lf 990899676335702084) (lf 121506572230805)) (node (lf 516151) (lf 123156980039726) (lf 516151) (lf 516151)) (node (lf 12986944728738600452128) (lf 860280997248581652) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050849) (lf 6272559594774731063308) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 79791760605869320014209030) (lf 3277113) (lf 1098959680723877908) (lf 79791760605869320014209030)) (node (lf 57728186064937) (lf 1116988373152940056) (lf 57728186064937) (lf 57728186064937)) (node (lf 1695823) (lf 16107044936) (lf 1695823) (lf 1695823)) (node (lf 16913400042) (lf 860288695843356722) (lf 16913400042) (lf 16913400042))) (node (node (lf 7600842263877932630150) (lf 3342691) (lf 93463857463338) (lf 7600842263877932630150)) (node (lf 26941189333009) (lf 1008892084880834588) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995510293) (lf 8855446074954330406990) (lf 51132995510293) (lf 51132995510293)) (node (lf 138554908754132) (lf 1044957722250641476) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 14429642887) (lf 13087752250) (lf 9002902918560800620594) (lf 14429642887)) (node (lf 66524279119897) (lf 8265123222106065813544) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 122604673957896) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 747672310303211528) (lf 16980599029) (lf 16980599029))) (node (node (lf 221207) (lf 927820693310439440) (lf 990902974870585418) (lf 221207)) (node (lf 97926681115941660810297348) (lf 102259413696564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1004413777510744084) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 765688905688498188) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 8560054939110678544396) (lf 90119)) (node (lf 86441664369572614215221262) (lf 100065222246416) (lf 9003056058540317540434) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 14630469684) (lf 1630279) (lf 1630279)) (node (lf 133056612319426) (lf 990873288258060308) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 79174032212100) (lf 3350935) (lf 9002812830075578630164) (lf 79174032212100)) (node (lf 11342766217) (lf 116553870114840) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929432590) (lf 119860592590926) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 882803389875388466) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 3342697) (lf 8560118005998136262698) (lf 44531361882121)) (node (lf 62125695672337) (lf 102265050841116) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308438262509764628) (lf 8855401042256591503444) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147447) (lf 1004413780866187334) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 14228676692) (lf 7231970454783723536440) (lf 31337759285257)) (node (lf 12416630952) (lf 9297942734051098345516) (lf 12416630952) (lf 12416630952)) (node (lf 53332555816989) (lf 1099000913752653832) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 6936741458422261956616) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409359877) (lf 3473689) (lf 828739302619283468) (lf 1409359877)) (node (lf 2214830105) (lf 981863889644355600) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575395639430) (lf 1008926169741606964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1004411579695415334) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3391821) (lf 7748515297854340235284) (lf 13624254603)) (node (lf 102816082665643) (lf 14227767320) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523123217) (lf 123159932829786) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129454063665) (lf 882806688410271800) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 3449251) (lf 1098976173398310960) (lf 3422724115)) (node (lf 133053390700723) (lf 1116978477548503068) (lf 133053390700723) (lf 133053390700723)) (node (lf 121510330671253) (lf 105012488036360) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926621024313) (lf 1044946177043005514) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10537361555) (lf 756683904919994384) (lf 8117477220718175928376) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 954857684640268332) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890978005) (lf 860290892316508172) (lf 123709890978005) (lf 123709890978005)) (node (lf 974943) (lf 6936804508817045258248) (lf 974943) (lf 974943)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 9002893890470824935436) (lf 1006706695)) (node (lf 1376388) (lf 9150548910053085855760) (lf 1376388) (lf 1376388)) (node (lf 5302214667) (lf 963870381587365942) (lf 5302214667) (lf 5302214667)) (node (lf 108807751488355205487591464) (lf 891817740988891178) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 80999653353768227677749252) (lf 3342675) (lf 9003056024455457079316) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 1008919572671741976) (lf 33538393350157) (lf 33538393350157)) (node (lf 50033618231379) (lf 963886874261880904) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 1099000916973879352) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 1597475) (lf 107757508788272) (lf 46731190542357)) (node (lf 1499191) (lf 9150359772062875484200) (lf 1499191) (lf 1499191)) (node (lf 16711950551) (lf 630578720997998600) (lf 16711950551) (lf 16711950551)) (node (lf 17249018089) (lf 1044956072647655516) (lf 17249018089) (lf 17249018089))) (node (node (lf 33537050976269) (lf 8043483056850111528976) (lf 990895278289190972) (lf 33537050976269)) (node (lf 11658900734476825231388) (lf 11677368366) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1826911) (lf 1004418175020449804) (lf 1826911) (lf 1826911)) (node (lf 1827007) (lf 8560181037701221892104) (lf 1827007) (lf 1827007)))) (node (node (node (lf 7305658333200028598407) (lf 3162419) (lf 765693305882492948) (lf 7305658333200028598407)) (node (lf 1035923583082487942) (lf 837761893560287256) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6241738821) (lf 927843783054786618) (lf 6241738821) (lf 6241738821)) (node (lf 1925323) (lf 122608834625584) (lf 1925323) (lf 1925323))) (node (node (lf 5301723143) (lf 3539291) (lf 8560136018197622521894) (lf 5301723143)) (node (lf 131403384971431) (lf 94568469331996) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 8265096221399022469198) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582258228) (lf 1004411581708681284) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 954848892909928580) (lf 107213926858796) (lf 1098993765584617520) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 123156577386536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 1004403881100640264) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 6789068426640514777096) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730829) (lf 94567664025616) (lf 9002956971651933814852) (lf 121508719730829)) (node (lf 1597507) (lf 1116988373153153070) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 860288693830090772) (lf 15101304993) (lf 15101304993)) (node (lf 3162371) (lf 666609716033650700) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 909804095509233676) (lf 1138821)) (node (lf 1564833) (lf 7822257235954015617040) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 16912449588) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 1098983322371915796) (lf 1892455) (lf 1892455))) (node (node (lf 92368641532036) (lf 3260741) (lf 828743700665794580) (lf 92368641532036)) (node (lf 128104447402121) (lf 136347495333912) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532684431) (lf 138552290541646) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 909824987639660594) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907429036952849072140) (lf 3457393) (lf 8560136020396645777450) (lf 82209907429036952849072140)) (node (lf 11216124826914660876304) (lf 116558702215196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14295916693) (lf 9298140914424935563348) (lf 14295916693) (lf 14295916693)) (node (lf 16712130775) (lf 1004423676470984774) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428896601853558792) (lf 15033172035) (lf 8560136028093227171896) (lf 10330428896601853558792)) (node (lf 16644513960) (lf 100067101294636) (lf 16644513960) (lf 16644513960)) (node (lf 8389369947) (lf 860278797688422412) (lf 8389369947) (lf 8389369947)) (node (lf 16980549821) (lf 8560054936911655288840) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 9002839847275296391180) (lf 4630683653)) (node (lf 6509830169) (lf 1134986279256653840) (lf 6509830169) (lf 6509830169)) (node (lf 40136939708425) (lf 1135039055815114804) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1004418176765280294) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624369291) (lf 3440975) (lf 891794095449096212) (lf 13624369291)) (node (lf 129205167038635) (lf 16107044888) (lf 129205167038635) (lf 129205167038635)) (node (lf 6510223433) (lf 131956428636256) (lf 6510223433) (lf 6510223433)) (node (lf 16175194345) (lf 1004411580903374904) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403094675) (lf 3219847) (lf 909828284765110320) (lf 10403094675)) (node (lf 33538930286643) (lf 8265096193911231774748) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 105014769737770) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 1099000918181838922) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627475) (lf 79169669234704) (lf 1098979471933440056) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 1135001672419442732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733455517) (lf 882782499154460684) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105583) (lf 8560117987306438590472) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 8117477196528920117260) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 9150566924451595370512) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 58829979607051) (lf 8265069186607118663734) (lf 58829979607051) (lf 58829979607051)) (node (lf 136904835915945) (lf 1044940128319766570) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95118293082253) (lf 3490133) (lf 882796790993518630) (lf 95118293082253)) (node (lf 1417387) (lf 1008922871206674456) (lf 1417387) (lf 1417387)) (node (lf 102157552558725185994768402) (lf 1117009263874179144) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315699) (lf 891817742196850748) (lf 16846315699) (lf 16846315699))) (node (node (lf 83417800140907063963435012) (lf 107213926793240) (lf 1098986069003108400) (lf 83417800140907063963435012)) (node (lf 65424633258023) (lf 11274715176) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354475983060) (lf 1004384089891045384) (lf 136354475983060) (lf 136354475983060)) (node (lf 2056315) (lf 1099005865245966440) (lf 2056315) (lf 2056315))) (node (node (lf 85835946946058649289785356) (lf 756683905725431824) (lf 7748524331441874059332) (lf 85835946946058649289785356)) (node (lf 139100905906333) (lf 100067235512366) (lf 139100905906333) (lf 139100905906333)) (node (lf 778319) (lf 1044912086343999500) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 945830694042075144) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13745036271621) (lf 3424565) (lf 846758097833033748) (lf 13745036271621)) (node (lf 31339370061863) (lf 963862685005709336) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436383245) (lf 8265096210403906191418) (lf 5436383245) (lf 5436383245)) (node (lf 16846250187) (lf 12818448432) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 3440993) (lf 8560172046994641551398) (lf 11745239183)) (node (lf 1071961176664260774) (lf 783712100559470620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995625029) (lf 8855401038958056620110) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 122608700489796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677910023) (lf 963877534184423468) (lf 828760193340211250) (lf 1677910023)) (node (lf 31339772813337) (lf 927833887450136616) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139083) (lf 882780300131205128) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 7748299118475156291592) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939724) (lf 8855211853688846254096) (lf 909835981749305414) (lf 8117414157133615939724)) (node (lf 680003) (lf 100060390408244) (lf 680003) (lf 680003)) (node (lf 876647) (lf 882810540257738772) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 6272640659568023879692) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1044912086343614476) (lf 1204359)) (node (lf 1564827) (lf 117657408552976) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 119852807815220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 860285396503117862) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3211591) (lf 9002839851673342902292) (lf 5033271307)) (node (lf 128105521160329) (lf 981884780365135896) (lf 128105521160329) (lf 128105521160329)) (node (lf 1071978770998018190) (lf 131955623329876) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194287) (lf 1004418177570586674) (lf 16175194287) (lf 16175194287))) (node (node (lf 720655664502898824) (lf 3178869) (lf 891806190077001770) (lf 720655664502898824)) (node (lf 92484965266054652776169490) (lf 136349911810076) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134704470319253) (lf 8265123247394833252438) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 1099000917913403462) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378259) (lf 16107724912) (lf 882806687403638840) (lf 1946378259)) (node (lf 94905178124558541550665754) (lf 116559775957036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 105012756086796) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 891787497708060680) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 8117414146134136815628) (lf 13221568645)) (node (lf 15100813457) (lf 8855364976076177129488) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874309) (lf 116560447045686) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 1099000915765919782) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140957195) (lf 3178833) (lf 9002920916466635718676) (lf 1140957195)) (node (lf 1053944579064430763) (lf 116553870278680) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6510223377) (lf 138554572243056) (lf 6510223377) (lf 6510223377)) (node (lf 7852679251) (lf 101161445752888) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 3441021) (lf 1098979471933243440) (lf 14161207443)) (node (lf 64325524299827) (lf 8855401011470265925660) (lf 64325524299827) (lf 64325524299827)) (node (lf 14430134471) (lf 105015977697340) (lf 14430134471) (lf 14430134471)) (node (lf 16712130805) (lf 122610311200848) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698373275) (lf 1116971880478343184) (lf 9003056044246666379320) (lf 14698373275)) (node (lf 68723570860085) (lf 9298113870836938735660) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218653) (lf 1004411577950584844) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 8560136001704948105224) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 1098955282677628940) (lf 10134560903)) (node (lf 96218610196615) (lf 9298239956233342550032) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 9150666024534118629430) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131957033582760) (lf 105015708942384) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 774704907479523466) (lf 3473751) (lf 990883183661023270) (lf 774704907479523466)) (node (lf 1548461) (lf 1080983764853276696) (lf 1548461) (lf 1548461)) (node (lf 120410953392339) (lf 1117010363385823304) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306159701) (lf 105015977574460) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 83418980840616371454885892) (lf 13086818328) (lf 111056043720752) (lf 83418980840616371454885892)) (node (lf 101717107957927) (lf 1008898681950601256) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 765686709819359240) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 6789032397843495747592) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663780156267462668) (lf 8264898028930557345808) (lf 7748542345840383574084) (lf 85837127663780156267462668)) (node (lf 1135011022429847708) (lf 116559910174766) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827023) (lf 1099000914021089292) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 9002956938666584981512) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 40134926082057) (lf 3522871) (lf 945837291111579668) (lf 40134926082057)) (node (lf 57728185999399) (lf 94562832187416) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249052440094292082700) (lf 14362001480) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16175161517) (lf 127556167467056) (lf 16175161517) (lf 16175161517))) (node (node (lf 11745222791) (lf 3539297) (lf 1098969576328790054) (lf 11745222791)) (node (lf 26941189365801) (lf 85766739230748) (lf 26941189365801) (lf 26941189365801)) (node (lf 46734814781461) (lf 8855419053356566134862) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863572) (lf 1004423676336767044) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12282159251) (lf 1597492) (lf 9002857882564526833714) (lf 12282159251)) (node (lf 66524279136281) (lf 8855392010868080934952) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 1004411577682149384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227422780) (lf 6936723444023752441864) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270359) (lf 819734300642934800) (lf 8560280150977884684358) (lf 270359)) (node (lf 1728707) (lf 1080963973643681844) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 891794096455729172) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 7231871351402665394188) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597587) (lf 3326229) (lf 6936804511016068513804) (lf 1597587)) (node (lf 1564815) (lf 136349106503696) (lf 1564815) (lf 1564815)) (node (lf 127008023044231) (lf 1008919572671742004) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 1004406082137194534) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033517067) (lf 3490121) (lf 8117414150532183326740) (lf 5033517067)) (node (lf 58827831894059) (lf 102259413696536) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583965263) (lf 123159664394326) (lf 7583965263) (lf 7583965263)) (node (lf 16040911023) (lf 1099000916571226162) (lf 16040911023) (lf 16040911023))) (node (node (lf 87970662154376) (lf 3252619) (lf 1044928579018293290) (lf 87970662154376)) (node (lf 133603213631667) (lf 963856087936204828) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443416773) (lf 9298167937122211463254) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 945866978798223434) (lf 2039929) (lf 2039929))) (node (node (lf 6107127827) (lf 1008919579315667022) (lf 9002893914660080746552) (lf 6107127827)) (node (lf 103916399583387) (lf 131952938975276) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057693) (lf 801717705861644300) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 1098953083654111240) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1220741) (lf 3473695) (lf 882782498147827724) (lf 1220741)) (node (lf 417827) (lf 9150539902853831098384) (lf 417827) (lf 417827)) (node (lf 12101424440460528091144) (lf 131953610063926) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 108807751488355205487820872) (lf 1004406082405629994) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1946296333) (lf 3195219) (lf 8117513229723985657876) (lf 1946296333)) (node (lf 1417261) (lf 136347495497752) (lf 1417261) (lf 1417261)) (node (lf 62127843385361) (lf 981897974504865864) (lf 62127843385361) (lf 62127843385361)) (node (lf 7718199347) (lf 1004423675531460664) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 3383707) (lf 1044938474622779440) (lf 1220629)) (node (lf 64325255864341) (lf 6715389554328785485864) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430036119) (lf 115461539487826) (lf 14430036119) (lf 14430036119)) (node (lf 17249018101) (lf 134148203995216) (lf 17249018101) (lf 17249018101))) (node (node (lf 51129237069845) (lf 85771570872336) (lf 891816085681651772) (lf 51129237069845)) (node (lf 33538661785629) (lf 9298140892434703007788) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344028) (lf 76972189941772) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023647) (lf 8560172030501967134728) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355835527) (lf 3178801) (lf 747678907372978196) (lf 13355835527)) (node (lf 100617059360903) (lf 1080949679992307736) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 123157785346106) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960491) (lf 107758515421232) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140973579) (lf 3391835) (lf 6936804525309719674918) (lf 1140973579)) (node (lf 26941189349415) (lf 92369446043676) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605092909203) (lf 1117012562409111624) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305913909) (lf 1044940129527726140) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85771907383428) (lf 119859854393368) (lf 120952453726256) (lf 85771907383428)) (node (lf 135801968418983) (lf 113260972589096) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398212635) (lf 122604673695752) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980598971) (lf 630578719991365640) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638229) (lf 6420241635954756255760) (lf 1044942872669454404) (lf 103914654638229)) (node (lf 516143) (lf 131953073193006) (lf 516143) (lf 516143)) (node (lf 12987084341976450695200) (lf 1004396185324437524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018097) (lf 666609713886167052) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 79791760605869320014209028) (lf 3359035) (lf 6789203541226405904404) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 100059182432280) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523139655) (lf 16643981384) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573144236) (lf 1004403883919212594) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 1187857) (lf 3178857) (lf 9002812842170206535722) (lf 1187857)) (node (lf 62125695688745) (lf 1080949679992504348) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327672045589) (lf 9150593980134220103758) (lf 64327672045589) (lf 64327672045589)) (node (lf 138555110105300) (lf 1098986074036666436) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 14429905047) (lf 589859) (lf 9002920932959310135346) (lf 14429905047)) (node (lf 66524279021593) (lf 9298140890235679752232) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 1004418174752014344) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 8560036922513145774088) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221199) (lf 954842291477315600) (lf 1098989367538090058) (lf 221199)) (node (lf 14228693186) (lf 589876) (lf 14228693186) (lf 14228693186)) (node (lf 1892547) (lf 81370236452884) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 6789167508031340363788) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155655) (lf 3195149) (lf 828739301008605196) (lf 155655)) (node (lf 1319067) (lf 7822239221555506102288) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 15033172020) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 1004423673115541524) (lf 7852597349) (lf 7852597349))) (node (node (lf 756683911430455428) (lf 3547567) (lf 6936804515414115024916) (lf 756683911430455428)) (node (lf 15637749927) (lf 117653515960344) (lf 15637749927) (lf 15637749927)) (node (lf 131405532717255) (lf 123159127523406) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 1004410480989077554) (lf 7584211023) (lf 7584211023))) (node (node (lf 44533509398541) (lf 3285391) (lf 7231970447087142141994) (lf 44533509398541)) (node (lf 62125695639569) (lf 8264979100320919928860) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832804051) (lf 9150548947436481200212) (lf 14832804051) (lf 14832804051)) (node (lf 7986667575) (lf 108858027147334) (lf 7986667575) (lf 7986667575))) (node (node (lf 84626873552489231146975240) (lf 14362894422) (lf 7305757431078695960632) (lf 84626873552489231146975240)) (node (lf 16644513974) (lf 11543150636) (lf 16644513974) (lf 16644513974)) (node (lf 6241869909) (lf 860268902083624972) (lf 6241869909) (lf 6241869909)) (node (lf 17249050845) (lf 7231889363602151653384) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 4630585349) (lf 3490073) (lf 7748461250260765179916) (lf 4630585349)) (node (lf 2214830097) (lf 1008885487811231760) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 1135026961187029044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 1004413778718703654) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3457357) (lf 8117450179329202356244) (lf 11476787339)) (node (lf 96218878664843) (lf 14362001432) (lf 96218878664843) (lf 96218878664843)) (node (lf 62128917192783) (lf 131956025983066) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323209296) (lf 1004410481391730744) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5570207763) (lf 3473785) (lf 846777889042399280) (lf 5570207763)) (node (lf 133053122240658) (lf 7896134290838605381660) (lf 133053122240658) (lf 133053122240658)) (node (lf 134705007206549) (lf 105012756471820) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710259515496) (lf 1044946171204460618) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537361547) (lf 774698303697911824) (lf 945857082321141816) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 981879282807144492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218715) (lf 846753702135431180) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 7231952413996934955016) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1543577607) (lf 3227943) (lf 891789697402585100) (lf 1543577607)) (node (lf 1409156) (lf 9298122862643030704144) (lf 1409156) (lf 1409156)) (node (lf 7181393995) (lf 981884780365283382) (lf 7181393995) (lf 7181393995)) (node (lf 108807751488355205353373736) (lf 1004411579963850794) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 95117487743115) (lf 3375445) (lf 801731996492890150) (lf 95117487743115)) (node (lf 1351112876781576204) (lf 1117005965339246616) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 63228026216531) (lf 981901273039798344) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 882810542942093372) (lf 16577880275) (lf 16577880275))) (node (node (lf 29138736029701) (lf 9663963152) (lf 945863679390810160) (lf 29138736029701)) (node (lf 31339772796967) (lf 95668786282536) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950549) (lf 1004379691844468744) (lf 16711950549) (lf 16711950549)) (node (lf 17249018041) (lf 1044956066809110620) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129237020685) (lf 9150287701274697891856) (lf 1044938474622943292) (lf 51129237020685)) (node (lf 103916399599773) (lf 95662343880750) (lf 103916399599773) (lf 103916399599773)) (node (lf 794719) (lf 990868890211549196) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 9002902895471056437256) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1122313) (lf 3309875) (lf 9002776801278559600660) (lf 1122313)) (node (lf 1035927981128999046) (lf 11274616856) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5033730061) (lf 954865381221662778) (lf 5033730061) (lf 5033730061)) (node (lf 1925291) (lf 111057050353712) (lf 1925291) (lf 1925291))) (node (node (lf 5301985295) (lf 3318163) (lf 7453367402570055188518) (lf 5301985295)) (node (lf 131403384971407) (lf 774704902646890524) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206032956583854226) (lf 8855392031758801862734) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434528969722038816768052) (lf 909834883244310596) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 116558702747780) (lf 13087637548) (lf 1098999263142838320) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 131952670539816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 860290892048072712) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 7231790284410349322248) (lf 16846119099) (lf 16846119099))) (node (node (lf 6936696433977169445004) (lf 774698305577123856) (lf 8560280149878373056580) (lf 6936696433977169445004)) (node (lf 565315) (lf 8265069182209072152622) (lf 565315) (lf 565315)) (node (lf 1153045214564941984) (lf 1004403881905946644) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 7748299120674179547148) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 76971183046668) (lf 1204357)) (node (lf 1826977) (lf 9664266256) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 113254932742196) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449944167) (lf 1099000914557960212) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 3293509) (lf 7748461254658811691028) (lf 1138699)) (node (lf 12416524425) (lf 12214255640) (lf 12416524425) (lf 12416524425)) (node (lf 1071978770998051014) (lf 117661971955796) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194347) (lf 1004413779524010034) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 3482023) (lf 7305793452179133595690) (lf 79724190736521)) (node (lf 1466419) (lf 117658213859356) (lf 1466419) (lf 1466419)) (node (lf 134705007206611) (lf 8855446078252865290324) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130743) (lf 1044943978019749958) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598984) (lf 15033983072) (lf 9002857885863061717048) (lf 10330428900450345598984)) (node (lf 1531963) (lf 102266124582956) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 1004393985764278284) (lf 6241869853) (lf 6241869853)) (node (lf 139104664395965) (lf 828737101985349640) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 7231970430594467725324) (lf 9463472261)) (node (lf 6509830161) (lf 7822347307946563190800) (lf 6509830161) (lf 6509830161)) (node (lf 57729796874311) (lf 102266795671606) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1004423674323501094) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3457359) (lf 8560181044298291658772) (lf 13624500363)) (node (lf 102816082649227) (lf 16643981336) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965257) (lf 136354475212896) (lf 7583965257) (lf 7583965257)) (node (lf 17248952553) (lf 909832140437930040) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013707411) (lf 3375485) (lf 101160438923312) (lf 12013707411)) (node (lf 31339638579221) (lf 8855392004271011168284) (lf 31339638579221) (lf 31339638579221)) (node (lf 12617996332616565440534) (lf 14965792816) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259417144) (lf 115455096930384) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698111123) (lf 954842291477086224) (lf 8117513249515194957880) (lf 14698111123)) (node (lf 1548349) (lf 8265069181109560524844) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 1004410478438940684) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 7231970428395444469768) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2617434119) (lf 3424553) (lf 945832893065330700) (lf 2617434119)) (node (lf 88859811084653856798556166) (lf 8855446040869469945872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 8265096208204882935862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803241) (lf 1099000916034355242) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 95118293049477) (lf 3359063) (lf 909818389160394790) (lf 95118293049477)) (node (lf 12684992683) (lf 1080981565829988376) (lf 12684992683) (lf 12684992683)) (node (lf 102158438002440724053245970) (lf 1135023662652096584) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 1004411581171810364) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980732527781374738436) (lf 107214061027352) (lf 108857020432432) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855654) (lf 92363808997416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16644751572) (lf 747672311309844488) (lf 16644751572) (lf 16644751572)) (node (lf 8389615707) (lf 6124949611188743929864) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127537679366701088780) (lf 6715371526736136437776) (lf 8560181070686570725444) (lf 85837127537679366701088780)) (node (lf 103916332482716) (lf 102266258800686) (lf 103916332482716) (lf 103916332482716)) (node (lf 1843423) (lf 1044957718492545036) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 990866690986868744) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 882786895388868628) (lf 22541666230281)) (node (lf 26940786663433) (lf 981877083783626776) (lf 26940786663433) (lf 26940786663433)) (node (lf 6241787917) (lf 9298167921729048674362) (lf 6241787917) (lf 6241787917)) (node (lf 16846250155) (lf 6375997488) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 3473761) (lf 9002893904764476096550) (lf 13892722831)) (node (lf 1071961176664260750) (lf 6862972507520915324956) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045651) (lf 9150548944137946316878) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641320661) (lf 945863680263340100) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3691192343) (lf 1008913530458210348) (lf 8117396152626348228658) (lf 3691192343)) (node (lf 66524279136309) (lf 954855485617012776) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733373595) (lf 1004410478170505224) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227619420) (lf 8559955857719852957704) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8117414155484147122316) (lf 9150359758868735950864) (lf 8117477228414757322822) (lf 8117414155484147122316)) (node (lf 1614019) (lf 954863182198259764) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 882786897200971796) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 747674507178983436) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3195157) (lf 1098955282677366796) (lf 1597575)) (node (lf 1826971) (lf 119856431841296) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 123151745351732) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927751) (lf 1004400584578973734) (lf 7449927751) (lf 7449927751))) (node (node (lf 2885804043) (lf 3342663) (lf 7231970434992514236436) (lf 2885804043)) (node (lf 1044936279962468488) (lf 1080963973643681816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092016033906830) (lf 136353669906516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 1044940128856637490) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724123619464) (lf 3277173) (lf 8560181056392919564330) (lf 79724123619464)) (node (lf 92487031301390908245950482) (lf 138548935098396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832804037) (lf 8855419057754612645974) (lf 14832804037) (lf 14832804037)) (node (lf 16577781943) (lf 111063492853834) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946378251) (lf 16644595832) (lf 7748515317645549535288) (lf 1946378251)) (node (lf 94905178124558541550600218) (lf 117659287601196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767837) (lf 76972189679628) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 74772159791112) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 8560136003903971360780) (lf 10000375941)) (node (lf 123156108116112) (lf 7896161305839299887120) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535120437257) (lf 117659958689846) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 860285396771553322) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1946263563) (lf 3211601) (lf 990873288056635412) (lf 1946263563)) (node (lf 1053937981860438154) (lf 117653516124184) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7583965201) (lf 138555109113976) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 945860937456959544) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 3506557) (lf 882808885621522480) (lf 12013756563)) (node (lf 64324987412501) (lf 9298140883638609985564) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650899) (lf 107764958093380) (lf 16577650899) (lf 16577650899)) (node (lf 16712130793) (lf 127550328922192) (lf 16712130793) (lf 16712130793))) (node (node (lf 8043618171440365453450) (lf 6346382602065745772560) (lf 7305793462074738245692) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 8265105209906579554348) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717661) (lf 909832137485139980) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056415) (lf 7305793433487435923464) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208302727) (lf 3326251) (lf 9002956940865608237068) (lf 11208302727)) (node (lf 127005338443943) (lf 10469212184) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982089117834) (lf 12482838586) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080093864) (lf 122607894986800) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 774704907278172292) (lf 3490135) (lf 1044926379994775590) (lf 774704907278172292)) (node (lf 1417357) (lf 1117015860944044056) (lf 1417357) (lf 1417357)) (node (lf 133605092925651) (lf 1135024762163740744) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306159669) (lf 103360469008444) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 83418980840616371656237060) (lf 113262784528408) (lf 990902974870536240) (lf 83418980840616371656237060)) (node (lf 135802102669491) (lf 100066832859176) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 1004396184519131144) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 6936606350433440595976) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736230924) (lf 8855193839290336739344) (lf 8117477227315245695044) (lf 85837127663781805736230924)) (node (lf 138551150084252) (lf 117659421818926) (lf 138551150084252) (lf 138551150084252)) (node (lf 1843297) (lf 860278798225293332) (lf 1843297) (lf 1843297)) (node (lf 17249050873) (lf 8560280116893024223240) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 79791760605864921497911300) (lf 3178809) (lf 990873288056373268) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 95661001654296) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495245659191197708) (lf 14630469704) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16980467885) (lf 127550328922160) (lf 16980467885) (lf 16980467885))) (node (node (lf 13892706439) (lf 3162467) (lf 9002956955159259398182) (lf 13892706439)) (node (lf 26941189365777) (lf 954848888547082268) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135158293) (lf 9150566958536455831630) (lf 64327135158293) (lf 64327135158293)) (node (lf 138555110105330) (lf 1044942878508122180) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14429642899) (lf 4832264227) (lf 882803388868755506) (lf 14429642899)) (node (lf 31339638497305) (lf 9150539916047970631720) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956933029675162) (lf 1004413776705437704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050675216444) (lf 7231871349203642138632) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 270351) (lf 9664102416) (lf 9003056051943247773766) (lf 270351)) (node (lf 1613893) (lf 1135007169977434164) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1004411578487455764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 747674509326467084) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 873778601320824964) (lf 3375385) (lf 7231952416195958210572) (lf 873778601320824964)) (node (lf 1826959) (lf 138548129792016) (lf 1826959) (lf 1826959)) (node (lf 1035945575865442498) (lf 1008922871206674484) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577798375) (lf 882810541465698342) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3244363) (lf 9002857866071852417044) (lf 9597722763)) (node (lf 90067113590792198824411146) (lf 927843783054671896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465169) (lf 131955757547606) (lf 5436465169) (lf 5436465169)) (node (lf 16040714415) (lf 860290895269298232) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3375481) (lf 1098971775352045610) (lf 1204243)) (node (lf 133602945163411) (lf 981870486714122268) (lf 133602945163411) (lf 133602945163411)) (node (lf 14295802005) (lf 8855446081551400173658) (lf 14295802005) (lf 14295802005)) (node (lf 66528440393785) (lf 1004418179181199434) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6107127819) (lf 1008922877850550356) (lf 891813886658396216) (lf 6107127819)) (node (lf 138001394393259) (lf 136350985551916) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369941) (lf 1004400582834143244) (lf 8389369941) (lf 8389369941)) (node (lf 1007727) (lf 6789203534629336137736) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 7748515293456293724172) (lf 13221666949)) (node (lf 11611218053) (lf 9298113855443775946768) (lf 11611218053) (lf 11611218053)) (node (lf 12101532530700077023240) (lf 136351656640566) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 108807751488355205487820840) (lf 882810541734133802) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3020038157) (lf 3227987) (lf 8560235087493820203028) (lf 3020038157)) (node (lf 33538393350187) (lf 138546787188760) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192721) (lf 1008919572671742024) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 1044940129259290680) (lf 16577896691) (lf 16577896691))) (node (node (lf 29138736029715) (lf 3441023) (lf 1098981670956531760) (lf 29138736029715)) (node (lf 64325524299797) (lf 94569274638376) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 120959097626716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114409) (lf 134155384815696) (lf 16712114409) (lf 16712114409))) (node (node (lf 33537319477269) (lf 702640711539064848) (lf 8560181066288524214332) (lf 33537319477269)) (node (lf 68723570810925) (lf 8855446056262632734764) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232520860) (lf 122604942393356) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023615) (lf 9002893888271801679880) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 7748380189865518874644) (lf 11208417415)) (node (lf 127005875364007) (lf 774711497837576216) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432453) (lf 131953878499386) (lf 5436432453) (lf 5436432453)) (node (lf 7181262891) (lf 122608700391472) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3440987) (lf 7231952430489609371686) (lf 3154255887)) (node (lf 61026184060971) (lf 756690504137375772) (lf 61026184060971) (lf 61026184060971)) (node (lf 133605361344659) (lf 1080987063388209224) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329169461) (lf 1099000917242314812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954848892909928580) (lf 13087506460) (lf 127550328799280) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 116559507521576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 860285394489851912) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 8117197971152999383048) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682645) (lf 774698304234946576) (lf 1098986069003206724) (lf 121506840682645)) (node (lf 1564859) (lf 136351119769646) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095471648) (lf 105013292957716) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018081) (lf 6789068428839538032652) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 92918464454791) (lf 3506491) (lf 6936777493816350752788) (lf 92918464454791)) (node (lf 57728185999369) (lf 426008) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197556295) (lf 16912449608) (lf 61028197556295) (lf 61028197556295)) (node (lf 16108044460) (lf 860290894866645042) (lf 16108044460) (lf 16108044460))) (node (node (lf 26939175854093) (lf 3211625) (lf 6936804527508742930474) (lf 26939175854093)) (node (lf 62125695688721) (lf 1134992876326256668) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135043605) (lf 9298167932724164952142) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 1098986069003329604) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 589891) (lf 1098976173398556722) (lf 963870385950048390)) (node (lf 11511025036863824265240) (lf 9298239969427482083368) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555817045) (lf 1004423672310235144) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599005) (lf 9002758780282980319240) (lf 16980599005) (lf 16980599005))) (node (node (lf 778267) (lf 981863889644191760) (lf 1044956066809086032) (lf 778267)) (node (lf 13222035588) (lf 13825065012) (lf 13222035588) (lf 13222035588)) (node (lf 1990891) (lf 122605479264276) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 7231889365801174908940) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p36438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15da2bac5d10ae915e62e88578a4430fcc91045e78b9e179a213c3f1084d4c461fa9310a4db0f84936536380760ffa294c03f0a514d8634a86b0a6bf049418b92b902a94d7608d805b04c94d6e0c5935991da208e4928822a6af04c40b253558ad608829a9c02d07f5213e492884e91af21cc47988d690e3249443853518352079a9a7c261269b002c122534b8dce4d261fd888f123143be09290f6a0b7416c87753478a3602329a2c81b123118ae31586230e954d0e3398604a68306cc0b0442780c618b4213533f81ea03c400f533da5324c821fdc3e707f54cee0088242a42b06c490a533986020c0c50d50eb8eb616bc3c9505f954230c41b88b5a89cb0fd4272505ba0b6417c27f90eaa0b713dc279905aa66f0f8c0769256a66b00cc12153338c46090c0058266a3c313dc8f051e389fe13dc8f15331836603a4110532f8fa6165c990932d845223d40e88837910e20da995c1a10eaa13142b153298eba0e9a2f0c5c70bc1100601a8400a64f188c32b53258d221a3c302532391da248e4928922a643171c11485970bb90dce1b98a6706ea2d5a1b9c37d06e62a3a98fcfb51ec207147b752038c46194a8f4d0c323d213d490150f787ce00b40a992c707f5139636784e4987f30fc55750efa0c643dc27a90eea63b383c7a184f51e0145968a6907b09ea4592272c13b09c94c6e01c82d704850ea61ef83a8a63300cc02b808290af221442b4c3f96d20dc461f53178262139a98ac5d30b9e1532989c05704cd4c462e885d309c14c3e31586270f8d4c3615283a6862f08f418b530b85fe2f7a984c3f502621392983c75d07514a0e3ec9282a60b0fd427253038cee1812980c6130096190c03c92ff920620064738800a5fb00c4044515387e2188421146b9a2a6456423e91608c33188c131434d8c321ae41a685f704a21fd447d43ab87be0eaa97dc3df0eba0eaa97cc1a903d94bde33880af05714bd63e586db0ee54bce11880cd02310bc61f182f0a5e3182432152ef8476024c14f52ed85da4bae34e86990c094ba621c860907f54b9e237846d08c6475a972d2e51f1e041480352e5820e04247aa52e3a4524b8c5f5837518154b8e9148a7ea5c300f40ae52df84fa09bc7fc52dda19a09dc8a552db87be1b0436283aca5b30f7c36086c5074d4b5e11d809d05454b5616992d0911f239c44752d38082091240dc8e710354b4601c8246a59f1d0c1c652cd8f1a1bda965c78f2593146437e52c791222076442881ca58b010412152c38bf217ec3b452318c5a48c2960c14b03a1124e2e780ef09254afe34487f6921324c44998908a57b03b408c52bb8b8e1f5425f85dea573047440a52b7a52a1f5c3e352b587e217542e98426a52708d49494865813a0a8208ec92b10c9045e08e820b022d4ace01e8244a5630bf44f952af81de0452956c6050dda19ea955c13b09d10d461ed8350a5531fec44552a7804e008c81e52a586aa48c2951c01f246a0c7c1b152a18072090a94fc0a508ad216e49e885aa53b083410e8114a537171c2ef81cf253323ac94bc933105d4a563ac87570c094a4e076811a81b319a435040d581aa003406c5291814a1162947c66d08aa1d7c302528d83361592924c5d501f24922945c0a508b54a263af84d90aed4a1e332867e91e323cc478528587be1d94941c68f0f8d4a062e883df0ece1f1a93fc6f30f2549f6367813b064d07c635f86050e161be20f7c1ef040e07c293dc33709fe04940aa52798c36014420a47fb925a1fea93bc75d0f8d49d60c59273919e24f440f52718fce2222937c7910d051fbe3f789170dd149b638c817d06c549ae35786ad0f8d49a627b812702a9499e11482050bba20e449e88e89033241c40c52658e661cec3e3526382e21c0c930c18f24bf1cbc92ec82711e624a292dc52101194966105820905e21eec1b252578d2a0bc20b3c3db02de1c141a9872f10de24f448f41618eb615da046c167001e0582045c08d0016022a92ac73724a31d143e3435987e64942145c62305160d6402f8266a4a704b40ae52518ce202bc22c524f85ae402a926c765074d492e30286a10d821f1a096c12d02560882923c86512562452421d2471085492634f849285df0f8c17748938baa1a7c24b484d8baa124a3fac7f510991f9e3f38892a48f24ac47e48a7921e229a294c3ef0a512146495885091831fbc46052458c26104a47fc6430fd71fac47f48bf8c8617bc37048958fd6225244fc89f123a22fa422c92d1089490e16a90088a5314a420042eb87c60baa920c51f247f0fbc200523d9256210a1ffc3ef07fd215648e8854a4771854321523991de204e4878812a46f05dc0bd801ea46b05e40ba801ea4671d6c0d58576a463018c133522f90fa24f449747f791de1fdc48686a8a45b04bc193522b80fe020400f5229a4520dec1b78a8ea45330fc1b68aaea44f04bc912c6c5064d488e104821103d94696911919908ce4692911c46908e2464a910c1a70356116a90fc6070e461b828b9d173243e45b419a91aca43f0cec196917ea2e745cc8c4833123914876105821303d9486e27c84ed236148661aa8386a42f17ec18e8268a42b1ec43d482ab0755484e4ca894b05fe25ca908d20b241a483e66f84b51451483625684b1093228ca905c4af0966127465f520980b6017c11044038076100a903c03702c9) (ReplayFast.packedGroup 6 0x4d9aa14c2130235509e0d585a903d950960978162a84717fc37c541985565062a10c033048d507e46e88eaa7431f6c9d0541d8f6a4ecaa0dc8cf11d21782a0cc31b003d505e14282eaa82b06940d3922aa8270a9497d439783320e5aa08c1a5034e007a1cbc3bb072d503e0b7818e9077204c41d540d91ba22aaa05c1a925f54d662f0935903215026098850d02c5501e809900b08ca4032a02c7110f8d500e22194018d1a120a9ffc76107524ff636487c6a7f700f412353e783524f9a9fcd3f908e211a48a153f9a292119c8ab53f78eca0eaa95fc7d5257e17829fac2a52766084c97d53bd87764ef29f9c7f327e323a42ed53ef85a203529f6c59d0f9e177a9f5c2a50f521eb41d5821327654fa60b0927d260d4f9e15293b327cb1ed41d553e383320e5e3a88396a7c31f842f353df8cce0ad29eec25306ca086492b53db91a614ca9ecc775126e23c42ec53d7845e01c49eac5e126b2063a9e9c36525c520464118810a7a30fe422191d2a79f1d549e6c4430ac94f2e04080cb022d4f2691a8364a78f039c24253c58ece15ea9e1c19503a14f0606580c7003d4efe2bd857909aa170a9dec1990b3a08a44759297017a074a9ddc00f064d4ee601b80d0a76b1d849da53b781d6046a9dac1ad06420eb29d9c2a505dd4e4e3e685a303361d3c2218775272615929d8c8db10594ebe0da857892731dd441bc83712714eb63a88774a7570c6c1af53a981da4bca9d3c05704c94e963e7859926034c042ef53a38c4609929d0c2330b6a179a9cfc69301de1ac49b58494a73b06ac2bc539b8d0e120a9ccc4f723b14e5e3168424822b084c08a53958e9e15929c9c89d126d4e46117868726eb4dd4354538f836a1d9c2bc538d872e0a64177538b81da0bba9c4d29903a54e1e076936ea70b45242369012a70700bc9c0c0a501ad4dfe0e992990bbd4df6343840709094dee3f28888858f030c1635379806609129bbd29710414dd69b885e0a6e712648f6c443080e47b221fc407087d4dc64788910a6df1a54177536d8d3e0bba9b5c6210cad4da616992a0a6632304446532b8e9e158a986d36726031dd4976c90711d54ba63a78774a563223c41e485790ae20fa951c05300aa088247cc20511f14a6e34984948107004c041528f8c164d2a946c74f122d4a0e34986b0a4ff1f3c93dc59d26cd499e279906ea4b31a54176524582761b3c1944c3f801600540b2494387c24a8a4a0c5c724cd22fe30388be869b08e41a6493f87c64bb249ec433260124ee114929a8bbb1f4c2ee416786ea059a499c5d1266124c62e4932a925b009c974492b8eb24a0a492c3e326190dce1b98c3e923b0c1c95848658cbe219248bc5c92519243e106925891e70fa492248e787e64a3a471c02d24f5221e3eb927e862b08f418a42a384760a8a150c23b0541113e1f5844e8bbf171c2ef440f87d2103a20ac3e908290d4e1ed835284a308e4128424d84720932127c239049d092e11c824a869f0f6c1a742e187ba0b8214fc23b053d0c6611e8318899f0fb4267441187d21042209c3e90825132e1f684ca89a70fb426944cd87da13322b2c5c90ac9120e2e684828ac317242b04839910e20e2440c887110121d644388749053221c414420591e60812466c8f3119920d64798834916323cc458489d91e6238a442c8f31139209e4798826801322140044863910a218a401c885100521a644288688fe3239c3f8480b91ce202a461c8e711852436487890c915f243c4574859921e2162465c925119521b6492886c91a72494469489b924a226a483c9331261237649988dc919324cc46448a592662292435c93310d5210649e88408fe724f43f948db927a236a467c93d119d22a649e88a890fb24f443e486f927a21ba47dc907122d220e483888290f7241c43d41a3923a068a42fc91d10bd202648e8808916f24b445b4879925a21e22fbc92b0bed1f9649587e4917724ac45d47a792861e9a47cc9410f4d23de49f87a6908324ec3d345f791ee17da41fc8fb0bed20f647c85f6840b20fc102483b907a081241cc841040920ae41d82048fe720e410241a39056068a004c7f300111fc63f880088fdb1fb400447e98fd200223f2c7e5001120be11485c70bbe23ac499882f0332074449887510ee623a449e887d066e0e561ec8394872f0f641cb45638b92158a298c5cb0a6114be2e5852e8a67172c29944818b9a1202242c5cd090913461f684d0a6cf171c2ee45d98b8e17622edc5c70bb54d062e89340a6cb0a1499a5333850e4cca994c3df265110061f7840082c317440b05319850a4c62201c3ef08054c1e1ef9306a62f0fd498b52a58c5a4a9295dc22f25754b5e32f92d6a53f0fcc94f52ab8d9e4aaa945c3f325154a461f99290a4f30fa493c52898ba24a2292bc3e324ad49361ef924ca46716bc9195241807e4902176c3e305d90bce1f182f2892f175424b45738ba215ca1fec3ef07f911761f9845c88af0fcc22b445587e61152248c5d50921123e2ea848e892b175424a436187c20d821b2c3e106c90d9e1f0836689c30fd427043ad87be0eb21d3c3df074d0e961ef83a489d30fd427444e387ea138a212c3f1084914fe2e9853e86bf0f841af436387c20d8a211c3f10845107e1f8841e88430fc4210445987e6116222dc3f308b5139e1fa84e68af717442bd45778ba2)) (q (ReplayFast.packedGroup 6 0x38242338f2b1e2635c47228e610e460b0408189ee9e57184ca6f86410e461a8c9438f2a9c1336c46e8872329bd26ee4dd95451c9a53147044f0f8bf21a02704ce9728f2091c73a8d81043a083401e80391c12372c08981850582040c4d34e9787c20f8c130800b048526ee7a68ef72a8a393411d95071e1e53146c0842d0096009c1f3821d041a0af416a82d71dba372c73a81130126040c4dd80770ff21ff440187e51012224408f80c507f606e40e284eb1c1200f40b249bb9b9653146c081031dba0f7c106821504d609e4a858ebf1d2e543c1c88e0903ce07144dd42b387be0f841f182b52a060aca7a6d51b29923d347269545859a3842a64c3e107c60a0c9a74f4daa363bdc3058f4d2a0e3c3ca628d81085a0f7c75f951f1d2e2fec76e82d52991546ea62950707c20f8c30486071dc235ac219934f13bf53141418ea31cb65514aa38e111c7e396c10e820d1c3e091ca8d8dab022600f416089df065e37b2aa3c2d5059a3b1c71f951b17f70cb45fd5545a98a35acaa2810305ae36aaa62c2852989551672d93651ad6040caa1ce1f1b5555062fc867aaa7f1bd4a9ec5ff0cf554ee0b8948b2a7349740c5553785fe2f52a9ac6a30c8154ce3329290aa631e2c37a552f8ace1382a63d4c7169543be27f90eeaa5b012c03c552b8e46302aa94c10300ed2fee1ef839117f5549e2ff86f6aa4b040c402c7e5100a031228ac1310a2a4c126edcd871bb6377c08180930189548e005801502c5542e1ef83e107c6098413180152a155486025818500f1547e1ef83e107c6547619283230bf60054134551b87be0f8477e94f51d05546605182baaa2f1c7437c551587be0f8ca89c671015e0aeaa88c00b07fd543e14192b2aa1b003c91f550b8bf60caaa84c04107fd51e61418ebe8f7351e49068cbf093e289a289c7b9042a144c2918576aa0f0f841f195058c5a018c13455038bf2004c13455018cca4a2aa7fc08529fb004c0684525807e149491f54fb8ed6170a207c613081d53e629a94f780b21092a73c517247d4f7e29184029c670f7c1f08e2982761b3c1954e1b8cca19ea70aca1d05ee2f7a708c3df07c64f7a6ebc153268a1b9a6c6ce1107be38a46c682d507a1363670f8d8d1bae083410a8e1b03ce071457983df07c23852714cdd707be0f847148e1b29ce385619f83331c663854a7ac6c50649539e70f8d8d1bae38a470d81c5041a08540f38af29c53387c1ef820d042a0b543c894e69c3f0b5c9684e11807a091c70f8e3307c20f7ca2a8e15059a384416a8e1b066a0e445fc4e1f807a091c16b8d8d0a52387c2368e28a9e700640b154f189d60ff2a77c749070d53b61f094eb8e860e1aa74c78b0df9539e0f483cea9cb1c741c354e38866184ca70c04b0829537e215861325e1537629a9308a9b714d4a6cc6210849535e35e8129099d53560988162a9a7147420054d187be0f8419194cf801e0912a66c5fb0cad00d601a83fea9971adc37354c98f1a0f4246bc8d70a65531e5a6837114fd53161f083e300ae0982a61c3d90ea22102a60cbfd076a315aa5fc5fb0846137626e853ea7fb1b349fe5439803e4cfca1c54bd817a089c0e954bb8fc252e611a85e6a96f0bbc17882a904ae1812a5ac7030e4d50060739400a9671c0c0b88532a96308bc070945d0bc152be0da87670aed514e3e79452a95b08b403884bb26b103ae07480eb003d52ae05b819703a552a61e492faa94f1c5c1b354a58f9e160c2ef54a38b02110c24d91faa94308bc25d85e0a93f1c1c0b98352a93b16740e9549b82e21c0c29852ed8b4623d249cd2ed0ef123d61dd893890eb1784a4b887511e95266114819b0b0a4e269c4936682730dd409c549786ea05bc3828352970318d45c0549582fa14faa49c74f26015246116818ea9171c0c395413982de522a09ac139026a0882a47c4d50aa12cde2cc859b0b022cda598c5990b36164c598548d801a004c044548b8fa64f5611693d4a913002c00980d6a90f16a42f3548583520eaaa41c7610eca1812a07c071281d520650e84a9191551fe34f80f9092951260b99448a8fb028ca3dc667056d502e1e5940aa8f3126c25a84ad144151de0d49306a8eb1b1437c54738336162c9605471a4720432a09c1a9282521ce0b98707040a21cc1a8546f81ea0974178483b90760432080c19907b2089c08081cd01fe040c4158823030d0406418882d10461fcc0808186a8c7518c0d78322a8db0124128544b8d3e512aa35c071031d518e93e9463064951a633782b8a8cf050c11281d0a8cb209c43954638d9a15daa30c0310109517e0ba835ea8bb120ca2dc8af11dd51661e392f8a8af06940ac81e88f4f05cc3d35455825e0c8aa29d36728a34bb43b947a78b960f64383831106a221d43d34be981c2037c5f453018f9e4c02a27d33f05e151361fa83f30ae9512e07c82f0a8931c1c1a852f7a4924bdc9b65447810a511600a815ca6ef4ddc0e653dba7b622b2a21c839116551063d487ad287f15e4a1ec213109950ee41b81d290ff20d443f493983321d4449c81d290230644408810a905f16744175439854e0bbaa1bc2130af150ce12982ed05d61eeca19543584a60bc4a19c21906c94f0e152936d81f24db20a0c141278550c603382490c620a5a9f0c23327c150be05782b6a85b1d9415683aaa7ff0f7c9ff542ba5da) (q (ReplayFast.packedGroup 6 0xfd495552cda59a55e6135956b85aa0902966d57d2ae21824abc957711122244445956b247a047440e88030fd63724ab6957f1b164b346d182d504820a3c1418d991a8e363c30a80491e5719047958076a59b1c743918dd50f1a4b3437e86b30d861b142758dc51b3e049c197831706ea054aac1c5cf0ba6560638e85509b6b36d42138d8eaaff146cab9557d805a362cabdc2d527f555e6abb956b1b9255cc275851b07f600b46c555778ba21754abac66508a955ce2e785d10f2216e2ab8c5d30baa10e42158d471b6a55be02c8420aadb18242e985d529be36d42138d8f0c2a190c21c842100b2351aab5c46508e236eaab4c7cf0ef1559e3b381b50755501e16c80d4a7f34fe4a0346bb8d761d4418c55658b321cac9919366a72f018c9cb55638b8e165436c85dd2ac34c8c39552778fb249da08ac2070229557e028824eaabb52bc2bb81ab07a5556e4618866aab30cfc0e29268aaaf1d6c2b955558cce0b3c34055538cce19faaa8c7150c09553e3328458aa9b19c422d554b8aa6550caa4c7dd0f8d551e0d5857aaa87154c386854aaa53184c219804b082535c630984331ae1546e1aa8266aa331854a36550b8c2610cc3215507908a1fa2a81c355064d53fe38e854ea9eb1c64a4a54d1855606c41d2430b849e0c2c42f8846a99300dc0b294c58032035aa3cc567262d4f5e25693d6a69f0c6447183bb0dd14b5e00c80d29d87079476152b98e864b2a761c3df1d854aa609486bd09a13d3633286809e570bfc1274f138f161bea770c7430df13b363a186fc9d870b641e74ebb8472025c02680089c8b155c2684e33824a00b40a992b9062d1fd63fa88909ba317bc18b4dc1805a05526c8c26d1c89361e0c28eba9a8739846e8954307ce3944719829d2a8a387c6e08d9109e6361c6d094d104d60a3c1488d431b963654024892d0c2a0b74444923d049d361e6c3833d2a8a364414e83e31b2a0b745e24ebb887243da75bc29d07c63ada6e8ce1f1ba13ade15f8e089d5300bca7f4e97801e00640684e898f221a021c5c3e10e920e2a730c3df07c253d2728c3df07c25152722c2dd0611382616e8b829be713cc3734ddf8e461b9a6edc3df07c6199ca8c4db78876184c025864100ee12ac2094d71809635c26c6c07725fe19026b8c47d0825357e17b8bdc9a93184c3204bfb85fe29e24f1c6c32609277e28e923e853b36341f083e3053a0a1c30c49bb98620dd463e45158e7e1942189d2a907f50aee28d81628567009c1fd92a900ed0a76a848d8d2a0e0f841f194c51e9a26ec14e82bd0566352413582831d46358c754951f07ce278c309804b1cf608f46af87e7082a14b415d865b0bf217fc2fb82690d6e1af400a8ec31d6e142c98242bbaa0e3aa46b1804b0fce1054296823d1d46009c1f383e107c62fec76182bb011e004c3f28269025217ec75b8515024a379215dcea90fce104c23d8851047a0f7c1f182bb13be116471c85f71d5e027496b83130fc92feea838ea91ac6012c3f38415047a3a8c01383e70d6e2fec6f285f713be14b411e8d632a0e3aa40258ea3004e0f9c1f083e3011e004c00c82690bf61f940948eb70a1a4c126afc0270ff20b5c6b84bfb8d6e08f41f3812509fe0fec44487e70bee1f9404789df87be0f8c15d8ea91c72104c32f847b08b23aba4a3c5070af10ace1f083e305664d3a222c27f004e224444588030fd601e41ba92f08567541ca6289bb0566278c14e951f088a357c16682d51aa62fec6b34445853a547ca8394c513760acc4f184451d120b3416a8e4517f63b32222c29d2a3e09aca6289bb0566277c7a6821d041a36dc72882d70226366c2228103128d36de1598f4d298a26ec135829d13be08f416b8445804e541c4f18db707f6376c2224db78c260f8444587eb1bbd11161f084eb1c12012c309802707ce0f841f194df127a23f40c287e71b0e104c0b1847b023e006400a87e504d211142fc84591b6d376e309950713c60f846ed8ddf9c124bc26edc04b004e0f9c47e89031002223ca96807707f6061408180b509d6377c3f2811f02c50ace14e89bb298a541c7708d6b009610cc13f8d490566396ca8f89031d0620046ed8dab004654a26edc2d305963b1c5fd8e3e9a930f841f1934e93bf0f841f1800b047e098214ec9bb1e9a5314a838e9704d60a0c14e8ea31dc235ac02584330566240c4008247004200f403c81851bd90acea838ee1298a35ac219861305063a8c1358f4d0c861c8c4ef429daa0e53144f1829d1d2e0a0c6a482b3048d36c61ba8b8c8567009ca8394c513c63a5c141826b05660f841f1800b007a00e4134860d1ae23c4c38e92f11206202c6f98db1017a02fc0818ddb2a4239826d8cd872a4236c26f9c07700fa012c0c28df29ae33aa472a8da1009654a26a4d4c51ac6091ca628d590566354c01e80391a92350ca8f82c11abe0cbc5c349e3885610e46b8429d853a0084123429d9006241415994c52a0e3a5c1358283053a278c75486130c821a8c341867f0f16199475d84651d5d278e401890513c53c4e1f092e293c70f844f18e098e3a4b8a4f1ce9704d60f841f192f10c1a09a436ac00b048d0a76401889107f61ec43df874b25a224141f383df043a08341f181131c123b0c6b18ea91c7239546d0861329be08ec16081030daa278c4ee829d107d382610e820d0226) (ReplayFast.packedGroup 6 0x1854af58b532b762394adf8439004e17a42f7818501c613ac28c850b07f656d4afa88891122049c45d881d09a2163c0a740e3830a184c30a8b532b7609fc47295bf0872009c69585e90be217cc2e785d10baa562c98a95f50e3a13d409383fb159a2b0456588891122222c071881d10061fac0a780790c8e066c2c280470faa2502472c6130c2a2394af58b532b7634e628e83fc96a70d3c318833d2bb9239630695ef0c2618545a5434f8c2a184c472834f2b7e1834af78b4b9c4a0a0c969434f8c261854af6834f09d613fc27a95bb2b1657d21a7c8e50c2618541a795bb11ef1d0c9e9434f8c261854472860d0ba617541a78439083e3544712828f0c1f00ccade434fabda00b4309861511ca184430785e90bde18342e985d526961c84319834f083e38921a7c02d07f6223447d86e926960da469585d30b8a1754213828316a623dc4388d391d160d3c1aa8b4a9a7300b41fd8889023a049418b949721ed2d4e14185d10e9e2d4a695c5d30baa34e42138d2a9d9f3b3c2138e1cabe33a2c2138e1691cb185430995eb0b9e174caf8957111ca3544af680252bea049caf955f58ba6175471684271e1557b631895dc91cb1ebc2e785d30f7a18c447295f12bda5704ab886132b4e3c2cafb95f5024e185430995a70b9e174c2a8854b0de61464ada95f902aa07240e38ecf2bf74b546da55f98bde205445d84d10b02163461555f789d613d420095beabeb185430986312bba00a40168db526c656faaf8c6150c26183410d87bd06c657b4ae095f11c4a57d401295f71ae957d630a86132be2389410d87bd06c61834afa95f7850a4c4aafad5ed2b82184c30a95eb2be23a2c09285cf0ba63544af9c54b030a184c30a85e90bde13ac6c381532b7e206c28e89191bbe56eaaf8c60d2bdf174c2ea841e9aa3174c2ea8d75084e3542af6c5cf0ba657b4290854aabdb18c43d785cf0ba61ef447255eb8ba6175475684271c3136d62e985d51b6957a691e87f8abcf17fc34055e18e865782af2c803112d57862e785d30a4215226c7cd8f1b5d277e22f8dfa807700ec4ef55dd9c3e5772aedd5db2bba07842e785d12bc216eaaf1c21f041e046aaf0c51b2bb55776aed8e072bba362aaefc1e3011957766c785251b5d576e70395db1c3e362aaedd5db1c3e3722aedd5db08ca387c9208daeabb755dc70f8dbaabb3142cac54e478a1e562a709ce47084e384aaebc01902c9575635a86e69c0f55dc7035573825e0572703ce072ae6574e28d8ebaaba31e442df55cf82520c62ae6cc5f05fe2f3aae5c615009209dc12755c98d7a0d1c18b444588721112ae3c6670571571621c842b086a3c24ad38d7a9e271b142938f129e73173c2e885231e523ce2adcc5d30baa544421055739c0e37ec059820f042e56e40f395c50a2e55caadcd5b92b8b119c6f855b98b9e174428b85ba9c0f56e470355c18ba6175430a86131bb2109c6fb55b9ab72147c75d55b9ab7211c4ae055c38ba6175430a86131c4e109c782544384fa39ca264d44309051036264840d0fc957062348ee8ab7f174c2ea86150c26157671184271dc9156e2ae855b11f156f602b8088ab77174c2ea8e35084e3c52adccf231d76147c2338ef4ab6f00fc91f55b58ba6175430a86131c5e109c78655b38cce19f2703ce0708d237eaad8c5572551562636293df825e0ca29b8c2cd27f54d1614793789e9317442ea929e9e734f7c2e7820f042e174429495889e531e3c2dc441380a2186c2094efb8d6a4d149344dcf9b9e3becabb8f2908be3ce26e7cf391e92373c23193709e9317442ea929f1e5211847a495918076539a9f1c4eb1d77173c2e9854a91cb1d2c2a848df845a1f4c9b38881a6461cba35dc5d124d21ba40dc95908ac71adc40e860b07ce0cdc47181250dd21b9c112819b0d760c6418b85910ac60eec0b788df11ca21c44408839292e3aec9f155af8b9e174c2e285d10baa345467981732936038cad6c8d3105556ae02c92b4aa1b14242e885d32a1a138aad4c7432629569e2e985d52add5696358867a8fdf1fbc44655a38f16566628c9598ab43173c10782170ba216ecab981e6ab3f003c271559d8a2e0ff2acdc2d5048d56662e785d10b71565e2e885d5015e19c422e55958d8a0ca2ac8c76b0b7d561e2e885d508ae003491f40e58f32177a071c0e301ca1f92ac2d57b1c3e07a2ab8c5d30ba255f2ab6c5d30ba2175420f84210bf2004c22e53d38b9e174c2a85345a68a1ba29b8d5771e511aae9b886aaa59b0b741274d8f9b9e55c430492cd1b5256149e98d8b005a56341fd88891122222c91e881d0fd655b438e93152b0e56446ea85191b9207240aa83330672367c6d1838d070e48646c755918e3a1c8c6d1838d070e0a0c6c7c28f068a363ca8c8d46ab0f174c2e8811f024e04946e28d9f0d9e13a29e9cdcf2b224f4c96685cf041e085c2e8808d03da1e2c2dc53d3ab22561c6e28dcf2b0a55c430485cf0ba637549e984f307f6222c3f5956d2b271c742a655878ba61744ac355919b9e4b346d495710c12083c10b84eb0a3614842868dc903da37546e2876d0d6a4f4c1fd888d11f61ba419a8d9f2b1f04bc97053d384361ebc3de80271a8e4de414782851b461d2c9e9558d89d613fc27a8dd51b8a562e3619310ab13079c2dd55878262138aac2c26b1b3209f49bc8d46aafb)))) (q (q (ReplayFast.packedGroup 6 0x18c4aee809927c600b409383fb1122222c40e88030fd654843218d470e3a4b2c0e081c7029e0dec0aa447d882a0d3c13d827f08f9158e16482ee882b158c3a1841504d60e322b1c415069e02646b2827d1cad105670f8097085618241a786310ac6368caee809905064f8c0168d4707f62224448888b0fce200c3f584148c2307140aa4563812e10ac04886091c0e00a49f183fb11161facac18642882b024432186410fa21c7409e86d30b9e083c10b804b2a5a36dc20a818329164c54494851911e207a42f08ae102862d522afce1f012e10ac30495d90da60d3c0488dc51c0e00a49f183fb1112224444587e710061fac2af85630c8619043e880991afa012ca9684152936522c2f8c8cf123d158eaec8099288635f22afce070052025c215860927c60fec4488803069e158c13f855e8ac700a4a90855f813235f22aec2830489131e3e9949888fb02646ae434f8c6257742f885631c6a184435995170aba11f4711860927c6025c215863321ee18442b18e350be218c41a783fb11161fac2af8e2d0ba61744a6f86bb1a0e131c68546bb84361ef43a18e1906ca0dac62146338ac638d42f893e3012e11f4711842b0c620d3c30483fb11161fac10d87bd0c664c5438e874329be38641b2837117dd18462f893e318024f8c04b847d1c4610ac318834f0c120fec44488bb0aba157c71684d10be2224440e85cf0ba218cc0a781b90b1e18442de8e2e8c67158c71a85f127c6025c23e8e23085618c41a7860907f6222c3f593150e3a1d0ca6f83771c3118469f1809708fa388c2158631069e18241fd8889117615742af8e2d09a2158c71a858f0f1638ba2b1c5f127c6025c23e8e23085618c41a7860907f6223447d855f1c5a173c2e986b50ac61dacac986e08ac711f471185f10b9e17442dc85631c5d17c69f1809708fa388c2158631069e18241fd888b0fd6223447d8891103a157c71680910be238bc28c8e350c220cfc70e956b05aa1e4413595350d05184635a85cf0d7517c623e8e230ac711942b1447d88fa145c7178e2b08c2158eabb8e2688fb4f8c04b85d51c5610bcac38e2708fa32e22afd3e3012e18c4a868e230c120d3c215950d1c46174c2e883f52556385c2e7855f0a1638d419b86b72b024d2a2afd50d1c46174c2e883f52556385c2e785492b164c4438e8e350d660cdc9a5455d8ba6174409381251c5a55f470b4559851e02221a7c02d2bb90b4e15294a883833af46bf80dd804a548204bc0970c121574020923f012e181cadd86090c21025e06e8d510c62577404b81c1030a57acadc8b4a83833aec04b85092bea145c1f782d32b760d3c27580dd1aa218c4aee80250f5e1ef496981c1050657ac3a58723067a2a320e0c0410ab2389471781c12ada205471388bb1c890b4e04b823d8a3a3aea0e0c559029e07240e382470abe0b4c6da4097812e17542e984270aba387cabb8db508ce389a0dec79107ad025e2ae83e71d7613ac06e8d51125a223447d8891111210e431895dd0ab2009471286332b7606f478685072bea070404b823d21ee0cf419f95eb0abe0e26141956a847b38941f38ebb09d603746a8892d11161fac21c86312bba02440c295eb05060d5446b838883830f9c49688891176047421c83371b0e43dc0c085f0837b56ec40e811d0aba0f9c2758559027a34ac2e985c50ba215f429583f509864aac1a78097047a0cdc471934b21ee1ba418b81bd0382158c2ce95ae8c6738942ae83e71d7613ac06e8d51125a222c3f58891103a222431895dd004a024428595f50a3218cc78688e5030a57ac1418245001a25041c48355012d250645d85d10baa08f435e95b10bee3c1432d845c91cb15640a781c9038e57ec2af48d78e3a4bc413e8e648c6703746a8843901221c743a192f104fe57aa308c51d0ab917ce1e587928abb174c2ea855c8be31af418b84cf293e1c1c46b4559824e04942ac95f50d9e025a2afc5d30baa3b3a2acc5d30ba2047c09384e92be90376ad380dc869f174c2e886b50d6e57d49558096827f0cf4a9540e389ee1b9a048c60d0c2a184c0488d512b56185430980911aa203767128099850a4de2048c6312bba184c30a80e32b762394adf8439004e0d3c69586110bd217bc2e785c50ba213fc19b83fb1112224444688bb103a200c47d80972ae257d40488127099e053c26881b90336250431986e10ed616442df95b48123185430980e32b760d3c19b80972ae257d447295bf0872009c2f484ff07f6222445d85ef027e13440c186130c2a2394adf80e32b760d3c19f84ff027e024469581810b8a18442f78439004e17a41fd888911760cdc04b95712bea133c29988d91072157cabb95c2812f174c2ea95f0812310e401385e907f6222430986150be217cc02287e5012e037404c80910566570c6da826b2b2e4da471e40e381c6184c30a88e52b7e10e40138d2b0c2217a42f785f10be6174c2e285d52bc2570456084eb0a32142c1fd95b52bea222409388bb099e13442ab85592b86565c5658183030214cc46c8839008a1f9404b8e12959718543098ac10a1657d428c95b50bde13ac07195e12b82049c47295bf0872009c2f483fb111222ec2688559099e2244401881d0e8634ac30885cf0b8a053c2c289410c662b5a560d5a901c5250603e8079044e011c02295ad0a65038e31895dd0c26) (ReplayFast.packedGroup 6 0x57666af95d9173949d61819275173958ce1de8b12ac63050c0ea562f82862e1ab16c6352c4d58ae0258bb51a9158a62518c86ac4f1f54ac985e0ac4b04dc110525da4ba063ab11c7d509724f52a47d48f0aa55886188907eac3f0b74432561d8fa6586e0c7925d0e5558660be8364a0033d4480084332009585e411818cac2b146caef56138212279ab08c43913cd583e00a8084910b2214488511b89e6446ab06c22f0bc248e691c810aaabf186caaf543ba32a3eac216919ea5d30e348cd41f3833650ec97441d583aa07cc0eb41f58db61f3441a89370ef106463988929104e06360c881f50319582e0fd81d0ac1321c47db56078b3a4fb494c81d6ab5f275cad78b9c905f1f3c4175605a4be018c34f8e06ac07154c2a885070a7d58061828a1c98ab06b49154bf583ca0f5a4facbf513560dd41bd89f497eb2824605836d13692a5e54b8c0b17ea0dd45454a9798aa0dec1b78a9698ab31541b68adaabff13fc1a386b71c65357e6af830505f227ca7b9d5ff1f5a09c47b955ff84fa09bc87155b198f60c14507540f814a034a99cc0550a7d275e4eb9339060a274299ac28f26690c0ea0782f906062d1aa07d5b116cd497e0318264908731ec3f6cc89094232b20d1c70524be503a0a3c6152b96210c320409b9f8e3f642158fbe80d31b6c3e580e10b9a08ac3958929123e209c4588205298621040c5818f0906048c04d874f0286051c03481a30fd957f6030853d084957ee11695fa9abf357c50d55fb8e0a05bc3e995faab630bd45ee49d7ab624ce44eb55fb8bc223b4411887112463edc0c583370e5557e60a486dd068557de3e586db0e5557d63e995f3845a1782af8c7f508f957be0b793d4aa330034a8c4899880e10fc29988cf113157b62a885530a1253d21cec39d057122063e98880abd7050caf0d35b0bc1576e2038532a4eb2cfc17e8b82924f1c1c93a8532921b24344934bb5a5fe01da5d9cb89176a1b6c5d955d997060bfc4f255c383ca0352440c8810bc157065cf95bf970e0dec5394ae982922ba2adec5190aa556ee3a18552ab731c1439755b580b2454aad8c30116cd56be4f28307167d56b699185e0a1f343e41378fd8ab570df4539490b8fa21c14353872f1246242aad1c0ed05d5564e477890d921a1a9aac5c7490cb1561e6598c0906f62ab2ac1cc0b0c6a2ff2ab1c2e50d4155665c39535971e0ed45d0552b81da5486118811aaa33004c042550d804e10e402495cb2bd201daa6fc23103cd53760b893d4a97f016421154b78d6e049418c54b1824a1842795c04911122244445923d10061fac795549f81560ada77dc4f71df5361e3048d86a93b4baca5b48738b9621ca9acc22d26b1250e30189429bbf181c6ef549b8f96558aa49c5832925526625494b0a92f08a4a4e540f8456503a417c3b5105d525630e8e22969708a45a54acd845e2b32370c5850dc111f6304847ca4ef0f7c93b548780525562a01c0e728054f9e1e393e6a79f06849e7537d89464df22eec5c70bb9059e3e98166a39f0a348e74d5182f235425a9c71916a551f613b951889bb1c4426e54718a1a5372a09c3c92825510e1199486a84f08cca1353ed84524fb2496c3e71259219611d88649d1700cc745541b85a251f294dc13d2bb548ce077929a9c631744919434f869e38c2879d11d05ba43ca9c6c207042604629b4c3d703520eb29a5c56708b54c4601e81e302c94aee0968164a55700c40b151f180b24bf28e7c73f264d3f1630e861f0f8d3af62d68ebc9f6f1c141a84f0d8b524f82051c0a3013e0bba767c5df28b6121275ec4d51cc93a2e14982429ccb06ac2bb4e5780ea0dc4a484e458f761ed436893249c5f17f43284e2d80c21082713c211041207a2712c01502ee52fa711c6610c09386614a808a9c0f18942114db780ba0882527c4ad096212bc5274d5184b20d92240c0e109521202695c3051721342e6db8d0b1aa210cc6954d0b9b6e342c7dc842f1f7936de6db8e069c270a3c0454db79aa236dc6954e079a163eda6dbcd510876472a695cd2b23b9354621b8d509b6b36d42158429240136d68fb843523e535fe30a824e9aa310e421691f09a5710ec21891ce9a17342c7e8842b1f81342e21a84291f89341e149937898874ff41944b5587e218b494a4b538a1652525a5c58526cd2b865708b4b1802050c5524b4b8296051453f4ae194ae2bcc0a48b0c95bf1a5c3024ad78bce081c10585790f6a2132566c2ff01be12fca3892ba95970384255868709092b06056856f08b52a3605182b8928308d408c48e58326084c9c646e183361b8246bc22903a11b8611481d28d771f4ca4546339e5a565c72746118d6e0c5a2afc7d3045a506ca4d447d88564d4a20ac6c50ded070611e86312bba4f8c20a81c12bb20d3c04b8ef1024e02646b78433004a11f475381852a421ffc40c814f02a60ce476592d51b5e071cad18ef488fb57742ae8283007255ac6d7813d041e085c76581e7038a2b7a20ac1c1069e105404c8d6f04fa397a20ac26b25a5070670f855f082a070423e827f012e10ac304834f0c6257749f1802d024e184223ec1c1082a157c70f8097085618241a786312bba4f8c016812708fa18461fd8891103a02646b48d470672184223ec027012e10ac30493e3062654820e0c47d082a0da42af8e1f012e10ac304834f0122)) (q (ReplayFast.packedGroup 6 0x5bd626d8e30ad7b126ca0156a3a542090c019811689b31a4c5c984d917635af45d84badadd256fc5d695bf0fa65ba4b6287b5173a259c5c38ae50d1e4c940a196e7171f0ebc1d9949f171d2e165cd95bf170a5ba45d6cb9d0d262e4c5c38b8d2d7a57ea5c2d6e92d8a2e7434996a3175a2e12b51d6e92df22e74b628b872dea54d4b5156f5adea0ebcb51417986c60d840bc8264adf32e8411696f8a93f0c741d3949f07515be63e98b872dca2b92b77c7cf02865bbab04d60910555bde0a19538a647086408c497192e2181243ac22d2cea4c8c43a56f58d1e1ed40d4948507520adc18e96f490eb1f4c43a56f580364c92b79c7cb2de524363e886db121a1ca2b79c2292dc95bc60a283f921455a4630086a0acaf06641d992c0a8cb050c188818b28ca3eda5d9d65703152e2eb488bb317155bbe2ce960aaddb00dc0ae56eb8cc219f2b74c6a32dbd5b9e2cd960aadcb0f04b72560b844a4d9c47688eb10464a5cb05818aadcb167436d8bc397864d9ab71c0eb04415b8630e8650adbb1f5436c85952cfe5b72b6fc6610cfd2b7e34d8adeacf708acb3d56dd8f961b6439556cf82fa5b3ca7a56db8022006c06b56d987822b92b6bc4d91cc95b56712922aada7052c05e8fea92cb259430256d182921b749bb56cf8d9e0d9aaf5c16f045a0db4af556cd84a60e0cb0c56cb971a0db45c34db19b622e7aadcc3f50d9e1812a18c253121d21d643a8139286256e24a6c94d0c0925ae4b5860492df25bc3024871805e0222398c70702e61ed43dd88d310e21cc29adc22d028a4d6c99044d789ae154aa24c4a501c24f6a398c5312892130c18786d08e5b1cc43cb872cad931e3c37e56c78e061cbab62c6950d3219fab61cbd105ee283ab60cbd505ea2d7ab5fca1905ee2f6aa06c7cf28195af62508b90ad775a842508b5ca62304bc28d9310ac7f03ec11055618fa61b742c99560a81b16642ec4bb38dba2eca670c7d30db62f0c2ec4ccf93d212844f34bc391da23ac49189070e562ee63ce92f497632e6c5c98b99045a59d4a2d9402975b2eb45d884991772154a5e0cce1199e1b7460d4351a8ca0d425ded3cf281a500a5dcc7b50d0a1eec5e18bc117621f4c11685e111da23a446988a92c7e500c9e3940117722ef4202844109aa395e2bd82110a7d2b460b78e56950f08b40b7967095075aec5684a7d95022a0c5438a7d2d771264b5cc0e727b705cc9ed4a858db21b6c54256b7906e0742b4fc5cd01ce1264b4f537397a62f445eb937317b15a765fe8bff18065a745f556b58dbe302ab4ec17101ce12649ed56798f9659e43984bed87ba303c5f68c1515ea1734073816f2d395ace00580130462035ab58c16f16ad5abe5ed82f516c95ab624d84ad18e15aae24d8ecea85750ac9d656a98b3e0fe40a486df128e14144668936928f167c36f8778869b251c2bd42e1869a0b82b18c0c32c615a9e53382f514f14f6e203870727b55a965b482f517bd5a8e36d968ead432d6c17a8bd0ad1b1544b468552ad3f05c4b4ec443033608942645697ad2e12b424c8baead3746ac8cf842b232955962cc956511d61e74b4cc9070edd36d66da91eb085e4742b4bcba909362e8aab0d5610bb15a562a08b96ad272e4c24c8b90ad231b6c36c8b88ad1f1f2c2cc822d28a61e74ab2568d89aa53d29aed3a726b959f61fc847891332e440388b93093e08ac2a0841f2cfa2e5c0b8840723e61c8c38f8898904b01c41bd849f01c208ac0a486dd07f2063440f8821104a22a4464881328021414234810aad1705242cf83f9031a14144648820ad13126c508568785ee2f12b42c1490a055a0e2d7939cad031f4c36d85990e5659fe3ce876eacfb2e445cb967b80e249cab3cd63d0ef159de4f4849b13d54ddea9c872a902320441de814303fa08049bb56078286581ab32c37b0fa65992408c22b0176050c40856758fa61782573c0bd15cd59ce00c801501f559c69ad85da91af040c46b564982860dec3e996492bc159beb37967113ca0bd44f9567193a259beb37830105f62e0ab37cb3f05ee2d1ab36d11d087244429f6c17d06cd235e0a183c127da167447688eb10464a5c0c481fb11ad59ae2bc857b2cd3141c2e156078782581aab4d42b2ad124e63e986db1271599e2cd80bd20a12cbe0b98530927316749f683c11271242e25c890a95fb599c5978afcaccf050c0a28c20965f05245974ae982e20402571d66715d22b8ab33c143028a2e22b32c3bd2cc708b42f088eb252e050caf0935903f6040c0e656619166066c41c532da65a177a94cd29926cd597e3ea94dca9c7012ca7195e500ed597636d87cb1042209c48389290ee21e74395565ba0a61c8c82a490b8c6a242ab2ccf5d20a610e481e562d897258b2a48c16f0fa204e4a4886a52caf209c49495b8ac9f12e4b2756559026042ab29c5e7040e15da9edd3db0909594661e84ad027149ce0b8963f110b49cc0c7443f89461f4431a86a7110a10fab27c22d2c4d4df6221904c91ab05bc20387070a66235446c88af10524df40fb818eac9b4e843415115a22a10ac888564b9b6a477ab1fc1712c7d59260fd893aac8f05bc7db564580ee1fec3f456438af215cc0d79304ac830dec5a6563f880e1c0c299563d920e248243ac22d10e958ee3ea85e0ac731f542ec5377844a4ddc0c55637844a2c22b1ac5a70af1) (q (ReplayFast.packedGroup 6 0x4f6c4ab56498c0a0c7c9e0542992ea265c36d8998a6b74d6ca14937314ee5a740a183b3210d29de53b8aa0ac3b154426bc7bb0a7e135c1fa9324aa732aac1128b10a9c70e1c14183669087482c421549f961231fcb798c78898f301c60284c715e550a662c849918ad4dfe3018326a3eb17f4b484bd98f861ed43e087ad17b1479e33484589faf18d47eb91f5085a479a050c0a1013e08827f4c05d08452f66987826894fb160c5ec40bb81765b1421e937f2d4d29de24c8aa28aff29f453b452f840e50a205dc0bb2dbd0d0e00e93b5264902ee05d843d2d8a4dfcb5242f59916126463e40bbad8a0d0c2bf852f01763fa4a4f937f0b6e1a3c349843d05ea1ed45ae89612d5e4c9443a845529462d8aa4fc0bb0afe14bc7f485528a5f02ec2bf852f122e1a4c21e834305ea5b149bf8add2d5e0894b5d80c30b3659245a65497ad5a321c24c8c78a85f0e1c14494f502fa56e41b3452f8afe1a4c21e834305ea02ecb62937f2d822b745ae942f2d5e5904297542f828a089417a94bb0b4e15f45b180c30336110c0e7882d1152500424c96a0a64708d434886930f7625049c68117043203a4a5f9322a6ff02ec12392d10102045a9adcb0b09322c22991c53f07ea4c8a997d6ad131d4c8e34987c30f821eec99292371c4a5b8a990c5190a0e3912965c143106d0f0e1e18c0ca45f1f2c2cc936686870d0cb6f4bd38b6652ea1a1d6c517be15fc05d96c506862bc45e98bdb1fd316d4a5d4bd392e64c943498bd30d1e1ed47f48bd50b6e21d422a94a317b13fa6116869317a6126cb3a88ed1246232c4118593178a0dec0a486dd031a1cb4282843917a1245e2d894ba86870894349843d17a6030c7f48bdb297615f42d885a717aa2f640a2819b0886073c41688db122e1e543ce8bc506f60ef436e83429fd3030c3498bd3044a126c2cd9649178925c6104932281775b1421e80bb0bbb26ac17b8a7881775b1405d85dc925748bc9d645dd887a357c2bfc68f0d0102eeb62843d1abe38542bf85dd01765afc5e287d30d0a1a4c5e99499088212a43da966515e25a0c2218bd881772f1405d93a115e102ee3498bd3093e0dec05d8bd08bbb15fcb6289f28aff10f4b628e151abe0bdc2bf8a1913ee17749d089bc8bbb1a4c50886910372177406a80c30a82283c50a841f0932101c82345dd82860ef40dc808d14261b740dc80d5018616847f08fe925963faa2bfc43d05ee357c4a593250d262844073966f04d627dc3498a110f761f0c3e0892b0f6a1a1499089bd0afe284c43a85b708aa528c50b457f86f608b43e986dd029225c450a96f5142e15fc2ee88ed11d2208c46589231152236c0c5818d0a0a1cac39681fb004e1e7421c94e30aca117c242532186f61f4c1de81432dcd21ae0a182250f961b6c5d648378e9e16440cd88368687050c395892110d60d0a5e1c6db0fa62f0a94cc59b26fd36d60b78705045a1b6cafd81092c392ec62ce9299292d14be3e9852e971f19aca17452f845a165c297814526424d6c1628ab391d607ec94b81ce92e305c4381896f86f65b424b4c70302e254e439748118ea21f2c3d340bb80e202ec40849638f9608940a286d91759253611296f69277129c55944d789ae14fa456c7d52bd5226e2cd893a8a5f4d6c0fd852e90eb16b4b6b452f828a4cba26cc37510e910f626c843d0a8e2e6c26c96df048210f432786910d261a3cb6287ad0d0a1eec4b1874b0a861bbc379889b129a25ac29788ad12e208b43e78db492c71a14b6296df0d26090426c843d0706150ca4f443dad8a1364b6f82410c9e1a3c3d687bb12c610f44b4874b12de1bb4340496f8d221a3c4b78b8f297525a61c189690d261a145c89693176125a62a28b9a887b258cb6284d92dbe1a4c3428a73172a2e6c5c88545172e2e0c5c989e5094a08ac038843c92c71364b6f824114e61a3c349869112d2175c2a5896d172a5b2c4b1496d8f763544936817d1c0e56e429f496994e60da41c18b9512c708b43498b93171a2e1c5c8816f029212842c99670915b25a4302489b92da4c92297c963264910f62038171278e22b4411889b11a6062421e84f50a5d36d625084071b6a1782adfc61d0ca9527e5c98b9109422ec26dad45b278d333e25d8cce97632e0c5c98b972d722e325c7c78b0d012e2e6da964a913308bc25485e089b329cc5cf84d911322e2c3d685b30466179a5c5c4d911325b7c5c5868f297616d43404ae38bf617fc35049658f3a241c97a489989b22594adf8bb10d1e2264a5d85b10d0122665d88ae515c61a44349896713ca4c94378889895c72e843e58225170e050c36d953b2d2925965728ae3011a56fc4b284d917621a4c3478b8f070e2e2ca5d85a708aa422c9e6cb9308862e625c7c08d12ca13645d896c517162b8ca5d85a7172a1a3c34984550f6a259c5c98b8717324c9436e8443171e42d4b64909897172ec45ca86932d8a2e0c5c98b8713ca20945c8496597621a4434796c50f6a56fc1eb808d15c61bf45c5909f212a55641c3949f12ca5b644b84bb1add22e7241bc1d1106e4bd25d6c16f0e0a4dda26cca73173e13645cd4b858b564a2226ccbad170a56fcb7496c517062e744b38b870d264c945c993cd172a13647188bb0a79b1f4c11686dd029254ec5cb96f5173215fc9b388ed11d2208c49188db03161cac0fd879d2799) (ReplayFast.packedGroup 6 0x20ae4158cac929f28749858cb292772b6c53d82ff1369242e5568bfb135520ae17f8bda90230bfc5e8457f86f62ff226bc00b29f910fe35b95ce81d702ec075843f2d8a0334040857f2646033403f86931c0e25c426b473183da146c0f3457f8aa20bd65e9854e81d75b1403f843f0d26381c34786910176242ca5d82f501d624ec2a785a508aa15fc11a94bb00fe2a9c4158bc68aff255cb25895512b647b44ae40eb85ea10fc48580bb2d8a15fc97180ea8aff1504a5d808129ce08d403f86931c0e1a3c99180c725222a7439889572c9625544ae93d112b103ae34296c5087e1a4c05d890b05ea253ca5d854f122e0204a73823500fe381c99093251056250407583210d0a1a4c2bf8a8315221f0c3da87c10f760e1c93588112d35253e4ab894f2c96039c4a8482b90564c82541cabd153229ec5418ac685eb0bd405d96c5087e242c34986910d1e01fc703893b0a9e52ec592898126422a9cb248bc781d22502592c6930d1e52ec348807f1c0e24ec2a789170102539c16b894101d21a4c348868f00fe381c49d854f0a321f0c3da87c10f7649ac5c59429154f4c84992831f24550bd621f890b05ea1504b62807f017652ec04082350d26381c34786790b824c8c54ec7c30f82043c948899b0a724d524cdc7b50f76395a398c6930f765b5499242f585ea1cc44cd83751861266e398843f12165b1405d808100fe266c349868f2976153c2d284550a36245c703868513020b5c9909325128203ac190838707a64d6a4cdc54f010252ec28d85190b4a245c349868513020b5c4a09321264a03ac1908387178e0f4c489d1ad211a0cfc8c44731887e1a4c347890b29765b142a785a508aa0bd403f8e070d0a1cc41ba9373186630dc61c8b0107ba5a7a398c43f12165b1405d87310f6a52ec2a786930d1e169422a851b00fe381c342838705aa0b349bf935a9057043cb1293c085eb0bd405d843f12161a4cb62808100fe1eec4cb9323264a38949e04731887e242cb62807f29760204a7386931c0e244a17ac43f121652ec349854f0b4a146497182f5133631245f28b2519862a7466a8cdd264a0f6c11285cd01ce1cc40cd882a85eb10fc48594bb2d8a0204a73869300fe381c17a89138f861ed43e087bb24d6244a4b6c42b1a9124ee3dd942f12d9242eb62843f00fe1a4c70396c11215244e1c3969a921725c4b0e44a38f9632c221fd6c500fe019c05d86850cc2244c49d8231019a242c8498e0723ea5054ac18aad155e2aac3e98aa1094618d43538aa3122210fc4788aa70bb253d42be85530a1a07a2849c0bb2c9e24ea485c0bb1276033411889130cc25b1484991f525c65054ac186851215424e48980bb1276033434296fb25c6242e4858aac92775b1405d893b292224ec05d82d72df6437405d96c525c601fc5ec89132dc22abc55083870c6a438c166910505ba29e249dc9130d0a2aac55796a1155a58b455044a3894624ec55d44a38972128c562490b95562a84557890b151d244e33096c50176244c11a9093019a5bec8fa94152b0719ec2da83cd03d9424eb628913212602eca48c28f0cc21ed43dd9491010201fc3dd96fb2d72031c4a18adea9232b8c350862705aa0b34b7a8361042205d41d58328a127244c05d82d72df6424c86ed6c5152e1984350860d00fe381c5ec80fd04d602ec15e87b5070e0b54166937f2d5a437487f918705ba50ae028830aa127244cb708661070e4b8c849867aa7ab0ecc62b5093846a1eb42f385b1268e2b8484986a52119244ea1596c51226019c3dd958718f632b4a48962327a952460339650a6ff0eac1d38c55026e4dfaa15c913196532862ce942a92275b14b7080bb0f6a585c48995831942524463c8635095e46aab5dc6610cf5524605d80cd2d8a019c34287bb045a58b4a4889712dea30c2b27c0ef25e532860668067181632bc63e87d5097232849ac83cd027a05240f785b7192d560e05d8913019a5b143dd89712dea4b8a489c6851226560cb62891325c6019c3dd8b15195e5aec63e82250faa12e42f088ed10460624b11c1692de9585e14796c499431f54116823100ce588c25c817126b204f40a48c97132e32dc65094151d7a079c65483af2925244eb6280670d0a5b8c3e8961718f2301c5888635095e050c353818d1052244ab0bd6a12c5a593c584961717f95b8e65796bb2dc5593e2599674ac4b1f0c3e081332c4952d638186db2986247ca5a558386f6560c5fe964f180d31560d88c54adf708d4b7cc0ef02315bde2d28aa8ac2f050cb0b88ecadeb0a3c1428364add30d8c1448366adc71f549ac84b918f94f56b538cad095a4f52b5cc3f12d715b5e5888c5d077632c2b65c50b0aed5b1608b96c185ae02eab5dcc0b155e050c58a56658b365992b4ed69d18115ae61f991f52d5f03bc24856ad9812317c1d98b12ad4f1f4c65656a586f65bcab50c229045a295ab4eccb507822c4ab4acb09078231fab48c231019a044ab32c7d52c154b2e312841ea31f004c0058259246a0192622c33322e12fb68c79087066e45aa5e3cbed178d2b2653f8a5707822ac254fcc0719622c4455592cb19492a760b8816f18892a4e6a8894290231a142bf8811157a12645634811952212645648a9f152620445614a91957e2adc54e88111521592e4aa849912ad4f6e4c08499130525464a8895b12aa))))) (q (q (q (ReplayFast.packedGroup 6 0x561c36d87d3045615f49b388ed11d6248c483967f2bed080628d855283eb1f4c11587b505fe12fc54e967511da23ac491890712b60dec36d95f72dba522c3ce953712a21dbc75e8a7c834b1eb405d81d12d8203ac3da81f5079a080441582330b6a07b40f787930a420694490420181d6286c07587ad01760744b60894f15b607d44368a0b121626d44fb88ad15220f3413587b50d0a1eec4f98949040207bc3c992232b12538c1b14201845a12ccb3a88e911b6216c4768923119615f42db85af0682284c50b86dd02921414ab081a10eaa1cb4af089650c121594100816d0722111c170486d921627dc1e687b5035252141d4830f09660d049b881ee868308b4b3a88ed10da16dc50986dd02920d02456c4b32bf507d607580bb03a22b6c0fa83af078e286c4a789f7143e1b6c4da8a0b0ea21dc436d893512464c8a0fac0eb14365b040e880eb129e2b6c456882b284e27dc50f81f514160ed450f8a170db61634624967883eb5b040e880eb0176253c56d88ad105608cc48589f703ea2a443da81a925f20ea40f385b30636248611f8162915b27dc619890a83eb287c3da87052bee247c4378c9f2c8d0746b6080eb121607444ad81f5011a2af40a180bd24723f920fac1d101765b0445680eb242624844ad890b157a050c49d894f06f62ba44ab879b169607d462f8541020205c44aa41f58b620f240fa8ca7017a163c81a4b4b8b621ed43d683af16961e4c3308ca70de2163c56f80bd191211549be495792b603ac4858143129e0dec90980bb1c4615041d783c912aa255c62f4ae992b62af40a1837b242620acb538ae9194e2d2c25a966296970ebc0fa96ac95d308ac2c2819b169623b44758823252e063408181ce927703ac485894f03a25b04456892112b61f4417f8abd028624ec574808d096e02f47f24ae992b603ac4858143129e0dec90980bb1c460ebc1e48541179e25544abc5cb15d124ee0a1894f0fa20dec41584bf26b2040c49d492181d6242c0e8822b129e5b044ad837b12422a74b4e87cb0db62af40a18bad2a7620ac4a88541011a1bf4b698c949243242c4a7895b06f608ac3e88a9d157a1b6c1e081432a762eb44a8882b0a82023437e96d32a6d23263e5927a83a303ac50d80eb115a07444fb8adb121647d44a789bd11922484505819912ae284c4b288310b424b024b2c86d2bf1255e07588ad1216074456d89bd13ee050c4648965129e1504624895692cb59944154921937a242c4fb814315b647d44a780bb07922594985808d14261b742d0909f0f164272464c9bd121627dc0a18adb23ea253c1d783b314162594985808d14261b7461b932111922484991cc490e59232650985a123ea4a5c46481cf0a0a0fdc2369354986f1ed43d685a7036a1e4ca3a83a892cb253c41591f50d0a30da0fac7b50b56559c0da93af25122b7c1ac41d181d6242c4a78a1f15b627dc50d86db23ea26d44de814307824c8c0fa81d103f6062c9bb896510412eb61bd96ee915b22b407580bb129e242c5488bad12b64efc1e4822b02de0dd455e81430316207c4379647062257329dfcbad12b603ac485894f277e2a425d6c0eb12162a444a788ad017627dc5d683c923ea05bc1ba89bd28ca282a5d6ca9113ee287c1ba886b137924ae4958396915b5b0407588ad129e242c5488387175a242c1ba8abd017a48e481253bf953a0dd44358abc975b03ac4a78a9113ee47d41ba870502de26d4b6887b50f5a26f4509814310d62eb450f86d3129b16c43c948ada5c603ac41580eb1216253445680eb1522256c25a95fa929b03ac4a748ad81d620ac07589f5115a242c54889f70e0a05bcafd8a1b0d4a2532456c0eb11592a465488a04a6ff0ecc1da8b16a6e716345de527397fe2ff4b3d8c02a1bb32345f0849f21b920965858af104562c24038882524e62c342a08b0ea5eb168c6584a9f9962301c3e586db0782050c54f81d72a7620d464e8937277e4bd40da875118b94d6e2d18c7ea6ab284c50796f113794c8e2d189bca643285c0cd89bca47312c44084bb9977257da711c22b0f6a1eb42d887930da61bc4a9d8e2324722542985c9b524261ed43d685b10f261b4c378953b1c46285491cc62516a548bea9b8c94a3eb08944de51ed923e57da882cab106f63032871caf3277a2fe286ecc8d280632aa849cbe1178a0ed45e74e978fa62bc45f096e51789395e4f98a112806285a6a4c6c51987146437c4c9f861e0c4450581a9078e0ea2624c635141d30e61da8c5e986f58b45074c33845a1f4c50f86db2aca48ba5fdc22d0f9e16645ef8c8b0bbe23b447488cb1152500c65481ab0af615e426185ad192e2f960a486df0a052ace11685db156659c25ebc0eb14392f4e91c85de978f3a5cb76457f98fa15fc5504b258276139a56dc9f7143a0dec4d54ac7a3be47cc2168fd295232a4461e4abd96262a9e17f8af0953b32d417f8be0953300bc042493b92762042548c2ff17992a0e3e78ece94f71b6c36e8a3e94a716cc9f04963940a287c50989631379294635696e09413081c2f349b58fa2286a4aec41900c9256e60482ff178925662e594b492771f4c03884bb27ae0804b0648ad9276294c4e38a511456282460584b9115920464088c7a92af28543818171143625363e889bd13ee2534397495592a22852415c82b143125465eb82ff193d) (ReplayFast.packedGroup 6 0x1aaa282c505096612bc63c4957895e12645954951893a500a4a4d69b086a10bc8c848d78faa235a49dd6a12a7124863e187c1026b04d427148d789664dd2464d63b0c6a1aaa456d0bd09e6429a44ccafd15591fb63f684b92c5121b680a8723202d21ae9339074906f10bc21a9140904b0fe4687472d885a4122380c43722251aee8838f85086e442a2afc7d526e9141663d84ad1959140e15281a9078e0eaa263c75103325adc3ba444982621b421cac61b28550d3623391a283e71f4cad686ba831b2a741e08abc82db3edc0fd8394825b08bc0b640eb8db21654a29406d817601b4349812d031a19e40758ab1155e2a8c3e593e114a63c342be8a7f069a2a1454d83b50ef224dc44e93cf155103ae075812d00da063405d86790d261a3cb608a531e1a11541a686fd089207cc281849f098e1b6c8fe90550206119c7e9840123bd131e2638bc48a071f2c5ff8c5919020ed4b548c7083e730346468c9903e632aa224c6fd196e322c24f8c0b192e32a436f8448898f2fe49b98c048893110c8fe41f3893e110c36e91fc81d704b4036818d017619e434980eb143e284450e87cb27c2294c786857d1426285c36c874f0ede24dc44e93cf069a282a0c8c4db0a9d063605d812d00da1a4c348868f0f6a19e4224818d15622abc55189530f9629e45558605045e12d42cc85df11d222a4a01940115521104263418d889202ec0368679025a1a4c348868f0f6a1a140c68caf131e32c42518bdb13162634643860507ba127c603834d0db601a462e8c9d076a1d443b889371162500ca008ca50882136caa3418d889208ac05d806d0cf204b434987b50d0a12d40c687d32cea23b447488eb119622a4483834d032207cc5ff8bc517f252642cc94030ea21104602876f035615e436c85ad180107ce1bd81f283230644606444981d611244d544c7aa8e21d426d854c889301b409686930d221a3c07587b5143227cc508894b143a08b4b4496750c0a23a44548e5728021104aa384c309b6157c50a434d817604b43da82e1878e07d6166948483e708acb3a88ed124623ac483968083231f4c3da868521ba32340d59499088215ec2bc84c30afa16b464c86dd2d090636115812d00da1a4c3da8685195e12d465b8c8b17d206343e78599088251742ef418d995e12d465b8bfb181505b605e9298825b02ec096867900d904b60c6816d14ae089c5578ab10f9604b403686932d8229fc5648a770db602f42d1905520a207ccb7b86fc831b03ac4d5816d82da03ac09689bd162a2bcc1bd806d0d2620920b6c06d0d265b040c8816d03ea1ab40c6837b17fe02f42d1849f2cb64b24828418d80da06440fa816d025a5b043e582250d260b8436d814307825974a9d818d021201c4081935b18ea40cc7f285412bbe4142170d27305c215041fe4341a04a040c7d542e197fe2ff493984a50a820234b788c0083eb01b4096819102da1a443478693181a050c8828be1191a1a143dd8c7f00e21294b3d818d1946207c2a088a9011a1bf464c93c70dba101484a942f1ee1075e221904a82db0644112812d00da1a4434780eb15b607440eb87cb129627dc30286db028620dca9d8a17142a136c2a089630dfa05b4722831d07a5075e0758a1e82db29ec0b641d1943e0f044fb419197ae01b43498cb71916127c605814307822fa411280bd0b46075c63e883300e25952034c37b0e0605c4034416d811a1bf484f412d82da2aac075806d0d261ed4096816d195e128c6038cb10db608ac1bd8b11028654ec64e82370f861f044358c3b02fa4bd405e8a9f23ce02b4054822082db03ac0368693025a05b40c88ab11546295c53f84a912710696028825083231a14075806d0d2604b40b687d3032206945788b0b15e6037c254889906f61b6c6da88ed11d22c0449188a929161cb42428b0f0c621014a4f85532bda2d4c5c541a580da1a4c3da80eb025a1a140b681910fa65a8446481a506f62ffc87194990882110c60281b52cd5069634280eb00da1a4c3da812d02da5a840c888c911de204c475929711d216743e98e972dca0f7406f8bff0952526422081a52c162b8405e94bd098e064c1a641a58b8e02f40858ab3037606043f941918fa644146068b17028652b4a4f416dad42302c5578b15196e520446b9606825b286456d89bd143e2874b7989f680db5b0407580bb0f861ed43e087ad03a2253c48581a503220f34036882b046616d43c981ef243a04b4290892080db0f34115826b0fa612d4b3a88ed11d2232c49188db12b60dec0fa82e11326264464a86dd029255842c9872d295a57849ac879d0e02141428181fb02d605b403686090986190471888fd194e1f94224856485c30dec3e9953702920d020fac7b50f5a16dc3c9852103dd06460d280eb03a2242c4a796c103ea256c1708191153a1b6c3e5837b10da325440880712d1521b6115854110222554038885b82e24974a45419192b6253c17f8a9d179e216ca9b814912b62a7436d87d106f6204403886350321216e3e886850a8220444aa863512b10b8611980bb0f6a06a41e392f90752079c2d9812f124107d607581d1121606944a7882b03ea2a744ad95870db60b8461c968e85c303ac05d81d112160694415894f2d8207d4ac387d3078e0b840f7813d068352b440842e181d6074448581a512b620ac4a781f5153a)) (q (ReplayFast.packedGroup 6 0x10eca848ee31ada183402c86071cba1a942ac8ea50e4609ec8f8949f0c7e23f408e88bb296a3bbca7c85350bf618b42729309260a38847428def023e0cdc30854b58b92172c35a84f709a637bc08f92aaa93f00cc02c86151c420a1404451f180b21564752863123e23bbc35a84cb1176245490f8ddf1bde0cecabd8ec8a3e3172c2e394f90a6a189468192391a09183621a842f087654247718d6d00b2374c30384eb23e23bbc283850d29f23bcc6f7860d0c5a38842ac8ea50e460cf413a8e5d0d4a18fc48088fb0dd61dac3b68f0f05aa3b222acc0330ab147c627580590d6a132c45d8915006647c46f7921f0ab23a9290fc33d1bbd47c6275957b23e2146c764828f1de61db490f8ea49fd312247f4549989de13f477794711bdd52462e48cc6a917144498b54798a2251e2308c3470c214cc627983fb2662132e2e485cb0d6a132a9abc02f25161224052856f044204440684f4b814a007a77fc1df26ad374e7a58eff08da387c6e94f4b87fa4d8c28b8dd308de3d2a04fc09f014a2132207c5cd0b96103aa40c29328ef00cc04444cd8b92172c09384cca8d71af418b5465859a51ea977c2c507220b74977545d804601da222c61500922224222923d28d9514e0208246a8a31f542ef48578476215a090c12302420494b0454498dda2b7a37fc3e10e1e1f1a1a9c6ff0f760d4c12482f0a36319d430240d78d2a055a051d38723624a6494980a301ae199c340542f815e55329dfc063277d50ae3248604a5af1c343a552098fc21a4c2f3820b0929444e00792d6a21f48241344f87a21e444c2198f8695cf02fc5735429939a01c453053c7950201bc4fc53bf8c5a108a9d7c07500e626a29c8c39f28d14df62fc865690ff4ff4192439783320e5c43f94bc97832f049b98c110db633329bac01301e2099c92b53738db25ad29adc6cb0d8e1f1a9aac7110f8e1b2c29f534985b2570a9a0c2c926454ce68a986211fd2018c92b532385220902990c62304cd4c2e3a4936aa5f31b0435f87c6a5eb1d04b6452c18eba0eb2957c7cf0b2a1b7c3a894510bb14a669c382d1236149ee38587090c0949ce3ee93430e121bb43a546a98d0e12ac3545267859a50ca92fc2190929497634992398fc21ac2917c22b28d547d611880ef23ea0462902c23129be47f63c881e8a3eb47d407792330d2621343ec86b12a021884a7c8e30a3eb03bca9044df9d6636842368ea280fb137c2bd407b80fa000403d51b181da25025a3cb4716cd459e9178a1296eb2dd45b75165883e4b2c8a8c6290f8d451e7e28650a217530463f51059022283a871c95b13ed2d1e5a382ff13a143769cb82f10d3e4b2a62dc3b518b54326b1e877096972d2c85c4b7796ee123a85ed14522ba13ec83950a7931a18843284d2bab62279c6958baa8e5f18d43974c33986647aa847cb9f2c0232ca83bcb9120eb2ff41df8c7ea09317ec7f44be197c245248b384ff20ed40fe2fc867ca06b1a1ca244b77884a01744264b7596ee18d45ba48c98fa212e44644fd5a74212cc5244fbb8c924a527dbc64b252907060e08dce82af193c0a8c7dd0d61000e0ab800302a13e56310865483fb07f424145158c3a14525a5d0a3085642b24a4d69b1292466c21491a08cd719ac5a54a9f83c22a7a508c7db1421128e3e984a29f1708ac8fa4f6d8fa25a9a7adc75b2c693a5e38796cc9caf1c64b674e258d1a4f1a711c7111c4921d63af88749b6b1d6cb414db18e32586226ec62d24bd05de0bb84dc9a270f2ca3b455b8b92156a654c4ab272113262e684c8881b0fa42064ca780b24ce206bc02f01ad1aae355963a8c4f189cb024ca38d5a56fa06bd3a101ad327e238846b2049323600780150111322e23584612285321e334845498d701647034c6596b631ec17e8bd098b312bc6874c49885210d48df4c398c4a121ca5f4b1988ca412a4abc95716311fde25987f6986f13dc81f4c33a40a13d48624a858c1600b427f93490dd521ae542886b22c92fee2378be988e245125f0cbe120f613e48374be189fa13ec8a64807916e201a5ebd6432a9e006498293409647319424e8c6a96332c6424e8b22975b08d495747f78faa1fdcb1c48658c4e098a42bc65f10ae21925b8c7d52b26177a5a5c6272ac52d167c7913304ee432259ecf6104ea3d3a09ccb3d1686297c09c8b44965744cc89484391f1d2c967ad842b1ec12c3e21c842d23ed2c2e31d86391a252c069a0954e95d30b745594ac9a1124254279908e957b049c27a90f6956709dca864aa9955213fc27a91b09553467427b919695472a8c7b38f6d09e63dc2551caa309fe13d47ea4aa39f7e13dc7dd4a9f806e14449ab4a85a2ca13dc27f914694fb003ca624a7b8d6a1ba24c6c98d228a29ec7c9498d931a29ec2148f94931b26347cb4a7b886210dc8a0449b96da126c5b84a7794ee3e5c8af8439228929de53b843508763e4a53bcf9b086e452a50ed1ab21c209dc7d54a17a32a3eac21c91aa942316c42f347018e023e1c7c684351f151c06b36843b0e0126d64da8fb51f5e10d47d949b5936a10ec21c91b8936b46ec21b91c681b3121c06c4993805a13fc94749918d9e2c924c6c42d229d235e11488d6931744a4895842d1f1d25965848b91076e315a41bc965106e452c214915092cb45148a7842b22bd258e29a854a92b336c453946ab8faa) (q (ReplayFast.packedGroup 6 0x107a2dec4530b92172c66884b1148219942e585c90b9a33a424485c71a2a4a2c4a0445387e60c342e485c50b8e199422985bd1b06115422d800d01520ffc77c8d37117a364c24a8b210bca336425784b11a3e2924118926b0efe16fa6c9c5c90b8a171c3d687b50d26451c2a28cd91b1312bc68f4d8388a62e9e3328ba69a775b843288b1f8c4212522dec4530cca16f458f8ba7815a116a2dec45307e6374c2e685c90b8a171c104820b041a17946798ba7198e125429d84171a76342427f84f31c02077c2de4d3b8b8e114c2f285c919b210dc186854315a63484693ccf906f6309267cc7a503f2080c3cd92608b7b16f495b8552998f1eec243853e974f114c2e685c90b8e1794679820b0a6a141c24a86931a3e16e42dd84b704623f5258fc4530cca115458f8535174e08743e18494974f2c7c29c86650b8a0884054934a963f114c3328dd30b92171458f851b251611546ce84f308da331c69384291b662c8629e848904412c7e6e984530cca4a2c22d80a91b3a11b430585c51b12349c0168221266214f42148db288a719941868dd30b8a159c2b6856f163e182c69d8453164217942f185a70a8a16a45d38d411e8233e41868f411a820fcc2e28d83246e0884244848b0a7e4d54aa84d839ba6182c186802100624cc4694c4371b0533de3058d3d1a4a10dc9984ba787e617142368ba719ee349a5d3cba7228d33de16b8680964319942b683f31b26146c2d5867b1b2e33dc6948b2099ef365c3328b1f1ba634ec6c985430b5633dc33d85ad0c1615b4016933108da10a421b8db9246636cc7548d729b73188432b8db9052634926dcc53b0b8a49aa6cbcdd31b2633dc2d6851b1a760c343328b1f0c1617146a08cf99c1600b4998846d085210dc6e68f111b0614f49ab4cf79b26150c69d856d0ace19941f9830d1e8222f467b86512dc2188467c4cf787e634f467b4d939a76114c6e9830d0cca2c7c2b685671b2e13fc2798e011e8234f46c98d9d88da370a6c9c5c503c200dc2e193810cf2364a6cbcd3b061a199458f83f707e617142368d9d1b2e37346d3c2d70c7d36762e383df1a4e376c6a18d2d1a6231b476183911a69365e1f986650ada171c45e85c524d6343e68784af199134ee6e9830d0cca2c7c2b6856707e617342e285c7252211b46e68d271b8622f4279926b0cf616ac2d38ce4963f15b42b3866507e60c346e985c5163e13acace8ef91a6e3bbc27b8def1a76178c2a285a9228e351422c8ba78d262e9a6a2c00d2bad34ee69d8d451a76374c1868567163e567477784f71bde34dc77c856d0cca1714229803d1b270fcc45e92370a7e188424392510ca135162e685c7241633ea69dcb1f09d615b4332830d07fa3be469b83f31643171445e926a963f15b433283f3061a17342e285c7163e2c8428b8ef91a6e34ec65f88bd24d61fb245ec61f117934ee2b68b1f164216ac332867b0ada2c7c59085171a6e0c3477c866507e633de3578cf699f3497cb014cf78d2617145d3cfc5117a1f1a590c30d0b9a17142e38ce50aa61c341fe8cc91df234dc25787450f8e1a4c6874b1f8ada199418685c50a82178c2a283fd1df234dc8a38fc51a6e3be41f985c524d622f63888604917333dc36c8cf8916f336444ac4b114911b1e29a85070ace4d2c2ff84e0861b5424186460d8cca1812260c50907f90c36306830d1ba61b1c236846b05ae117c45c86650c0e17342e38dc7163e370c27993310996008401388bd1a8a225445b8d97081e1a946d984c100b203f40424b1f8ace4d2c0068019015202b469385c50a0e524427184ff0a72362477f822092d71f6c3c948b985ae11b46dc48b589fe2c82363cdd30c0e11b4235845f0d8e2e3c790896b0cce22d445c8b1f1da122e62e685c70f224d2434180fd0d46130245ac607116a22dc3f388bb1116103c5d384cb07f600b445c4ba789fe13cc45c4b1f8c0e34ec78e8ba709fe2c7a5d3c6071a763c746c98ba707f6222428387e709ca103c29a8f029b270ebc7248e8d249a0e442838c669a774cc45d3c02d27f637e24b5cd3b0c0e171433f86810fb21dac3c88ed112d61acc5d3935b27fa3c748f88e8c974f1a54a0d8e671b3a39224b5c67f0b9a2e9c34a86930d22506c4b58e67057e39225d3c6810cfe1f6431886b0971f199433f868100722e9a363c5c51b72349c6e386650cfe1a043ec876b0f221dfc6d38e5d1c421b1c3e38695171e365c6c98d9d857e10f2363c6b30d8e1b246e18d9d23e313cc19a84cb0dd2230e46189189cbb1f6469385c50b96171c34887c70c521c5472e84950152116c9a585a70b56370c2798d029cbb17342e585c708aa169c6754e2187e618125d3d381014a4a448fa80d2964336e47908f1d163f2a7c6fc48b98bfe199478e8f0328e237e2227c5cd0b92027432f844e900f1a4c249430d8c1a0c3470f8dac8c7f19fc34086930fb21d6c3e387112aa10c362e485c7061a37bc31f88071172336423180c308de3b9c5908ef30cca16bc34048b9917219942318ee69173201c34093a10b92030c2378b1f0b4e3bca403c5c90b8e2e9c5d4846308de3b9c77986650b4e1a0231fc0290b9a171c15e82cd05aa39747208ec90d4a041c04981c50982201c062430d8b9a171c01e93fb057a39743528107098222e4431824504d60c32308c5f90cfd18366e98435085e) (ReplayFast.packedGroup 6 0x2b0c567899b08320fc426a84eb1ba6171c00f83fd104a00f477784f71bdd2b3e2e585c71a3a334c3ad857b042612bc42686931a352b0e26a88071ba6172c2e386df1846114c56788b513360fc469f880709aa22d46e9845315862b3c3da954709d653ea567cdd308a6201c26a88b50dbe0fd4567853509b62b7c2474acf8b96171c6114ac38dbe172c2e38a41156e14d46114ab7891e12443da9436948315cc2ba87b5287922d66e985c70b9a201c26a88b519fe1b7c2e685c7183928ee992954a917306d49e248b5900e1354229830d1ba636d43ad88b9147615ecace81af0b8e173459484eb158a22d40a28ee71bde118c0af80371b5928ee2e685c7100e13543ad85cb19d614dc26d87ed8b9a171c4ce84eb0b8a32fc1fe87ed07f21f649928d370f8d22e63ad85730af2085427585cb0b8e173467584db0a6e1d6c4ce85c51bf2523c3a294950f8d135640384530b9a172c2e38a3b156e22e46758ce519fe13542d59556917322e455b880708a6171c4cf85431481267e664899f1a7e1a4c62c4a4188a62adc5208ab7100e523c2a98453061a17143d687b50f861a4c2b991470a2e291255bc80708a60c342e685c90b8a172c2e38d1519e63424924854319b22b4c6908cf7156e2dec42687ad0f6a1f0c349806d228e39da51dc8071ba617242e388b9147634242a18d210db6309255bc5c70b92173467980ef149201c46934a3b900e22e46e985cd0b8e28ec672854319fa1b6c60e4a3b88a622e451d8a41891e0fc469f4a3b8ed62c7a4d8c4db15bd22e62e585c7100e114c2e68ceb19a622e442680ef0962290a45cc5cb0b8e173467586931b2d201e22985cd0b9622e451d85471362338c66284af1a4a201c68249b1948222e422985cd0b9626c4103820b0bca15e43da884d190526c645c84530b9a172c5938ab7158612bc2588acf100e26c2593ca3b0fbe179c22988b91482510c66a85cd0b962c7459384af09622cd440389c299ab28ec2a38a4107fa374c3ef944308a605149a388b51bdd290645c8453148128263ed8a0895af3b9c2358f20948f117c2308ef2948b3c9c22f8ef8947722e422985cd0b9628ec52085a70b4a29146718d25163e124a522ca451ba61b645234a458b9a172c6778cd5163e12c42498a44948f374c2e685cb19ae33c42588b1f0926291a520c5c90b9633442e585c90b9a33a425784b11a2e201c5204a3b917217242e58a3b19a212bc2588d172976290251dc4531476510456b4a3b946222e651d85450a820ff445c93a10fb6339a504c5a714123d6a673c453061a374c45a8ef914a2339a45ac46b09e611b422f88b499cf114c18685c51df234dc773846308c236b4779877f05ae3f143e391472db61c449a148b98a820ff451d854508a60c346e985cd19ce22e43d685e30fc233e43288621091e12bc1fc8d010b3e3bca69fc48f109a14d420b82130ebe15ea45ccce70a820ff451d854508a60c346e985cd0b920fe477c8ee708c611846d68ef314a234fc2e081e11bde13dc7778535091e22e269fc54107fa34dc2e2944305ae1a04a6487631bde1f1c27b85371ddd339e6e985450a822f024cdc99b091d28ee2a08a3b18e51d7e3af87630c0928ee2a085cd1902114c2a08a3b1bb6169c2588b1f0926284a58fc6932d7528ee2a0854518e6114c1fe830d0b9a12bc2588ce71b9a2c7c2f394b9041628ec676c6931099339e51794bb19cd2c7e3d687e1147619440778b1e88a733b4229846b08de34fc9b180a52a9e54043328d3707e6369a69fd5091b59114ea84845319da0fcc779846d1b8e1994a8092911a7e369e2e28da69b9b3d1c2358ef899db39242e385cb1b9a340c67685c91a2a114422983f3061a374c2e2854919a6360c1fe8cf924f60fe42438ef31a6e1d1471094989b9b33b42e485c70b96392468a845108a60fcc1868cd31b0612c45218e670c0a18847a3846b08de3be49b18dcc9ccf17ec94494f70a5d39763ee942b0d6139262e58c7519da114c2e584af09623924a5c8a149c9317242e587e10fb6345c228867a9c431d7c3e34e0b89d653fa676c453146317342e58cbb0b96171c2e68ceb095e12c467694bb146138062e585c70b9a33ac3ef94b9197612c45184df98b9a171c67c8ce49bb715046e1c5c9192136e678884291df133de03a8cf69b3b03bc24a4cf99e8e13e427e8ef92b6e382a67bc37d19f116f6305933088a7114c2e685c90b9616f46c18cf719d2334425784b11a2e48cc5204d838b9a172c2e38ceb19a612bc2588d1b2466290a67bc56f0ace16f42298dd30b9a17142e585a50bca169c1fe8cf71b06338c65d8cf1095e0fe436c8ced1a6e3b8c7778cef086213dc3278d6d1bde4a8c97e4d8388a616f42b385a507fa33dc6e9856d0bc6169c2288d830d2619ea6c9ccc5095e34126c1c5c50b96125410e80ef0f8e1cdc6928a470962335c36c8cd4948f291c36c8a449a4b33142588a3699ef0c346e985cb1e823c4477c84f3085233122dec45307e617342e585c70b7a159c2b68d831a4a33ac669848719ee364c6cbc4af1a35364e2e2855124f6552267bc30d1ba61ec46a0959d29ee33da692c56f0ada159c229830d1ba617142d285e50bc60ff46c98489090e3504afe94f7044233de69b8cf7004e34926a0c5c50c4218a46a087c69b27171420f91650c4235026c1c5f908a2)))) (q (q (ReplayFast.packedGroup 6 0x17242e384d58a323422245c825091617242e38ca4891707fc2458a410a6a2ada245c1ff09aa084c2458a450f6614dc2bb44d583fe06cc44a84d50d82183226ac5c5036607fc4d886c30aee084410a8cc725f107fe412818f036617242e285cb0b8e34544d08d0303fe135468e86f10eb62b7ca1f84510c0a1c9c24a86291a82334c3e384350a2634da393c5c70b9620940c78d030366135468e85c91a2a07fc3ad82132d95135641285c70b961c9c68d85c70b961352393c1ff031e20942e385cb1a06172468a81b30e4e2ccc4d0869310ea06ac3b9876b0dee192435847738ebe181422885788e4f1dac0ff88250b8e172c0dc87270ee60f4c2d18eda8ee7171c2e581b3104a172468a876b0d2606e444f81ff13424e3c940845124f61bda0ffc18f104a171c2e58d030b9234542d585ad1a3a2ccc0ff87278782308a0ffc1b3104a063c2e385cb1a06172468a85ab0b5a1c9c349889f16663474291857d0da61e840ff81f90f361dcc49b8835297a074c521846d08c648cc9418ee70c42183244fc5cb0b8e2ccc68e85c91a2a171435f92f918464a041e083d31a691c9e41285cb0b8e1c9a412c1b3104a146444f818f0b96364c44f818f0b9622d451b80ef046a48cc941862129ee046a45ac5cb031e227c07e8d24913f20940d98519031e370c2a28825151206ca412c18f297220942a08a130bce082c41288950a820834103818f0b921714648944d096212dc6658693116920962e485cb193652e441285cb142920962f38207031e52e411988250b96349405e84b1036607e43cd85cb0a160584a578cd725da31a2412c5cb138612c458e448d8b92172c64d418f891a063c70548078d821b0c732472789aa346a31fc1b50ece0ea226ac4af19a51236246818f0b96171c64e448d831e123426a818f036613ac1fe85c50a9e1cd439f872b104e53dc2fd869b0df614063ad85a70f8e08342f344d58b9631d2246c18f0b92172c68c8cd10b92063c2e581b30e7e4a0c2578d16831f17240c780ef138a123426a8545100e337226ac5c90b8e22da246c5c70b9227142468cd9138a063c24685c90b8e2092246c4eb07fa12340c7820b0bce15f438e89c501ee03bc10c81b30da61e943cd863f0c621c9c49488cd113e258c26a84291ae6473c54c8e191b6236cc7558e63020e27d226ac6d30a02130c29f84d50d7e1c543064963886e10c4771489f8f4a17240fc82030f362ae444f89628c7f063c4e292830c7d12360c7820b0bce1c7410e84eb0366171424692f92a61209e4138d291df12a262d386fc938b063c4e28a450a6e27140c78a450e1a1ecc10e85c503664be410984eb2a6215da522c21d043217143e38a4507e2105c3af4a458a7e15c424749c58f76063c10c848d0a7e06cc36183f515bd209e21a843b1ad9063e0c78895104e27142488a45092929362758552938b06cc0c789c50a6a14ec52684870f162902526c75b036617143e3878b042a15da525c3752c3527160c788950366271422888270e7e5694522c45107e606cc34992ac904f13ac4138552938b2c7c42648278a8a13ac0d986fd09d6063c1fe85450b4e28242f394b9040e058429a84952412209c50784b718f526ce37e81b2831f22540c789b3109a124434b83f10c0926ce0c789b1912a183244fc37b1829225634d84170929209e34984872dc21cae6dc8435085e3b8a28acec1086a3a920c7c1b30f4a17242e281f904061e6c2e386c50a2a227c0c787430a8a1cfc612926d15a631441b68d331d824be421784871d55063e2e3879b040607e42e487a50366227c2e2818f0e56209c97c472b8b921a4c2578d22831f171c3cd820303f217243d281b3113e1b0c36286d30b8a063c41392f90d26121ca7a872b26ee12bc56a472b8e560dd41bd8bf0904f1b0c36286b30b92172c1f0829d1a7a34c409484d329da23146998869245257220c7c5c70f36080c0fc85c90f4a06cc44f86c50bfe13ac2a9818f25165bec44a472b86d249b454a836f1511063e09e84eb0b9205140a4818f06d20dd49368bf0831f06cc36987a50b9207e4101879b0e5624a4413818f245e019c21d8437136227149458bac936308cc2f383fd2516488477c8ea525ea079a44fc6c5113d14560d986c50f4a17240fc82030f36171c924884d0d26145444fccd90a8a2ae466e889f12c75b4460a489f86d20dd49368c468a2b13ac0d98515113e0ff4522489f83661b0c36286b3086a53c47738e85113e118c6d6489f8b92172ca0d93631dce3bbc720812909a6227c227460d87e6183245ac75f0f8e213438884510c09122610984890af5068e1ba81a2912b12c44d948078962293231fc5cd0b9218fc2578cbd01de12dc512463f8b9a172467a8cdb01de12c45254453806a045a0d9c453100e17342e485c7036633cc66c863f109a209607788948c7f171c0d988070b9217346798cd90d26362226ac48f09221eec20cc2190a7d06ce45a8453100e06cc20c83f509aa26c46c144d5900e06cc26a84eb12c510662e585c7109a123c0778535148612c466941b3958622d44038453159e266c1f881b31a7d0c363ad857a836722d4229880715862b3c4cd841907e21354275830d0b8a171c3da87c30d2e1a4c2bd81b3035e209466f801f07fa291425b95bf144e4f2c31f4825895e114c3da857b035e06cc45a8693100e) (q (ReplayFast.packedGroup 6 0x247648e8b3517b92d4e10582f0966b0bec50d4b3381de03a422c4b2981761a04593c7d90d612c860648d44963f1a540364b1d8f561eec35840a7ab8e0ad405382f0960b1374918936d24da109a577c78b0cf522160b8888529652b9e07682f095af00cc0424ad581de33b253ac66705a22a323cdc6b706621e6a52fca7514be272403a89a694bf01cc0388a5e94eb2d044f3806f14e92b4e38c93ec959f0aa449f4aa995ce279a287c50f15512b26336856d08b52b16a17936d08ad2b0e2fd86509573099c30c805b05dd022602b828d01112ade16e824e95531b0c54ac56709cd2a2612982f08e5f1c0c39741d383320eec0e94a4b8bfe1bea523cb6b060e287a522caf326fe2c12521c3df041a085416a83cf23fa0f42520c31122d51d562e994048acb13ac0468be083ef1684b2b41a188861d540d093cf0aca23840fb88af090528ee0be871924da0d9c129838c946f1ad40938dd690730f6c0b78838946712cca494a318b02110c2b2c5df283e1592096c4b5025928be70f8116942b182421c82b2938b17ec37d416d876a05b24e1c56909c126ce5548ac8936317e42ff832902f126864c894f4933f0e341b2499d825251aa4cdc66508b5258e8dd91b9085e46da494c64d0c09237623684671e2d234689b9009119b11b489d48b785ba424a45ad2e3113f0d3480f902508be408a1a6c34d232a118c8c9434d88da0d3244ac6010cf5214e2fc86508fdb1c3c1b1424faa0e093a3d2ce5b07c61fb44298e111c7e1e9415f8b8290a71fb41d78e5b041a08541f182cd05ae38fc3d28dab10a63a0c7308e511dfa37b40f3833f038a2bb2429cdab075e0a741ef820d042a0f841f1839125de2f2c4298347108a3a8c44a92b31bda079c0e28aee912b0a7414782911ad6572c77b4827803200340ae4825868e2faa3f6cec705aa3b1c1ef820d042a55ec1e883cf1c3e47f23d2c29d05ba38fa3d0c73f0cad1e6e30a834704ea190c47e923d023a094400383168ee708ec04987e48ec70db4548472b8ba6175405247278e4e1cac9b18ef48e57175439385d10e564a7c791472b88be3cd2393cdc92aee3c8c2318f348c1b12cca2845ed8f9e55a22c5c12709ee162635a84d08aef17b442882a082db0dbc18887050ea247b4437887d02d915ce2c489308a2b162ca3993b11261144e46e88d08a030524116818a89ab1bbc302441987c61a743e34203846203340f641b3a64a1ac20c7c229271100ee2e485cd031e00ec64240a58c42107a01dc03b040602942a084d4814b080c20c803b036602940fcd3a10df90296101803b031e06cc2e285150fb61d6c50485e729720fcc10385770d8602341fe878d17ae553c3328537014a18140fc85010a261a444ab85a11c0a07146e345158406106401d81b32a7e1bd43f086c10d86594a26ac18f1461106601d818f0a8a3802101c03b031e06cc2e685cb0b4a0ff410185450e7e32ec395956f104d080e01d85a70b4a26ca0fcc18f0b9a32e42588a2e807f00bc7a5403b8076172c2e385cd031e33ac0d986d30f4a07e4101879b197e4efc01f8535083214642a18ac519fa135441380672c360da41ba8db1189913562e685c90b8e33cca5793bf197e2674ada86210ebe19442bb85730a5e4ce45198be72a2601c46aa8d4f05ba356a20cc1b308321cfc2a94419831e00ec01f85c70b9a32fc41394bf0bf633942e58ceb0a76172467981b308321bd43ad87ec883300ec0c7803f0b8e173465f93bf0b9633ac0d987431b6214545628c4d06da307201fc3fd0a3a06ca01dc5c7031e173465f85cb19d606cc36987a503f2080c3cd8ac5007633f42a9851d16a6258c5258c4c8077171c0c785cd197e00ec59485cb19d606cc2a1873f19ca1cac0a294d3247e00fc6fa84311a9500ee20c85cd0b8e063c2e48cf3007616b467285af133a17143dc920b197e33ec1fc8d3709aa17fc3b18a3a89ab13542bcc0cd0d0113560c78dad08c61a0477392f30152116220cc18f0b9a17242e38cf3007616b41fe403b883206cc01d81b3083214a42e685c7031e172467981ab0c1a07a220cc1b3031e17342e485c719e6201c0d5899d09aa10642fc857903da183611887b88af31e3433d86f7264a397226ac1b3031e17342e485c719e6201c0d584d48a273b6c76484fb1bd113562e685c7031e26742e48cf3148e10642fc929115ad10663af860d0af1063e0d9818f0e7a10643c186f68833063c26a87db0fbe06cc20c848d0a821bf226ac5c7083217240c787ab0f5a06cc36185cb1a2a07fc66c85ff0f62171425884af1492347c07787dd0fb22134a17845b015a4b6c59082310b7e13542a944198e4e063c3d487ad03661b0c2458419295e3994289873d0aa51c9e0c787a90f5a06cc361848b083252bc73285130d7f1f7c3ed86fc8a2706cc37884d50fc2386a26ac1b30de2171c28e83d32dae3b242358eda883306cc28c84188917123c244884c8833063c0d9873d0bc6154a0ffc4190929063e0d985c7031e20940ff848b09aa144c28c899e89ab06cc2458825031e17242e384d50366122c28c81b30e4e122c412818f0b8e1afc3498d0e8d7f1afc36285c50b8e4be494083e1053a54546968d3118da313c1c883471a6a4ae4699472783fe1c9c3b98adf1a7e11443028715148a22523b9c3f507e60fc44cd4727891620940c785138366) (ReplayFast.packedGroup 6 0x6860eb895f02e6263c1148cf5130616144c084a10bb623ac452840903422652204c67912ce110c0618476834333d44c18173265e10243c8877f03ae257c4c7858500e603b4301801d0c02004435186870faa19fc0d0897b054a2494175832704a60912204c1d712be05cc4c78cf51306260425084430b0a0fcc8fd417383ae257c67a898307de0fc41f983e51312110c2c7840923ae47bc0b98980881333d44c183e51312110c2d8898501730fbc1f9898127b602e21f2c5a7010d0e5e116860c83af01cc9d486010cfe01cc07681d70d2a2a2499d41d78c021a040398ce5003618049c382b90c0600741938d1283a71eec17640d1837216fa043c3f307ea555a039c0730d2a1aa2039ccf51306252c301801d00220fcc1fa86a9093e021c4c7807312f622e44c4844301a2075c05e80bf12be259c1198503078e06a41528cd30f660e94176950f048a4f7419340d199ea260c043898f00e625ec0e983f507e622e44c4844300360fbc00883f101a603449d985b30a0608644c287b30a7e261c26291d507f226020ebc3f32095074e1fa83f311722624221894b093e075c825801b002203440e9818f1331075e05980bd017e257c4b3823328b101ce043898f129633d44c1849f00e6075c4cc41d39296127c0eb407380e6021c4c7894b19ea260c00d801107e61d440c7895f01a2089c05e85a307760394826882d088621f4472944d1311063e1f783f107e633ec4c48981088616348eb91ef02e70fe420389850a82261a039c087131e252c67a8983093e0fbc1f980b5133201cc113895f19f616cc4c4898527a2260205cc3f923a502d64a5801b07de00441f985b50b4e16c44af80d1131226144c080bd08860fe481d40738afa0f6467a8983093e03842e683f107e60fd43a880b512be02f40cc83bb072e039414c882d106621f446d87f310264f3c0b4810b13122394176857b0f6614fc4c3817312f2094c4b08073130102d63a8857d19ea260c24f80e119f616cc4c4898508864f3c47088db114e22bc49784830f3202e2043c94b19ea260c24f83f307ea08bc488857d016a262445c897b031e26643e787510bbe23ac94b8907010e265c072895f0b5a261436c876e81cb02f40e9408781ca33d44c183e508fe252c24f86a9002e00441f884090c9e26044b0808700e63f02204c1510d510f96488857d129633d44c1849f045e063c4cc87cf0bbe23a41fa83f3016a262445c897b01c2173454194c307ca261c203898087cb06744cb89110afa252c67a8983093e08bc0c789990f9e177c47688230d520fc41fa94f512f2254c4c08ad102ae25820cec3f107ea1c14381897929ea261a0c7c3f507e602d44c488b912f60f642e889110afa252c1178cf51306127c35480e10b9a0f8c3ec8e310eb6257c3e38199033a265c3e9818f0cf2259a0cec6ff0e1a25e44c3817327e50396488857d129608bc67a8983093e03840728799090622a49f840e5929633d44c1849f122215f4070822f01ca067423a85df17a623a44548a090901067667a89831296038424f822f122215f407280b513120fcc1fa80bd12be36d42d69547133226143a687cf0bbe23ac48380b987e60fd4239876f09e647e205ac9110afa252c11785d719ea260c24f86a901c225141f285550886039423b8473017e02d405c89670cf226642dc87cf294a1d3c27588e911d628c445488db120e067424084830ac21dbc30b868b0d6a182c41e888f0fe210241fd40e59146229c45488ef01ca120a488ccf51306252c24f801b00220fcca51898919d6257c06896668dc326244ba83c10dc11aa64ca894b0d520c144b38cf513061a1c2558911131e1f54654889519ea260c1fa8e31282626244bd8581034132a63ea894b045e1a1c25580e100360fbc008895f01a2166c05e8bd31d9e40f4504c42d130124464a58983132a12ac44a81d79296006c00883f3274228244af80d1131202f40eb46a9929633d44c18995095632a44c0891107f21aa44c287d10a8e265a67dc5a919d524461f791448d5333d44c18995095603841f986a9122222c49cd84431312282444a4ca9929633d44c18995131e1f546544cf987764eb267ac69f19e933de4bd874f1172262267ac3f107e603e424b4cf3842208240f54cf187e20fcc349849699df1a4c2474ceb83565132674c94b12ce0bdc4b94ce787de0fcc9fc4ce58c0219fa671c67901a5224e07c889282c35654922813702c1337e20195b703d133761be8ab099b7512c70382f099af1e1c66b492b877624aa66bc77f0f8d33569b586b099a70f1c9a84cd186ca3316314871929ed0ede3c08f0e831f06642cd83b70186063a65fc7d70e961bcc2a54cbd8c521c34a7b4cbba91a1162652c05928ed32761b68b569937198433187c6990b039c34696aa81430284b1f4c838d2a2c9a2cac6df0b292bf657e8c0898db299c18389aa98d31b0c37d4afd93ee0c1c5a64a8ba5d6181433382ee8b2b16542f64a5d95fa29740a58a8a98b31ea43684c518cc2199c9c54c4fa896479c1ac82ec987b30f4556836d1811313636184e6988f1bb43024c23985212d45014c1d95620ed454d4bf1860e2d7a5f3c3c118c52f763da82ec97af1e3c37d4bcbac3e44423b1c76312150bf65ea82fd19292eb63ee81b296f72f5417d8a12814f199c0534b35859e51ea567c5ff159d))) (q (ReplayFast.packedGroup 6 0x39ba4b0c03b1dd5257e01d8d7892a700ec79b494b80763cca4a2c03b1d25250e01d8eb4926300ec725491d807636f248dc03b1e31244601d8f2e91df00ec79e48e580763c1a470c011267d131e1dd84c6915f08a499648a78f9e3282451c713152522761129606912b0afc6c8487387b621ca43ec713128520b63e793d8902703bc426480f8b5e080a406c03b1dad1f4e3e785e08e0f448c1c890fa825b066409645138a2624c21f2c70707c91e563ad87928ef308cc2d981e88eef1de43ca8776890b101c45488cf090a1e8caed47998d3e479a370c623051a4c4a36cc535272d1aa6077811a8be35b1c2f894b28d171cd439e87c68a47148c91f46178e1618ba301c7dd0e921ac2300c6011916455c22f91488c0345548ae8465228917f600887610eca50aa2edc69302a117661dd8c0c8b6b40cc8e281c72135165e48e8b468af732545f88a128af331b455645738ae63ebc21991ba8ae710b42158fb48ac3182c1fd455b886646422abcfa908563eb2298c42d08724682253d20713650d2e383834a8943165cb2b44818fba193c3a5447f8e1e5bd223cd2d70a95036e19880da88eb1ed43c944738872445a204c70f06c90fd63e7936687e714c40fd932a87e3469481443ef8f661e4a1f2c34b0a2615ca0c9c7d103250c3681e830d209d0d2e2628b2e861b13cc82a41fd845a57820fbc60908fa184c95841d78b6e14aa0d2c5b10aa1068e1de963083430ddc1be8c0a833b22c444e849d088607f49ca410b901a042a0c9c6350345063e3038efa82e75a64475415f894e1a1c5b8410d817a2b32072c2170f8d036e30586b7133a21a448d8df281731c3c1b040b585ba215a043c1a9074901ce3e78bb0803b0a1c133401b8c36069200bc42d208d00464c0801b131e004406d899907de0fc41f996af1306128400b895f1b6a262422194a323a616dc1fc8984802f006c4c7898107e200441f996af13061284039897301ce1a342e380db13320f74301801d002e0fbc2fe83f50452166c2ed88e911521214a0184071312261c45c80870b5605cca7a832b130a064c134897907f21fcc874834b22ed006e06d899907ca2624008823507e20fccb578a11130602e44c240119302006c4c2810d01ca01cc008921307de0fe48a4401b821a006c4c780e5016a00444ca801707de0fc42a38a99132e38bc7eb8980821b036c4cc801b131e03940438989016a01cc4b98011132a1a244a580df07ba005c1f98587130a151c2a089971c5e26044a98a99130e06743e8863500e208ac0b8855b1f95039605a80b3002226544a5807312e615f40728acd131d02d64a580db1332006c4c7810d02be16d405a415f80e600449098ce6821b036c4cc801b131e0f944c480730022484c1f983f5021a40342ab9010821b006c4c780e500e60044909901281cb036c4cc83e5131201cc0089213132a25cc4a580df0afa16d42d8895f130a12dc113819b021a203c94b81cf029625d205ac0bd12bd006e4a580e5045e01cc4b98011132a1a24909855e8023036c4cc807312e6252c06f80110afa006c4c7822f01ca26042ed88ef102602d44c285b712be02f40af417387e60fd418640b5931e15f4072822f0bb623ac45280db133219e44b380bf2cf9006e00880db133205cc05a89828023004406d899900e60fbc1f9867919d24fe2008c0db1332006c0088ce282bf102408540e5897e12a40d0899481b7075c4ca818f01b605cc99740db831e263c2cc81d7132a1f3c072895f02be01cc4b983f103ee33ac4c4847911d223ac454890728061dd44c183af246633c44a5898101b6487411780b308122f4a0fbc76b031e07dc2aa85b908e611d423cc18f281a263a23ac18f131e16640eb89950f9e03944af815f00e625cc47488eb1152241ca01877513060ebc678821304161cc2239c76b01ca257c30080b308e615e44a54473831e263c2cc87cf00e625cc06f822f17a62604204c07112a507de4c4818f131e16643e7815f0bb223ac483877507ea0fcc45c897b076a25d20ebc6a303ad063e072895f19f626240c785b3130a075c0b989830173110c05c41d78ed622520c7c0e512be1dac44a818f034305cc4c1415f87e60fd43a88cf681cb1dac44a81d702e6260c0d080e5129652ec2d293db130a06e400e83ef002226044a9815f2de103961fa83f30ed622540b98983034222e44bd807312e6039c2d18227017a127c072882d106622a440988a71c4a042c504847883af1dac44a85a307e20fcc1fa898f03ae1f3c1149233129602f425a88f50bbe25ec47588b9252e1b820ebc98f04521f3c2d1807312e60fcc1fa8983265e177c47488eb1152241ca018989117233e44bd41a19312168c039897308f6110c94688e1115e4f6ca01417387e20fcc677407392ea33d44c18073131e05cc250898082e7075c0b9895f07ea0fcc0d088b91312066c4cc8073131e1f3c1e082290b224cb40a1895280e701cc0fb80a38d2a028a0fbc1d702e60fd41f981a1117226244af8999078233d44c19393132906860398173003618040d081f705724e1c33e41f782e601cc94c88948343075c0b9897b1332257c67a898f265e20ba0b9c073003618041f983f50342262445c8173132a4e1c33c82b882e706844c4808707e60fd42d589850afa22e44bd81d712be05cc4c782290c1a23ac94b81f712e9) (q (ReplayFast.packedGroup 6 0x175432f8d289b172044aee833f1b163b2c16694529b172044aee833f2b2e35326c4c5631d020cfc6f14811812e0a44122803925a6204419f8ecb1b5217442ea95751a9b119c7694811812e0a4412280391a7a4b4c2e885d51be2362caba84671bf5025e2b180970f6e086c10b87bd1cfa20447628d4d1d420cfc6f395dd1ab60d94a2a93710755360e08189dc9a9b025c2e885d525aa368caba82d51d62514c2338ea69a63146437d4811812e158c73e86c50f7a086c6b581c104920d94193800f064a091c6c187b7042e0b341d545638ac60ccc04b833510223534aee8de71a421c9c2938d309023383c408929a9a9b348439395dd0e82146498a4563812e158c19b8d4d1d4223dc76f4d4d8ac6353404b83371d8a360e69087270f1e56626a6d3450ac6348439392b91a9935b6485814922cd35366a68dcf066e3614ab582831c6a39e496a8dd51ada3c046bcc2d528a535b60818ae908ce18ca6a6c2912ad5349e69092b90e4d158e04b85631ada379c67ed5dd0f82087c1078d0705224c8c9a08d4d25aa349c1778ddd1b16378408982dd04de040c4e54cf780165112408cceb1d891f1669087270b9e1744ae84563812e3a846f58ceb2bb9025e1b48563012e086c3de87c506c620423e2c563012e1f143e087b7043e1ebc67e8cf7050e0904122800b001e09949d9959499fb158c04b821b06d21ef41b288118e7e48a22b1c0971a0e0da43e0821f0436083c3de856304920d946bc881125660bc46c18331067633f496a81131b22367c7298d891ac1364669093110e4d36261b485cf0f7a175408189f509021cac9209211220a34d47844cfd86d200f43de821b06ca341c3db821719fa3a026c1c369012e204401e8d790f7a086c2b1824906ca341c3db821705aa3b7c1968e9d19fb04bca2a83ab0556007c3958cfc90230da42b180971a0e20446c18d851a0a09cc5334d839af20cf419d82d51bd535ee6c28f01085a3c52408c21b012e341c1b487bd0ac609241b28d210e4e1f0410f85cf0ba609ac178922909021cac2a584eb0a2e35ec4088d851e02341478a842d1541204604b8d07067a37c46a68df70c1610b40248811056535ee6f0833d1cf135e61b487bd0436158c1248365012e341c3e0821f041e0904968811305e248a424095d91a65158e04b856304824fec1438e35067a37622b1c0971a421c9c2b1833d06620cec6938d5b1c2e4c4470e4d278f82087c6ec8deb050e188c164824505de002c1324563812e1f0410f8e351ab60a1c3118e0f048a0ce40058edf0ac6099204bcdcf2536577419e83391af207041a793e3012e3b7c16a94531e0210ac23e889110064d941b48d051a4e36126bccd790f7a0da43d7874b043609241b292289af35774197833904920da469087270b9e174428c8d791af63ca47404d7b9a421c9c28c87bd04360d943e087b7042e1b1437d8327064a1e3c00783ab048e09141568c47052e569c30b4d799a421c9cb6486f90d8a3a026b5cd211ad61c9a6b9c51b255535b6690957f0e4d35ae28c8d309aab0cdc8774d2784fe009403c80dd1a4d34167628d551c1d2be6682859d0b062be26adc287256535560c28d849a9f353c01680271a99353e6f880251add0076311801c9a67173c2ea8d329a970db461d4d4196b60ddc5504d3f8c46195269ecceb253534de219842b1add34d669a8eed085a35ea69ac429086235ba699d2111ce134c639f93149a5b1d241c64d29aaea3b4a693c049012d348e2ff867e9a4355dc6908d231e364d8c2378dba9a4b012402580969a473ba42358f1a9a43119423484611dda4d8c6df4d1f9a0a30aa68ecef12ae23a1a68dc70b0e122f4a070c22b01c134660d9864b17a5345e2d394b8810700340414d15a6ba5acc1324d0f867a061451b44cf824e13d42674c258b3216346124d0595f616446124d03884a342a680d23d0fd651f41a28cfe83e712fc0f9410d8b36043267fd4e50c8533f610d821f00c901860308db699f706d43b394af09ca0ea267cc5990c1919c60da93e8856f02bc33882b699ef09249878623038133d607b801e81d708bc0754cf189ba49249df4ceb85224aca674c001000e054a242c12709a1042e3dd87ad0e950386070817100e212140854bad8c9e176a323c3cd03dd1916311873b24ca4be433786048bd3191c2f486448a2718948a8434b8a260d2a008c01117592a2e0088a8a988f00446234ce78022513a567c011159d24a6008892889ab004426a403f802200fa672c01126051d7e008875e917b004445e41b3802206ca671c0112821334e0088fb6995300447dd4ca1802249ca645c01124f531b600893c898ab0044a244bf1802250aa5e9c01123612ec60089418968f004462a4b2f8022505256fc011231d2b460088ade953300447224a9380225252541c0112871290e008949c946300449754a098022520a4e1c011278126660089342932f0044992493f802224fa4cac011256d263e00892ac83e300440f8498980224a524c3c0112495261600892349307004491b4981802248aa00fc011003d18160088604833b163434387cd0e9e067449b876e92f74e3405849798f6a1ac2072c21501c9229e11488a680e708a403944a1845212824bac3c927e925ce70f8a428e5f1f44397444584e611120d7c6cb138501f60d7807c807700ec6fe49678076) (ReplayFast.packedGroup 6 0x63c6e7842f1dd9063e6838094824317ec32a40b59a42574c393409d8c16355204ac041013a025475d8d651d8a002469087270f5e173c2e987bd0a0e146c2a88eb91bce145c38e874b0d6a3a9c3958993085a3ab204acebb09d6010404e8d210e4e1ebc3de80950a2e141c28d8d4f27a61d2c39580b504f239e438e8009024237c47018df70d6a10b4947412184f21c7472f82790c16343c73940b580821ef404e87af27a61d2c3958ebb0e3a048469087270a36145c6a78507016a13ac00485d30baa29b45358a691af6101c6fb8f0b1dca182c51b41838c1643da090cebb1a421c9c28d85171a9e141c04a84eb0082027400485cf0ba6061468295dd1be2380c39586b5024237da04ac041013a1ebc3de80950e964f4a04ac5cf0ba615440208d851a421c9c75d85071afa1ad428b872b1aea146c6a784eb0e3a34d404a4121885a560494741138d6e0d1ca589247243d02d6020809d0f82087c3d787bd02261d2c240828705e202d2089cd210e4e3aec283851709d6010404e800904361ef460592e306ca0a1c6e795dd0e4636147808f43024e361a05ac0092bc6438c69940418b9e174c020854a813b3484393809d0a3256a404ecebb016a09ac14895dd05060d3c08981211b9e1824016809109d612146c28113016a0a446e7860905060d3c13595dd024200b404884eb090a0fdc10f87c105e20da469087270ba617542838d7d024e060c69b8d75084255b402180131aee519404e8d5683071ad40938609005a0244242800907f60a6487b89931112224445d881d099e49a411288848243373c304802d07ce08e404883690012348439385c51aba34bc692843911ee39e427f856105662224448888d111648f445d881d100623ec3f58d7f28fa01e432186410d12037c382818303021c743908121262a1f940aa8507032e39cc47c8a7b0e9e1622089c65f022502761f58239013a2ada089ce1f1cbe35bc10f8009041e17442ea81131b5e040caba89ff13f6110c77440b59a5a57746e78d3d1a421c9c2e885d52aea55ac98d959d1a9e363c05a818f09d6141c10b892d112220746a685d50ba255d400481c502aa049c2338f1e842f119c6bb418f9a7a4c6c69095a10e4d02d6107821703ce373c6a78d8f1d9607140048d210e4e173c2e895a10b7e1464283876b1e02063c77840978bf61be204ac0091ade4a3c6c24009889a002404b82d52646373c04a86090f6e0244ab5826b0c6610e4496888b0fd633fa04ac09700120e2410f87c105e20b54123800d28ca4c8c6e780911a421c9c29181e528a6363c1a785d50ba255d404a85631e02397c68e8ee91c86181c35a83ed058202d23dbc009012e55ac2e785d30e830e0c2a8444d80120b54a2982470016348439387911e1e4ad43a086810cb6025c9918389069e08e46e793350c660ebc69e8cfd012a158c6c28d75089a35bc35a81f68e830f9c1f48ee48cbf3484ace87268c6713ac1fe80971a7a02542b185d30ba218cc74e957d263918ce04b8009075e34f467e856309ee13fc68e45238f8a0022242c2710c6511362e985d11ac255f46be429980a208e4093809107d217442ea847d03ee2224795865b11761f94242808f089a11746bb423d859209020cfc19f10e50706af8801a812b002469380968083348428c87268013158c69087270012010472395711d39010600480970ac6348439380411d3a3a549a28d61012a373c0e0823d1e723a1a11ec2770122025c69e85631bc6009430484f5087224b47958e52812b025c2b1829125a6091474380391b3e17442ea957508ce3a3a020c009012e1edc10b85d10baa02541d5804105224b4c122800d001e00e419495950bfe3754780845d08ce3cb2020c7b7042e02541d587410012348439385d10baa373caee82991a5208f402095750a463cb46618d84847b57740148d291b9e025c69e823d1e86393c6c28f01263a0fb4093823b012634949bd892c85331edc10b80950756002411e8e1f1ba908f604b8d210e4e1b1440840958e82002404b8d3d041e085c32f81e7107a373caee809105324d140e087f104d602546cc8d471b8a009411e8daf0c1213d4319c4391e5624b204ac21f012e083c9a2865f022609acacb80951aee348439384671e7235ba04ac1c11b9e0244aee95971a4a18cc04a8e688c6757740e282c502060b344db4095812a0fac0148249043e1f0417882390d8a39cc09387e9108a20fa14cc65f0532025c3198dd519864d146c24cc3838a00a404a8f43024e0fb404b8d2519860a0c71a8e7904720b14a924cc3a5a6119c780483d812e0a443f8c2cd04811d0600480971a7a34843938ed91bd63b7c1f681270d8a1fc43a08cc28fe320f432f8da92b2e3b4c04a80971a7a37ac0048edf268a35a401286c51b9e07040488d2504ee08e412787f105b6212c41fd46d068a0c9c00c9464907b002476f86c5012e348439387b7042e0eac408d595064a003c12283831a91002640895dd067e20f46d4865f1c7a08ec004465f80720b2c12340098ba2174c04b8d3d1b1255f440895dd067e20f46d48ed9024e1ad41f68dcf0c0e024432f883f1a5235a40128d25001202747a48ed29a534d1404b483d8ba2174c04b8d3d1b1255f440895dd067e3b6409386b507da373c30380910052362c71e823b0126197c41e87f11a4a4d146b4465f8ba2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c5d48c0e80830af4123800d00820a1c4398041057a091c00582872896454c1c48033060a514c4db8d2b14f634ba020c389057a091c019800d00160c14a29829704ae2ab434a80410ae6108c9cb936d0a76199c4d195c680830af470f824700660e2414b8aad0d46094c124802127f60c14a29826b15664db46078d1d1a0a32849df860919fe26ecb15871d0206010449e4ab3857a2ab433380d716510e2615e8247001e0f8c141838905222ab615e824700660c14a2989b7136a56c24d4cbfd18620db45504305857a091c0068305050e26a4439d25924ae199cae3821310e526a618282bd048e002c143944b22a626a401982c51c3e514c4db8d2b1a5229ee55982190bea2ab2182c2bd048e00cc4d482c5057e387c14b830514d24db49df900094d30af43338a68860b29ec4d482bd048e00cc14b82571c3e26dc60a8305137a0ef44fb49a9857a0a0c1f18247001e34cc1c4c69524b2495c33380a704261a043ec89a9071134ce15e824700160a3c1418291058a0afc70f8d331a6a512c703900105ce2aca69ac2bd0506554c1764d33857a0a0c5718d2a86eb0dd455546bb9942347435d8437058240ca697cfa5230a10b48c34d299eaa407c21690208237083410e811a9a4f3e0c8818437220134962e886809a4310d48c24d1da05e0b048834d05a06e0b048864cffa0620b048844cfd8f4a359c21c8edc99b7359c624ce3b15d23b724b1c9631892471c21591bc968f2d1c1d54cd7a22a4472239cf8719ae11cc7c44cd7885610b47c64ccf8d021d5c30249bb93762a8251bcc8b0e9526fe06180bf137d15ce2b98a37236d1e6e39186070f35330e2e885cf0d01310e08a94de94834eec12342f9857e0b147f690051ea20be47ff49a993524c1a320cc4320650be652082f90c8102ee34e80ba99433e141608f5699371c3c3a54c43820e040c7d94c15857a20464088d2315152046109820b27f6079a182c3052c662042607cc0f057e0b147fe48f791ee5a1a556cc3d155a0c14502836d13ed2ab64d5830515590bde4fa837505ee2f32609c249053a0acc1ae85d10c09010602081851fc1303e80e82c121fd2ed61338ce3130a02225d4c33917f92e8e2a1939695c74cdc4db4ab7adbe0bb2330c7b30f521d2a213c535084d02ee3dd87ad01761984b758c470e952aceb6f82f094f7320c83a4a6b80b24efc66d4a698cfe320c3404a418c820c14559430196b60c045074a37a37e10e47d84321864218124ffd1bd1f6610b48dc49fb8ca2277e645821a93831e0c29149b798a219fa4d4c3570fe1268e1c486808c83012430a827d004e18240a3864105ee2ed24cac0490c2a36324c3cae3152521ce356887291ef0dec70a48e394120eaa456c6110ca122163ee875d19160244107887f8d223282439c64b0d5e0a643024845825e007a41fc83f108a26a40a589a2908b05140a489b8907f26bc4fe8143138112a62549676907b1e042054811860a30222fac40906ca187c32844d185f62f12254c4d109522e8a268cccf094a2eba254c4a9175111762fa865b09a2155422e47f185660c9a0dbc75b036d17f61ef85fd01211fa60d887c7835a007a3e2c6932b7d1f06805914508c6450a3dec83718d629da229d36308a51ede9b483a68f5f559c4c8472b8c4257f2393c36d14810abe15781b127ca0bba37fc05f00b6022209dc13b0d9e540a345c6b5099d1916025827f0866191232fc607247519160c2802500f118f630593528c6713fc47192c70ac1183e3078633218213e4852463389da13bc855460f915a430a030c08919c60252004c00900c117de00486448a27002428945d580121a2a2e9c00910fd028600480a08ba3002464d45cf8012335a2e2c00924a910660048418826b002409a45b98012310a2c4c009228d158e004935a8a47002497c449b80124592242c009221d113600486fe888f002495d440b80123f121c4c00924ed0d3e004954a856700249fe429980124ffa110c0092545087e004930e843700244ca421780124992107c00924d5063e0049284816b00244c340958012494a048c0090f8d0226004822080833fcc1428f56801301040c7846d001101060448f49016a063c02089df00110226004818f0ba21754aba845f1b7501060c7804104d60024236845f2aee4c6c6dd40418082063c01680091a421c9c2e785d1011202446e7860908da0fec22f958d09d613fc2dc8f490f163cb2048c04101220252044c041012a222c3f593d30e3a02246e7809185260242044c089031d024600485cf0baa126a044c09125e101062ea85d3012a55bc004818f0852174422f95751e090026004818f008257146e74009816a17542e98095008255bc0c783e70012348439385cf0ba23c246ff8d6b1e7e182c27f8ebb0a0e3cc435a81270aa21c74373891500660a4c45d8089291a133c2c48e2b081608e42fb8457088e3c6a020d3d300821c7469087270f5e173c2e987bd041e1d2c2a5851b0a0e085c6ff818f012a002410d87bd0532264c35a821f1d710a6604a821b0f7a3b1410fd05f0c1e0d9210bc2930129083e1b4871d031e173c2e9854b0e9213ac6e795dd0122182401683fb11161fac31e809500ce00242e785d31826305cb2f8a80832f015c14693a2831f197c0cb818f0012175460785d1088630520cbd5771dd1063e04a95a71dca) (ReplayFast.packedGroup 6 0x10f435846e19e9a2b52242c6e10909369e29186f89b4710bc7e34d9fab562e7a10fc29d043d29062898a409b3313541fe4d7b9af62a826cbd1db25ce41026c9d0df04ee3e9a6c8c9df0cad363e23391389b1b11b480440b1842202c44c243a393ae2bca195c3a3026e0caa03ec01f2a9e01f2557c7cf2619118620b923286fb11bc230846b20750de629186f4834306841be8379155d0df61be8c0a8e2b1c54317437d86fa29fa64fcc9f235211b48144d8ba00e44bc23691289b13403c8a2847122b9361664585fc9aff0f7c0444a17942e35f66be843b086e466a6becfa7086a3eb24cac2771329343e0128d0e9af70df463e4871844221c26bbc985133d0ad633782b49aeb0f843028717056605e26b4d13d1f2209dc8654d5fa4da4b8a51ece1f147a045a650c7a51ab210e473a4b1784b60792242c52f04920a74118952b09092ade362801093af0ef41df8b1683cb19cc4c48b24837b07940de43d58fb206ca05dc7c108da117c80640419ad201044eb83d501760a1c15e8041156e0af40208d692bb10f5615e80412aa50e7e1598bf085ef14ec24742b18e2e0d8a020c2f701761ab43578041057a0ac41cf936f24b2086407a8623264e4c8460993230fd90e7e33383d50f020e7a1eac3e30d5e34dc2058656856302ec325864f05ee1ab43578041057a0a1c3a3925724b20ac43b0820b0c0a22f46ba85e70aa10ede8ef939921450e765518437154610c48e890a109ee473217bc0412af635a415e966f01765b0c3278d5f076e0f8417b950901760af43d29323073a3aca1dbd5091ad20af4b3780bb0c9e1ab43578041076e35d465085530a9e4f841ea4d758bfe3a221eac3d50ea90ede6b482bd2cde02ec327864b1c3e18143329323076e227a1cec4371ac502ae055839c9adf0f8c17882ed0b8a03c49c84cd38e2e0d9a650c52319410f5632587b319a60f52504c0ab057120f69be8657107a1a021d6ca0907591216311848487ab1d841ea4d6b8ba219fa3b0c3df0122063e0c787609ad3010496a8d68887f10fcaad94d69ad3357c08b4d658aa235866d892e29abf0af474580ba9abb00bca8c80d29aaf465439191de9aab33dca304d4d8fb20c040484b35966e32c42d18b1091ef2b845a547b788be413233ec5d10cf91776315874b0e1e09a205dca3d01750bde2ee82f71c291c4639190f2876f2b6c47b85dc82ff004c0bf43018a2610943888998858349b49cb40bb945e0c0405d8041057a387ca29957b12e6091c005800d166a0b043ec87812d86353428983b7133210943498754858302ec02082bd048e003459a800f001655ec4b994531c3e28bc18083d12d8635347878681141210942ff87b7064e1c642e887e12d7e1c0425682c12cb1353e63f8c1b97fa1b6c63e435d86ba1fc21dbcaad076e108a4bcc7a912f12906004842486071bfc130430181760c0c70f8d5f0602010415e8c1b048e0034a3d8a40860302ec6af8e1f022a010415e8d4f2af6091c902800d079e51ec18092c09a9f02ec70f8d5f00820af460dc11524de55ec1eb8a69846207a2520c3e1022a1e043c4957b2dbe481404883cf25820d761ae8357052d26de3c88c1a8603348c52040bb817626dc5349259270e4c6205dca6901760c044dbc0bb057a26dcad74301a70e0c04534936d24b24efc05d82bd258a4c6c6a6c47305821cb26a5c6730fb21e04592c7170121283602d82668e5b283459284390e59351e2a28009084134f63eb844c9a6f1a541f187dd1916024269ac59b15b934ce11693a491734e3cb3488b89a5331fc2568cb09a3b024410f871704cd283681c904308663d6205dc0bb057a28340208c8307a113ee27d860e9a0b183c27f91e89837082c1099584941b02ec506925904ae4dbc109869507c6306c3ec92c105662662625cc071a962aaa60dca0d26da02ec92c93bf04a6095c9b782190416084c34a83e300820af41eb957b1c3e091c50481e9001e0eb419387f10d921f743f096028ec31d843024abf8eaa1c543024a3f98362afc1b68c4a947b0af4a10447988f2154a2cac22d0b29283605d8c83141903ae11780eb0f3a526a1cfc39f07a12836aaa804086eb30ec1ba8cae940f28fc4fe8a3d140e05b45064cff845a26aa650c5630a55311e623810a8ecb4ed41d687650c0930562858ee0981f13d427f905697533f8c7f584f31fcd2ace2f2823693ff27fc27d84fd233927fe8cc84ff2365268e27c909081770af4020957b07c64b54123800f13462acc05d943305de084c10589ff24de07a2559c9a3057a0a0c55b4aad8a26108a53dca7b21523dbc21690ae94f729ec21c842b1ed129ee7b38433214127fe1e783d70f121fc496049a3857a554a38bc7170e261812336c66d012121ce823903d0856414a3a3c0a705d91aee333860482ff00640bf438989662802182c7810f12024217cc7390e8e0242162c9ff058a3ec42148fae858b10c421b91b6857f3144340404180820af412040418082387c15e9453048e00340199465057e1aec15e82470066010470f8304857f387c02082bd048e0034a3282f90522303c01993fb28a60afc1628f511ffe3f6c19c8bfd086e400a17cc041057a091c00694650066387ca2982f91a3a32846828439060b045cb6142f980820af4123800d28ca00cc9fd8e1f28a60afc1628f511ffe40147ed843905f2)) (q (ReplayFast.packedGroup 6 0x44e19e8112894b13dc68740e1894a03824bdc0e912f50b1e02082c6852b0a5469649d793ae36fa4c3c6ad130d18ce016863291af010446b4b0380822cfa184c0410611297661d8c2e87371b341cd4a3f845249fa4cfc2cd2b650abe07882ae933305d49d549738fb6345a45ad57b12e5087e124821e849f08e4127430b80820c2a42bc4eb14b90fae1f588568a2b0ecc28a487f876a4aba0a3c277028d10f6020843c90e343a487384631fe920b65e989970c5d1f064cc859f167512165988999165902ee05d83438f824554233900e8657367c59f4321835a0c8215fcb7b16bd088e8e491b909fe426a0cbd195211a13fc8d6411b941e0bec5e840a3857e19e415f80cb057e0b5c11180a324721a4c63582bf08a61a3c3e18979163a08d43f0894112e2014c0748b3302364f2c0cb882d0366260416a82cd02ee12141a188b517ce151c362889f0656258c4388c1d06da21fa438cbeb1802300c6028bf907ca3032195cbfd147e53046188aa10e4e315a0cbc223128203a43f08b0303660c7c4c0411b8446250402994768147088ca5d82bf0146151c3248737032e046c08b820f019a1d7c2e04197857e0b5c111894100a65202051c2bf0146032e16b811681470a4c065931b0cae088c051819712e2529c111882d057e19d43f0939f1976114c1b9889e81970afc32b861f299a088c051819708a608d44cf80b30196031c6a1820f18a60cac4384c538cae187c6bb499f8cae187c11180a3032e25c44cf94cd191a0c9a4ced2a92ab62672346c98506c50df61be868c968f2a840a18b0889f713c427d91e49673004c132439f8fba1ab41cf4b118d5a1abc3118d7484472c44111931a966f35045fe4b119622045a1e0cc0119320f045864b11a6f2088e15f82d704452c0e4b88b1d2dd1088e08b828f044528f61418cd28447088c15f8675147a032c06388a317a61c5c12d8c6c947b088c08b8285057e19d44b889838e2e0d92394c37b192d088e15f867904450e561ca9100844728f41118116872b46441ca90de84472c44149822288c3327c59c846f203d088e15f8223059a4e1a111c2bf05ae045c5818b1d12e21544111950508c214fa111c82d16060afc588803518a64b8c9c6897905aa0b345a3846104464b2420a86f70a424a24101893b0e5231a48d44729966e260cb6b8d1f0b461ca2230cb030aa220b497180350a6a523c919843faaea227a111cb11057e20b416a8979059a2d1c5818c5325c6154429684eb0446245ca4b91ad22e645b48c49103234e0e4421f422396220afc41682d512f20b345a38b03006a314c97185512df21184b2782232b1e14ac2be8c6921c244bc8c488b7220531a69718c6918f25b5c690918c98d334a42568bfd18fa53045e14c538aa62c0e15f8679057e0b5c08b82bf162220b468d8481057e346c5d687dd12e234643778b0286430c841d54c41826e022261dc29d04e609b46ac4c2f853a39541378d628f6f1a343db4be78fba1d2a5a2cf7316892eee8948b9988da401a59ccc9f23312c4615f82d715f52c1e61d836b180d2c0e37d8c690a9617eca5f853e95f74de408b4ad99622301c1d98c5c947b0b5c15f49839672260c57d49998b42168c688498396762c0c0b68b0688c348cc29d897908c124ce1c28157070d245e1918e2306491ca66298ad918de2cec0a1962087531f2c36d872886430ab419083a8905b0afc16b882c8bb317645fc48a7a6fe2f9a43fcc41076a30ba416c385051e045a3dbd05123f6119c8ed4755846216b40f64461857e48cc23085350da22f4a370c59910591b3e8f48d0523c2183a032c9830a6a0192354c7cf02e6177a346cd9725ce1eda297c4ad09473f3c8ed843923fd1216499807c857f28f424295c10a5e5a8c3258485057e1f644538a3d0ce61ab42518235122e345c354854f08aa12349e68eae89470afc29786ad090a5a8c32588a7147a1a34b4b8eb309451a3629786ad090a5a8c32582bf0d521544106848c8a5f0afc3ec8da889471544246c7d9133226243aa4485857e229c6d68a3d167e120e32782f58fb221fc35842bf857e34545dd88a7147a1214a5d82350dc214bc25186cf05ea153c2d2969314e62e0c5c993cd172e2b945cc848d07ba039c346848302e20894b3046cf87c21f846d8871924da1504a7a862313221b3c3af8997012114be24286e1046a34545dd88a71b5a28f435180fd12b2128c642919f225e1a04787866722060e54870852f04d132163708a3d2d25128e8a995b5276d121651e8bbb17361b842428daf14e608b45cf8ba117062e4c25195f50b3223a464288a9080a5004b4693cc890b28f45dd88a712b234546d686a301fa1abc3408f0f0dc2199cb4b91031d6644bc2e885510a76467c1ca90e1032e12146d58268872b0b741ca4d15945e34541428dc69b5f36dc5c84d159b8e36bc08b8f0f1a2936be6d78dc697772eec6e4864f1b6618626e4d5e700212eee5dd8dc7914e5a8c6e2d421052d2eee32796a2962f1f64124829d162d2afe55f80908a5f092414e80570a5e1bfa56acdb517751aa656a96f90d5247d49c14dbfadb22e82453cdbf145d0eee1dd88a69b8758941914dbf851e5a8a6dec69510c90e6e1cd83249b7702b422b4db98dfe09926dbc4ad173536ce38787dd07c234926d7cf0f274d36b613596a29b57522408b4da9947a) (q (ReplayFast.packedGroup 6 0x362c1a089a503a2294c11994431be6153c37e910b1b62281c26f889f07f2158c4cd83951366004c05495fd00c126968c4918508da407245ec3e50c9e1ab409c87e11c3e118444f86650d0216c42a784df117a330a1f2c139135a27542a389cb0272275405187e10d5a26b432489a70cea151c2a28d850cf217141cf875f0172273c82f8d15134a0fe41f289d100e212c47dc49a78a8e1cdc4e589a693ab06844d649cf814a109400980f7133621324d6c0a3139e362c1a089ac939f37ec0518b5b14ce274425880711f55272e1f087a51a2a0fe482f4429939613cc7e684291f85272e2548fd292bb0104ae044bb88523da21f2ca7114c6299453783e514d904e609c87dd09760a5c4ae8675146e272c1b58ab70171272e25d8e1f1bc5257625d829704811f3e6858b368ed337d459f43f5909a123c07b842482e71f3c0b983f48b730e843b444bb827212ec1f080b908121c3c0ba86ad0fba17f42dc44bb8272193c05184bb06d6257225dc1390c9e028c25d836b139e1ab44ea82d9139527566b7966e939f04e4327836b0976192439b86ad043617f41e882d91b1512ee09c873f0c9e1f741b586ad0976273c4ea92590cce36145f88a751685275632780a3023659bc5a68675073e297c8b949cf9bf6347a25dc6ad0c92449c25d8737043617f4885495d94ba0f8c72a8d63023637ac4e8417b82f625724e5c341014626b668f89d0934f086c69249a5931a37a413c826d1ef610a47bc48df8a6a4b2a254c4291f8d059e80a84391ea504e66b28139142e04e414b8b4516b504e605186310d5a1abc09c83410952237c25d85511b620b3492c8d271a3e059c68c82d508c2137cade82b3143212b4870917305ba27c20b3c9cf13b226944ea89cb05ba059a46fc4a90cf219d409c83410c62028c4d68a2b144e28b41168461113e362c68f85991582274c46f864b0f3a0b5416688e322162aba254c139068218c405184a90aa236c425d804113de269c4f589e1045a1c142568880897744a425d8f8e895304e41a080a313ce01046c5413985ae37ec35680a31bce01046ff85511b6204e4325803901a6004c04f8423095250ea6ffc0411721379e35680a3225e1ee404f803901a5378e5a2829701460d044e84d1f9bc6347c2368de69a3f3d541378ff09687137c44f82b3015e347a0f0c1e12771257607b895c83a307444de49ffad2a2ff21cacde30729268e4ff9089134642525a0c9a713de27ac26c89e0897710dc897413982722d045a184bb13911aa62cc86a88ab7466c2ad8fa694bf12c425689d486eb27d41ba84bb137504e652f813886bf0d841af8717043219940584dfd843202c26fdc26b263537e605480889beb37d45b54caf980e2aac1bd8cae9b774becab38dba9bef0cd419f907c9beb0efc5a64df38ec21ecca4246e18ea21b826f8c6f10c0937be06780c918d937b605c836a8237046c5ad4deb80e2299a270c56309c1321634a8c849bd337a413682791eed37a67c982732199379e7d5826f21c1378e8948fa704de437a1b5c36b1966531a6f0c7e11bc11da633787689b73087c6dc4de18fb61a0a6d7d3bf06c9364e24a80f727450d069728341225d18a6205860486cb36c420f8e2d0c520d92179c69f05e52cf605180d485e703e417945eb8bd62cf413f82731ff12ae63118ab89363364c8cd471b8122144c38d46eb8e2e0d82372c1790c3117ae8158f5504ee3fc21b8c6eb0bd61b921b5c36b14fe0dc45f5473ba74600544d847338e761ccc10d85230df504de09b83aa993f1b3c1944a8f970e2a3c59f446188c2327c8ca4389896e0e22247cad1091d32c63878a311bb5317663e863718f52c6663f8c790b0631da3dbcc5d076a32c21bec37d0f6e2c646d74ddd9fc2118c84c4ddb84be086a6ecc7830ef62c9258cc47116312cb61088b2c995b12b42578cac9baf1f7cac885e695c7028c57192748ecb06b43b24c6987c21b3ca2f4c41a0e60cfc8b046cf82663102307cc690d0513f6348862e89f71b3c30784fd09f537563bd821f131d367e42f83089967327453347b18f7e1ec43a543f1a34a0fc46598465204518ee31d8d9e993b0ddc64e425f84be185a336c5d10cd919a633484549aff48943628137026635fc1924dd38cd2116a6e7d06b226a0cdc8904dcd95de1e2ca934a8f86ee29ca1b5c37706d62a3a6e4c7d70e952c6e55a8c1102862c6a336c6f30cf519a6334866c9b8f0c7c1b34c3ba3ce30ea6dfc43d271649d26dbc56709c536cea93867a9b5f40f423491d29b5b10a48574dabaade53dc34d88129b53292c33d41a18342299cb208b689a530f8438785d0856f34a415b4cb3a34a407a637cd410cf518ee31d8c6f1965367e6378b669b2f1f5c51b4d7b8ba219ea6bbc7d70f252c961f08b249ad7471482881c5216d347e6278d1e9877239c048487190e23fdc23390f085530aa461d4d5981120b8c2044d418bf21952694d47f06b10bf617e8b5e8ab301642ac4d21a0e613f48b04d1fa85e18fca894d178bf6194a68acb5f186a0dc455244018a3e1002688c5450b85343e10681e69a0b2b4424a4cbba01e41cc0e28c52991b35ec5ad4c85a8de2a0a637c6390c6a2da2634c7831ad5314e8a2912322c218cc8394c3b84be1812617c71718d92dee8a6915908ce405a59dd12d200e119c8944b2d8412079a2fec7dd0bf9) (ReplayFast.packedGroup 6 0x3f923ccc77b0f06162203ec07d2b160a4403e4739ad5a2dc456c42e9aa3a174c1748dc28d4313fc8a245bb859a559a2b5c93f02ee0fae47082ea876f43448af82771f2d0e1685c90a320ca417483990b30c2a182416e83ea844709c413e8f7e83a7483c25b84b3144d06de46684dc826b457482881031f9d01f616a82d700fa04d44cf953d0cf6386c49f866303a6521408b9105221606da0e9c11700fa04d44cf953d127e386c88289ff036f40246c79136831b438c0c681d080fb092414e813500fa06dc3ef87391af506de141838c826b0b540e9807d071a28ac2a387432742023409a8c650ad6169c6328c7310d6567c122413580fa19dc0e98135071a1d0c3ed81b70446179a0dbc07d252619dc0e981352896169caba83b6826b4e841c687390e86151c515838506aa04d463281b70ad715946394135a72e0f842a38ddb19621ed417484750da2169c2f28134876f0c1c16b80ba836f1374124829d27421f6c2f2877f036e36e438b821315821244350430796b60c1c5074395a6da50bc449422388ea2d4a0e9c2d505ae074c11187431b9a045c3fa422385060b340e9867700fa045c9d0910504460e0c38b812b0fea16c42a78c7315a626444354223a20a4e841c385470a8a31cc046856510d6169c271801914c9074e03e82cd047e0a0c52f936d03a6568c17582ed0a8e1d0c9d0821301e21e6404692fb18e6088c4ab8b23140e052c1d98ddc8447088c5fe88bd0f5e21ac82d839513622a8c4d683b702062ba22afc2cd14bd0d5e168811680fb0b3403e40f781ee09a20d8ca1d187d01f616b811700fa06c43a194e908d6441403e8743036253a437e86f90d864db42b5837c80fb0b5403e4307860e31ea03ec1b100fa264449d8c7310d626b455183218206283a03ec1b1064244149b692110abe0d5c11f8283127e0bac17680f101ea29bca9e875708ea01f42dd435795fa22f41ab48cda6da4efc49f904905d5157e01e950f08910c8619088cd036202344fa803d02c6021c098855f2215233692188cd226d25d614192a4927700f4a1248bd917a420c19f917e917b0ccc19a90ba8abf38c453243579f66471c13e8b5a8643269c2828cba83630b540d895410cf65aec331832112760d5c0f794850afa442c1b488bd134e0be4415890b129e438c1168bc3074f2a7450f4357948a0be43f1838701220d5c1d3855e92770f8c17c8a5e8643543c5678321290a441488589a686434b84190855f8bb244144d341b18cee06c4378878b0ef61e0c6f8821f127e1fd20d8caa905aa25d48828aa905aa2bac4ba89a70abe559ca5481b114c9157e2af893b15b125d64ba8aeb8b6e191a4d3c505227525d69b6921115d6283c3208b01295225d41098a3105d6269c141838496032c249ea8bfc95d72ff455bcc4122752aa628d803d2a1e11243fad10508d711ac9c2915c88d72fec805846b201d0d9e3fa947c8257563c970812b06cd291652288bd853a1e9472c88bd19b529c6a938cd3070d29be1098a6d8416079a52fc38d070e08fc14181d383a6297a224c2ed127e0bac3dd87b511c204bc2244a65933602ea531c0a92a9d297e49f82eb0432371c4704a4587be1762453cfbf087647aa2ecc5d9114e29122ecc5d914891a86350809081e703cc67a405b80b61252243c4872ae929765688416948348048ef84391fa524ee25996ac8abf24ec2af49a7863a4ca238ac49501e6266a23ac7ad08e9157eb568ad90abe1a245e28bcf07662bc21f7c7ab07dd15ae5809574882f105c38a41af835e269c520856b026928b68be8467203528ae2a2838c943b077c0ed8088940f306425b89f893eb0034a7946a1843e1a824f8c61f0b9d0fb61f383ed23b1194e205865292d7515491686cd8d9a52122b8c98506cd02c62a980b1070e153c3ed94f50f2626243ad84172aea0df2058c991070e0f8438b836715a6082410c80b10a9a04d42b8896a93c3158c98449d997022dfa4eacc5b19311ede3db8c0680df2ad45b7806f1445273e6128c2a93232644ab392449397119c85a49bf8f661eec3df8abe8f5f1ebc71443898712308a181d54f06f909865e28bdf06f629e20dbc263043e1d74124829d04c60984181821f002600540db49b19866478c85f84f32151221633988848137026c58791d1086647aa15fc3f9057d26b64d68ba886df300461a836f192d26b66078c372089269e109821d1481269656e80bd13a125764f580bd15d522f66b38e5902063692412c825067a0cc483f4825a13e0cbc8ba47cf8a421be2320c641020e04247ab471b92ca4022325d009227604147c84531865a20921cad1112236447a09cc4ad096227aa030c06102720a5c1ca87e10d621a4c29887ce8bd71c8c30384a48ab714ec38d45578a8a1082298d2cb1b5e15141b944dfa252401c2389130872b018450b8061052e0e521f2d2fb12ca40721cace1f00c20e54051834113a50e566fd89b10bd611b450e43658ab614c42ab41e5937e2aa2030c1390fc21ab41f2864f0c9601840f2867517a64b8c59287170d9a0d820f2c06107ca193c4ae813907ca193c3258e1f00c21ab43f080a3072a263426f83e11b6207941b289cf0d02579c22883f489bf25644fa80bf0962403a1cac9bb07c207947a680ba80c30f94325864f02721ab43f080a30d4622f415e867917a60b3416a82d7047e)))) (q (q (ReplayFast.packedGroup 6 0x4d8c4934c5b8522316a666c0a3264e2b7e045806094eb0e1c56f838c815729d405581e899971d0ca3a49c18fb21dec33986ad138218a2661d27d295e518a65dc69f249250bc1774779a6c61de210dc249053a086a65ac6830d5a1abc6614cb18e1e50d2280c16f06da1402203c40720e132ae01a806a8a231444a6a4c6f86c21b143024c639bda068230dcc3d2c4e312a028c61b00a2308a62ec0a313a11d8e3b190e298b70a1c149806098b30cdca5b405baa0a016c13442bf87c60afc08d4c418cf201aa61bcc3714ad30fe02c9460986f02f44d54417882e12321edc3db18611f1e3e3827d04e23dd203bc07725fe542a603c7ab18b130166028c06976705bc11287d11765284611a8a109867028c0354c27a6c601aa612c0411735308e96682dd1b3e211a440c7a31101114e051845300d5036631280d89833306421d8da2983347dc2188fd8981f3f4c900843323e530161168a7e8b730acc2dc809093af275c8374bfb808229ca1f4c3e900965912127c3e905ba014412742518c2a09425f6c73f17012f7e32c8d41194631bc64585ce9703345c37c463b970218ec5ad4b758a261092585cac30df1298e531889e81b70d1c06d4a9d8f162a7248fd079123e3d8a4d0d34d084106365ba8b0b031926260518dbe8e5b26849364459815a1162239c9891aed0b0e2b9847305861cb25dfc9bf0a7d0e5607a839497533e448658049226e3e4450a913c974f10b485649d7a0f210e47b143a393ae0e8a01fc03f1b550c4e013831287470e8c5c347ef8c161fba5c0c26b0c763172555caab04562862268c4d113ed2dfe13b916895572d0c5554b6f80822e7a544c43d151257621e1c25328950e8e1e183a296a710f4aec83e3012116062cc8580968708bc67f47f1a4321b421a8c3510fe12cc60208b949647348c9ef4b21abce1bda587cf93020a402a4e7c27721a5125e7a982771fdd03de07b8496900b20144e74ae98b46131a52acfd320aa040c8b04a478e1e291a2c0c581195520166128581184d1f1e7da826f21c91f061d294d10f8d12162428b310f8113462688b4c826b04d452a880486170b7418541e19642078256ccc8b17cd277e33b89de815302a46824aa98f1636a2551c5810b32343254ec6770f0e28da32fc2750cbd1f3e39f87ce86b30d646dd480f8356203a12fc69d04bd25363ed894c8eab06ac3aa415b82b654d220bc69b082d22166518d9086bb1eac1ae43018f560c02032c00b00c907de1f481f6877f0f7c44243b194be072c0e48fde834f27d40d3873082b70ec41df8c6282b3056c0ac801e826f0c9c09b83248b6b16d46b54a5fa10e462c0e3901c94ab04240838f5e949f486c8ce4a479bfa0d8a522c43d0e8e5762520c43d05da57622adc7870efe156c2e74a35a3464654233902482ff27b40bf899a8f2b1f6c2d38794945701045c349ed974e37e44cd49eb93d612cc25a89ec93d727ac25b8bbe8cbf1c8c32f41798bf61c4c0bc48e191c2289e51882ee8e0f1c1c89d4a1f85fe282a4dfc7ab137d26c665784b515b52646ab38ba72951255e4c88956935b13cc8b349a79aae4772412c82517d9111e01e84469323264483d8339227d264619d833d20d9242e4a7837b1215255e8939135067e41aa367c6cf0645249e9208aea923f09dc82c48d99a424572453d50900d51ebe7c08ffb020a43ea0e9ca4f03a516d63d785b491270ff40354829948e32d21a5cbf9180a2fac1a58c02900b3e6408290128e5f095454141dd801e540c2fd951a83b307740ec82208daf10d46d64637801e583a2f8c4af093212c451a43ed81e612521c2cbfd180e12e4604435187be0c8a0c6cccb0c6e3332035d34500d505ae29e855082cf059c80540b18fb652e2035c0cb00d501f6466950480d70b54035958b052201ae03e836900d605ac53b8d0b016206342a295412a7a386cb5d83f5083d06366858405129e0d442a089550e0606321a8c94f21c61bf48b386dd03fb29044538435086e3f62058c07d14ee01ac0b58d0b0b2e438c2028369274202c41c185470a8a242c5488d6d12aa3e2c0b78926816305ac035807d14ee253c2cb806d27421f6c33b8d0b080a26d41b4838707c2376438b8b250b9e1d745aa96ad0c6a1f4416b82cd047e17c42a080b0831b438c4a7890b12aa05c429988d9119e20a448f922f0e5e57dc52a416b80d601f468580f50a8a157a07ad0dd01ea03e4210412b927e4ed41f5406b80fa0da453b89b500d61d0c0c685971056438c1c1890b1522293c0b7822d14820cfc19a81fd03161e5c1a8406b85ae063403e8a770b2e0b344da82bd050601ac53b90e3129e293c33d8e1b2a4e290436b833f070a08041be406b80fa04ac0c68a77059a1c0411d8d0b06d2293cb2c8093129e3db441581b9057a242c2a9855115d614d409e83ed295a4d640fe806b254e05ac402418d80fa0b34449412b80fa0b344498a77136a063403e89b514ee0b344498a4f0256165c03e8a770e8629041b48383121620ac8718a9105ae0cfc0b78a872cb207f40e587d5162504ae03e8a77059a224c0958596917b428c85c84391ed504ae03e82cd112629dc03686771a160a0c1c385530aa20f8438b8dd9025614d42e7852a9127233468545f19216253c2f8895490a72c242c78c768c9704240838f588c83190432547f590a619ea3d7c1c90396) (q (ReplayFast.packedGroup 6 0x12c42568a1883fb0a3c3178b1d12f22a340518a970cea145c6858a770a36141c28c81fd0fe2387c16a82cd136a49643808a2d290a16cc3db88bd164e2c4a45ec33f095a22f2593c4ad178a27dc16e80711ef52c4e60e8a7e945b26d42ec81d1075612c45609659145a30da3f8c62d272e2f4c2a187f0952f145c546862f14ee146421e81fd02ae01045158b6f0db62e82546d509152e16ac70f8679151a1a4c21e8aef990e02ea56ac62f0d612abe6458550954f00341234a979c3e19e4546843d08d52a363178b26949f1ac434987bc945b01c42588a0d9eba3ee42338fc89413153c2d285508b071d3c2c18aae83d3084c10581e894031ab41b5815725c5279e16a91c493831484add808d27423b324cac21906c62832277c4ef149e46ca277c4ef235e13cc8cc44efa43613bc8cb496b9112340444547c18f82021c67b4925852e01f42b947ab96262a9c4de41f18f561ecc3dd81f0920b1ec497148f984d64aca44ad3a115a90bfe219827d05fe0fa2431cc2901462802223c3df040e084c0d484468f3327043cc467da07e19f43284861adc21b0c4cb485d8fc24d821dcca8d1412079a0adc15b181a1dacaac83b917f1202e0d4896b0749202607a947e8cfb1d1439b867c8dd3182c37447fd8fd24bea250d33d09411ebe209867a8ea74b4c392cd07053d1c56a0e892481c71ad4071465d944612d4664405ba72e51fc02d463d8e2a55d2317d50918b50e4e3318cce8537319c5d28a2317c60a6c02087ae841f1abc107840b1916195a1a4c4ff0c790a861438d3e853f19649938060851b33141b041cb85a223320e1c04b085a5172062c28d26f1013e3878dc8809b1d2432b4005800a0b5402680b328a645e40028471145a46043328e88800b449400291750c5e45c40208b8706724fec8424005800a013670f901a800b0014892810722fd008e4668bd0800b008c7d18d07230618bc8b8800504f64492002c0231f46341c8c18005009a0a1489290db0c2a308c16690fc809b008c9bc8fa2800b008c7d18d0723060014a849179086a45fa002d125059a000400280231f46341c8c182bd22ea18bc8b88e9b1d3243f49bc828521b6225416e8615009e013442e886110c65424428923d101624148bc82a1053e093406292f10ea619741c9834903861c9447c4023857a45d43179171059a449487e810304f2024c4ca823f0aee436c1439183152e008c025917b02cb4e5c936807c8047024c011945d0ff21ff44018809112203140dc81cb038a4604842852522f20f9c496877309d6047c0b2457784f2012444a82dd184615dc42e49958c5e45c4959908506722d324add50900c118bea84912512b63e8c577918304fa387c80d8023020601048bc84390c122eac4d6828321b6279c31789949757090403580a313a52bbe70f901b05224b4c8bc846d22fd2a5e21c8a9695d70a441224ae385224c2a54bd50922f1256e709803522fe341c8c180a322f201ac21a912500821a945d5462f8d4601aa04fcdab010900fe318829700fe00cc2fc809f12b636c461789830e2e00644b889c3007e10f4317409f8bf20a5c019810b0c2e290c2048c2f1b5e027c4b84a43814630f24d6c28f145d261e0518db112b6150c64a495b81462a5a493cae32cdd245e55f8b748447088c87c480fa48a53d448b46298e7e146431486f48ec700b40158fea83e302442ea942303e11ca602c8ad68dc72094323cdf7188a42522c4c70f1bde488c20442bf954a1ca460041eb8c8e4e8433c82bf0b1207ac3c280e50cee1b8c0058ad68dc75464035808500a6016402b8c2f059a505c37188370ec62522371d105135244ba323d3a10cf20afc0f5878501ca01ac1e680cd165e080ca6f8a9d04011626421964f03a50afe9bc81eb85ae07ac3c280e50b120afc95986468b130b3433c806b0cee0a5c2098589142e29dc6858adb119a242c4ad45898afe0d061a08a0e88271f5c6ea8d96857f4e8433c878501ca01ac33b85b715de1e1c23c41eb819a045a099d3a10aa5039615f8679079a4e8433b81330f161e0c3bd841303a61e14620853f0ca229442c4861f08323764072820d07be0a7475981eb2b1239b47488347152114fe376892888270334683921d2d2104ce09980cd064b341c08b4133857e08fc9d08679079a074c33b82bf07fe310416b81330c9a11cc2db832522e656e41438293059a104c6c59195122646b48d384491359104e20991c9227646e48e1833d09e6426c224916688270cec19c9161223e43d452a90bb05ba11244f9432582660f3415f864d08e619dc645876b0cf24e840e983ff18820b5c38e89290d660c942e787d721d60a1c14982cd08260bac2248a6e8827261c871847b228a43448b0860b0dc624543f380bb090e2634209914e864b0f8c79d8eb31daa0cec8718e6c82670b5c1e683ff18824e8433c81d30cee0afc3288a511586187c311853f059a502c4079173065204cc4c18324901f438c73685cf08d514fe1e683e31486173c90e42bf85ae0afc9598aea857f19e432c89270f0a19e49d087d70cee322c40786550242074c15f840b0eb614fa15fc7a5057e39b2407cd07253a0f3433b8c8b0cf2203c49381210a7f0f349d08ce515264c5c31085cf0a96488c29f4927879a249c0f7867917bd249e10a8d0e8f0b249c1fe46298f0a1df42918628924f) (ReplayFast.packedGroup 6 0x23b4411817305560c6c4c0835682e72ff461886710a0216ac63940c181d6028c0208b91016e31fc0f58b0918ee066c63c858518f61f540608bfd16022d1c28288ae818303ac0518041172202dc63f81eb17fa2d1c5848c77033631e42c28aa1045a31ec3ea8bd10a0a183444d88e9016622a4b5e8c7101de046410382b5295102de07580a3028201045c88c650ed6062c62b80b7019a0454a16867a816f2ff40758aa1014631e458496a518fa16745a3876b2d2a08b463d87d517a21a242828cf9113a22bc5b893010b2a23b406080b703f606543ce817318e5062e0758aa1014631e41168c7b0faa01045c88bfd0316210cb278b09168e1674263418b8ed60e3c8858bfd01d62a841168141014631ec0208b91105e21fc5848c73019a1d545198c768283010407580a3172205041e68c7f078e315c3a88c7b0f9a2ff463280cd022a0ebc5e886891542062c53481d52df631c42e6849d03ea167c639854718fa353c3b8892f0a82530c3818c7483eb1d443ba8bbd126a24dc63b88cb116250042208575098614345f28c7283ab03ac0518041172205041e68c7f078e315c3a883af154231e42828d32831703ac0518c7b00822e440a083cd18fe0f1c62b87510f9a03341d78aa117a215f43ba893711e222c40c5839718f1062e0518c7b2df616a4638895118ed05061d780eb1542028c63d804117222c24112814118fe0f245fe8c57168e06640ea9467252e23ac3068c7903161e3c2d885a718e6023463b8515004631d436e854518f90756584814118fe07542cd8c7883ab15f40c5c0b101d5050658485a301d6028c63d87cd0ed62a845848225075e2f443448bfd168e05044a387770eea31cc6a7879d0a8e31e42828cf9113a22bc5b888ed018202dc0fd819502e7208c469897d0a860c2c63a82ff0a6505065fe80eb154208940518c7b17a225f4632826b01fa24d449b882311e220d4458860d2956519c0a081d518f207ec05980c12df631c424e8e2507d2062208acb2f0229046e2a38da881d737fc08d9105141e07d458f8c7d0cf218bc63f80eb161248e463c84b512722ff2075c1f5220a37fc33c8c7f02e631dc0c580ea82e744146ff867918fe046c31781f5163e283c3a7858d247231e4117817303ea44146ff86791a9d0a6651f93bd18ad07d60fa8c7f053231e42a3854503162a846398c7518ee167c26283bb07e62f945fe43f38e9e231c46588cf11b624d41f987970edd0eee36f8bfc853344146ff81f518fe046c3278d1b0fba283c11784b50b320a6463b874f0b061aa4369874b06d20e0c5508c3117fa0cfc5434299941e12d411781f518fe1f4c47588a50b32175c2408299161202f41dd847718ae110445c44818b321d343b3910b26010a665079105096a08bc0fa8c7f0fa623a4454811b17a20a642209401175a31c214cd1050bae046c9ce95470b5a055c4cb84db0a95062e5fe85ed0316151c58485a3141e02f43b59695168e075441a893718e61b7c3bb418b941e441408d8dff0bda2a841158d1b17fa1dac2d485470a8a31cc63a82990dbe05240b8910b1062062c1b48481100e1bea418c59f1042241c3bb45eda20a1f84a218a0f161202f42d1876b17fa5a5463e857f168e07544188835124624dc5dc42998b520f1c67d41f59bfe19e488240eb8ed637fc60d8299075e03ac88587a903e90a6663c8a0f045e16642f640eb8ed6441408d8b1f1bfe2ff42bf80eb075e442c0d482991a3103ae5078c79045e1dac63e80eb18e621d458c8bc290eb37fc08d910510ea346245ec69301461ee2054c45b01521152113c225044e26aa442cc19181d19ae33582968ec70b34a1046a5a42e181412d832687630ec452f9029038a424221dc9bf155d0c2eb1b8188856b0b34aa9424f8cce19e431786ad1c22221410786230eba1d1c15a411f98f212fc63d41078fb6173c2f3404d95ae0a5a01fd44b0c5a51fa011ce1f007e5424026806b00463dc483d804121563fac08181070522045cb0890c4820f00fca84804d00d60902026c11f009a42540118f712a1242ac01f8e0d08ce11c485a90c31c364a1c332877f0f0e22f42058884809b008c7b8907b218a041c16b8feb02060132083d509215600fc70f8feb0cfe19944e5404d80ce00fc85d811708761a94514403fa0f600fc13580231ee209bc13e827920c6431484a8623009900fe83d824f1606041c01f8fea849f041c7f5824f007f4d8c855803f2175093e31790c520f601040118f71014642ec21d9612823f387c7f54107820e008c7b886a320f6040c08f90630092093c31790c5059a18541859066849f008c7b8907b0206317208fc0231ee241ec08181070146047c4e982cd2a1206dc855842d2161047e0118f7120f6028c31790c5064210ec85d410780463dc40518107218a41ec020810328a658448554107814618bc83d90bb0082041c4e4403f85ae11b47f54023804641ec68390c526f20a3c1429095023e42c402c8ad721761a9421a803f215610941fe84eb130d047e68390c5085600d48554023a84241ec9bc826b050a418c166906705ba0b5c7f580931a0e431430a80332a1242ac01187632162093c08f83eb17a122f615e82d7059a0a1c16a907b1fd6419c831909f0206024c2bb434f8d260d3a07bcf0f2bce1a0435d866500fa4db407b47f194a219444f895408e03))) (q (ReplayFast.packedGroup 6 0xfdc0358675059a0f74ab3845b08ce3f2a1f0c15504f22d141f0822304d64b3a1f0c15504fa09bc1db8277020609e45a288f920c202cc1fb826b2ad61f1c0e2833f048201ac1d880a313710ede0aa826b076e09f413792d321d90ede0aa826b076e09c49698f76876f09ac9698fbc84ef09dc0aa826b076e09c498d8f4e876f09dc135931b1ec109de0aa826b26364b7a0aac15504ee387c80a427787c609ac96992dd08da0eda0aac26b02aa4acc48f415587c609dc0aa8e1f1fdd05560aa83e107c609ac96992dd086a24b4448881d04ee119c23890cf21aa55ac33282451ad20034a43934b08dd05561f1826b09022d1496992dd086a24b4448881d04ee009c120931b092e1284869812705aa35a40e281550666431c23883cd21a912861f18481168a12463618c14886b13ac1f18481168a23e448f84ff09ea0f8421a846e890309fc13990d688df273c8b144358d863b821f1cf9b07c600e424b826b25a63e4c2368f9687c709ac12243e19f3a2dfc86c43df83364fba1d2cc4127f50e2e4e09371007a0e2cacd91b8871744448ca93fb007a0ebc1c5917707220cb43e08bf887174acc9fd803d0d8a489c09788e10716004c6a88259185e1c3c33b86f687173c4c09792270d8a4f7c95993fb007a1fa43fe93f7082a1a942c4958e85572ec412c82aa85ff1a4ca3f8d92855f0abc9b18fe107fa145c84e846f21350abe70f90971fc211b484d41ad854a0bbc3da81ac82570a9409542ad8d7e179a155c2ad055630ba14eca930215095615283a504261c520d6c2a5055e0eac0d6823f003e09541f542279a16030210ed15f225e458409f9072842b457c309914e841b0a1c9504147830a071c00140a7844e3e2c52b4083aa12029c0a38e5507c226a405387a5010610d47364147814e1e940a392d10715051e05380830c620f7c62093451942442c45a8e58814f387caa280a7010618c414e83e1028e4b8c3d88e61116a083416e8e3b0a6238da106c3e3178a0f841f18bcd06da29e20a3c0a71c7222d414e82dd07be0f8c74f81471ca239ec1c88bce828f3a7c6d0820d042a0f8c6f281e7038a2bc2053c0830f4a0f8c9a280a71aa610e406040a7853a0b7405388b5043a1e9404186090c620a7403593450d4633f40a38d66843b020c31887a5053a09241f188b5124e36941478d6702060bfa053c04107c62e0c1ef83e31882424a041c7a5053a0f7c1f180a7043a020c73a8e1f1b9611c42338f451e4a544c72682dd090201ac9a280a31b02040c4f94481853a0b741ef83e321261e2c24040839c3e020c3d2838b89423652041c38b0976387c248821d116a1e941ef820d042a0f8c060808307f2459c87187310f5602f4261c3b3141512ee70f8d430985087670f88b50f4a36942368ed4814f22d40538e591dba12ec248821c897739640598d431cfe0e2c25d8e9e814f0a7412483df0f86029c26384c91a86131470f8d9489931e94059846d092239b410ec29d04920f8c10e44c787be1f0c14e8249014e0f8c73a8e4d00823822262c38b1d6e38dc25d8e38898712441c58d9b0986368210ec9270c5e5762041c0b309221e9414e82490f860874030862f194a020c46e84952a9d130e14e83e107c609b41a38a9118b62d5a25dc041053a0f841a38b8c894311b4736438b85220e2a248cd07253912061f089051d7d11de27f81128887028c56f44418c461b92209c9970d2a05e46de43f581d226049bc43f38662532a073c18501cd0fa69698c4104810eee19f83ba87bb09140079594879b146466543bb8eda2bfa1d8cc4314de2bf492b84d0838757940e14397852234b2102c53504090d7601684ff05d508162838db700321b1a084c199275a23d449589370ee60114102410594aa04140849016861713fc185435793b22dca18dd03d038a46e2185c60b024a1adc9a7430193a6127c5b640b79a16124405b87b918a50bfe624829c85e735a45d442eb8fde1582174c0a30cfd01de219804b00ed0b660cd8988856b0ad421b8ba6856b12ec7b5409b8ae6026c19f8a7a83f7039416682a105ae542403582b5018207ea15ac2f314c60baa0fdd1271676264458041f58f0a514a032c01300c907b6304896c83ab164c55141cf846a375a0decb431555067616c81bc8337028c15a4195882a29c20c1cad107e905ce39d861882d31eec1ae41618f7e0c020a0c3e31ab1045656a8cd481d7547c17440e7867a060a066c4b7093e3302060c0eb014631940208b9118f602dc0b08c7117fa030463b823502822f444a888ab252e03340738b09022a07ac0f68c7f0b66067436f8c7281cf03ac05180c118ca2f4463d8c77016e058463889511166110c24e80e70b921a241ee8aa1044a066c264883902d205c46188c750e325bd451740cd98ee2a8405980cd16122d1c42982250336073a0b0ce1f2df5030607580a318ca01045c88141016e030463f8bfd014631ec3e68aa1056a0b5cab3942718ae2c245a3822515d1030605181eb0b4e1e545849509056a19dc03582d724b6559c1d881610afe26a4375853f082502de0a080eb1542028c63d8041172231e43ea80b718fe07ac58480c10eb605cc62b8bfd16022d1c2508c730b56221c2bf966483172d1c5fe4173808203ac0518b9101820504ab3863f18ca02dc63f81eb16122a8463c822d18f61f54282859b0bbe) (q (ReplayFast.packedGroup 6 0xae0158665033a2394102888d125a257c61c80590ce1083e27f84f3007651e448842059182132c21041c38cca1a04332847112961dfc107867e822b54244b3803f11de0f7c08a891d12c2250c30584671236101c4a982fb0386244426586b51176245416a880d06761b9c38e822d0e49070e01f83250cca250c4b0891d05f64d2c102951911ca070c4af440787be00fc48e896111de119c48d802b022a250c0ce88e505f6101c210c2051221101e203833b05aa2032208c60b0ac24a3c44585ef11fd101e26586b5117624546ef4115807e045417dc91d129611c44b0411580d619d44b383df007e23bc48e896108ce00ac48d81150ada159c48885bd05f6254c107c62f041d0bee215843911ca15644af4115814617242e3942f08aa116c9b68693001a00641f68603022a1f846848a4919b207f417d43df92ce00fc477896107be13e44a541c384f2040c0e1840687bf0f7c48e440fac2a00ea1efc4f309fe0f7c57d803b12224f2c28843df922217241fc8467123619949a585672a322894081895e833b10ac2b09271081d00fe16b83df0b8e1044341803f2a02259c4b98c24807f4d8c48d896111de00fc27c84f309fe252c4888a9f007500fe01f8931089e228446088fb11de0f7c341876b0822132c48884651296067454f880d00760cfc1b8871d0d7e4c6c4d689530e46250a208c3df007e259c34184112a664db4aec4411808203542e485c711290f7e4b383df0fc20b5c21e8ad526350f7e4b382d707bd0bee5b282fb17b50f7e02085c7173500fe4b3804105a2171c01f8b9b05a259341ef403f85a2506c333843d008217342e585c708222ebc5db803f091a1a02208c2d10cce506c42e824f0d01101e2e685cb009610b420843bd86d61fb40d042fd8d06160c6e442c7987a1aac62542818ba61bf2138c9d5180108d6490967309c50026004841f093606a4961422d8c5e1afa0fcc5f706f900260048420839f16cc0fc41b5937a130c4fb406785fa019c2bd41ad963e2b520d1c43d01eb066c9c5407581221d6c2c2406780ce03d4586808d15c2068c552822500ea2e540518c95192e1f4415f8c730c6a25a45d98c8f186a28ec0d68b5f071a4de413841ad81da06b41e1880f14d628ba0d1cc9718021bf464c86db004503d60338075172a325c15f80ed0146325460096911a0e31cc21a81eb0c6a1bf464c86db236901d664b82bf01463254552804100ea324c116846f18e501d603a82bd0146593203ac2bd057e03b46008aa5161a023457083bd055e0f5c1e7807501ea32442c781a31066216416340f5846a169c0da854f295e14e40444075954a2c340518c95192e1f44b738c9280cf028c64a8c0101ea2e540338b0d011a2b841de82af07ae0f3c3ae8075192612cc0518c9519261f543ae8aa5039e34f4af58c34839f028c64a868511ad01d63eb80410d9e15146408c73191e126c203406781ea028c033964d1925019e07a8b951802028c64a87d500822a9463984b92be623b4427806716be18e403a83770501019e0518c9518e612e455287d50bae03b40e786dd00ce548236ed4dd2bde323c74b8c34839f2a941b68c351d2e152a07ac0f5014632540768c0125e62c340468ae119261f545528c73097257ac61a854b1d2e2d7c9bc80751ed503d607680a3192a08d463984af25e6151495e9293011a2b8407a81cf1a0e2d2a367c5451011174e5c087d90ba51b2621e82ef2bb1064e5cf8a73173a064c5c641f197fe2ff46048beb206a300a041c08303e10d3e041834e8cfb020c33e41078106041a363c0830f31105e04184168d7f020c3f841d981060762338c083122d19b60418d468cd3020c65a4629810618a2107c083041d194e04189fa8c9f020c5ba45b9810616e231fc0830d9d0de604183788c1f020c6a5460d8106277a2fbc08313d905fe041817e8ab7020c2ad45ed8106194a0d7c083035d177e04189e08363020c0d845d581062872270c08309c1174e0418da68ba3020c6bd45cf81061cca2e2c083193d16a60418dd28b2b020c61d4593810619b22c2c0830cd1160e041860e873f020c1cf448d81061232182c083060915d60418abe82d3020c0b44573810620f22b1c0831a9914fe0418aac8a67020c37f453181062ed2004c0830011144e04185128a47020c2ea45158106174a050c0830141140604185d089b7020c2e744d18106158a264c0830a45126e041849a8817020c20542b381060aca110c0830441085e0418216816b020c05a409581060252048c083012102260418088898f020c68e449f9972127c51144c581061f643ad840a85cb020c17285f68977533437a44a1850e090224bca312715120604185c4831f1ecc0c7446f919218d425c88808763003400c83b0886b03b46559690875b19d434a82a52766496410982570c0a1d8436483ac87c7020c68d864f0fba1a543a5852317a6095c14b876324b10f86141823f02550be604182f8835b0f2407681ac87bb094ca1982a718d90ede9df82a11a150ec63978ce684ef150c396427180ea3d92136c0830816087c14b42238bb209541d1415584d64de40aa822304e20edc1f0827708da3dea111c3e104ee02cc1db83f702aa09ac7be826d168a55e43e392b3048201ac1668f6f263e49647c682dd07620cfc199822307ba3e821d8c3b115d90f76122800d0482) (ReplayFast.packedGroup 6 0xda41b980610c46033c39b8263019e0da4317937906e601840b98277082505ce31783690e6e1f749bc837300c2188c2fe817306e6033c13b862f06d2033c39b85fd0fba1134227844726f20dcc030862301562654177866f2aaa0ee2067c44f0fba111c317937906d20dcc03086230156280438786ad089a1d7c218825d08aa0a9c11085b9019e1fb41648b2c88ab1f7438786230c5e11061778c13132910c6387862f08621102227c62f26f20da41b98061041228043f686ad08631f743118c1284c7098c6de8ab926ea12042fe946884ef18bc9bc836900c209dc9cb8431166d09de3ee862f04ee0acc18e86930c4e203a13bc7dd0c4618bc4cb8bf1089a1d7c33781b704ed111e31792b288632a3c020898c86e749041b984310c5e0da49b1959d1c4e10d6204836a886318bc2189511264110c6920837306d24d8c32487dd0c5e328cace8c131c4e0ef21b9c62f06d20dcc317924126fa4c9c4c18db1042215443bc854e88572c1c5b24421995212020a5c4e51b6249f20a2c14502962a02207c14502922bd20d8d15f04fe3e5a02ac05300aa06c21f7c74900c10f2e34f88cd18d619aa1b1c42d20e10c162c087b682e705cc6ba42e3951a579a07dc62f014603ec02642c7959e30ba15fc0910ebe16a214dc6a3096212b40d687e110c50a568ef91d108623efa136c5ad0916122411b856f0111099654c8ad4819327048b040a184a6033c0648259130a338c050421f8fc22b520fcc62f29a60a5439f8ccc838f071c83941f3843e0992084cb9717362e7c4f281f3173902ae0f580ab0f161e3414d402b805604220fac02b10750406015810083af00ac3f9413380562102077d12f20e608547cb914f29c2579406e40b7865a0ce48918f1320e502ae0f593fb03ae16dc2d7857d015602dc07793a1026657643c88d2312ae07d40fc84e7001e0064889923f14c907e61fe886a83eb30845ea8b8913fa307c05f8acc826702dc0fc848303ae16dc09941d7a8a602ac0eb80b703f24e840fa829b0f121e0470f82472842002c13684df04d2312c0308c3d135212e46c4429ba7f64b440f741f5a7f602ac05b81f901de0104aec8483151a2cc44ac89a283af4fec05580b703f203bca2981f503ae576421e8b170ce6183c679898283eb502c1e5941b03dd075e9fd8be1015602dc70f824703de389c005800f0f1207d40eb82c7065217fc4c184a10bba0afc14d42c797c21fb415f84de83eb4914936836305621c4c33281f4853702dc26f41f59b6a13a20c9c8450d1903ee02c8296815703ec05b81f903d6064c3dd87ad0d2a1a6423a829b03ea50cca18825301562c8c1b041f5832602dc0f5843d0d3e1a5407793a103ea4b8c908912e83eb1a140de810b0c624844163912e832703ec05b81eb03ea064c3ec829b03f2120c9d08a8d0e8e095c246854c85371d742f941f581f602dc0fc943504a60fbc1e58746832702dc0f581f901de4e840fa83cb05364b8c97b9211225e0104695819316810a6e0fa83050e161c244db8a8a83eb07ac30880fb016e07ac07793a108e64b8c0fa8041145627ac9fd891283eb44bc908838926da4dc44ab40fb83f203ec3ec869515a903ee0f587911c3e184440840b781f61f640fa81f905220a3c05b82e301de4e843588c83035a387c6208a8d0d2629dc12387b9001a4584839914528f613fca05829a837318544b540fb83f20a0c148828f05c603bc9d081b9114e091ca29800f03a6348caa9940b148a0ca407d40b785c607e407793a103720e0c0f59453051e4c8c14182470016003c20780b703a6348c19380fb94ee314a05bc1f903d603bc55387d7274206e406b947b28160c8c21087b50d26553c29f80fb016d10863eb8ad4881f07ac3eb81f901de10f41a88d1315aa2912203c62f11590e9602a946085c749041d2422185c614c20fcc1eb048103be70f938d240a07d41188e1f023203a407793a103f216bc2db845703d602ec21e954309b507e61188e1f023203a457d811701024e3411081f512e20564a6a8e3103f10f7e308865107230e4c24042e98f5a085c174437982661bf218cc08d2742357c2a642fb8cba12b42588a3885d3199416a8680845b1a540bc886500c1085e33286790f22085c21e8693132e11548f3845925222e14006923f08d5085e33c8665060a322c56a85730d61083e28589e2810f442c04389fe840b18840ce41c38cca0ba4a07402b9c3e00aa08ac1151526070a08ad5410229070e363877b042d04565498651022a18120cec7a10e7e04a6317865080775624362922725664fec01e86fb088e51d41c182ab295100ae0ce8911040a070c207880d005600ec78989450a4e17242e581290d7a134c462886929d200ac3a18943065a0c641c89371126108161028911033b06741fb82fb033a00ac48e820f08ce246a107c665269600642874205923a067401584f5099a230444681c30f16119c48d8e1b0cca028c1028953125a11f44af88e52a3230e402c8ac90ce2148c2f195bc840b1e2c28c86af0d5a1cfc1bc41c3833a0fdc17d41158cc6085a01fc51b09a2177ca4585370ad20242015c115005600fc48e891b08ce258208ac03f0056247448d84692b3a252a015c115007e23bc48e802b033b54244b0402b8cca070c4a98f4d08e2252c3bf8787005613cc10789111a46159c268869308a9))))) (q (q (q (ReplayFast.packedGroup 6 0x567407281070f222a7433b87870efe1e2c08c85b10f2a153c2ba8183225e44a46c5845f2a0244b20c1c0c105ae1a7c21f4119816656740838791153a19dc0fd80e50f161dac0e9843b040246b4897919509b6070c0cb8913018228c401686b305d502ce055959d016603943c8878b0ed6046428d85070386387c816901d203e409c19f86b506b90466ace80b3020e1e1c3c5847903f6348c07287910f161e5408c8c73113e29f427384a682331e443c5879501ca19949458ac1285e0f92059c10701ca1e1c3c580b3034a4b5c05581e52b3a060c2a985e5069a19945998118830756740fd80b30b6219fc0c18665292e28d20d2c0ab034a0bbc08387870f160afc23c42ef820e1e2c02781fb1a4603943c8877f0a3607940cd81370dc62ff20d2c1a50a9d07ee3398679020e0bd405180e5015603540f28b29200d041e3c3877f081604a4072879109021ab40fd96de81cb1e1c3bf80e50646041a172c9b3038646b48ca91a712261ba4461868a820f56744a4877f0f0e144c50b94bf020e19dca7b85752bfa53e4663959d05ae227a083c2e50b620ff43c3877f1292285c28994f7297e179429d81070a021a4c33f42e58f0e1dfcace8949142e144ca5f82e50307348c30896df0cfe136c33282f703050b9607287870efe19cc59482e50d2615d42a485171292285c2b1841b29ed0b96a4b912e81cb039454e82bf05c903961ad86ad2dbe0bbc07280af811a02ba1adc77f09010bbeace85b70b5616c43bf878b0a86120414e86ad1a46341c35680cb03a650ec24394d909ae28d2172c78b1b92550c28b82ee857f1e2c2d883fd057e0b946e482ef929232f450b42e58efe0b94356842085cb5b7c24042bf8f224e8417282bf01aa079480e8965077e34ac80342e58b620ff43c893a10f161e542a287d70216013c2f284e102fe31cc4d994c9113d0afe3c5877f0146348c14e8480851716cca2b42678d061c3c2c1804e83bf1bf49b9802283b70b5c0ef82cd03b5077e1b481e303be00f41de81a71309076e0ed81df04ce14cc6ad836924da07ac01e82d7050a096c09985251c36291c681857e84cf0da416b803d06bd084619d83390045079e5528c0106da30d208ac98f0215031608a8ac30dda54f2057cae10385017e14582870ea6188c02f828704ce0d6c14580af0942082410c80c502fa4e8c172821125a64c6c32a94d908264dbc21082c903ce088c6978bfc815f086402f828727460a849b78e1f0516490415f82a7015e04e459d42bf80be0a1c9d1828b0542387c34a92410c46195c15f889e85cb0a1c311805f04ce0d6c14592b304820b9432382d510490b9610c82ef00be0b949d142efa566188c02f826706b64e8c145821905de0a0434a8bec85df0904323882505920bbc9b795be8503188c2e7828085cb4c9c17286ef144d071e0e3900e869741cc19e832f22c21054891432b8bf204a20adc15b158d0c9e2408323881604a215fc7450e6e0afa171c7490c5e0e32170d3af28510b7e67786930c790b6615c8c7b093a31c2066c5f1019a288424e8a1a857312bc24c8c88856341cc897915f1f2e45842f5915a852b0684027836a84c70c8c3668326825304a432b424fa47a04746e8946c84870e8415c41c3a11a070ca849088838711b47ef803908be422c16b81c284431e0c048420d887602420eac6df004504e616c813882f301045d04139841a56bcb37813903aa320a09ccf0f041a05e4ad7966f008237fc32b885d02710836ad7843d02a219241c84179ab5e10f40bc8603071a05e611095af087a01043579379160605e41068243258a188c999800b0726131c22686650656227a110d5af087a01040a8832b26f20e348d58fab04fa2cfa0eac24f264e533449f41bd8d6e0cdc4c9417984d64b140304145881e051452c415b852a10dc254413383aa056c099855082b704fc0bc80cf05ae07543f0925d14a6510c0d68ad507fa2bba099c13f019e25e417080a302f2075406789b1163a02ac099836925c615fc6a8926d0aa6105410e94610a3e29da099c17903aa04fc65780a3019e26c458e80ab035a1f240ad8133195e302c6308cb7076a1b82099c1bd0bc204cc474415b859a04fa099c15b06f62a6c0998ab082b72fe4606813386d20f643a886a90e461c7c88e8133047e0b7c97183dd04c104fe06780ab03aa088413195c107a2056c020913f227a04fc9fd82ae84ef21b460542638352098c0ea817906d2033c05595c10082371412d95e70d76238ca298f4d01762fd4300426383aa4b8a110c1d502f202ac37e82e30ded075605582630bfe1a041318369019e1f742ff8a370d8a17ec26a82211c3e02ac13b857d1c4e201c9f082b103aa312a13bc0a304c617fc2fd8369019e1f7451b8d990e121b042ed86c30d8a13541108179015609dc14b86eb15ae03eca8c8ca713520b3416a859512c64b64aa3827107f20d2c1968339210109de13185ff0bf60da406787dd146e36642ed817901ae1b1426482211c3e4efc13b87ed05aa2cb21b9c0c1017509de5ec89a900ae342a131c0cf002108861b480ab019e05e49fd80a31a360f8c5f385210df608fc4fa89c52a46228c134804c82f306841b480cf044219d40bc836a844306843ee80ab06d634a434041798e1e2f9c4bc80111a6e1b140bc40cf8c5e033c0d0417399ba2daa067c62f26f2) (ReplayFast.packedGroup 6 0x5540e04039879a07ea015d073228a3e5c4968889117607d48399123024a45147cb892d111a23ec448881d11120474013863114ee0f9c73580390d6e0cdc0de8633013a3164185857d06ba1c840c082250055037e49688911006222445d923d06d2009c31883e7061e25d410090d102aa456c11c814d0092572c093858b0d1628543f2807901be08ac0cf4039a2ba41cc8a291231b121adc19b8039034a0d72100d27d12ea0d14a3e90d083eb45148b081f50a3207ee0fd913b25aa027c01441fba2ba072470f814a83eb4584248915b0e863b8435984cf0a5a53a43a194231996153415692cf070e082451e4045808a0d1c86841eb807a18243918411117e0fcc19d81a5224644ec988915c837f451405b9073025e35cc8ae84711c3e403a05bc0b726f1010e02190d083771c8c208419788a650820a6c367125900a60a59161201e00a409e915d11b2053455b913b03de2bdc3b683bb07d20a448af86071df6456c2848be8829b35e4235414b829634e4235414b8922456c3a18519079a4ae49649123227602ac1998af7022713d4071c3fd2289027e807813d038e07148ae92b9227500b68b0915b1a0e3e5c8a2860b013e038c0938d071f2e451401683e726460a44571931b131a453c8078349009622244488773103a43eca4382c92275038e8a2915b09ea049c7cb912f01ce2634068c6210251027e38e8749094a44ba04bc519155101ee4c6952d229d011e135804321a20a1c023915f1f2e06140129123065e0da4092813d07fa13ac0a988170ff619148a7851d0db20ac2023d15f1f2e06140129123065e049409e8a77228a18246c3809d09ea13ac85e916122b61b0c022834500f6453c023893c80f7109c29a95052a5e4922022d123065e04948a28d8709d604f485e8185013a458427a915b0d862f5c89d80251cd601140a6881710f20e04023c71d2a6101160c28025065e06fc0dd81c5008a1ffc43d837e808b01e403d8045008e07d2021d123065e0da4092826b04920d1c02182971f2e18bc01281850092093c3fc881510ee01e40a9838109d61c741fe90a680870a4c8af863106d2092414b91230086458423b80352289010e318836904920a5c021809722460d1c197826b29a614648a281c1229e0a345f74043812e0a14868828f225e0a4c135803309d6534c8a284f522b61b0c5eb9517228a457c3049123068e04941978615008623f4321883700b253e429a80850c4a54bcab784930a95010e8918615247a047400d8251049a0c548a7804305b60e3c38385352a26027a04bd123050a4344149915f051e44bc09e80d1012e534c85e4097851e44bc149915f050a434489180d122ba0d1c197809701c602e45f78bf70a8e16645f940e3a1a244bc8918347024a0cbca9386f70dd61acc3618bf7062e456ca698867133a451440d85911b81025e868912f22460d1c19780e329a6451401680970a16456c35e899d0b1e4d7a04bc09706de508c0418c6e81c702e43798bee81a304f48b088d9022502de147912f01a20a3c05b912e81a30a4c142828f0066457407180d102960ce40cb414b848e1b148ae814b0df6151cacd915d03d61624661880483d744ec0e485d915fe16ec57c414b81561e34379913b029607248ad84f115ed038e09e821d082a02ac3c6913b0672072457940b7827a0a4c14780b71a92087205bc293006a4514147828503f6456c27a80d10d8a14646988bd70efa44ec29180b718aa1ef460840d18526457c01a9145005a182414290d10e3a0a3c135803322c2042c19e847709fe055c8918411106e016465e80850e96372457387df180a07ac8ae81fb22b6038c48a89191176206c2c592690aaa03420fdc507029507ae19e81a5185630b495f8bc8834b1db40cbd59b2275059e3bd8220817f02f405f8ae4820f039405980ab014e04643c887870efe1e2c971848302ce19dc54e86310816194cace8685020e16c40cb416781660464971848313521e443c58d23053a136c386950928424fecaa983df02ce24941088a2a82cf3714ace9397106d046608c80b3015603943c381a50cee199c69480d528661afcaec95c10afe2b6c05f95092842059a0d2c0e50f0e1dfc59281a50e2e3544549860504b601320d2c7910e2e354407281190cfe1dfc3c38b25016602ac053878b0ed606942d881d303d6365c933806d268e08720f5c5fb0d0a15f431886bf0e3a150cace93470a0e1094368831d0e720abc8dc91c9067a2a1468382c4834b1e4408c80b301561e2c1fe8197811a2b84157821114fe30246008bfd15e612bcb784119816602ac07287910f0e1dfc3c5862f05ea19e43398a8d01aa2c9421e8adb2b82023405f895704ed041e4d48c3d189612e430d40e581661e1c3bf878b020e0a543bf878701661e443c580e50232136c0518611020e56740cd8e1f2842091c005819704ce1c642bf95c10c9e0b0a0cbd2e313524b5c681411981465b7a072c77f0f0e041c05180b301561e443c58677153a039426d857f268e4b8c933806d12ae302c6048635095e457a083c0a31a0e0c9c06596de81cb1c5c97140b38f2204640cd80e50166041c54e867703f61e2c2be876b2b3a065c2d8851b0a0e10ec2a884db0a5a1a140d280c112ae31ec3fb8c16834b125c34f86b3292e0b920cbc0b303d6039404681c30307051458d41198166)) (q (ReplayFast.packedGroup 6 0x1a0a073c3d101560f3a071cc272841037e70d837c8193525c00140b7aa9e02ea05ac6930c0502b616080b8813f1f7c64d409d8fc225e492e885d0a7e089a047cd3f127d02263498e06805700acaec407381e6007c039884c80f71a5434886931672479a039c0ad011101be3878c6c80ab074c67787b8808f1a543499672808b028c03580e480872e7405189e4807f01045ce402b807e068c09c802b211e2fec1c1803b02de30941b48041173a1f549eb8d2a807f068c01bc04113c900ae0d18c2506d201040158a2b006e05e40558ae51a562fec0a194ad13c900ee0208b8c806f1c743b587e303460da401b81a3027210f41c38a8904a628ec38c80f105da02443378242806f1c7461280410db62794117810880571f445ce40298f9a1b6c015890d0d4e1e74014402b8db61e8c3cf90c9075100a64848770804b04e4001400783de16d45728041000700ac014802b098200ac01b850720e6000c0218007225e011c2728535229e14b47cb8185004a09ac03d898d0ff203bc3f3828724f24342003d073000600ac02182910922457c8b0809d228a13fc00340378056130402a402d85ae2e3a001c02b098200ac00184eb005a00ec0229161228a13fc27c907322ba01bc01b803f299a2a5405d403fa28a000c01584eb005a00ec022916109fe41cc27c915d0e8a328c01f406f8006451401584eb005a00ec022916109fe502483940458e7e067425d8c4d098a196201dc02b008a000c275802d0076003c098817720e601bc195923f228a42f427f916110c218a2022c02b000613ac02281310a9e01be016873f00dd011600184eb005613940168043260a1b2ca66812109021d24260822c8077188429a94db083e005498286cb299a1f14240402d800613ac015803b0a6a1394891802d20e6457c0218f9700de13042488a77225e1b640d88044807700b48af802b00863e5c0378491007609fc897406fa0e6000c8b0809d0d4100ee01680431f2e457c8a7843300561244077852d299e083a016c02b005300f4a04400380064acc839400380863e5c0018185225e00b43a480d100863e5c0018185225e04f401592d300524c6c4c68507022e01ba016c04322be4b4c0034003805600ec0158043013a001c8af809f008602744c68ab5008604f404e800722be4584047881911f63e5c012802b0a0e45740168123005244bc14f833d0e3a151c001814706e22aec0e4807280534c6c014408f911a010c7cb80250056023c8b084c10056010c8a280070ac2457c4c6809f8db22b8c0308f94813b1304015408f805600ee2488043007602d439f829e807700ac28583fc805b41cc0a7931b038d00ae015802d22c2147428c8054805b54240164029a2ba41cc0e38028805b1b4c01584eb0086001c8af802d20e6146c9fd82d708d500ae70f802b22c200ec8398043011e456c8a284f3000e457c675912f2af644ec19d846b013a1dac04f898d1821027e31081290e6e1d1428086690cf60b3431783ef073e2c1204ed15b22c21ad40218f97228a009c279913b225e0cec235811705d60d0c4c686650c4257f45608fe901121754559408f80764904839403b805600ec1fe802c807700ac8b0915b09ee0272015d15b0056023c01d811320e500ee294809f228a13b48ae804314ee00ec89793fb24b6076c4d4409fa5661cfc3178b0a811f00ac8ad89c120e613d48a28403013d00ae015826b011e2704839931b013f027c0a5408f8056010c7cb912f036209cc39f90d128ea09ac9018413050100ae04790730a5202d439f89c1225e1f3c362802a816b010c003915e811f023c04e873f07fa1be43629123065e0ccc897913b25aa4bd4235409d8086457c1fe8006811f456c09380431f2e0094047912f030a054c40b87fb013a457c6c380e2813b010c1fe820500f701ec7cb408f81c6010c1fb800722be0a445a84043a68a44bc0479073013a00cc12280990085027604780b720e5023e0478d0722be02d48b080c90a1a147c8ad914501be44bc391809921a2036c04e40df832e023a064c08f1a0e02d48b0915f07fa4de4147912f0e46451404c90d1006206fca6a912301b6456a05ac0a30a424fec046808301564ea4b2783791496271439e80b4811f00c40478084813b06fc891408faa4600e428f80559c3e11aa01cc51b00a900ae18c86fc800f3e5c8a28631125a2224428800720e600f40159123025e00e489781b1088a434404e916127f64acc36292272b120af4155816911c209640c9838f0d4a43ec047865b05450276496888b0fd6223447d8439004e07aa01cc03d228a24b421c86090c6215748688155037100ae0039073228a3e5c01c912f013a032483983350055027601e8439004e304404e91610d6e0bac0d2851b22b902764e0912e8073001c83991451f2e10e43188027036200e460881bb0a42458201cc32d005755ec89d40079f2e451409e8007224600ac092912f065e361a003c13d228a3e5c49688911006207421c8631004e00e489781b1030a1114322807921a2453c0038ce9272e039c19c916122761b143c6834b0a861bea01cd145007204f4496888911761f9c21c8631004e458406f914f042a012ca7088f3013a456c2c586b5023a08e411d897721a243ec55b828304790476093847b117610340fb808f089611748aa409d8c6249f409d834521a2) (q (ReplayFast.packedGroup 6 0x3b340a288df2596344427d4145818e03040a28003030211b483740b181c600ac1fe867900d618bc0588a4d0fc206cc0d6856510d606442e0414f805619e424285c301460bec1e089e681c700ac03580e3151a0ff43ec808d014603543178ad50d2610f43de800303ca127c0a28fdc81c701ac015862f28a6038c1eb83a3029e23420bbcd8d226d053e1d183d7014601046ff80c715ca26d461f8a732c5e0aba071cb3d005502c60a786fc805702c407188a70056054a071ca2f01c6065c08b40cd8bf6096c52e40b1914e04d445386832742035433f86650fb6554c058878b0bce082c364950927f102c6453867f0cca1a0c05893a101aa18441c9894d07fa02ec4538683016218441c9894d07fa554c03595d91a562904466828701d102c645386830cfe554cb6f87db0f22199405885e704161b2442680cd000504d6a108a2e80d701ac17180f1801a0902035c24125a601aa069c76b03bd02263ac875712521982014c0c7018100462ec89b4801b2c749bc800d005200440a88be70d8a34e4116407baa12031a014c029001a4de4051950905ae034c646834080535424014400d811203c434a817700f60032044c02907fe002c04480f182a20e32014c6750cf225e4051802909ba48c40db93bf0c4e4e5c0318cf110ba34dc15382a9147605f4562838d082a21f401e818c805325e401487dd0bb64d3429f4029a6f203c2006ce1f26f219d44bc800d00c2067c69b838c801b2c7427e93790cea19e44bc80a307fe003401489d313b6273409a8b690bb634dc6cc8be72a9e063a09ac3fd0db614744424029805204d20cfd37900c2063c1c685db2a9e0034122418f99de05dc9bc80a32a12063a09ad59d0269063e01883011692274c16680bb10e2283416e8103200505de0aa807b871a13744bc8e1f0fba180c0f9807b00160ffc069837281931f8406441758c1e0f5a0b9c2d50c8104fe56180d1091d048e1c48176822b18bc0624111adbe0f7a087c00b0026097463640f58bfe199424740e98102014a063c0e900a7342c00f803128fe043c349849500a62b5a018c837005f03d40cf8949026603d4040843d0d621f64685801f0062031c0208111241a00bc57281c507ae258a088c0d3043e020421e40f581ea03a4087c01f2bb220da017c02f10e503d607a87631a1503d600f8d0b0c6e00cc04c83ea81a720dc0408138818f2d2c36b80c6805f007c6859519005e034c074c081106d031e5a590a1085e42a2040c0811a1602640198e1f003e4de401882cd00d60b544a48963018e025c10890e313ee51fc0b9856b03e1031e018837d03de54644cd8c4f0f56559c2da84b1036902066858099163a19e441682cd05aa4d144b1894901024b6409985d88103342c9a2894905aa258c04c82cd24b2007c01893791716048c108829b18161c445e2401f9a164de403f9421003e067c040813f021e04444e1809918d1020600f819f034d007e68594210146007c6ce869b0d2e01ac08a401f8146342ca108c330572007c07492f3104e2d2c063819b12f619940408d970de62b82040c0a31c35007e0518d0b26f25084619807f0102007c07a954f034a06c40d581750e1e063a0d8c6770c1a1ebc30b41ab814620dc68594210572066c66b937900fe55041348e1f05aa4e34438867b12c64fdc45b41a59a16508461980a305721eec3d6810b2d76164c055808d11ed03d605180f518a21a7408a413f834a342c04c81a71b62153c5088d0b12820fd409f89990bb20f4c4b141a7a5c625220d2c9491a16154404c8d60833f4d14685418d8aa61b64136852a82e750cc15382c6827b1e0409e87d70f02144c08592d70c1a1b54212413d89020b5409e41478c3e04a2089c55d00160772070c0b30f25029e0a388248053029c05580290b3e2daa014cb5f16d616645b28b6b0052151c070854116d2299c5b089d104561f2c5a686db10b601c45ad40e18a8e0682014cb6b005216645b24029814600a4070811302e6167c0c6417381460d5a070c0e116d2044e05382310afa1f7c2f340e1805203842cf8b5e81c300a42be80a716f205cc2c38b7d03562dcc38e823101460fe432c8cdf25d100a65b580a70a8e15f4051858d0c762d8c2a381ab01c2028c5ad8b67095e2da40d08029169903861d782030ed1029e56e80a70b462daa053cd3516ca029c3ed857d2971029e56e85a116be299c2be8add0b42163c070854716b615045b089d100e22d9c0538b690c761f440d0926281c32d8c5af89d116b626942a08a6716c203840898b5c831f5bd49bc41819fba405c27f900a82f310d40d04177a1c6000a0b0c5970005054e0e98002829f19e4449414d8c5e0bfa0a5c7a9031d051e1088646827f08cc145413d8d5a5b7a023c0a3008d04ee5888618824f01042bb4125834e209a06fc7b302c1015e1b48c628073192c5874031a68a10040189379281235540559461074a546402c80570072548c70f81d90a42049406f8675024604cc5df8551284e266c1f840df9aaa02aca308e1f0072100406f41259b8a18bc33e41238cea341c56c40fb81f6256a08ec693087607fc2a840fb8cca1a0434980a30c6e022c07d823f07d9044e3ad8693287e044c22886f11be213141ea41138fb2085c3c940c3817e27bc06189c682130b849e38b4e81e70b3446640f1871a0182077c0ab027e) (ReplayFast.packedGroup 6 0x50c1d98100802b00540ad404780a2011c01a8010808f045c023805181960b5c1fb819700a2028c2309025069a039470d405187ee065c4b880030132341c051819b2b4603041fc808119a24b8c0f38cbd0a8e150c65f8e1b1b55011e9b18010808718840528543025100de39b85d0805300a413c827b1fa100a67d5827d235500460218037000600248ca801105ae0b3416a903d222246e401489f7178a040c16e8fb9013243a2008c03701e60042014c33b0672477c1c590a2802300a400880370012011c02886750276110a028c0290022010c0b040298022000c0148d07008e18bc8e58fb904d600dc00182a105ae0b34874903d2222040c0284047808e00460048043000646540088e1f207a01dc7dc8279020602d48ca89cd2566428c19e802b23bd02d606389d280ef4de4008d47f05b6472c01b8003008209ac03b8287052643a45678fb92abe211c42a885f016a0b2c9488010816b000c062903c80ef00dc16b91cb05b6031c03b90a3006e08fc13591950006010481e80b5050a43a4095955f1092220cacd91b90636530419c83c4816b031c02180b5000501de8ee861304d6000c70f838b207a269c8ef86070c8623f491e955f21d20a147dc92a7020601da064c9d11bd62d6a062c103061102d61908fb8808703f401b800300120b5c1669195022e25c457d9111050a09ac87495a300a20b7453c91cb178a33441b68bcc806f000c21e8139016a0314142804302a203240018139016a0a147dc80cf006e000a021c0430199033e08192d12079010e0018139016a0a147dc80410d46387c81e81030085033606291dd000601045ce80cd1a5618d484740cd800604e405a8285087a03260208117005a204c1db8b90818b000c09c8287016b000c09c80b5000604e405bc0091b8902d631782932aa63ee48748003087a444417682dd25a2000c020903d064a360a032ccaf2b0e0194130810d15b5017e02f8a42808b011470d40b19b9e0cf41989068814319ecb5d86630a45027601e94d4812b2f3c50f8c5e80d705240ea406595e6295c1bd8b1480bf26a425c8c4a8037006caf480dc80bb31ec2558a0e80570314171819d0c4600aa018c62300c100be067805e805707e469c8060802b13fc15a4013811a22640e14011a3a62f2c87440098012514c0158e1f0026004405595e7132e3c3c035862f002a2b54064842301d237fa004c02f2a120022017c05d0abd002602e806b005618bc4bc802f002219d41c38031277e0b5c16682d500260024a428e070ce2108c569821f019217ec9ef8553018207f40f74031a68a00ac017801100ba0e1c05580a300d618bc01880c1019202c468c82331e1a4f845299575039e153c5e08e570d723e74050810514410176035802b0c5e25e401780110146387c06b82f90e86004c70395090062030400188bd04663c349f08a530a8a127c11a886b153200f40f18125108900be16b801505aa004c01580a300d600bc02e801524820f0c31786930d62180c4bc925d0022518405585530aa2146c0ac8ebd242a11ac06089b5060a14bc3db405d80d600bc1e1802b002a18bc34986b10c06497400880ab00ba2f4ca84806503de154c28392c909d607f460380c106aa0c74147817280cb0b5400a405d80d600bc015862f24ba03343a0402f80561a4c4994015a8a64fec01586930c0601ac317925d002202ac340866519da07a400a806b005607f42a940138016004c12340159bfe02ea009c00b00560ffc04a8387002a180c009802b0d2602da00ac01500160ffc015806b0c5e01743498695005e030202ec02b012a24ca00ac095002200ac035934500c60b3400a82d504c601741c394eb00ca00ac04a8387016a00ac965860280cb1f740328264812b002c1ff802b002219d49a28015002602ac035838304b232144c2819519a60b5404a805d001205ec032841d17a602742a980b1019203040fe8302813b0054005806b005618bc05187e10a820acc0b18b1f00061ef4435849e801302ac31787410fc2497411994270011025600a800b14ea487415d8a6e808f00a400140118056028c008803d013a038c11b815d012a011c30140e381c6004401e802b0cea01ac3179573104e05741c381310e2e15c412d8bd312f2270436840b1a92e06b4001409d805601ac317925d002200f40518bc72482511c4138cf72a9e027405d4011816200ac0718679014601ac08e8157035a1f840a7816b0e0200420b5c02b00d607f433c862f006a0a242a880c702d614d40ca852a8023038c058802b00d619e408e8157035a053c0fe87e10c5e25e4a8484a3166a523ca57955d0021055e015806b0c5e035c0ab85db0a860304965807a823b02c4015806b000604740ab85471179047601580e30162028c0be95191d5200aca84806b0c5e25e433a80a3017611ac4cd954f269616945048693023a14f4136417d8056038c058950900d618bc4bc84eb0cea19e453b82d705060b3416a80bb08d62b041d58173a21605cc179414f8c5e028c06080d710ba283c5848bfd18fa31e463f84b51271051612b944a816300ac05180e3016205f41fe806b0c5e053c3f0925d10ba06b4527814482fb00ac035862f01c60ff433c80a301ae055c2ed83c1028a031c63582d513690516060849f000502c6015806b0c5e038c1fe86790162035c0ab8e1f0bb6)))) (q (q (ReplayFast.packedGroup 6 0x525c4ca84d10a8e4dbc1678053044609c4885802f27c217541ce40538c820b14507404b8062542433c80250072028c3518009018e014ca4b805508f61a4c03a80fb01e2012c0a8968d06e9014e02987e1007200c4a8480c7001a19e492e82d713fe510c03b405380620b5c07887e1004a2b5401c9509018e00340bb82e9017500c6004950900be1f84029862f0d5a0c9c9bc80310725014ea84803900a6017c3f080a300e6035403e86b10146079406a800d0072020415b82e92ace1c6a040c00d017501f6006950900ea01deaba80ba80eb00e416f407380be4e84af387e10365017e02f80250072525c07a868080bf009401c94970d26028c02a863d01ea1f643ad820c809709ac0069129226644ac0f688fd0fce54a41428f8e804b012c02f804d0072009431795091a15017e025867500720024166950900c20134685862f0d5a1abc193862302762ae43d98440809b0034001404b806a00e4001800d1a0e031a01cc0a3001200e49df95090e52018201cc04d00964de4317869302a2028c01c8d5d1642017a026c04d00964de4317869302a24e5c01c800900e649b420a82d700bd01ce026804b26f218bc4bc869302a2497401a80092a0a03e40e58cbb069e18b4afe86d901461a4c971826d08c1017e00480390096028c02c946126f2013436c862d2bfa00d4317925d0d2625e40a8834f2a320634295899b0b7e04cc44f404d80964de431780a300b20024026404b8012012c317829700be4fec025800900be00f40518e1f248218bc92e862d2bfa018c34982cd17a601f40b2831f00e608dc0998a17001a362a02fc04b0c5a018c31780390146002402f82d5059a2f4c16b950900fa50cc0b29217063e565403b85d90102442a02fd4530096002402f8e1f272e18bc34980390146054403a926d082a01dc83b83a3010304cc50b4077936a1904006895713f101d6349803901ed017e70f869300720024a84868101ee19940ba80ef113d012e34980f100121abc19380d10cc60e7c056923112b500e6004950900721a4c025806100c62d542b1404b80721a4c004805926f218bc546856305ea2d5420b854e8073542433c87d9014600249df80612b6a01649bc8d5d05ea518454680df0a7e381c6d7956f0efe1dec03a853507e213ec1b7402d9c3e00b49bc828500ee0da4063803912e210244d44039805a4de4019807706d2017406380392286199464580851aa226a201cc05d1c3e402c2318010805b01dc02f805d2282452c00880c70e3a3e4c13f804b0bd223f43f38d71228600b408b80391451012e7c9827f0096020444b88030c8a41bc9fd8e1f249e00e4a2e40819f261274a94407780ba0024894405f80ba031c3ee86b1163a1a44347800917ce44a426a8133011a060c837405d818e0032022c04500bd007e09a800d008e12bc00f4045adf6155a00fce1f12e2045c09a8197013200341928035003e33440518c3d01461184022889e801b00340cd800d0182068c076936d00ba387c4a0405da92e011a006c00900ba0034040937925a60182006c05d010201dc993805d0102003409c407780ba020409c800d0182017403486950c921204210814b18fe01dc0998a0f18f20a64584407780ba02040458e1f068101a602e808101821a5409c87e100d215142a38c7307fa0034324802b09021cdc210875f09c20e54473807709de26cc0f0889e80ef1a54099905f0b8251bc27d803d1a8a064a034c05d010204e4993800c80bb002403b8c3100ba31f43828c7b0fa20f6c5078d2b060e0304550822b02de032c5fe896f18e602d463f806902da12ac62b93c318e102d603b805d15422ff44dd8d2b018202ac06280b5161101a64bf897d141e31fc0b68c57278631c434380690a8231d2065cc79023e136202ec0090196315c03b8c31141e2a840b7805d16122ff44d4805080bb02ac63f80cd18f2151c639807700ba032c62b859f04661f7c5508c3117fa442c4d480eb06220524393916f03c6070a066c0cb18ae02ac63f8751141e2a841158c7b097e53049d240cb9a560304152830700ba095c03b800905ae26a4065818b038600f40ae812f0ec9032e15283c703524f9c4058a6c80bb0304695944b00ee30c45fe80cb007a04ac62b9455062200244d48c7100ba45b2065c00900ee032c4d4818b0385032e0608d2b289631ec05580cf18fe315c3e6875117fa31ec638868700ee30c455089a903861e9c0a48c750a8631ca03bcd2b060e030403b838324cd01de0608d2b060e094c06580cf18ae0f6403b8aa1015631fc63e8c7b078631c4343805d12fe25f45078bfd00d231d4569854118e624ec0a480d281970304695830704a60f0c5078b090196315c5508b01031615fc080817118ea2b4c407958f119a0b2415740cb9a560304066830680ef31f418380c1078631c402e8d2b18f22ff406b8b0901960a9403b943318fe5a541b4859d19c1035e5078c79045e0c1c06083c318e201741298d2b015631fc0678c5722161d449d240cf854a2f7428140cd854a0f84a1940cb961231e463d8c7d0fa2283c62b8b010259031600482d307921d74103821304aa4fac6bf80e0816b283c62b805102de30c203bc0090afe542470f8076810301045c880c100120f8c33c9267010203041d693eb078e053a040cc7f18ae2ff4618816d18f901de059846080a3) (q (ReplayFast.packedGroup 6 0x51fc024406580120144032804b0052009400d82fd0e1a4e5ca84805c80cb00a4029c0250221014601480250272006a027c0251b6500a6012801b001a013c01280092a1200a40698051016a005c50b4051801a00a4a8480250a0a013c00480d10656341c33d943b01560192014d5090052013c01280510252294435f8623028a0bb41d882d106050146a8480f3018d00a60278025001219649bc803d0a0a00a4070404f804a013c01280510035005600a801080a3014c39b874500a200942e840538012012c00680250a0a5424063801117460fe4079807680a300940048677003600c402887af00950146012801b0062002433b864d022a194c08382d508e900d602980d706da00d2027c0310035012e00b8296807b009400d4033804a01f2018c02500fa002401e803300a21cd439e852308321a6462384d5006100f6019805102721ed4360803d159e012c30b8604809700cc69c8025007a512c02881550f6a0bc4109820b0cda1014176821902822d9c9bc800d142e2d74025842b15961f54a2d94a0807b0144019803d0a3a2e8c02e403d807a00cc36086fa807b01443da87b300660094055821b0de62d5492d808100fe2b8412f8c9d038500ce028810b027200cc16682ec80670094028808f009e0314085870f021e04e401e807f25a64de4040806b00ce2e8c019800d0592026a047d23100a24b4c02e40518272038c56780c900a21eec30e808f18de13541b580ae80a3009404080c900fe038c09c82ed05e20a9410c840902f2037c5ac8add00965ac4028408fa566009403f813902420914007808f054a0b2419480a68193009409c80e3019e01fc04080c906ee32cc0bc8057121e0372064c0e30192082c65182f08193009409c80e3019e032405c840901bb086409085c48193038c0648ca305d903269bc87450272038c067802500fe039406e8b5916ae0c440648f9e81cb18fc173851481c7009469f408f8242023a070c1a1071a4de431d865901923eb206fc13900fa0a940aa80dd048a003c090832881bb055403f813925660b2401580a6807b00f45418019032500e625884af0071006e00d815280d3006c03440db80360582064c01b0191035e00d89aa80cb006c03240958036025206ac01b0211034e00d81228187006c06140cd80362902065c01b0f55031600d88288183006c5a940b58036242a056c01b074d028e00d8a068133006c4ae408b80360742043c01b1425021600d883e8107006caec4081803615e203fc01b15f901f600d859680f3006c7c540778036459a03ac01b21c501ce00d8ada80df006c4aa4063803620aa030c01b129d017e00d80d480b3006c4d74055803627f2029c01b13ed012e00d89d08093006c4ee4047803627a2022c01b141d00e600d8a02806b006c5024033919a0172018c0251b5100b6012867e804f021c8934017802e022c1498033010a016401a80c7004e384c016857f1c3e362a016c01701160a4c019808500b200d406380270006384ca8c809900de00b44d48e1f1731009e0198017010a01640458293001a00d40634021804a31ea00fc519004a2aa200ed407003728bc00bce1f2842011c00f8035032e2eec0cb803526f2387c4b88d07002e031c4d4847f0afd005e04c9379284201fc4b8804719a20114971400180620fdc000800300e6017c000c00129de005a000c017268a3d7400d8ff7009200ac82a8aeb004233ac7f2800100620d1400e833f20664d04001900304de0b74125884b100201e42168ae3208d007600d8ff7002e4d147ae82910002009c530401b8062005c6758fe50056415427f8aeb0016000401c801d20320d1435b83371c65005e00d80990056415400d804b1fca40940188f5d002e413c001827900aa411c03194da8037006c015905480373fdc0258fe5204a00c402983451a0e3d7400d90470c421cac204812880a73fdc0298d071eb9014e0188001204a012c7f280532032005c93e904e80ab13fc305842d06260372029c33d2bfd005e812804b1fca0cf4018860b0002129455e871d002d006e139842d0035012e6ad90251a0e00c41fb80610056415400183252af640cc19d80548003012c959800300021c7401883f700a63d7403a800d002f034400b407580620fdc039d6590019014e14980530019012e01883f71fca002481281851eba4de4149804a804f09bc0014001800200ac013805f80620fdc025c053009900060138d070012414c01890550c16009c1fb9025006602647fb827500a6197c3cd88fd1206240480c923d111e23ec1a48fe5025e4aaca0484eb00960fec1b6800104a1014e06380590006007c56b404ba0aa00c41fb904f061a5752013c009004d00e61418112804f00e47ae9025030a3f94025905500a600e47ae9025030a3f9482a8117004e577c819833b007a00c41fb9409061a300202ac03d27f60b3422490e2804f06147f28031004e414427c957b20660cec3b683711232223c2b080711425014e81280310a361434828904f25660a1c7fb80db2af64064819958f06761db40558c0c809700c41fb9659009900e60188f5d07ee00acb2c8009204a06147f2803d0a4250944fa80830d1a26a2018d509207900be3418025804a00e40518009006219e433a9509009618bc35686af00560c9c9bc87b300c20a7c0a6813b0c46387c1cf8bf10bfa) (ReplayFast.packedGroup 5 0x1d404a806302860f640cc854500de05c40c4881f1042075c94b80ff03990146028801880ab0104055801915ca19e40658051859e4db4003404f8bae006a026c36905290066004801900961f5c04480450f250066012801b0156151c04680310096000c00c80478012255a00cd379011a028c06a804700323d8a025c735000e31540b34049870632c2022c009020d010e01285ec8073002414e4037801202ca017c0251a45009e03680328027009c0128db3005e009c0098007004a00dc0018039016a01d201cc3c325c500de0138013004a00248d68037000601d405686db00c100de00380251c364922017c0252a7a5504003802f01f22a2a017c0250026036a013c01b00861f7c0178039004a0024a84953d006e198404f899f002e0b5409b829700ae009a021c5450fbe00e40038025001218aca9e8037053a027c02d4039804a0282009c01b0026009408d804f00270114009801b0086012401280392a12002400b8d7c8073561c25e80728027006c02280390096151c0468013097a022c042804c80270234012800900262264108804d855e0b541eb404b808a009400484af2b0e004c2a095412a12002409480c729ee285a01cc045004a00e2023cc95097a0152022c025006a31ea021c007004a00243ef854504665504a9e9443006e0a7404f817f16ed00d625b8044800f001c01282d88033215c25e8084802b151c00d4007800e0b541668e1f000600540068001002e0094004950900220edc233834d10e228348e091190206024c0934015800e006c16a8015004a386caa783592aea1e5400c9594800f00541208247001e001c01280090036000c020843d010600d44ac87df06a100d665895c080533d8c1b1906e800f4fec70f80250012000c5158029000e025c48940298006006ca109453002a009400480e7073203341db8068804f005c004802706ca2cac4668028804f00340134015802e387c00d802500120004025802b0542000c00695090022010c023854501720294a1d803503ce040c00a809d0851011e025950900060034004801701a2011a021c01b00965424001800d0012005c2a38043008f011ca1d404baa12005c00d80250012012c2a0804d076e031c14b89a08097014400b80250012000c0068031076e012a028c0170012153c0268d5f142d012601287f4808f0024971857f1b5e031c09481470c460d8201bc025006d0056683801480530094004808300660b34023401b8052006c017404782ca012a00dc029004a0024055805100ca348c00d8505080e017c020843d001a00045ce8ae50132030c05f859b045218d4b16815f23fe1a2402381190ab6))) (q (ReplayFast.packedGroup 4 0x4e5c2a28072800b0024a848a168007001401080350005001601d8009002a00aca84898d01a21d1400284eb10d62f8429a803d0bca06ba002d509131a034400a802b000a002c001800f0a8e008c25e805880170054001800b2a120092005c02b002a000c7ce8f63005254247c984ff001603442a384b1010d002e0058002805354244c64025886e41bc0c291288047009464a401d804a0f2a008c0251a75003e0128384801700946564005800a002c00783970161003e0058d07000a0e5c4ab800f00520cf44c5400f804a004470f82a101a2233439585f50736120406c80ba8017001400b89d7067a00245954005808e0074016800500360b54acd956b000e5084005800f016e4db407381690d4a37842804005800a008a016c02300220016002832f001244d2008c2c90021007600e8241072e0b544ab401daa120a444ab92d516f60b54332802c802b009400d802b2af6014c00380130cee00643ca8ac301a202a409f40118732039a000c0310156006400a83fd096200441fc8a5b017a00740004031806212c4001403baa1229da018c02500aa0104038804f170e00c4041843d009200ec0b7803f008202ac03c80190fae050c1b680e7030e1d7440f80c110de1c341a98b9701f223545c9404f80aa013c03880ab00f200641d783c900a2) (q (ReplayFast.packedGroup 2 0x2400185e70416001c000804b003204f424a803905aa00ba000c7db0006179c105800700220002001c7910efe007c01b80450032010c026400180060034002807b001a002400d801300021f6c0078297272e2d5429d8091003a009a002c003001a0014004950900ba002c14b800f827203cc019400b8036) (ReplayFast.packedGroup 0 0x6c00980170fb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36438 : (runProg 6 (evenMask 217) (s36438,get4 s36438 0) p36438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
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
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h88 h90 h96 h100 h102 h104 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,Z6937,(R u1 Z3 1)⟩,⟨(R u15 Z735 15),(R Z4822 u90 90),(R Z7831 u104 104),(R u15 Z735 15)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R (R Z5535 u32 32) u90 90) u96 96),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u113 Z2535 113),Z6147,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z179,Z3596,Z7097,Z179⟩,⟨(R Z996 u18 18),(R (R (R Z4969 u76 76) u90 90) u100 100),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z1999,(R (R Z5725 u32 32) u96 96),Z1999,Z1999⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),Z6408,(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩⟩,⟨⟨Z359,Z3797,Z7424,Z359⟩,⟨Z1194,(R (R Z5116 u32 32) u96 96),Z1194,Z1194⟩,⟨(R Z2157 u44 44),Z5836,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3023 63),Z6568,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z567,(R (R (R Z4516 u32 32) u96 96) u100 100),Z7629,Z567⟩,⟨Z1418,Z5312,Z1418,Z1418⟩,⟨(R u38 Z2350 38),Z6018,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u118 Z3212 118),(R Z6779 u88 88),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨Z35,Z3433,Z6973,Z35⟩,⟨(R u79 Z757 79),(R Z4860 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1813 u100 100),(R Z5569 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2623 113),Z6255,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3666,Z7128,(R u65 Z225 65)⟩,⟨Z1046,(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),Z1046,Z1046⟩,⟨Z2035,(R (R Z5741 u32 32) u96 96),Z2035,Z2035⟩,⟨Z2855,Z6452,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z408 1),Z3859,(R Z7489 u88 88),(R u1 Z408 1)⟩,⟨Z1280,(R Z5153 u100 100),Z1280,Z1280⟩,⟨(R u108 Z2178 108),Z5864,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3082,Z6615,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z634 15),Z4680,Z7657,(R u15 Z634 15)⟩,⟨Z1491,(R (R Z5372 u32 32) u96 96),Z1491,Z1491⟩,⟨(R u38 Z2366 38),Z6054,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3239 63),Z6815,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3467,Z6997,(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),Z4889,(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114)⟩,⟨Z1871,(R (R Z5607 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2670,Z6311,Z2670,Z2670⟩⟩,⟨⟨(R u38 Z265 38),Z3703,Z7162,(R u38 Z265 38)⟩,⟨Z1079,(R Z5029 u76 76),Z1079,Z1079⟩,⟨Z2055,(R Z5765 u100 100),Z2055,Z2055⟩,⟨(R u113 Z2943 113),Z6483,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z465,Z3885,(R Z7522 u88 88),Z465⟩,⟨(R Z1312 u18 18),(R Z5198 u100 100),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u108 Z2269 108),Z5943,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3112,Z6663,Z3112,Z3112⟩⟩,⟨⟨Z684,Z4761,(R Z7705 u104 104),Z684⟩,⟨Z1519,Z5414,Z1519,Z1519⟩,⟨(R Z2399 u102 102),Z6078,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3260 127),(R Z6849 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3550,Z7065,(R u65 Z129 65)⟩,⟨(R Z964 u81 81),(R (R Z4923 u76 76) u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u38 Z1926 38),(R (R Z5661 u32 32) u96 96),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6366 u88 88),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3738,(R Z7336 u104 104),(R u15 Z309 15)⟩,⟨Z1155,Z5069,Z1155,Z1155⟩,⟨Z2130,(R Z5788 u100 100),Z2130,Z2130⟩,⟨Z2986,Z6534,Z2986,Z2986⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4212 u32 32) u96 96),(R (R Z7551 u88 88) u104 104),(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,(R (R Z5262 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2316,Z5980,Z2316,Z2316⟩,⟨(R u127 Z3163 127),Z6728,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z715,Z4786,Z7755,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5463 u32 32) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2479 u44 44),(R Z6116 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3298 127),Z6890,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R Z6948 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),Z4836,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1772,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1772,Z1772⟩,⟨(R u49 Z2544 49),Z6158,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3632,Z7108,(R (R Z191 u76 76) u100 100)⟩,⟨Z1004,(R (R Z4974 u76 76) u90 90),Z1004,Z1004⟩,⟨Z2016,(R (R Z5729 u32 32) u96 96),Z2016,Z2016⟩,⟨(R u63 Z2815 63),Z6414,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z372,Z3827,Z7435,Z372⟩,⟨(R Z1203 u32 32),(R (R (R Z5138 u32 32) u96 96) u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2164 108),Z5843,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3045 127),(R Z6576 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4536 u32 32) u96 96),(R Z7636 u104 104),(R Z587 u44 44)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5333 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2354,Z6031,Z2354,Z2354⟩,⟨(R u118 Z3218 118),Z6784,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3439,Z6978,(R u1 Z40 1)⟩,⟨(R u15 Z762 15),(R Z4865 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1819,(R Z5581 u90 90),Z1819,Z1819⟩,⟨(R u113 Z2634 113),(R Z6266 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,Z7134,(R u65 Z233 65)⟩,⟨Z1053,(R (R (R Z5007 u32 32) u76 76) u96 96),Z1053,Z1053⟩,⟨Z2039,(R (R Z5745 u32 32) u96 96),Z2039,Z2039⟩,⟨(R Z2883 u54 54),Z6458,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u1 Z426 1),Z3863,(R Z7502 u88 88),(R u1 Z426 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5168,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2182,Z5883,Z2182,Z2182⟩,⟨Z3093,Z6620,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4737 u76 76) u90 90),(R Z7669 u104 104),(R u79 Z647 79)⟩,⟨Z1496,(R Z5378 u100 100),Z1496,Z1496⟩,⟨Z2378,Z6060,Z2378,Z2378⟩,⟨(R u127 Z3248 127),Z6820,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,Z7006,(R u1 Z91 1)⟩,⟨Z917,Z4894,Z917,Z917⟩,⟨(R u38 Z1880 38),(R Z5615 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2678,Z6319,Z2678,Z2678⟩⟩,⟨⟨Z281,Z3708,(R Z7308 u88 88),Z281⟩,⟨(R u82 Z1107 82),(R Z5035 u76 76),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2096,(R Z5770 u100 100),Z2096,Z2096⟩,⟨(R u113 Z2953 113),Z6495,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z475,(R (R Z4007 u32 32) u96 96),(R Z7527 u88 88),Z475⟩,⟨Z1350,(R Z5212 u100 100),Z1350,Z1350⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5958,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3117 108),Z6692,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z690,Z4768,(R Z7717 u104 104),Z690⟩,⟨Z1535,(R Z5430 u90 90),Z1535,Z1535⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6088,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,(R Z6856 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z146,Z3561,(R Z7082 u88 88),Z146⟩,⟨(R Z969 u81 81),(R (R Z4927 u76 76) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z1933 38),(R Z5666 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2738 113),(R Z6372 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3758,(R Z7355 u104 104),(R u79 Z328 79)⟩,⟨Z1174,Z5081,Z1174,Z1174⟩,⟨Z2135,Z5823,Z2135,Z2135⟩,⟨Z2990,Z6540,Z2990,Z2990⟩⟩,⟨⟨Z512,(R Z4276 u100 100),(R Z7565 u88 88),Z512⟩,⟨Z1394,(R (R Z5266 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2327,Z5988,Z2327,Z2327⟩,⟨Z3175,Z6739,Z3175,Z3175⟩⟩,⟨⟨Z719,Z4791,Z7765,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5486,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),Z6127,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z6897,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,(R Z6953 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z747 79),(R (R Z4851 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,(R (R Z5544 u90 90) u100 100),Z1787,Z1787⟩,⟨(R u49 Z2596 49),Z6234,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,Z7114,(R u1 Z195 1)⟩,⟨(R u82 Z1011 82),(R (R Z4981 u76 76) u100 100),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2025 u104 104),(R (R Z5733 u32 32) u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6422 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z390,Z3831,(R Z7446 u104 104),Z390⟩,⟨Z1236,(R (R Z5144 u32 32) u96 96),Z1236,Z1236⟩,⟨Z2169,Z5849,Z2169,Z2169⟩,⟨(R u127 Z3056 127),Z6591,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4541 u32 32) u96 96),Z7643,(R Z591 u44 44)⟩,⟨Z1452,(R (R (R Z5363 u32 32) u96 96) u100 100),Z1452,Z1452⟩,⟨Z2358,Z6042,Z2358,Z2358⟩,⟨(R u118 Z3223 118),(R Z6795 u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,Z6983,(R u65 Z63 65)⟩,⟨(R u79 Z786 79),Z4877,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1825,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1825,Z1825⟩,⟨Z2647,Z6284,Z2647,Z2647⟩⟩,⟨⟨Z244,Z3686,Z7144,Z244⟩,⟨Z1064,(R (R (R Z5011 u32 32) u76 76) u96 96),Z1064,Z1064⟩,⟨(R u38 Z2043 38),(R (R Z5749 u32 32) u96 96),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6464,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R Z7508 u88 88),(R u65 Z441 65)⟩,⟨Z1292,Z5177,Z1292,Z1292⟩,⟨(R Z2212 u44 44),Z5903,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3097 u44 44),(R Z6632 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4745 u76 76),Z7677,(R u79 Z658 79)⟩,⟨Z1505,Z5396,Z1505,Z1505⟩,⟨Z2386,Z6066,Z2386,Z2386⟩,⟨(R u127 Z3252 127),Z6830,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R Z7018 u104 104),(R u1 Z104 1)⟩,⟨Z941,Z4899,Z941,Z941⟩,⟨Z1911,Z5643,Z1911,Z1911⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z6350 u88 88),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨(R Z295 u102 102),Z3718,(R (R Z7313 u88 88) u104 104),(R Z295 u102 102)⟩,⟨(R u118 Z1112 118),(R Z5045 u76 76),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2108,(R Z5774 u100 100),Z2108,Z2108⟩,⟨Z2961,Z6503,Z2961,Z2961⟩⟩,⟨⟨Z482,(R Z4072 u76 76),(R Z7536 u88 88),Z482⟩,⟨Z1364,(R Z5228 u90 90),Z1364,Z1364⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5968,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u63 Z3128 63),Z6716,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,(R (R Z4773 u32 32) u96 96),Z7740,Z694⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z5454 u32 32) u96 96) u100 100),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6098,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6866 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z159,Z3575,(R Z7086 u88 88),Z159⟩,⟨Z977,(R Z4936 u76 76),Z977,Z977⟩,⟨(R u38 Z1942 38),(R (R (R Z5709 u32 32) u96 96) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2745 113),(R (R Z6376 u88 88) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3762,(R Z7370 u104 104),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),(R (R Z5091 u32 32) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2143,Z5827,Z2143,Z2143⟩,⟨Z2997,Z6548,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z519 15),Z4312,Z7577,(R u15 Z519 15)⟩,⟨Z1402,(R Z5273 u100 100),Z1402,Z1402⟩,⟨Z2338,Z5994,Z2338,Z2338⟩,⟨(R Z3199 u54 54),Z6747,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z723,(R Z4799 u90 90),(R Z7779 u104 104),Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5516 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2516 49),Z6132,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3325,Z6920,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R Z6964 u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z751 79),(R (R Z4855 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,(R (R Z5548 u90 90) u100 100),Z1809,Z1809⟩,⟨(R u49 Z2609 49),Z6248,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3652,Z7120,(R u1 Z207 1)⟩,⟨Z1023,(R Z4989 u76 76),Z1023,Z1023⟩,⟨(R u38 Z2031 38),(R (R Z5737 u32 32) u96 96),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2847 127),Z6445,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3848,(R Z7461 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1260,(R Z5149 u100 100),Z1260,Z1260⟩,⟨(R u108 Z2174 108),Z5855,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3063 127),(R Z6603 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4552 u32 32) u96 96),Z7648,(R u15 Z621 15)⟩,⟨Z1478,(R (R Z5368 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u38 Z2362 38),(R Z6048 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3234 63),(R Z6802 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3460,Z6992,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4885,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1834,(R (R Z5603 u32 32) u96 96),Z1834,Z1834⟩,⟨Z2666,Z6302,Z2666,Z2666⟩⟩,⟨⟨(R u38 Z260 38),Z3696,(R Z7155 u104 104),(R u38 Z260 38)⟩,⟨(R Z1074 u81 81),(R (R Z5016 u76 76) u100 100),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2047,(R Z5761 u100 100),Z2047,Z2047⟩,⟨(R u49 Z2927 49),Z6472,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R Z7514 u88 88),(R u65 Z450 65)⟩,⟨Z1300,Z5188,Z1300,Z1300⟩,⟨(R u108 Z2219 108),Z5918,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3107 108),(R Z6644 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z671,(R Z4754 u90 90),(R Z7690 u104 104),Z671⟩,⟨Z1509,Z5407,Z1509,Z1509⟩,⟨(R Z2395 u102 102),Z6071,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3256 127),(R Z6841 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3531,(R Z7054 u88 88),(R u65 Z118 65)⟩,⟨Z951,(R (R Z4911 u76 76) u100 100),Z951,Z951⟩,⟨(R Z1920 u102 102),(R (R Z5655 u32 32) u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2699 u100 100) u114 114),(R Z6358 u88 88),(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨(R Z299 u102 102),Z3724,(R Z7319 u88 88),(R Z299 u102 102)⟩,⟨(R u118 Z1122 118),(R Z5053 u76 76),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2115,(R Z5779 u100 100),Z2115,Z2115⟩,⟨Z2977,Z6512,Z2977,Z2977⟩⟩,⟨⟨Z492,(R Z4096 u76 76),(R Z7545 u88 88),Z492⟩,⟨Z1375,(R (R Z5247 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2302,(R Z5974 u88 88),Z2302,Z2302⟩,⟨(R u127 Z3152 127),Z6721,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z703,Z4782,(R Z7748 u104 104),Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5459 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2475 u44 44),Z6108,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3292 127),Z6882,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z165,Z3582,(R Z7092 u88 88),Z165⟩,⟨Z987,(R (R (R Z4955 u32 32) u76 76) u96 96),Z987,Z987⟩,⟨(R (R u38 Z1950 38) u54 54),(R (R (R Z5713 u32 32) u96 96) u100 100),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u118 Z2794 118),(R Z6400 u88 88),(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3773,Z7396,(R u79 Z346 79)⟩,⟨Z1186,(R Z5110 u90 90),Z1186,Z1186⟩,⟨Z2153,Z5831,Z2153,Z2153⟩,⟨(R (R Z3015 u90 90) u114 114),Z6559,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4428 u32 32) u96 96),Z7596,(R u79 Z555 79)⟩,⟨Z1409,Z5297,Z1409,Z1409⟩,⟨Z2345,(R Z6003 u104 104),Z2345,Z2345⟩,⟨(R Z3203 u54 54),Z6770,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4816 u90 90) u100 100),(R Z7797 u104 104),(R u15 Z730 15)⟩,⟨(R u38 Z1723 38),(R (R (R Z5521 u32 32) u90 90) u96 96),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2530 113),Z6139,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,Z6929,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R Z6939 u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z737 15),(R Z4823 u90 90),Z7839,(R u15 Z737 15)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R (R Z5536 u32 32) u90 90) u96 96),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u113 Z2537 113),Z6148,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3602,(R Z7100 u104 104),(R Z188 u76 76)⟩,⟨(R u82 Z998 82),(R (R Z4971 u76 76) u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2001,(R (R Z5726 u32 32) u96 96),Z2001,Z2001⟩,⟨(R u118 (R (R Z2805 u102 102) u114 114) 118),Z6410,(R u118 (R (R Z2805 u102 102) u114 114) 118),(R u118 (R (R Z2805 u102 102) u114 114) 118)⟩⟩,⟨⟨Z365,Z3799,(R Z7427 u104 104),Z365⟩,⟨Z1195,Z5123,Z1195,Z1195⟩,⟨(R Z2159 u44 44),Z5839,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3024 63),Z6571,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z576,(R (R Z4524 u32 32) u96 96),Z7631,Z576⟩,⟨Z1429,(R (R Z5316 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2351,Z6019,Z2351,Z2351⟩,⟨(R u118 Z3214 118),Z6781,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,Z6974,(R u1 Z36 1)⟩,⟨Z758,(R Z4861 u100 100),Z758,Z758⟩,⟨(R Z1814 u100 100),(R Z5573 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2624 113),Z6256,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,(R Z7130 u104 104),(R u65 Z226 65)⟩,⟨Z1048,(R (R (R Z5004 u32 32) u76 76) u96 96),Z1048,Z1048⟩,⟨Z2036,(R (R Z5742 u32 32) u96 96),Z2036,Z2036⟩,⟨Z2859,Z6454,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z411 1),Z3860,(R (R Z7494 u88 88) u104 104),(R u1 Z411 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5154 u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2179,Z5866,Z2179,Z2179⟩,⟨Z3086,Z6616,Z3086,Z3086⟩⟩,⟨⟨Z643,(R Z4733 u76 76),(R Z7660 u104 104),Z643⟩,⟨Z1492,(R Z5374 u100 100),Z1492,Z1492⟩,⟨(R u38 Z2368 38),Z6056,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3241 63),Z6817,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z6998,Z88⟩,⟨(R (R u82 (R Z913 u81 81) 82) u114 114),Z4890,(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨(R u38 Z1873 38),(R Z5610 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2671,Z6312,Z2671,Z2671⟩⟩,⟨⟨(R u38 Z267 38),Z3704,Z7169,(R u38 Z267 38)⟩,⟨Z1084,(R Z5030 u76 76),Z1084,Z1084⟩,⟨Z2083,(R Z5766 u100 100),Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z6490,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z471,Z3886,(R Z7523 u88 88),Z471⟩,⟨(R Z1314 u18 18),Z5204,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u108 Z2271 108),Z5954,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3113 108),Z6672,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z685,Z4762,(R Z7712 u104 104),Z685⟩,⟨Z1520,Z5417,Z1520,Z1520⟩,⟨(R Z2400 u102 102),Z6079,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3261 127),Z6850,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3551,Z7067,(R u65 Z130 65)⟩,⟨(R Z965 u81 81),(R Z4924 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z1928 38),(R (R Z5662 u32 32) u96 96),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6367 u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3739,Z7340,(R u15 Z315 15)⟩,⟨Z1167,(R Z5074 u90 90),Z1167,Z1167⟩,⟨Z2131,Z5817,Z2131,Z2131⟩,⟨Z2987,Z6535,Z2987,Z2987⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4256,(R Z7554 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,(R (R Z5263 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2318,Z5982,Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z6734 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z716,Z4787,Z7756,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5466 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u108 Z2492 108),Z6120,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R Z3316 u96 96),Z6891,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R Z6949 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R (R Z4838 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1773,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1773,Z1773⟩,⟨(R u49 Z2549 49),Z6159,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3633,Z7110,(R (R Z192 u76 76) u100 100)⟩,⟨Z1005,(R (R Z4976 u76 76) u90 90),Z1005,Z1005⟩,⟨Z2019,(R (R Z5730 u32 32) u96 96),Z2019,Z2019⟩,⟨(R u63 Z2820 63),Z6416,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z375,Z3828,(R Z7437 u104 104),Z375⟩,⟨Z1205,(R (R Z5140 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u108 Z2165 108),Z5845,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3049 127),Z6580,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4537 u32 32) u96 96),Z7639,(R Z588 u44 44)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5339 u90 90),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2355,Z6032,Z2355,Z2355⟩,⟨(R u118 Z3220 118),(R Z6786 u104 104),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3445,Z6979,(R u1 Z42 1)⟩,⟨(R u15 Z763 15),(R Z4866 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1821,(R Z5583 u90 90),Z1821,Z1821⟩,⟨(R u113 Z2635 113),(R Z6268 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3682,Z7136,(R u65 Z237 65)⟩,⟨Z1057,(R (R (R Z5008 u32 32) u76 76) u96 96),Z1057,Z1057⟩,⟨Z2040,(R (R Z5746 u32 32) u96 96),Z2040,Z2040⟩,⟨Z2884,Z6459,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R Z7503 u88 88),(R u65 Z434 65)⟩,⟨(R Z1287 u81 81),Z5169,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2187,Z5890,Z2187,Z2187⟩,⟨(R Z3094 u44 44),Z6626,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4740 u32 32) u76 76) u96 96),(R Z7670 u104 104),(R u79 Z648 79)⟩,⟨Z1497,(R Z5379 u100 100),Z1497,Z1497⟩,⟨Z2380,Z6062,Z2380,Z2380⟩,⟨(R u127 Z3249 127),(R Z6822 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,(R Z7009 u104 104),(R u1 Z92 1)⟩,⟨Z938,Z4895,Z938,Z938⟩,⟨Z1886,(R Z5616 u100 100),Z1886,Z1886⟩,⟨Z2680,(R Z6323 u104 104),Z2680,Z2680⟩⟩,⟨⟨Z285,Z3710,(R Z7309 u88 88),Z285⟩,⟨(R u82 Z1108 82),(R Z5037 u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2104,(R Z5771 u100 100),Z2104,Z2104⟩,⟨(R u113 Z2955 113),Z6496,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z478,(R (R Z4008 u32 32) u96 96),(R Z7528 u88 88),Z478⟩,⟨Z1355,(R Z5222 u90 90),Z1355,Z1355⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5959,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3119,Z6699,Z3119,Z3119⟩⟩,⟨⟨Z691,Z4769,(R Z7734 u104 104),Z691⟩,⟨Z1536,Z5431,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6090,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z6860,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z150,Z3564,(R Z7083 u88 88),Z150⟩,⟨Z970,(R Z4929 u76 76),Z970,Z970⟩,⟨(R u38 Z1935 38),(R Z5669 u100 100),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2739 113),(R (R Z6373 u88 88) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3759,Z7356,(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),Z5084,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2136,Z5824,Z2136,Z2136⟩,⟨Z2991,(R Z6543 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z513 15),Z4284,Z7567,(R u15 Z513 15)⟩,⟨Z1396,(R (R Z5267 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2328,Z5990,Z2328,Z2328⟩,⟨Z3177,(R Z6741 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z720,Z4795,Z7767,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2511 49),Z6128,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z6900,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R Z6955 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z748 79),(R (R Z4852 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,(R (R Z5545 u90 90) u100 100),Z1788,Z1788⟩,⟨(R u49 Z2597 49),Z6236,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3642,Z7115,(R u1 Z200 1)⟩,⟨(R u82 Z1012 82),(R Z4983 u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2027 u104 104),(R (R Z5734 u32 32) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2840 127),(R Z6423 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3832,Z7450,(R Z400 u88 88)⟩,⟨Z1254,(R (R Z5145 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2170,Z5850,Z2170,Z2170⟩,⟨(R u127 Z3057 127),Z6598,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,(R (R Z4543 u32 32) u96 96),Z7644,Z618⟩,⟨Z1455,(R (R Z5365 u32 32) u96 96),Z1455,Z1455⟩,⟨(R u38 Z2359 38),Z6043,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3226,(R Z6796 u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3455,(R Z6985 u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z788 79),Z4879,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1828,(R (R Z5600 u32 32) u96 96),Z1828,Z1828⟩,⟨Z2656,Z6290,Z2656,Z2656⟩⟩,⟨⟨Z247,Z3688,(R Z7145 u104 104),Z247⟩,⟨(R Z1070 u81 81),(R (R Z5013 u76 76) u100 100),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u38 Z2044 38),(R (R Z5750 u32 32) u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2912,(R Z6466 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R Z7509 u88 88),(R u65 Z446 65)⟩,⟨Z1294,Z5179,Z1294,Z1294⟩,⟨(R Z2214 u44 44),Z5907,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3099,(R Z6639 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z659 79),(R Z4746 u76 76),Z7684,(R u79 Z659 79)⟩,⟨Z1506,Z5401,Z1506,Z1506⟩,⟨Z2387,Z6067,Z2387,Z2387⟩,⟨(R u127 Z3253 127),(R Z6832 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,(R Z7019 u104 104),(R u65 Z115 65)⟩,⟨Z948,Z4901,Z948,Z948⟩,⟨Z1912,Z5649,Z1912,Z1912⟩,⟨(R Z2695 u114 114),(R Z6352 u88 88),(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨(R Z296 u102 102),Z3719,(R Z7314 u88 88),(R Z296 u102 102)⟩,⟨(R u82 Z1119 82),(R Z5047 u76 76),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2109,(R Z5775 u100 100),Z2109,Z2109⟩,⟨Z2965,Z6504,Z2965,Z2965⟩⟩,⟨⟨Z483,(R (R (R Z4080 u32 32) u76 76) u96 96),(R Z7538 u88 88),Z483⟩,⟨Z1366,(R Z5230 u90 90),Z1366,Z1366⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5970,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u63 Z3139 63),(R Z6717 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z695,(R Z4774 u100 100),(R Z7741 u104 104),Z695⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5456 u32 32) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6099,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6868 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z160,Z3578,(R (R Z7088 u88 88) u104 104),Z160⟩,⟨Z978,(R (R (R Z4941 u32 32) u76 76) u96 96),Z978,Z978⟩,⟨(R (R u38 Z1945 38) u54 54),(R (R (R Z5710 u32 32) u96 96) u100 100),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u118 Z2781 118),(R Z6380 u88 88),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3763,(R Z7380 u104 104),(R u79 Z341 79)⟩,⟨Z1181,(R (R (R Z5104 u32 32) u90 90) u96 96),Z1181,Z1181⟩,⟨Z2144,Z5828,Z2144,Z2144⟩,⟨Z3003,Z6555,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4328 u32 32) u96 96),(R Z7581 u104 104),(R u15 Z531 15)⟩,⟨Z1403,(R Z5276 u100 100),Z1403,Z1403⟩,⟨Z2342,Z5995,Z2342,Z2342⟩,⟨Z3200,Z6767,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4802 u32 32) u96 96),(R Z7781 u104 104),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5517 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2517 49),Z6134,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3327,Z6921,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3418,Z6970,(R u65 Z30 65)⟩,⟨(R u79 Z753 79),(R (R Z4856 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1810,(R (R Z5550 u90 90) u100 100),Z1810,Z1810⟩,⟨(R u49 Z2610 49),Z6250,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3654,(R Z7121 u104 104),(R u1 Z212 1)⟩,⟨Z1025,(R (R (R Z4991 u32 32) u76 76) u96 96),Z1025,Z1025⟩,⟨(R u38 Z2032 38),(R (R Z5738 u32 32) u96 96),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2849 127),Z6447,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3849,(R Z7468 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1273,(R Z5150 u100 100),Z1273,Z1273⟩,⟨(R u108 Z2175 108),Z5857,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3068,(R Z6604 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z622 15),(R Z4584 u100 100),Z7649,(R u15 Z622 15)⟩,⟨Z1480,(R (R Z5369 u32 32) u96 96),Z1480,Z1480⟩,⟨(R u38 Z2363 38),Z6050,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3235 63),(R Z6803 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,Z6993,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4886,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1837,(R (R Z5604 u32 32) u96 96),Z1837,Z1837⟩,⟨Z2667,Z6306,Z2667,Z2667⟩⟩,⟨⟨Z261,Z3697,(R Z7157 u104 104),Z261⟩,⟨(R Z1075 u81 81),(R (R Z5017 u76 76) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2048,(R Z5762 u100 100),Z2048,Z2048⟩,⟨(R u49 Z2930 49),Z6478,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R (R Z7515 u88 88) u104 104),(R u65 Z452 65)⟩,⟨Z1301,Z5189,Z1301,Z1301⟩,⟨(R u108 Z2223 108),Z5923,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3108,(R Z6650 u104 104),Z3108,Z3108⟩⟩,⟨⟨Z677,Z4756,Z7694,Z677⟩,⟨Z1510,Z5408,Z1510,Z1510⟩,⟨(R Z2396 u102 102),Z6072,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3257 127),Z6842,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z7058,(R u65 Z126 65)⟩,⟨Z952,(R Z4914 u76 76),Z952,Z952⟩,⟨(R Z1922 u102 102),(R (R Z5656 u32 32) u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2700,(R Z6362 u88 88),Z2700,Z2700⟩⟩,⟨⟨Z300,Z3733,Z7331,Z300⟩,⟨Z1129,(R Z5054 u76 76),Z1129,Z1129⟩,⟨Z2121,(R Z5780 u100 100),Z2121,Z2121⟩,⟨Z2978,Z6519,Z2978,Z2978⟩⟩,⟨⟨Z503,(R Z4100 u76 76),(R (R Z7546 u88 88) u104 104),Z503⟩,⟨Z1381,(R (R (R Z5258 u32 32) u96 96) u100 100),Z1381,Z1381⟩,⟨Z2303,(R Z5975 u88 88),Z2303,Z2303⟩,⟨(R u127 Z3153 127),Z6722,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z704,Z4783,(R Z7750 u104 104),Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5460 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2476 u44 44),Z6110,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3293 127),Z6886,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z166,Z3585,(R Z7094 u88 88),Z166⟩,⟨Z988,(R Z4964 u76 76),Z988,Z988⟩,⟨Z1977,(R (R (R Z5714 u32 32) u96 96) u100 100),Z1977,Z1977⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z6402,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩⟩,⟨⟨Z349,Z3774,(R (R Z7404 u88 88) u104 104),Z349⟩,⟨Z1188,(R Z5111 u90 90),Z1188,Z1188⟩,⟨Z2154,Z5832,Z2154,Z2154⟩,⟨(R (R Z3016 u90 90) u114 114),Z6560,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4472 u32 32) u96 96),Z7604,(R u79 Z556 79)⟩,⟨Z1410,Z5303,Z1410,Z1410⟩,⟨Z2347,(R Z6004 u104 104),Z2347,Z2347⟩,⟨(R u118 Z3208 118),(R Z6772 u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4818 u90 90),(R Z7799 u104 104),(R u15 Z731 15)⟩,⟨Z1736,(R (R Z5522 u90 90) u100 100),Z1736,Z1736⟩,⟨(R u113 Z2531 113),Z6140,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R Z6932 u88 88),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,Z6943,(R u1 Z8 1)⟩,⟨(R u15 Z741 15),(R (R Z4827 u32 32) u96 96),Z7841,(R u15 Z741 15)⟩,⟨Z1765,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1765,Z1765⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6155,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3613,Z7106,(R (R Z189 u76 76) u100 100)⟩,⟨(R u82 Z999 82),(R (R Z4972 u76 76) u90 90),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2002,(R (R Z5727 u32 32) u96 96),Z2002,Z2002⟩,⟨Z2806,Z6411,Z2806,Z2806⟩⟩,⟨⟨Z366,Z3800,Z7431,Z366⟩,⟨Z1198,(R (R Z5127 u32 32) u96 96),Z1198,Z1198⟩,⟨(R Z2162 u44 44),Z5840,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3025 63),Z6572,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z579,(R (R Z4528 u32 32) u96 96),Z7633,Z579⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5326,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2352,Z6028,Z2352,Z2352⟩,⟨Z3215,Z6782,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3436,(R Z6975 u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z759 15),(R Z4863 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1815 u100 100),(R Z5577 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2632 113),Z6260,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,Z7131,(R u65 Z227 65)⟩,⟨Z1051,(R (R (R Z5005 u32 32) u76 76) u96 96),Z1051,Z1051⟩,⟨Z2037,(R (R Z5743 u32 32) u96 96),Z2037,Z2037⟩,⟨Z2878,Z6455,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R Z7500 u88 88),(R u1 Z414 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5155 u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2180,Z5875,Z2180,Z2180⟩,⟨Z3089,Z6618,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z645 79),(R Z4734 u76 76),Z7663,(R u79 Z645 79)⟩,⟨Z1494,(R Z5375 u100 100),Z1494,Z1494⟩,⟨Z2375,Z6058,Z2375,Z2375⟩,⟨(R u63 Z3242 63),Z6818,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,Z7000,(R u1 Z89 1)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),Z4892,(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R u38 Z1875 38),(R Z5611 u100 100),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2672,Z6314,Z2672,Z2672⟩⟩,⟨⟨Z268,Z3706,Z7171,Z268⟩,⟨Z1090,(R Z5032 u76 76),Z1090,Z1090⟩,⟨Z2084,(R Z5768 u100 100),Z2084,Z2084⟩,⟨(R u113 Z2947 113),Z6492,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z472,(R (R Z3930 u32 32) u96 96),(R (R Z7524 u88 88) u104 104),Z472⟩,⟨Z1341,Z5206,Z1341,Z1341⟩,⟨(R u108 Z2274 108),Z5955,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3114 108),Z6690,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z688,Z4763,(R Z7714 u104 104),Z688⟩,⟨(R Z1526 u32 32),(R (R (R Z5420 u32 32) u90 90) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,⟨(R u127 Z3262 127),Z6853,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z139,Z3553,(R Z7075 u104 104),Z139⟩,⟨(R Z966 u81 81),(R Z4925 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z1929 38),(R Z5664 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6368 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3741,Z7350,(R u15 Z318 15)⟩,⟨Z1168,(R (R Z5077 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2133,Z5819,Z2133,Z2133⟩,⟨Z2988,Z6536,Z2988,Z2988⟩⟩,⟨⟨(R Z510 u90 90),(R Z4260 u90 90),(R Z7556 u88 88),(R Z510 u90 90)⟩,⟨Z1392,(R (R Z5264 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2319,Z5984,Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z6736,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z717,(R (R Z4788 u32 32) u96 96),Z7758,Z717⟩,⟨Z1659,(R Z5471 u100 100),Z1659,Z1659⟩,⟨(R u108 Z2493 108),Z6122,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3317,(R Z6894 u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,(R Z6951 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z745 79),Z4842,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1783,Z1783⟩,⟨Z2594,Z6166,Z2594,Z2594⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3637,(R Z7111 u104 104),(R (R Z193 u76 76) u100 100)⟩,⟨Z1006,(R (R Z4977 u76 76) u90 90),Z1006,Z1006⟩,⟨Z2022,(R (R Z5731 u32 32) u96 96),Z2022,Z2022⟩,⟨(R u63 Z2826 63),Z6419,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z377,Z3829,Z7441,Z377⟩,⟨(R Z1208 u32 32),(R (R Z5141 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 Z2166 108),Z5846,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3050 127),Z6588,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4539 u32 32) u96 96),Z7640,(R Z589 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5341 u32 32) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2356 38),Z6038,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u118 Z3221 118),Z6790,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,Z6981,(R u1 Z44 1)⟩,⟨(R u15 Z765 15),(R Z4867 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1822,(R Z5585 u90 90),Z1822,Z1822⟩,⟨(R u113 Z2636 113),Z6272,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3683,(R Z7138 u104 104),(R u65 Z238 65)⟩,⟨Z1058,(R (R (R Z5009 u32 32) u76 76) u96 96),Z1058,Z1058⟩,⟨(R u38 Z2041 38),(R (R Z5747 u32 32) u96 96),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u118 Z2886 118),Z6460,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R Z7504 u88 88),(R u65 Z437 65)⟩,⟨Z1289,Z5174,Z1289,Z1289⟩,⟨Z2189,Z5895,Z2189,Z2189⟩,⟨(R Z3095 u44 44),Z6628,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4741 u76 76) u100 100),(R Z7672 u104 104),(R u79 Z656 79)⟩,⟨Z1499,(R Z5381 u100 100),Z1499,Z1499⟩,⟨Z2381,Z6063,Z2381,Z2381⟩,⟨(R u127 Z3250 127),Z6826,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,Z7012,(R u1 Z100 1)⟩,⟨Z939,Z4896,Z939,Z939⟩,⟨Z1891,Z5628,Z1891,Z1891⟩,⟨Z2682,Z6338,Z2682,Z2682⟩⟩,⟨⟨Z287,Z3713,(R Z7310 u88 88),Z287⟩,⟨(R u118 (R u82 Z1109 82) 118),(R Z5038 u76 76),(R u118 (R u82 Z1109 82) 118),(R u118 (R u82 Z1109 82) 118)⟩,⟨Z2105,(R Z5772 u100 100),Z2105,Z2105⟩,⟨(R u113 Z2956 113),Z6498,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z480,(R Z4060 u76 76),(R Z7530 u88 88),Z480⟩,⟨Z1356,(R (R (R Z5224 u32 32) u90 90) u96 96),Z1356,Z1356⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5960,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3124,Z6706,Z3124,Z3124⟩⟩,⟨⟨Z692,(R Z4770 u90 90),Z7735,Z692⟩,⟨Z1546,(R (R Z5432 u32 32) u96 96),Z1546,Z1546⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6091,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6863 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z152,Z3566,(R Z7084 u88 88),Z152⟩,⟨Z975,(R Z4931 u76 76),Z975,Z975⟩,⟨(R u38 Z1937 38),Z5689,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2743 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3760,Z7359,(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),(R Z5088 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2141,Z5825,Z2141,Z2141⟩,⟨Z2992,(R Z6544 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z517 15),Z4292,(R Z7571 u104 104),(R u15 Z517 15)⟩,⟨Z1397,(R Z5269 u100 100),Z1397,Z1397⟩,⟨Z2329,Z5991,Z2329,Z2329⟩,⟨Z3196,Z6742,Z3196,Z3196⟩⟩,⟨⟨Z721,Z4796,(R Z7769 u104 104),Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5511 u90 90) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2514 49),Z6130,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,Z6917,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R Z6956 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z749 79),(R (R Z4853 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,(R (R Z5546 u90 90) u100 100),Z1789,Z1789⟩,⟨(R u49 Z2598 49),Z6242,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3644,Z7117,(R u1 Z201 1)⟩,⟨Z1016,(R Z4986 u76 76),Z1016,Z1016⟩,⟨(R Z2028 u104 104),(R (R Z5735 u32 32) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2841 127),Z6428,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3842,(R Z7454 u104 104),(R Z401 u104 104)⟩,⟨Z1256,(R (R Z5146 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2172,Z5853,Z2172,Z2172⟩,⟨(R u127 Z3061 127),Z6600,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4544 u32 32) u96 96),(R Z7645 u104 104),(R u15 Z619 15)⟩,⟨Z1470,(R (R Z5366 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2360,(R Z6046 u88 88),Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R Z6797 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,Z6988,(R u65 Z65 65)⟩,⟨(R u79 Z793 79),Z4880,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1830,(R (R Z5601 u32 32) u96 96),Z1830,Z1830⟩,⟨Z2664,Z6292,Z2664,Z2664⟩⟩,⟨⟨(R u38 Z251 38),Z3689,Z7151,(R u38 Z251 38)⟩,⟨(R Z1071 u81 81),(R (R Z5014 u76 76) u100 100),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u38 Z2045 38),(R (R Z5751 u32 32) u96 96),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2920 49),(R Z6467 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R Z7511 u88 88),(R u65 Z447 65)⟩,⟨Z1295,Z5180,Z1295,Z1295⟩,⟨(R u108 Z2217 108),Z5911,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3100 108),(R Z6640 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4749 u76 76),Z7686,(R u79 Z660 79)⟩,⟨Z1507,Z5402,Z1507,Z1507⟩,⟨Z2390,Z6068,Z2390,Z2390⟩,⟨(R u127 Z3254 127),Z6836,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,(R Z7021 u104 104),(R u65 Z116 65)⟩,⟨Z949,Z4902,Z949,Z949⟩,⟨(R Z1918 u102 102),Z5650,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2696 u100 100) u114 114),(R Z6354 u88 88),(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨(R Z297 u102 102),Z3721,(R Z7316 u88 88),(R Z297 u102 102)⟩,⟨(R u118 (R u82 Z1120 82) 118),(R Z5048 u76 76),(R u118 (R u82 Z1120 82) 118),(R u118 (R u82 Z1120 82) 118)⟩,⟨Z2110,(R Z5777 u100 100),Z2110,Z2110⟩,⟨Z2968,(R Z6506 u104 104),Z2968,Z2968⟩⟩,⟨⟨Z484,(R (R Z4084 u76 76) u100 100),(R (R Z7539 u88 88) u104 104),Z484⟩,⟨Z1369,(R Z5231 u90 90),Z1369,Z1369⟩,⟨Z2295,Z5971,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z6719,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z696,Z4780,Z7742,Z696⟩,⟨(R Z1551 u90 90),(R (R Z5457 u32 32) u96 96),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6100,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),Z6873,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z161,Z3579,(R Z7089 u88 88),Z161⟩,⟨Z979,(R (R Z4942 u76 76) u100 100),Z979,Z979⟩,⟨(R u38 Z1946 38),(R (R (R Z5711 u32 32) u96 96) u100 100),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u118 Z2783 118),(R Z6390 u88 88),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3764,(R Z7382 u104 104),(R u79 Z343 79)⟩,⟨Z1183,(R (R Z5105 u90 90) u100 100),Z1183,Z1183⟩,⟨Z2145,Z5829,Z2145,Z2145⟩,⟨(R Z3012 u114 114),Z6556,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4380 u32 32) u90 90) u96 96),Z7587,(R u79 Z550 79)⟩,⟨Z1404,Z5295,Z1404,Z1404⟩,⟨Z2343,Z5996,Z2343,Z2343⟩,⟨(R Z3201 u54 54),Z6768,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4813 u90 90),Z7791,(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5518 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),Z6135,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,Z6922,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3420,Z6971,(R u65 Z32 65)⟩,⟨(R u79 Z754 79),(R (R Z4857 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1811,(R Z5562 u90 90),Z1811,Z1811⟩,⟨(R u113 Z2621 113),Z6252,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3658,Z7124,(R u1 Z213 1)⟩,⟨Z1038,(R (R Z4992 u76 76) u100 100),Z1038,Z1038⟩,⟨(R u38 Z2033 38),(R (R Z5739 u32 32) u96 96),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2850 127),Z6448,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3854,(R Z7471 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1274,(R Z5151 u100 100),Z1274,Z1274⟩,⟨(R u108 Z2176 108),Z5859,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3071,Z6607,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z631 15),Z4636,Z7651,(R u15 Z631 15)⟩,⟨Z1481,(R (R Z5370 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2364,Z6051,Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R Z6805 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3464,(R Z6994 u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4887,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1840 u44 44),(R (R Z5605 u32 32) u96 96),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2668,Z6308,Z2668,Z2668⟩⟩,⟨⟨(R u38 Z262 38),Z3699,Z7159,(R u38 Z262 38)⟩,⟨Z1076,(R (R Z5019 u76 76) u100 100),Z1076,Z1076⟩,⟨Z2049,(R Z5763 u100 100),Z2049,Z2049⟩,⟨(R u49 Z2932 49),Z6480,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,Z3881,(R Z7519 u88 88),Z459⟩,⟨Z1304,Z5195,Z1304,Z1304⟩,⟨(R u108 Z2224 108),Z5931,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3109 108),(R Z6651 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z678,(R (R Z4757 u32 32) u96 96),(R Z7698 u104 104),Z678⟩,⟨Z1517,Z5411,Z1517,Z1517⟩,⟨Z2397,(R Z6075 u104 104),Z2397,Z2397⟩,⟨(R u127 Z3258 127),Z6845,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3545,(R Z7061 u104 104),(R u65 Z127 65)⟩,⟨Z960,(R Z4918 u76 76),Z960,Z960⟩,⟨Z1923,(R (R Z5659 u32 32) u96 96),Z1923,Z1923⟩,⟨(R u49 Z2713 49),(R Z6363 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3735,Z7332,(R u15 Z302 15)⟩,⟨Z1130,(R (R Z5062 u32 32) u96 96),Z1130,Z1130⟩,⟨Z2125,(R Z5781 u100 100),Z2125,Z2125⟩,⟨Z2981,Z6522,Z2981,Z2981⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4104 u76 76),(R (R Z7548 u88 88) u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨Z1382,(R (R Z5260 u32 32) u96 96),Z1382,Z1382⟩,⟨Z2304,(R Z5976 u88 88),Z2304,Z2304⟩,⟨(R u127 Z3154 127),(R Z6724 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z709,Z4784,(R Z7751 u104 104),Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5461 u32 32) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2477 u44 44),Z6112,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3295 127),(R Z6887 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z167,Z3589,Z7095,Z167⟩,⟨Z989,(R (R Z4966 u76 76) u90 90),Z989,Z989⟩,⟨Z1978,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1978,Z1978⟩,⟨(R u118 (R Z2801 u114 114) 118),Z6404,(R u118 (R Z2801 u114 114) 118),(R u118 (R Z2801 u114 114) 118)⟩⟩,⟨⟨Z353,Z3793,Z7422,Z353⟩,⟨Z1189,(R Z5112 u90 90),Z1189,Z1189⟩,⟨Z2155,Z5833,Z2155,Z2155⟩,⟨(R (R Z3017 u90 90) u114 114),Z6566,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4513 u32 32) u96 96) u100 100),Z7611,(R u79 Z557 79)⟩,⟨Z1414,Z5306,Z1414,Z1414⟩,⟨Z2348,Z6008,Z2348,Z2348⟩,⟨Z3209,Z6776,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z732 15),(R Z4819 u90 90),(R Z7802 u104 104),(R u15 Z732 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2532 113),(R Z6143 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,Z6934,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R Z6947 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4831,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1770,Z1770⟩,⟨(R u49 Z2543 49),Z6156,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3620,Z7107,(R Z190 u100 100)⟩,⟨(R u82 Z1000 82),(R (R Z4973 u76 76) u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2015,(R (R Z5728 u32 32) u96 96),Z2015,Z2015⟩,⟨(R u63 Z2814 63),Z6412,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z369,Z3823,Z7434,Z369⟩,⟨Z1201,Z5134,Z1201,Z1201⟩,⟨(R u108 Z2163 108),Z5841,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3037 63),(R Z6575 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z586,(R (R Z4532 u32 32) u96 96),Z7634,Z586⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z5329 u32 32) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2353 38),Z6030,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u118 Z3217 118),Z6783,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,Z6976,(R u1 Z39 1)⟩,⟨(R u15 Z760 15),(R Z4864 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,(R Z5580 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z6264,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,Z7133,(R u65 Z232 65)⟩,⟨Z1052,(R (R (R Z5006 u32 32) u76 76) u96 96),Z1052,Z1052⟩,⟨Z2038,(R (R Z5744 u32 32) u96 96),Z2038,Z2038⟩,⟨(R Z2880 u54 54),Z6456,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u1 Z415 1),Z3862,(R Z7501 u88 88),(R u1 Z415 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5166,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2181,Z5879,Z2181,Z2181⟩,⟨(R Z3092 u44 44),Z6619,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4735 u76 76),(R Z7667 u104 104),(R u79 Z646 79)⟩,⟨Z1495,(R Z5377 u100 100),Z1495,Z1495⟩,⟨Z2377,Z6059,Z2377,Z2377⟩,⟨(R u63 Z3247 63),Z6819,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3501,(R Z7002 u104 104),(R u1 Z90 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),Z4893,(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨(R u38 Z1879 38),(R Z5612 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2673,Z6316,Z2673,Z2673⟩⟩,⟨⟨Z276,Z3707,(R Z7307 u88 88),Z276⟩,⟨(R (R Z1102 u18 18) u54 54),(R Z5034 u76 76),(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,⟨Z2095,(R Z5769 u100 100),Z2095,Z2095⟩,⟨(R u113 Z2952 113),Z6494,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z473,(R (R Z4005 u32 32) u96 96),(R Z7525 u88 88),Z473⟩,⟨Z1343,(R (R Z5211 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u108 Z2280 108),Z5956,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3116 108),Z6691,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z689,Z4766,(R Z7715 u104 104),Z689⟩,⟨Z1534,(R (R Z5421 u90 90) u100 100),Z1534,Z1534⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6087,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),Z6855,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z141,Z3560,Z7081,Z141⟩,⟨(R Z967 u81 81),(R (R (R Z4926 u32 32) u76 76) u96 96),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z1931 38),(R Z5665 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6371 u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3756,Z7354,(R u15 Z320 15)⟩,⟨Z1171,(R Z5078 u100 100),Z1171,Z1171⟩,⟨Z2134,Z5820,Z2134,Z2134⟩,⟨Z2989,Z6539,Z2989,Z2989⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4272 u32 32) u96 96),(R Z7563 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,(R (R Z5265 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2326,Z5986,Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z6738,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z718,(R Z4789 u100 100),Z7763,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5484,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2504 u104 104),Z6124,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3318,Z6895,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,(R (R Z6952 u88 88) u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z746 79),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,(R (R Z5543 u90 90) u100 100),Z1786,Z1786⟩,⟨(R u49 Z2595 49),Z6168,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z194,Z3639,Z7112,Z194⟩,⟨(R u82 Z1010 82),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2024 u104 104),(R (R Z5732 u32 32) u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2834 127),Z6420,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z380,Z3830,Z7444,Z380⟩,⟨Z1235,(R (R Z5142 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2168,Z5847,Z2168,Z2168⟩,⟨(R u127 Z3051 127),Z6590,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4540 u32 32) u96 96),Z7642,(R Z590 u44 44)⟩,⟨Z1447,(R (R Z5352 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u38 Z2357 38),Z6040,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3222,(R Z6794 u88 88),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,Z6982,(R u65 Z62 65)⟩,⟨(R u15 Z767 15),Z4876,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1824,(R (R Z5587 u32 32) u96 96),Z1824,Z1824⟩,⟨Z2645,Z6280,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z239 65),Z3684,Z7142,(R u65 Z239 65)⟩,⟨Z1063,(R (R (R Z5010 u32 32) u76 76) u96 96),Z1063,Z1063⟩,⟨(R u38 Z2042 38),(R (R Z5748 u32 32) u96 96),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u118 Z2896 118),Z6462,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R (R Z7505 u88 88) u104 104),(R u65 Z440 65)⟩,⟨Z1291,Z5175,Z1291,Z1291⟩,⟨(R Z2211 u44 44),(R Z5898 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3096 u44 44),(R Z6631 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4744 u76 76),Z7674,(R u79 Z657 79)⟩,⟨Z1500,Z5393,Z1500,Z1500⟩,⟨Z2384,Z6064,Z2384,Z2384⟩,⟨(R u127 Z3251 127),Z6829,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3510,(R Z7016 u104 104),(R u1 Z102 1)⟩,⟨Z940,Z4898,Z940,Z940⟩,⟨Z1897,Z5634,Z1897,Z1897⟩,⟨Z2691,Z6348,Z2691,Z2691⟩⟩,⟨⟨Z290,Z3716,(R Z7312 u88 88),Z290⟩,⟨(R u118 Z1111 118),(R Z5044 u76 76),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2107,(R Z5773 u100 100),Z2107,Z2107⟩,⟨(R u113 Z2958 113),Z6500,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z481,(R Z4064 u76 76),(R (R Z7532 u88 88) u104 104),Z481⟩,⟨Z1363,(R (R Z5225 u90 90) u100 100),Z1363,Z1363⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5967,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u63 Z3127 63),Z6715,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z693,Z4771,Z7738,Z693⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5443 u32 32) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6092,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6865 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z158,Z3572,(R Z7085 u88 88),Z158⟩,⟨Z976,(R Z4932 u76 76),Z976,Z976⟩,⟨(R u38 Z1939 38),Z5704,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2744 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3761,Z7361,(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),Z5090,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2142,Z5826,Z2142,Z2142⟩,⟨Z2994,Z6547,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z518 15),Z4300,Z7574,(R u15 Z518 15)⟩,⟨Z1398,(R Z5270 u100 100),Z1398,Z1398⟩,⟨Z2330,Z5992,Z2330,Z2330⟩,⟨(R Z3198 u54 54),Z6745,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z722,Z4797,Z7772,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5514 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2515 49),Z6131,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R Z6918 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3413,(R Z6958 u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z750 79),(R (R Z4854 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R (R Z5547 u90 90) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2606 49),Z6244,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3651,Z7118,(R u1 Z206 1)⟩,⟨(R Z1021 u88 88),(R Z4988 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2029,(R (R Z5736 u32 32) u96 96),Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6438,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3847,Z7458,(R (R Z402 u88 88) u104 104)⟩,⟨Z1259,(R (R Z5147 u32 32) u96 96),Z1259,Z1259⟩,⟨(R u108 Z2173 108),Z5854,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3062 127),(R Z6602 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4548 u32 32) u96 96),Z7646,(R u15 Z620 15)⟩,⟨Z1471,(R (R Z5367 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2361,(R Z6047 u88 88),Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R (R Z6799 u88 88) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,Z6989,(R u65 Z66 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4883,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1831,(R (R Z5602 u32 32) u96 96),Z1831,Z1831⟩,⟨Z2665,Z6298,Z2665,Z2665⟩⟩,⟨⟨(R u38 Z256 38),Z3690,(R Z7154 u104 104),(R u38 Z256 38)⟩,⟨(R Z1072 u81 81),(R (R Z5015 u76 76) u100 100),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u38 Z2046 38),(R (R Z5752 u32 32) u96 96),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2921 49),Z6470,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3878,(R Z7512 u88 88),(R u65 Z449 65)⟩,⟨Z1298,Z5186,Z1298,Z1298⟩,⟨(R u108 Z2218 108),Z5915,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3105 108),(R Z6643 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z669,Z4752,Z7688,Z669⟩,⟨Z1508,Z5404,Z1508,Z1508⟩,⟨Z2393,Z6070,Z2393,Z2393⟩,⟨(R u127 Z3255 127),Z6839,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,Z7026,(R u65 Z117 65)⟩,⟨Z950,(R (R (R Z4910 u32 32) u76 76) u96 96),Z950,Z950⟩,⟨(R Z1919 u102 102),(R (R (R Z5653 u32 32) u96 96) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2697 u100 100) u114 114),(R Z6356 u88 88),(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨(R Z298 u102 102),Z3722,(R Z7317 u88 88),(R Z298 u102 102)⟩,⟨(R u118 (R u82 Z1121 82) 118),(R Z5052 u76 76),(R u118 (R u82 Z1121 82) 118),(R u118 (R u82 Z1121 82) 118)⟩,⟨Z2112,(R Z5778 u100 100),Z2112,Z2112⟩,⟨Z2969,(R Z6507 u104 104),Z2969,Z2969⟩⟩,⟨⟨Z485,(R Z4092 u76 76),(R Z7542 u88 88),Z485⟩,⟨Z1371,(R (R Z5236 u32 32) u96 96),Z1371,Z1371⟩,⟨Z2300,Z5972,Z2300,Z2300⟩,⟨(R u127 Z3151 127),Z6720,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z697,Z4781,Z7744,Z697⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5458 u32 32) u96 96),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2454,Z6106,Z2454,Z2454⟩,⟨(R u127 Z3291 127),Z6878,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z164,Z3581,(R Z7091 u88 88),Z164⟩,⟨Z980,(R (R Z4952 u76 76) u90 90),Z980,Z980⟩,⟨(R (R u38 Z1948 38) u54 54),(R (R (R Z5712 u32 32) u96 96) u100 100),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u118 Z2788 118),(R Z6391 u88 88),(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3765,Z7387,(R u79 Z344 79)⟩,⟨Z1185,(R Z5108 u90 90),Z1185,Z1185⟩,⟨Z2146,Z5830,Z2146,Z2146⟩,⟨(R (R Z3013 u90 90) u114 114),Z6558,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4381 u90 90) u100 100),(R Z7590 u104 104),(R u79 Z551 79)⟩,⟨Z1408,Z5296,Z1408,Z1408⟩,⟨Z2344,Z6000,Z2344,Z2344⟩,⟨(R Z3202 u54 54),Z6769,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4815 u32 32) u90 90) u96 96),Z7795,(R u15 Z728 15)⟩,⟨Z1712,(R Z5520 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6136,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3335,(R Z6925 u104 104),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3432,Z6972,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z755 79),(R (R Z4858 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1812 u100 100),(R Z5568 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2622 113),Z6254,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3665,Z7127,(R u65 Z221 65)⟩,⟨Z1044,(R Z4994 u76 76),Z1044,Z1044⟩,⟨(R u38 Z2034 38),(R (R Z5740 u32 32) u96 96),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2852 127),Z6450,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3858,(R Z7473 u104 104),Z406⟩,⟨Z1277,(R Z5152 u100 100),Z1277,Z1277⟩,⟨(R u108 Z2177 108),Z5863,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3075,Z6608,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z633 15),Z4660,(R Z7653 u104 104),(R u15 Z633 15)⟩,⟨Z1482,(R (R Z5371 u32 32) u96 96),Z1482,Z1482⟩,⟨(R u38 Z2365 38),Z6052,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3238 63),Z6806,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,Z6995,(R u65 Z70 65)⟩,⟨(R u82 Z902 82),Z4888,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1843 u44 44),(R (R Z5606 u32 32) u96 96),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2669,Z6310,Z2669,Z2669⟩⟩,⟨⟨(R u38 Z263 38),Z3701,Z7160,(R u38 Z263 38)⟩,⟨Z1078,(R (R Z5020 u76 76) u100 100),Z1078,Z1078⟩,⟨Z2050,(R Z5764 u100 100),Z2050,Z2050⟩,⟨(R u113 Z2940 113),Z6482,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z462,Z3883,(R Z7521 u88 88),Z462⟩,⟨Z1307,(R (R Z5197 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2241,Z5939,Z2241,Z2241⟩,⟨(R u108 Z3111 108),(R Z6652 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z683,(R Z4758 u100 100),Z7702,Z683⟩,⟨Z1518,Z5412,Z1518,Z1518⟩,⟨(R Z2398 u102 102),(R Z6076 u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3259 127),Z6847,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,Z7062,(R u65 Z128 65)⟩,⟨Z961,(R Z4921 u76 76),Z961,Z961⟩,⟨(R u38 Z1925 38),(R (R Z5660 u32 32) u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2719 49),(R Z6364 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3737,Z7333,(R u15 Z308 15)⟩,⟨Z1133,(R Z5063 u100 100),Z1133,Z1133⟩,⟨Z2128,(R Z5783 u100 100),Z2128,Z2128⟩,⟨Z2984,Z6532,Z2984,Z2984⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4148 u32 32) u96 96),(R (R Z7549 u88 88) u104 104),(R Z507 u76 76)⟩,⟨Z1388,(R (R Z5261 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2313,Z5978,Z2313,Z2313⟩,⟨(R u127 Z3162 127),Z6727,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z710,(R Z4785 u90 90),(R Z7753 u104 104),Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5462 u32 32) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2478,(R Z6114 u88 88),Z2478,Z2478⟩,⟨(R u127 Z3296 127),Z6889,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z173,Z3595,Z7096,Z173⟩,⟨Z990,(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),Z990,Z990⟩,⟨Z1989,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1989,Z1989⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z6406,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩⟩,⟨⟨Z356,Z3794,Z7423,Z356⟩,⟨Z1192,(R Z5114 u90 90),Z1192,Z1192⟩,⟨Z2156,Z5834,Z2156,Z2156⟩,⟨Z3018,Z6567,Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4515 u32 32) u96 96) u100 100),(R Z7617 u104 104),(R Z562 u76 76)⟩,⟨(R Z1415 u32 32),Z5311,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2349,Z6016,Z2349,Z2349⟩,⟨(R u118 Z3211 118),Z6778,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4821 u90 90),(R Z7827 u104 104),(R u15 Z734 15)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z5534 u32 32) u90 90) u96 96),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2534 113),(R Z6144 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3355,Z6936,Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36438 ok36438)
