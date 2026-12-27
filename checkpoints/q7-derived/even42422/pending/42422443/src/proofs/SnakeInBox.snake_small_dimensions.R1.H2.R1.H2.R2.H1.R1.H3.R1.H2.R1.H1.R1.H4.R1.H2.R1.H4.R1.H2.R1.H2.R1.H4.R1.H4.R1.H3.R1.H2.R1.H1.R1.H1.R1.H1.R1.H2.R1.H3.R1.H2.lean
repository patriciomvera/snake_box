import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s36097 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326211) (lf 846753699786522636) (lf 90117)) (node (lf 1319067) (lf 12214362166) (lf 120959835799626) (lf 1319067)) (node (lf 35738222026805) (lf 819740898383806492) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925351) (lf 882810539452432392) (lf 1925351) (lf 1925351))) (node (node (lf 40134926016521) (lf 3359035) (lf 91270471270436) (lf 40134926016521)) (node (lf 127005875314855) (lf 702640708586242064) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 117659019165736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250187) (lf 1004411579561197604) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175837705) (lf 3309933) (lf 108862791794726) (lf 26939175837705)) (node (lf 91277957943850287122137102) (lf 8264979093723850162192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 50033618214931) (lf 117653516058676) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641320661) (lf 14966734898) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429642899) (lf 136350381572120) (lf 1098999263142838320) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 100059182432280) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 14227767360) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 630578717843881992) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335435) (lf 3408153) (lf 738671705970737172) (lf 1335435)) (node (lf 2214830105) (lf 548928) (lf 2214830105) (lf 2214830105)) (node (lf 138551150198940) (lf 109961632350236) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 860290892316508172) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3260741) (lf 7674647265562168016932) (lf 2885787659)) (node (lf 31338833158153) (lf 6715317483540607893520) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027399305) (lf 927837185984856110) (lf 14027399305) (lf 14027399305)) (node (lf 7449927727) (lf 1004418176765280294) (lf 7449927727) (lf 7449927727))) (node (node (lf 720655664502898824) (lf 3375485) (lf 101166478721066) (lf 720655664502898824)) (node (lf 32439284441139) (lf 113259361976336) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 954876376337989684) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 1004410481660166204) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107127827) (lf 1008895937198424092) (lf 7231970454783723536440) (lf 6107127827)) (node (lf 31339772813353) (lf 12482723864) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890978005) (lf 1117015860944044096) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445872513900345131228) (lf 738665108900970504) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 1062930883168043028) (lf 9463472261)) (node (lf 319523) (lf 1008916280780783688) (lf 319523) (lf 319523)) (node (lf 581699) (lf 7822203205952626606120) (lf 581699) (lf 581699)) (node (lf 1958119) (lf 105013292957716) (lf 1958119) (lf 1958119))) (node (node (lf 15944059559947) (lf 3457359) (lf 9002947946860493013028) (lf 15944059559947)) (node (lf 58827831894059) (lf 7600815242275805528080) (lf 58827831894059) (lf 58827831894059)) (node (lf 100949364644900102929465358) (lf 1135002771931004974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753462198480) (lf 1098983323848310826) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 12013756563) (lf 89619861766160) (lf 11945787440) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 9150548910053085855760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319253) (lf 1135007169977516086) (lf 134704470319253) (lf 134704470319253)) (node (lf 1693419988264583224) (lf 14966882372) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 51131384569877) (lf 963877533915988008) (lf 9002920936257845018680) (lf 51131384569877)) (node (lf 66524816023577) (lf 15033171992) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 116562057658446) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 990866690986606600) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4765048839) (lf 3244337) (lf 107762072190996) (lf 4765048839)) (node (lf 1368103) (lf 16912769148) (lf 1368103) (lf 1368103)) (node (lf 954873085387358340) (lf 837761893963087912) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16711983273) (lf 1062954525352886292) (lf 16711983273) (lf 16711983273))) (node (node (lf 3154255887) (lf 3490139) (lf 6789203551122010554406) (lf 3154255887)) (node (lf 15906349227) (lf 9664102416) (lf 15906349227) (lf 15906349227)) (node (lf 53331750363153) (lf 837769590141796404) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 129755190755376) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371656237060) (lf 1116999919636250640) (lf 1098981670956531760) (lf 83418980840616371656237060)) (node (lf 64325255864341) (lf 819747494782369816) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 1135009369000771642) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 14966997074) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682637) (lf 13086752820) (lf 134153036005436) (lf 121506840682637)) (node (lf 94905178124558541550665754) (lf 7379481341585722294300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 136354475212896) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034753) (lf 107761266884616) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 155659) (lf 3244301) (lf 7231952416195958210572) (lf 155659)) (node (lf 1826977) (lf 1116992774085738550) (lf 129756331606096) (lf 1826977)) (node (lf 68723570860085) (lf 7379535384781250838556) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 14966390792) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869319544422404) (lf 3277117) (lf 93469494558756) (lf 79791760605869319544422404)) (node (lf 8486285992611741450374) (lf 819734300642705424) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 138549740404776) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 12819136548) (lf 1941613) (lf 1941613))) (node (node (lf 44533509529617) (lf 3178869) (lf 846770192460939306) (lf 44533509529617)) (node (lf 1071961176664260774) (lf 927820693310537744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092925651) (lf 13422362676) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641205973) (lf 860290895269298232) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 963870385950048390) (lf 878297595318222876) (lf 9002839868166017318962) (lf 963870385950048390)) (node (lf 101717107859607) (lf 113254932578328) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 16643981376) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 7231754255613330292744) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 7305649324896429572116) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 117660831105088) (lf 2214797329) (lf 2214797329)) (node (lf 516151) (lf 116558702215196) (lf 516151) (lf 516151)) (node (lf 1876133) (lf 945860934504169484) (lf 1876133) (lf 1876133))) (node (node (lf 2885902347) (lf 3211591) (lf 7231952429390097743908) (lf 2885902347)) (node (lf 101716168335525) (lf 85771570872336) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081278475) (lf 6863008546213539004462) (lf 50033081278475) (lf 50033081278475)) (node (lf 1958095) (lf 860285396771553322) (lf 1958095) (lf 1958095))) (node (node (lf 936836693155233928) (lf 3539325) (lf 7748479281151949111338) (lf 936836693155233928)) (node (lf 92484965266054652776169490) (lf 123154966773776) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327135158341) (lf 1008923970718318644) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 1004418178241675324) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550643867) (lf 783718705078321192) (lf 8707709980683172020280) (lf 12550643867)) (node (lf 35737953558553) (lf 116553870213144) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733455517) (lf 116561655005256) (lf 121510733455517) (lf 121510733455517)) (node (lf 9335178535360133824700) (lf 9002749773083725561864) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3227943) (lf 7305712375291212873748) (lf 10000375941)) (node (lf 1368227) (lf 13825761358) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 900812289283096616) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 860288693830090772) (lf 16040911047) (lf 16040911047))) (node (node (lf 1206973497100812292) (lf 3162451) (lf 134151425392676) (lf 1206973497100812292)) (node (lf 10994736881380117200906) (lf 9297915697060171284496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967755) (lf 116559910174766) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679251) (lf 105015708942384) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 89619861864464) (lf 891813885987192880) (lf 1220629)) (node (lf 64325255864371) (lf 9298140877041540218896) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 9150485880549023481910) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130745) (lf 1004418178912763974) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663781805736280084) (lf 1116985077504344104) (lf 115461069619256) (lf 85837127663781805736280084)) (node (lf 12416630952) (lf 1008922871206674456) (lf 12416630952) (lf 12416630952)) (node (lf 778319) (lf 138552290541646) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 97865662087176) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355786375) (lf 3195187) (lf 114359142055956) (lf 13355786375)) (node (lf 56628540153895) (lf 1117005970372755534) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630279) (lf 11274813480) (lf 1630279) (lf 1630279)) (node (lf 1646761) (lf 1004393987374891044) (lf 1646761) (lf 1646761))) (node (node (lf 9731956871) (lf 3408225) (lf 7305739406784581795878) (lf 9731956871)) (node (lf 15906152589) (lf 1008885487811067920) (lf 15906152589) (lf 15906152589)) (node (lf 114912858284177) (lf 1116992771199516724) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727597867123) (lf 1004403883919212594) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 954848892909928580) (lf 92369915805720) (lf 13288128560) (lf 954848892909928580)) (node (lf 64324987297813) (lf 954855485616750616) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 123157785346106) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315707) (lf 1098993770618060882) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730829) (lf 116561319460916) (lf 115461874925636) (lf 121508719730829)) (node (lf 103916399648923) (lf 8264925057125391384604) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 105012756471820) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 114358336749576) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 7674692288364302270476) (lf 1204357)) (node (lf 1826971) (lf 12483584058) (lf 134154512400466) (lf 1826971)) (node (lf 68723839311901) (lf 900805692213428252) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 860277698176778252) (lf 1990819) (lf 1990819))) (node (node (lf 756683911430455428) (lf 3408193) (lf 909817289648767012) (lf 756683911430455428)) (node (lf 26940786663461) (lf 927820693310210064) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 9298113868637915480104) (lf 114912455614661) (lf 114912455614661)) (node (lf 1639378441399517284) (lf 1062972118612672548) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 990885382684278826) (lf 82209907429036952849072136)) (node (lf 26941189333009) (lf 1008885487811166224) (lf 26941189333009) (lf 26941189333009)) (node (lf 133605361377491) (lf 1135017065582231604) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863572) (lf 1004418177973239864) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10330320810210796666888) (lf 837759151358033948) (lf 108863597101106) (lf 10330320810210796666888)) (node (lf 135801968418967) (lf 123151745187864) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057755) (lf 1135020364117164096) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067049149) (lf 666607514862911496) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 747678905225494548) (lf 2483101701)) (node (lf 6509830161) (lf 136350381572160) (lf 6509830161) (lf 6509830161)) (node (lf 1564847) (lf 136349911810076) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 1062954524816015372) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3457353) (lf 9002839860469435924516) (lf 11476770955)) (node (lf 12416524455) (lf 9150287701274697891856) (lf 12416524455) (lf 12416524455)) (node (lf 129207314800843) (lf 9297978763947629002798) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 1004406082405629994) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 3506559) (lf 114360618450986) (lf 5570207763)) (node (lf 102816619585683) (lf 7896134284241535614992) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 1135030259721961524) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 1098983325056270396) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 878301994170105896) (lf 107764488110136) (lf 14698111115)) (node (lf 66524279136281) (lf 138546787123224) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218653) (lf 138551887888456) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007735) (lf 8117315064743311228936) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 6936804515414115024916) (lf 13221666949)) (node (lf 10773132748219717271556) (lf 14362894422) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 55530236715013) (lf 963862685005807656) (lf 55530236715013) (lf 55530236715013)) (node (lf 15503777959) (lf 1004410478975811604) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731940491) (lf 3359063) (lf 846767993437683750) (lf 9731940491)) (node (lf 12550758539) (lf 7379481334988652527632) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297862) (lf 8265069182209072152622) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7718199347) (lf 107764957872176) (lf 7718199347) (lf 7718199347))) (node (node (lf 46731190542357) (lf 927848735286345744) (lf 12348489776) (lf 46731190542357)) (node (lf 29140480991253) (lf 756690501989793816) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098995421161226388) (lf 138550679928886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058410315284664) (lf 1099000917913403462) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230805) (lf 900827139535339566) (lf 134152767569976) (lf 121506572230805)) (node (lf 136351858475176) (lf 756690502795198492) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827023) (lf 136353669906516) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 7674674271766769500168) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 129752305074196) (lf 13355901063)) (node (lf 56628540137479) (lf 1008922877850550356) (lf 56628540137479) (lf 56628540137479)) (node (lf 47834057990151) (lf 109962437656616) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 860285396368900132) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706443) (lf 3514795) (lf 9002839861568947552294) (lf 13892706443)) (node (lf 129753781928076) (lf 100065222246416) (lf 129753781928076) (lf 129753781928076)) (node (lf 123709085524113) (lf 12482723892) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727597867061) (lf 882810542271004722) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 116558702747780) (lf 100066497314840) (lf 1098989367538040880) (lf 116558702747780)) (node (lf 93091568025198314593222676) (lf 837765192095219736) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 67626072694859) (lf 9298167921729048674362) (lf 67626072694859) (lf 67626072694859)) (node (lf 9298289549712696230074) (lf 15839256684) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414157133615939724) (lf 123156241842228) (lf 111063962566726) (lf 8117414157133615939724)) (node (lf 138001260109995) (lf 837755296490618908) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 860268901815189512) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 129751499767816) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 114358605185036) (lf 1204359)) (node (lf 1564815) (lf 109962102112320) (lf 1564815) (lf 1564815)) (node (lf 12685107357) (lf 963856087936139292) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 860285394758287372) (lf 7315693637) (lf 7315693637))) (node (node (lf 900812294115631238) (lf 3547567) (lf 1098968476816900132) (lf 900812294115631238)) (node (lf 26940786663433) (lf 1008885487810838544) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 837765192095268910) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980484325) (lf 1004400584578973734) (lf 16980484325) (lf 16980484325))) (node (node (lf 88520417976457) (lf 3506553) (lf 6936777505910978658346) (lf 88520417976457)) (node (lf 1369129474381430824) (lf 7822320286348798918672) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8043744303020015894674) (lf 14630469684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 1062972119954849848) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450345582600) (lf 13087506460) (lf 9002947954557074407474) (lf 10330428900450345582600)) (node (lf 9076653869361651826838) (lf 12214255640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057749) (lf 1008923970718318656) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 7748299118475156291592) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 882786895388868628) (lf 4630618117)) (node (lf 15100813457) (lf 13423108168) (lf 15100813457) (lf 15100813457)) (node (lf 96718788228421268288176160) (lf 6715398561528040243240) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449927719) (lf 1004392886789505044) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476885643) (lf 3293515) (lf 108862657576996) (lf 11476885643)) (node (lf 11342749833) (lf 6862945479326081286160) (lf 11342749833) (lf 11342749833)) (node (lf 1053962173196812426) (lf 900815587818078254) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2105581) (lf 12819185706) (lf 2105581) (lf 2105581))) (node (node (lf 12013707411) (lf 734172510832263184) (lf 846774590507466800) (lf 12013707411)) (node (lf 837769598262853778) (lf 8265096187314162008080) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206611) (lf 12214337590) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 936856487451033668) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 11275624488) (lf 108863999754296) (lf 15944730714125)) (node (lf 31339638497305) (lf 13825064984) (lf 31339638497305) (lf 31339638497305)) (node (lf 9298167940976811344028) (lf 8265105225299742343240) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105595) (lf 846751500763267080) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 101165002326036) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 15033983072) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 819747495453573160) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2040037) (lf 945860935041040404) (lf 2040037) (lf 2040037))) (node (node (lf 10537279629) (lf 3490135) (lf 11140464678) (lf 10537279629)) (node (lf 12684976293) (lf 819734300642934800) (lf 12684976293) (lf 12684976293)) (node (lf 1712209) (lf 8265123225404600696878) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 115461539381296) (lf 16443662515) (lf 16443662515))) (node (node (lf 83417800140907063963435012) (lf 981874338628845584) (lf 891816085010481200) (lf 83417800140907063963435012)) (node (lf 33538930286613) (lf 900805692213133336) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248672326) (lf 12482773050) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255332443) (lf 1099000918181838922) (lf 8255332443) (lf 8255332443))) (node (node (lf 88521223348365) (lf 1135014320159031342) (lf 114361826410556) (lf 88521223348365)) (node (lf 32439015923739) (lf 8264898035527627112476) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095471648) (lf 138552827412566) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067577) (lf 7674692286165279014920) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13745036271621) (lf 3424567) (lf 6567788577942053109796) (lf 13745036271621)) (node (lf 88859811120682653817520134) (lf 1008926174237950042) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118211393151111) (lf 9150485872852442087464) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 860290893927120932) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600842263877932630150) (lf 3342691) (lf 7748479278952925855782) (lf 7600842263877932630150)) (node (lf 1433647) (lf 9297978747454954586128) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 109955995140148) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389300) (lf 1004413779524010034) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3691192343) (lf 1335320) (lf 1098993765584617520) (lf 3691192343)) (node (lf 65424633258007) (lf 927837185984806936) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733439179) (lf 1008916274136809536) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558125) (lf 1099008064269221996) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 221207) (lf 138551552344116) (lf 129755660517446) (lf 221207)) (node (lf 9224227824150620029082) (lf 954848888547082268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 860285394489851912) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 91268860657676) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 936825693676109836) (lf 286725)) (node (lf 1319063) (lf 13087719478) (lf 134153975529546) (lf 1319063)) (node (lf 35738222026781) (lf 100066027552796) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 1004410478170505224) (lf 1990887) (lf 1990887))) (node (node (lf 40134926082057) (lf 3391803) (lf 8117315080136474017828) (lf 40134926082057)) (node (lf 100617059360903) (lf 756683904919994384) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489704943750) (lf 119858042454056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 1004413778584485924) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361882121) (lf 3342701) (lf 114360350015526) (lf 44531361882121)) (node (lf 96218744414351) (lf 9297996761853464100880) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 123151745286196) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 1062972119552196658) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159239) (lf 136352529055768) (lf 1099008059235991600) (lf 12282159239)) (node (lf 101717107957927) (lf 4295393304) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 14362001472) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 6567671468958578475016) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597579) (lf 3424537) (lf 6567779561946705330196) (lf 1597579)) (node (lf 2214830097) (lf 1597504) (lf 2214830097) (lf 2214830097)) (node (lf 1564735) (lf 7822320292945868685340) (lf 1564735) (lf 1564735)) (node (lf 1941733) (lf 1004406080392364044) (lf 1941733) (lf 1941733))) (node (node (lf 5033271307) (lf 3293509) (lf 97867541135396) (lf 5033271307)) (node (lf 31339370061833) (lf 6862891436130552741904) (lf 31339370061833) (lf 31339370061833)) (node (lf 936859236700815496) (lf 954858784151732270) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449731119) (lf 12819152934) (lf 7449731119) (lf 7449731119))) (node (node (lf 7674566190327676371080) (lf 3391869) (lf 9002839863767970807850) (lf 7674566190327676371080)) (node (lf 32439150206995) (lf 116557896908816) (lf 32439150206995) (lf 32439150206995)) (node (lf 51132995625029) (lf 1135020364117164084) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 1004411581171810364) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 1008913529384468508) (lf 7305757431078695960632) (lf 6107389979)) (node (lf 31339772813337) (lf 109955995140120) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218715) (lf 1135030259721961536) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131196) (lf 6567779555349635563528) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 1098959680723877908) (lf 10000343173)) (node (lf 352291) (lf 1117002669690388552) (lf 352291) (lf 352291)) (node (lf 614467) (lf 819747494782468136) (lf 614467) (lf 614467)) (node (lf 2023655) (lf 122605479002132) (lf 2023655) (lf 2023655))) (node (node (lf 15944059559941) (lf 3490127) (lf 115459727441956) (lf 15944059559941)) (node (lf 10994520702000933650442) (lf 7822176171160722800656) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100949364644900102929432590) (lf 109962840309806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 1099000916034355242) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 107212047810576) (lf 1098976173398310960) (lf 14161240211)) (node (lf 33538930286643) (lf 9298122862643030704144) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206597) (lf 109963377180726) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693423836756623416) (lf 1062957277017636932) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 51131384569869) (lf 981877088682983464) (lf 114361557975096) (lf 51131384569869)) (node (lf 66524279021593) (lf 16643981336) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 119860592590926) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 1062924286098276360) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9597689991) (lf 3309873) (lf 108861583835156) (lf 9597689991)) (node (lf 30239724216359) (lf 16913031292) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026930679425286276) (lf 7379535391378320605224) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369576617) (lf 1062972117538930708) (lf 15369576617) (lf 15369576617))) (node (node (lf 5301739535) (lf 3539291) (lf 6936777503711955402790) (lf 5301739535)) (node (lf 15906201741) (lf 927820693310439440) (lf 15906201741) (lf 15906201741)) (node (lf 1513254010252492816) (lf 100059853537332) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16309182643) (lf 134153237332016) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670547) (lf 1134996725959720976) (lf 936856480001851440) (lf 117108525670547)) (node (lf 33538661720085) (lf 92363272028184) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951430) (lf 109963645616186) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599003) (lf 990907379560972370) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386137229) (lf 1335348) (lf 108864805060676) (lf 103914386137229)) (node (lf 94905178124558541550600218) (lf 95667980976156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397716005126304) (lf 138553498501216) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8657838145) (lf 9002893888271801679880) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 7305739392490930634764) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 1116999922186387510) (lf 134154378182736) (lf 1269911)) (node (lf 68723570860061) (lf 102265050841116) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 1099000913752653832) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454791) (lf 3326269) (lf 801730896981262372) (lf 92918464454791)) (node (lf 8486322021408760414342) (lf 79169132363792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453641) (lf 8265069178910537269288) (lf 44535120453641) (lf 44535120453641)) (node (lf 1639378441399517284) (lf 14966620196) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 82208726765350394861289480) (lf 3277173) (lf 909820588183650346) (lf 82208726765350394861289480)) (node (lf 1071961176664260750) (lf 954842291477413904) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361361107) (lf 954873077803057204) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 1004406083345154104) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31338296188949) (lf 89620667072540) (lf 103366038880306) (lf 31338296188949)) (node (lf 135802102669479) (lf 116553870114840) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 16912449600) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 76974940848136) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1089541) (lf 3440925) (lf 7674584206371291693076) (lf 1089541)) (node (lf 4362346521) (lf 119857706909760) (lf 4362346521) (lf 4362346521)) (node (lf 516143) (lf 117658213859356) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 1004418175020449804) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033517067) (lf 3227975) (lf 7305739405685070168100) (lf 5033517067)) (node (lf 92919941079177) (lf 7600761199080276983824) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829979607051) (lf 819750793988456494) (lf 58829979607051) (lf 58829979607051)) (node (lf 1958063) (lf 1004400584847409194) (lf 1958063) (lf 1958063))) (node (node (lf 936836693155217544) (lf 3359103) (lf 9002857878166480322602) (lf 936836693155217544)) (node (lf 92487031319406406334308386) (lf 136349106503696) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 46734814781461) (lf 1135024762163740724) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 12819333180) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698127515) (lf 92369915904040) (lf 9002857885863061717048) (lf 14698127515)) (node (lf 66524816023607) (lf 117653516058648) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 117661166649416) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872510601273245884) (lf 747672308155727880) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 7674647256766074994708) (lf 11074117765)) (node (lf 1400995) (lf 13826023502) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 11274715176) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 860290892853379092) (lf 16040911015) (lf 16040911015))) (node (node (lf 1206980094371930122) (lf 3227987) (lf 765703199339659302) (lf 1206980094371930122)) (node (lf 12550791339) (lf 783705503489703952) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300559) (lf 123156980039726) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679219) (lf 122607894986800) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944596496403) (lf 107212047908880) (lf 909828284765110320) (lf 15944596496403)) (node (lf 33538661834789) (lf 9150593946049359642640) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098999269653364932) (lf 113261912113206) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249018101) (lf 13289119814) (lf 17249018101) (lf 17249018101))) (node (node (lf 85837127663781805736280076) (lf 1116999921246863400) (lf 9002956965054864048184) (lf 85837127663781805736280076)) (node (lf 136351858475176) (lf 1117009263874179096) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843423) (lf 117661971955796) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 9002812823478508863496) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 9002947938064399990804) (lf 11208351879)) (node (lf 30239724199943) (lf 981901277938794580) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834058006599) (lf 954855485616947240) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117019166727536808) (lf 860280998322323492) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 11745239183) (lf 3440993) (lf 7674674288259443916838) (lf 11745239183)) (node (lf 15906349197) (lf 1134986279256490000) (lf 15906349197) (lf 15906349197)) (node (lf 15101206735) (lf 1135007169977434164) (lf 15101206735) (lf 15101206735)) (node (lf 68727329415221) (lf 860290894866645042) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 116558702747794) (lf 107213658325016) (lf 13556596784) (lf 116558702747794)) (node (lf 93089501971846011145191444) (lf 1008898681950502936) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 136351925076026) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 1099000918718709842) (lf 16846250203) (lf 16846250203))) (node (node (lf 6936696433977169445004) (lf 117660831105076) (lf 120959433146436) (lf 6936696433977169445004)) (node (lf 138001394393267) (lf 9150368772665060474908) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 1826879) (lf 942181) (lf 942181)) (node (lf 2105593) (lf 115457848393736) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 103363488743436) (lf 1335429)) (node (lf 1237135) (lf 13087752250) (lf 134155183489116) (lf 1237135)) (node (lf 68723570810909) (lf 10469507100) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 1004392886252634124) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 3440961) (lf 936838887815643172) (lf 900799099506311300)) (node (lf 31338833174565) (lf 954842291477086224) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512069) (lf 8265105207707556298792) (lf 13490512069) (lf 13490512069)) (node (lf 200119438647396) (lf 1098983323445657636) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 79724190736521) (lf 3375481) (lf 1062942977795948586) (lf 79724190736521)) (node (lf 35737416622097) (lf 1116971880478670864) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605092909203) (lf 13825065012) (lf 133605092909203) (lf 133605092909203)) (node (lf 1117027414004498644) (lf 12819300408) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10330428900450345598996) (lf 89620667170844) (lf 9002902918560800620594) (lf 10330428900450345598996)) (node (lf 7010591510958326464662) (lf 136347495333912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 1008922871206674496) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 6567707497755597504520) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 91269397528596) (lf 4630585349)) (node (lf 6510092321) (lf 136352529055808) (lf 6510092321) (lf 6510092321)) (node (lf 35738222010417) (lf 138548935098396) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443547813) (lf 1098983321835044876) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3162443) (lf 103365099356196) (lf 13624254603)) (node (lf 11342766217) (lf 9297861653864642740240) (lf 11342766217) (lf 11342766217)) (node (lf 1053962173398212802) (lf 837765192497971246) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1958125) (lf 882810541734133802) (lf 1958125) (lf 1958125))) (node (node (lf 5570453523) (lf 10939293760) (lf 120957688315946) (lf 5570453523)) (node (lf 133603213631667) (lf 9150512881256066826256) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 837769590544482358) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 1099000917242314812) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 837761900606865448) (lf 8707746009480191049784) (lf 14698373275)) (node (lf 35737953542185) (lf 13422362648) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103053717661) (lf 8043735289215570313288) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007711) (lf 93467615510536) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 7231952420594004721684) (lf 13221798021)) (node (lf 10773348927599102173218) (lf 14631067738) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 11953940565910847266882) (lf 981877083783725096) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 2040039) (lf 891817739512496148) (lf 2040039) (lf 2040039))) (node (node (lf 10537246859) (lf 3408215) (lf 891803990382477350) (lf 10537246859)) (node (lf 15772115115) (lf 95667175669776) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297806) (lf 9150512897748741242926) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 122608700391472) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 954870333050617872) (lf 1062950674377408560) (lf 46732801155093)) (node (lf 64324987412517) (lf 783712100156669976) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 7896134305132256542774) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 1004418179181199434) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 11678277678) (lf 107764756545596) (lf 103914386186381)) (node (lf 16644513960) (lf 756690503600504860) (lf 16644513960) (lf 16644513960)) (node (lf 1843297) (lf 138552693194836) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 101164197019656) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 134150351650836) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 1135023667417153620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 7600959370658021179432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 1004400584444756004) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222791) (lf 3539297) (lf 7231970444888118886438) (lf 11745222791)) (node (lf 129754989936780) (lf 7822239221555506102288) (lf 129754989936780) (lf 129754989936780)) (node (lf 14027399313) (lf 954865381221548084) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 1004410480989077554) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 10939269144) (lf 945870276460675120) (lf 1237015)) (node (lf 1499191) (lf 95661806960664) (lf 1499191) (lf 1499191)) (node (lf 104575551798932480008470554) (lf 13422362688) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2072701) (lf 15839518828) (lf 2072701) (lf 2072701))) (node (node (lf 8117414155484147122316) (lf 123158389325876) (lf 114362497499206) (lf 8117414155484147122316)) (node (lf 138001260109979) (lf 85766202359836) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 1004384089891045384) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 134149546344456) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 115458116829196) (lf 1335431)) (node (lf 1826959) (lf 109964249595968) (lf 1826959) (lf 1826959)) (node (lf 16980091067) (lf 1008892084880932892) (lf 16980091067) (lf 16980091067)) (node (lf 7315693605) (lf 1004400582834143244) (lf 7315693605) (lf 7315693605))) (node (node (lf 900812294115631236) (lf 3178821) (lf 6789203550022498926628) (lf 900812294115631236)) (node (lf 31338833174537) (lf 1116971880478343184) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512009) (lf 95661807009838) (lf 13490512009) (lf 13490512009)) (node (lf 1941733) (lf 1004403883113906214) (lf 1941733) (lf 1941733))) (node (node (lf 114908697043081) (lf 3539321) (lf 6936804527508742930474) (lf 114908697043081)) (node (lf 1369121227842846736) (lf 7896107262643771342864) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8929188018558074372242) (lf 15033172020) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147495) (lf 1098983324787834936) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959660571) (lf 954852741669879836) (lf 115460666966066) (lf 3959660571)) (node (lf 9076653868811560468630) (lf 1008906378532012056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 1117010363385823296) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 81372987424776) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 936830091722620948) (lf 2483200005)) (node (lf 123156108116112) (lf 13423370312) (lf 123156108116112) (lf 123156108116112)) (node (lf 96718788228421268019740704) (lf 6862972514117985091624) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7986798663) (lf 1004393986301149204) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624369291) (lf 3342667) (lf 9002902910864219226148) (lf 13624369291)) (node (lf 12416524425) (lf 756683906530738192) (lf 12416524425) (lf 12416524425)) (node (lf 8634058124478159274122) (lf 11677466670) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941713) (lf 14966669354) (lf 1941713) (lf 1941713))) (node (node (lf 14161191059) (lf 878287698908119056) (lf 882803388063301680) (lf 14161191059)) (node (lf 1089973376620322978) (lf 9298113855443775946768) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330785941) (lf 954863182198341686) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693423836756623476) (lf 945863686705791044) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 18143888187405) (lf 13087604776) (lf 8707755016679445807160) (lf 18143888187405)) (node (lf 66524279119897) (lf 14227767320) (lf 66524279119897) (lf 66524279119897)) (node (lf 1135030266232520860) (lf 8265123239698251857992) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 909801896485978120) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 9002839851673342902292) (lf 4764803079)) (node (lf 11342749829) (lf 16643981347) (lf 11342749829) (lf 11342749829)) (node (lf 11953940565910645915652) (lf 7379517376979811090472) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876169) (lf 1004418175557320724) (lf 1876169) (lf 1876169))) (node (node (lf 10537246853) (lf 3359067) (lf 990883183661023270) (lf 10537246853)) (node (lf 11476967565) (lf 837748699420852240) (lf 11476967565) (lf 11476967565)) (node (lf 53331750412361) (lf 9150593962542034059310) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880275) (lf 122609640030256) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980732527781374738436) (lf 1008895936393117712) (lf 909830483788398640) (lf 83418980732527781374738436)) (node (lf 64325524332597) (lf 10469212184) (lf 64325524332597) (lf 64325524332597)) (node (lf 12618104422856248672278) (lf 954865381221597242) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255266907) (lf 945870283775557712) (lf 8255266907) (lf 8255266907))) (node (node (lf 103914654638229) (lf 100066497314868) (lf 115461338054716) (lf 103914654638229)) (node (lf 67623924949035) (lf 783712100559470620) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450596896) (lf 123159932829786) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067553) (lf 103363220307976) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 22541129293829) (lf 3506487) (lf 6789149506826970382372) (lf 22541129293829)) (node (lf 100617059377319) (lf 1135026963804553306) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489772093634) (lf 9298059825442386935848) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726059) (lf 1004406082002976804) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 3178861) (lf 103365233573926) (lf 1187857)) (node (lf 26941189349415) (lf 837748699823554576) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618231379) (lf 524340) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434528969722038816768052) (lf 1004417078058942514) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838675991) (lf 1597464) (lf 14764703792) (lf 5838675991)) (node (lf 93694038668630720082395158) (lf 1008901980485435416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139091) (lf 1117002666804314176) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 1099008066416705644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221199) (lf 100066497396790) (lf 134153707094086) (lf 221199)) (node (lf 9224227824150619963546) (lf 981870486713958428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 1004400582565707784) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 93467883945996) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90119) (lf 3293449) (lf 9395634188) (lf 90119)) (node (lf 1319055) (lf 981884785264377910) (lf 115462680232016) (lf 1319055)) (node (lf 68723839311931) (lf 7822239228152575868956) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 945860934235734024) (lf 1892547) (lf 1892547))) (node (node (lf 79790579942186610048679940) (lf 3506491) (lf 6789167521225479897124) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 783705503086870544) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 123156577386536) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 945860936114782244) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398541) (lf 3285391) (lf 120957419880486) (lf 44533509398541)) (node (lf 131403384971431) (lf 900799095143661584) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 136347495432244) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 1098983324385181746) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 756694358065217564) (lf 6936804531906789441586) (lf 14429642887)) (node (lf 101717107957911) (lf 109955995041816) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 14630469696) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 6789032397843495747592) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335443) (lf 3490073) (lf 6789140490831622602772) (lf 1335443)) (node (lf 4362346525) (lf 113260637044800) (lf 4362346525) (lf 4362346525)) (node (lf 532543) (lf 8265042150715703230492) (lf 532543) (lf 532543)) (node (lf 2007269) (lf 882810539720867852) (lf 2007269) (lf 2007269))) (node (node (lf 2885804043) (lf 3342661) (lf 9002812838871671652388) (lf 2885804043)) (node (lf 10920724719606218145828) (lf 702640711002193936) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1663051) (lf 1008901980485484590) (lf 1663051) (lf 1663051)) (node (lf 1958123) (lf 14966636582) (lf 1958123) (lf 1958123))) (node (node (lf 936828446616682632) (lf 3416479) (lf 7231970447087142141994) (lf 936828446616682632)) (node (lf 32439284424723) (lf 117657408552976) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045651) (lf 1008922871206674484) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 1004413780195098684) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361555) (lf 1116982328255512604) (lf 7674692312553558081592) (lf 10537361555)) (node (lf 66524279136309) (lf 524312) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890977949) (lf 1135043453861691456) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345000124) (lf 90169080578056) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 6789203541226405904404) (lf 11074084997)) (node (lf 417827) (lf 1117002671837872200) (lf 417827) (lf 417827)) (node (lf 680003) (lf 837761893560385576) (lf 680003) (lf 680003)) (node (lf 1892551) (lf 860285395295158292) (lf 1892551) (lf 1892551))) (node (node (lf 9887580933094851559428) (lf 3211601) (lf 120957285662756) (lf 9887580933094851559428)) (node (lf 10994736881380318601250) (lf 8264898028930557345808) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 100949364644899552838074382) (lf 8265042160611307880494) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986913395) (lf 105015306240048) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161436819) (lf 819744752043212816) (lf 846777889042399280) (lf 14161436819)) (node (lf 31339638579237) (lf 8265123208911926280208) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 7896107283534492270646) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693423836756607032) (lf 1098986074036666436) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 85835946946058649289785356) (lf 1008898686447255592) (lf 8707800052675719594040) (lf 85835946946058649289785356)) (node (lf 94300641436780481776877608) (lf 16912449560) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 778331) (lf 123159127523406) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 1098953083654111240) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10134560903) (lf 3326257) (lf 9002902902068126203924) (lf 10134560903)) (node (lf 25841275035655) (lf 1008919577168183374) (lf 25841275035655) (lf 25841275035655)) (node (lf 8412670170696942895236) (lf 102265856147496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040009) (lf 1098983322371915796) (lf 2040009) (lf 2040009))) (node (node (lf 5301985295) (lf 3318163) (lf 6936804525309719674918) (lf 5301985295)) (node (lf 12684927117) (lf 954842291477315600) (lf 12684927117) (lf 12684927117)) (node (lf 1513262256791027728) (lf 954863182198259764) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 9224480056519836713138) (lf 134155384815664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 1135014318145765392) (lf 13153894448) (lf 117108525670533)) (node (lf 64325524299813) (lf 900812289282998296) (lf 64325524299813) (lf 64325524299813)) (node (lf 999917328870719638) (lf 9298059835337991585850) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598971) (lf 1062964973599031378) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572181645) (lf 1597492) (lf 111063828348996) (lf 121506572181645)) (node (lf 94905178124557991190806554) (lf 7600842270470639566876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1153045214564843680) (lf 138555109113976) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249050873) (lf 108860778528776) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 7674674273965792755724) (lf 1106053)) (node (lf 1269903) (lf 1135007172595253302) (lf 120960372670546) (lf 1269903)) (node (lf 35738221977629) (lf 8264979100320919928860) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925283) (lf 860268902083624972) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454789) (lf 3350935) (lf 828752495148138532) (lf 92918464454789)) (node (lf 8486322024707295297670) (lf 900799095143333904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 8265096200508301541416) (lf 44535120437257) (lf 44535120437257)) (node (lf 200118431989860) (lf 990896932388569124) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 82209907356971112272592904) (lf 3309941) (lf 936842186350526506) (lf 82209907356971112272592904)) (node (lf 1071961176664227982) (lf 963849490866372624) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410819158163) (lf 963880277192015924) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513108) (lf 882810542673657912) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 31337759285257) (lf 107212853116956) (lf 9002857882564526833714) (lf 31337759285257)) (node (lf 100617327796375) (lf 117653515960344) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1008919572671742016) (lf 1810525) (lf 1810525)) (node (lf 139105067245757) (lf 9002641686692668473352) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 872488965) (lf 3490077) (lf 90169885884436) (lf 872488965)) (node (lf 6509830169) (lf 123156241842240) (lf 6509830169) (lf 6509830169)) (node (lf 1564859) (lf 119857237147676) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 12818939916) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3293511) (lf 7674674287159932289060) (lf 9597722763)) (node (lf 11342766245) (lf 7822122127965194256400) (lf 11342766245) (lf 11342766245)) (node (lf 12175328513094792527882) (lf 100067235512366) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 1004403883382341674) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 3383707) (lf 107763548586026) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 138548129792016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 1008926169741606964) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 14966816828) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627475) (lf 107213658423336) (lf 7674728341350577111096) (lf 12550627475)) (node (lf 31339772715033) (lf 123151745286168) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218709) (lf 123158724870216) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056891) (lf 6789149491433807593480) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221601413) (lf 3424553) (lf 97866467393556) (lf 13221601413)) (node (lf 1466531) (lf 14228414548) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 927833887449972776) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1004406080929234964) (lf 16577781959) (lf 16577781959))) (node (node (lf 1206980094170578948) (lf 3277139) (lf 801731996492890150) (lf 1206980094170578948)) (node (lf 11745452171) (lf 6715398548333900709904) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967751) (lf 136351119769646) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986896947) (lf 105015977410608) (lf 7986896947) (lf 7986896947))) (node (node (lf 29139004465171) (lf 10939924496) (lf 936849882931986480) (lf 29139004465171)) (node (lf 33538661834773) (lf 9298167898639304491024) (lf 33538661834773) (lf 33538661834773)) (node (lf 990909030104334484) (lf 123157516910646) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712114361) (lf 14966898758) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127663781805736230924) (lf 1134999476013858856) (lf 120958627840056) (lf 85837127663781805736230924)) (node (lf 16644513974) (lf 1008923970718318616) (lf 16644513974) (lf 16644513974)) (node (lf 1827035) (lf 119860995244116) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 6936804508817045258248) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 115458653700116) (lf 13355835527)) (node (lf 56628540203047) (lf 981901280086278228) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 1116985074618204200) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 1004396186398179364) (lf 1925227) (lf 1925227))) (node (node (lf 13892722831) (lf 3473761) (lf 101166210285606) (lf 13892722831)) (node (lf 103365502861452) (lf 6863008529720864587792) (lf 103365502861452) (lf 103365502861452)) (node (lf 14027448465) (lf 102258876825652) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867109) (lf 846774592856358962) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 116558232961156) (lf 107214061027352) (lf 990902974870536240) (lf 116558232961156)) (node (lf 93091568025198314593337380) (lf 1116985074618007576) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 138550948364346) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 14765514844) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117288054694580748428) (lf 119857706909748) (lf 129755526299716) (lf 8117288054694580748428)) (node (lf 138001394393259) (lf 9297942725255005323292) (lf 138001394393259) (lf 138001394393259)) (node (lf 827427) (lf 1564767) (lf 827427) (lf 827427)) (node (lf 17249018081) (lf 9002956938666584981512) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 107761535320076) (lf 1597573)) (node (lf 1564823) (lf 1008908582051905594) (lf 134156257230956) (lf 1564823)) (node (lf 11658900734477227950108) (lf 927827290380304412) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1876069) (lf 860280996711710732) (lf 1876069) (lf 1876069))) (node (node (lf 7379454313395251101828) (lf 3506497) (lf 11006246948) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 963849490866044944) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 9150593959243499175976) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484331) (lf 1099000915631702052) (lf 16980484331) (lf 16980484331))) (node (node (lf 114908697059469) (lf 3424633) (lf 1098971775351783466) (lf 114908697059469)) (node (lf 35737416572945) (lf 1134986279256588304) (lf 35737416572945) (lf 35737416572945)) (node (lf 133605361344659) (lf 14227767348) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135041812513980628) (lf 14966784056) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330428896601853558792) (lf 107212853215260) (lf 111062620389426) (lf 10330428896601853558792)) (node (lf 9076653869361651925158) (lf 100059853537304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294557) (lf 1117009263874179136) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719037) (lf 7231790284410349322248) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 801722100888240148) (lf 1409392645)) (node (lf 10805813393) (lf 138549404860480) (lf 10805813393) (lf 10805813393)) (node (lf 96716463925156082222497824) (lf 9298113862040845713436) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15369543845) (lf 1099000914021089292) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3195211) (lf 9002857874867945439268) (lf 11476787339)) (node (lf 101716168319113) (lf 6420223621556246741008) (lf 101716168319113) (lf 101716168319113)) (node (lf 981897982089117834) (lf 9150422825756193669166) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960209) (lf 945860936517435434) (lf 16040960209) (lf 16040960209))) (node (node (lf 10134659219) (lf 89619861536784) (lf 134151828045866) (lf 10134659219)) (node (lf 133602945163411) (lf 7896161305839299887120) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 102266795671606) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 891820491177246788) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 92369916002344) (lf 9002893914660080746552) (lf 8043618171440365453450)) (node (lf 35737953542169) (lf 954873077803057176) (lf 35737953542169) (lf 35737953542169)) (node (lf 1135030266232520916) (lf 8265096218100487585864) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 974959) (lf 801715503818473480) (lf 974959) (lf 974959)))) (node (node (node (lf 7231862348606289805445) (lf 3309867) (lf 7674674278363839266836) (lf 7231862348606289805445)) (node (lf 10773348921001831055364) (lf 14631329882) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 11953868501719538221060) (lf 1008898681950601256) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892553) (lf 1004411578487455764) (lf 1892553) (lf 1892553))) (node (node (lf 86321394720901) (lf 3424599) (lf 909818389160394790) (lf 86321394720901)) (node (lf 15771984011) (lf 7822203192758487072784) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092566125265038) (lf 8265096203806836424750) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 108864469516336) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004465157) (lf 963859940119330832) (lf 1098979471933243440) (lf 29139004465157)) (node (lf 64324987412501) (lf 85765396856856) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653250196) (lf 8265105215404137693238) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615707) (lf 13557555274) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230797) (lf 1008913530592428078) (lf 108864268189756) (lf 121506572230797)) (node (lf 1531963) (lf 92369446043676) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600452128) (lf 119861129461846) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9445859000902036996286) (lf 8707691939896383438856) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 9003001981259928535060) (lf 7305658333200028598407)) (node (lf 88859811120685952419553314) (lf 1008923977362178134) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217821732469624815622) (lf 7822320299542938452008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 860288694903832612) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706439) (lf 3162467) (lf 7305757421183091310630) (lf 13892706439)) (node (lf 1062952877562298508) (lf 7896026197850478526480) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 15101206673) (lf 1008908577555300404) (lf 15101206673) (lf 15101206673)) (node (lf 68727329300533) (lf 891817741525762098) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1677910035) (lf 13086752792) (lf 13959299120) (lf 1677910035)) (node (lf 31339772796967) (lf 900815587817930776) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 927851479636181056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 16376127604) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117414157133615890572) (lf 138549404860468) (lf 115462009143366) (lf 8117414157133615890572)) (node (lf 7010609527555859234970) (lf 900805692213329948) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 860277697908342792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 6051198665889813790732) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 3326229) (lf 120955675049996) (lf 1597575)) (node (lf 8191210140627507527822) (lf 524323) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139100906021021) (lf 1116978477548437532) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564549) (lf 860288693293219852) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3195205) (lf 6936777502612443775012) (lf 1138699)) (node (lf 31339370061861) (lf 1134986279256260624) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027399365) (lf 900815587817979950) (lf 14027399365) (lf 14027399365)) (node (lf 2072813) (lf 1004406082137194534) (lf 2072813) (lf 2072813))) (node (node (lf 114909770817677) (lf 3187075) (lf 7453313361573549899818) (lf 114909770817677)) (node (lf 1369129474381381648) (lf 8265042144118633463824) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8929206032956583854226) (lf 16643981364) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 1099000916973879352) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 954870333855924252) (lf 120958225186866) (lf 6107144219)) (node (lf 1515577) (lf 1116992771199516696) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 1135024762163740736) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 8707529810309797806088) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 9932505108) (lf 4630683653)) (node (lf 1335331) (lf 963880282359513160) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 7379481348182792060968) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 860280997248581652) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624500363) (lf 3359055) (lf 111061680865316) (lf 13624500363)) (node (lf 828755251310133384) (lf 7379454313390888255504) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 954858784151830574) (lf 1695823) (lf 1695823)) (node (lf 17248919761) (lf 990896932791222314) (lf 17248919761) (lf 17248919761))) (node (node (lf 12013723795) (lf 756694357259911184) (lf 891810587452260400) (lf 12013723795)) (node (lf 1089971177395601554) (lf 8043744265628499492880) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319301) (lf 1008906378532094006) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710259515448) (lf 1004418178778546244) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 33537050976269) (lf 927833893154439208) (lf 9002902921859335503928) (lf 33537050976269)) (node (lf 35737953443865) (lf 14362001432) (lf 35737953443865) (lf 35737953443865)) (node (lf 1135028616763703452) (lf 9150593976835685220424) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105583) (lf 936823494652854280) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617368583) (lf 3506479) (lf 103364025614356) (lf 2617368583)) (node (lf 15369314469) (lf 16643981379) (lf 15369314469) (lf 15369314469)) (node (lf 117111478853765) (lf 100066832859176) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876137) (lf 12819005460) (lf 1876137) (lf 1876137))) (node (node (lf 702640716170477700) (lf 3391835) (lf 1062940778772693030) (lf 702640716170477700)) (node (lf 15906201765) (lf 79169132593168) (lf 15906201765) (lf 15906201765)) (node (lf 44535523123217) (lf 9298167915131978907694) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 1564720) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840614172431630340) (lf 1008913528579162128) (lf 936852081955274800) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 1008892084880637976) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248573974) (lf 1008908577555349562) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 14966980688) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682645) (lf 102265520603188) (lf 120958896275516) (lf 121506840682645)) (node (lf 94902964506261946789871642) (lf 6862972507520915324956) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1153045214564942032) (lf 136354072559706) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658067521) (lf 8117414143935113560072) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 22541666230281) (lf 3522871) (lf 6936723459416915230756) (lf 22541666230281)) (node (lf 127005338443943) (lf 1117015863829921888) (lf 127005338443943) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 113260972589096) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943819) (lf 882810541331480612) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854093) (lf 3195245) (lf 9002857875967457067046) (lf 26939175854093)) (node (lf 91276186993368266130636814) (lf 102264245534736) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 63227757764691) (lf 113254932676660) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434676543674628493180980) (lf 1004418177570586674) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5838921751) (lf 117658683621400) (lf 15838576688) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 1116988373152940056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 1135017065582231616) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366077) (lf 5460866824533992112136) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 188431) (lf 12214255651) (lf 114362765934666) (lf 188431)) (node (lf 9224227823600260169882) (lf 1008892084880834588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 1004403881100640264) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 801717702841729036) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155655) (lf 3178765) (lf 97865930522636) (lf 155655)) (node (lf 1564833) (lf 1008913531129298998) (lf 120960238452816) (lf 1564833)) (node (lf 33539064504349) (lf 837755296893321244) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 12818907144) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605864921497911300) (lf 3522875) (lf 6936741473815424745508) (lf 79791760605864921497911300)) (node (lf 8486322024707362447522) (lf 79168327057424) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453701) (lf 136350717116456) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 1004418176631062564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398537) (lf 3482023) (lf 828755793683021866) (lf 44533509398537)) (node (lf 855780147877691534) (lf 9664200720) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953392339) (lf 138546787123252) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 1099000916571226162) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429905047) (lf 783715955829489692) (lf 101167015591986) (lf 14429905047)) (node (lf 135802102669491) (lf 426008) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 15033172032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 6936606350433440595976) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597587) (lf 3375389) (lf 6936714443421567451156) (lf 1597587)) (node (lf 6509830173) (lf 117658683621440) (lf 6509830173) (lf 6509830173)) (node (lf 516155) (lf 113260167282716) (lf 516155) (lf 516155)) (node (lf 1876165) (lf 891817738975625228) (lf 1876165) (lf 1876165))) (node (node (lf 5033287691) (lf 3162439) (lf 6936804524210208047140) (lf 5033287691)) (node (lf 10920724719606218145800) (lf 7379400270195359711248) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 58829979639883) (lf 1135002771930906670) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958119) (lf 1099000915765919782) (lf 1958119) (lf 1958119))) (node (node (lf 936836693155233932) (lf 3506557) (lf 7305757423382114566186) (lf 936836693155233932)) (node (lf 63225878470707) (lf 119856431841296) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995624981) (lf 1135023662652096564) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 945860937725395004) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361547) (lf 1134996726765027356) (lf 103366441533496) (lf 10537361547)) (node (lf 35737953558569) (lf 113254932676632) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766869) (lf 113263120072776) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513899808129212) (lf 8117306057544056471560) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 6936777493816350752788) (lf 13221568645)) (node (lf 1351843) (lf 1135017068199903304) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 92363272126504) (lf 1614019) (lf 1614019)) (node (lf 1892519) (lf 1004400583371014164) (lf 1892519) (lf 1892519))) (node (node (lf 9887580933094851559428) (lf 3244369) (lf 129753378816036) (lf 9887580933094851559428)) (node (lf 10994736874783047434250) (lf 9150341744470226436112) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858300615) (lf 113261375242286) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255348851) (lf 122607492284464) (lf 8255348851) (lf 8255348851))) (node (node (lf 7748434236364146507923) (lf 837759150552727568) (lf 882806686598234160) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 9150566924451595370512) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206549) (lf 8265042165009354391606) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130805) (lf 1099000917779185732) (lf 16712130805) (lf 16712130805))) (node (node (lf 85837127537679366701088780) (lf 1008913530189774888) (lf 9002947957855609290808) (lf 85837127537679366701088780)) (node (lf 136901614297257) (lf 1008919572671741976) (lf 136901614297257) (lf 136901614297257)) (node (lf 778327) (lf 136353267253326) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 6789203534629336137736) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 111060607123476) (lf 11208302727)) (node (lf 30239321546759) (lf 1008919579315667022) (lf 30239321546759) (lf 30239321546759)) (node (lf 1026937276495052932) (lf 900812289283194920) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2039977) (lf 1099000914557960212) (lf 2039977) (lf 2039977))) (node (node (lf 9731956875) (lf 3375457) (lf 7231952430489609371686) (lf 9731956875)) (node (lf 15906349221) (lf 963849490866274320) (lf 15906349221) (lf 15906349221)) (node (lf 14027448521) (lf 963870381587218484) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 860288695843356722) (lf 2007157) (lf 2007157))) (node (node (lf 85771907383428) (lf 89620666875928) (lf 1098986069003108400) (lf 85771907383428)) (node (lf 64325524299797) (lf 11274616856) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951382) (lf 116560715481146) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315739) (lf 1062972121699680338) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730837) (lf 113262784528436) (lf 114362363281476) (lf 121508719730837)) (node (lf 103916399648939) (lf 7822203199355556839452) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 8265123247394833252438) (lf 843877) (lf 843877)) (node (lf 2105597) (lf 111059801817096) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 101164465455116) (lf 1138821)) (node (lf 1564827) (lf 102265520652346) (lf 129756465823826) (lf 1564827)) (node (lf 68723839311925) (lf 9297996768450533867548) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 1004384090159480844) (lf 1990851) (lf 1990851))) (node (node (lf 110512261177481) (lf 3375425) (lf 846766893926055972) (lf 110512261177481)) (node (lf 1384489) (lf 9663873040) (lf 1384489) (lf 1384489)) (node (lf 1477224663142154248) (lf 9150539916047970631720) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 200119438647402) (lf 1062954526426628132) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 82209907429036952849072140) (lf 3342709) (lf 11408900138) (lf 82209907429036952849072140)) (node (lf 35737416622121) (lf 981863889644290064) (lf 35737416622121) (lf 35737416622121)) (node (lf 133604958691475) (lf 1008916274136809524) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135043461982863588) (lf 945860937456959544) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84626873552489231146975240) (lf 819744752848519196) (lf 107764085456946) (lf 84626873552489231146975240)) (node (lf 135801968418983) (lf 119852807651352) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817045) (lf 1117005965339246656) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067180253) (lf 6051198663690790535176) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 9002749779680795328532) (lf 1409359877)) (node (lf 4362346513) (lf 123158389325888) (lf 4362346513) (lf 4362346513)) (node (lf 1564855) (lf 123155772080156) (lf 1564855) (lf 1564855)) (node (lf 15906676901) (lf 14966423564) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403029131) (lf 3424585) (lf 101166076067876) (lf 10403029131)) (node (lf 101716168335497) (lf 8264843985735028801552) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328519691862294538) (lf 9150404811357684154414) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 860290894329774122) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 3473791) (lf 108863060230186) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 7822347307946563190800) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045637) (lf 1135026961187029044) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 1062954528037240892) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111123) (lf 819747502097350696) (lf 7748515317645549535288) (lf 14698111123)) (node (lf 66524279136297) (lf 136347495432216) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890928797) (lf 136352864600136) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056887) (lf 91268592222216) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 9002812830075578630164) (lf 11074183301)) (node (lf 1351717) (lf 14228676692) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 954855485616848936) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 882810540257738772) (lf 16577781927) (lf 16577781927))) (node (node (lf 1206980094371930116) (lf 3342675) (lf 828753594659766310) (lf 1206980094371930116)) (node (lf 15772016811) (lf 783705504295010320) (lf 15772016811) (lf 15772016811)) (node (lf 114912858267791) (lf 138550143057966) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255332403) (lf 122608163455024) (lf 8255332403) (lf 8255332403))) (node (node (lf 29139004497941) (lf 13087408144) (lf 945857082320945200) (lf 29139004497941)) (node (lf 64325524299827) (lf 9298275985030361579536) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269653364884) (lf 136351656640566) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249018041) (lf 1098987173548294214) (lf 17249018041) (lf 17249018041))) (node (node (lf 86322065875085) (lf 107214061076526) (lf 129754720993336) (lf 86322065875085)) (node (lf 136351858475176) (lf 1135030259721961496) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827031) (lf 123159530176596) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 7305739390291907379208) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208417415) (lf 3391797) (lf 120956211920916) (lf 11208417415)) (node (lf 56628003266567) (lf 1008922875703066708) (lf 56628003266567) (lf 56628003266567)) (node (lf 47833655336967) (lf 1134999473396121640) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315742795) (lf 105014366699556) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745222795) (lf 3490145) (lf 8707691956389057855526) (lf 11745222795)) (node (lf 129754989936804) (lf 819734301314039824) (lf 129754989936804) (lf 129754989936804)) (node (lf 15101206729) (lf 900822184887795764) (lf 15101206729) (lf 15101206729)) (node (lf 68727597867093) (lf 1004406082942500914) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954848892909928580) (lf 13086654488) (lf 1062960569982206000) (lf 954848892909928580)) (node (lf 93091568025198314593337364) (lf 95661001654296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 9298113878533520130106) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 14967079004) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615939732) (lf 119859854393396) (lf 134153572876356) (lf 8117414157133615939732)) (node (lf 102816351084699) (lf 819740897712701468) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 860264503768612872) (lf 876647) (lf 876647)) (node (lf 2105569) (lf 120955406614536) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 108861046964236) (lf 1138823)) (node (lf 1826967) (lf 1135009371618508858) (lf 1826967) (lf 1826967)) (node (lf 11658900736126696718364) (lf 954848888547180572) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7852630117) (lf 105012756086796) (lf 7852630117) (lf 7852630117))) (node (node (lf 900812293645844612) (lf 3522881) (lf 990882084149395492) (lf 900812293645844612)) (node (lf 31339370061863) (lf 981863889643962384) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027399367) (lf 819750793317351470) (lf 14027399367) (lf 14027399367)) (node (lf 1941739) (lf 1004396186532397094) (lf 1941739) (lf 1941739))) (node (node (lf 114908697059465) (lf 3449251) (lf 6789203553321033809962) (lf 114908697059465)) (node (lf 11215908654132681310224) (lf 109960827043856) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8929206034056162730178) (lf 14362001460) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982748884) (lf 1062954527768805432) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10330428900450345598984) (lf 10940022812) (lf 114361155321906) (lf 10330428900450345598984)) (node (lf 9076653869361651925142) (lf 900819985864507416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 1135023662652096576) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224522429) (lf 7453151213295266594824) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 828743699055116308) (lf 2483134469)) (node (lf 15100813469) (lf 138551552344128) (lf 15100813469) (lf 15100813469)) (node (lf 96718788228421268288241696) (lf 783718697629237288) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 860277698713649172) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3244363) (lf 107763145932836) (lf 13624270987)) (node (lf 12416524453) (lf 756683905725431824) (lf 12416524453) (lf 12416524453)) (node (lf 1053955576127045770) (lf 9297996778346138517550) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1958097) (lf 1004418177033715754) (lf 1958097) (lf 1958097))) (node (node (lf 10403094675) (lf 107212047581200) (lf 828760191729549360) (lf 10403094675)) (node (lf 133603213598867) (lf 8043735258429244735504) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330785989) (lf 900819985864589366) (lf 121510330785989) (lf 121510330785989)) (node (lf 9150697582724241866934) (lf 909834889686761540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 900812295390167080) (lf 7674737348549831868472) (lf 1286173)) (node (lf 66524816023605) (lf 1008916274136809496) (lf 66524816023605) (lf 66524816023605)) (node (lf 1008927827197329564) (lf 9150539933640156676168) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 115457138689183988937637950) (lf 828737101985349640) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1105927) (lf 3326251) (lf 7748461254658811691028) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 15033720928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 1134999473396023336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892521) (lf 1004413777510744084) (lf 1892521) (lf 1892521))) (node (node (lf 9731940485) (lf 3473751) (lf 936839987327270950) (lf 9731940485)) (node (lf 8633913991695749628042) (lf 9150368766067990708240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 8265105211006091182126) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 122609103093808) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801187861) (lf 963877532305375248) (lf 882808885621522480) (lf 46732801187861)) (node (lf 33538930286629) (lf 85766202163224) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426780905495) (lf 900822184887844922) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615675) (lf 14966931530) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730843) (lf 1116999921649516590) (lf 111063291478076) (lf 121508719730843)) (node (lf 33539064487979) (lf 7822176177757792567324) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 123159664394326) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 7305757404690416893960) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122313) (lf 3408183) (lf 747687701318516772) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 1117010368419266646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113812943986823) (lf 8265042157312772997160) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846266603) (lf 1004403882979688484) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892968591) (lf 3309923) (lf 7674692302657953431590) (lf 13892968591)) (node (lf 129754989887628) (lf 9150404794865009737744) (lf 129754989887628) (lf 129754989887628)) (node (lf 1008921229322158224) (lf 1135009369000722484) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 68727329169461) (lf 1004411580500721714) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1677910023) (lf 109962102112280) (lf 14093533232) (lf 1677910023)) (node (lf 30239992635415) (lf 11677319192) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 954873077803057216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727731888189) (lf 16376389748) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 270359) (lf 138546787147828) (lf 120959567364166) (lf 270359)) (node (lf 9224227824150620029098) (lf 10469408796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 105012487651336) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 90169349013516) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 6125057704176870785044) (lf 1204363)) (node (lf 1318945) (lf 1335360) (lf 1318945) (lf 1318945)) (node (lf 16980091037) (lf 1134992876326354972) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 1004403881369075724) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3227973) (lf 7305712384087305895972) (lf 1006739467)) (node (lf 26940786647049) (lf 702640710196887568) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 11677368366) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 1004413778718703654) (lf 1957999) (lf 1957999))) (node (node (lf 114909770817673) (lf 3219847) (lf 7674674290458467172394) (lf 114909770817673)) (node (lf 1466419) (lf 9150485859658302554128) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 16912449588) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 882810542942093372) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644179) (lf 981874339434151964) (lf 134152364916786) (lf 3959644179)) (node (lf 35737953558581) (lf 102258876825624) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718556701) (lf 1135026961187029056) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104127525053) (lf 9002677715489687502856) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 990873288056373268) (lf 4630814725)) (node (lf 303139) (lf 1008916278633300040) (lf 303139) (lf 303139)) (node (lf 565315) (lf 95668786282536) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1004396185324437524) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3440975) (lf 114360215797796) (lf 1155085)) (node (lf 1400875) (lf 92368640737296) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 1116988373153087534) (lf 44535523139655) (lf 44535523139655)) (node (lf 2105553) (lf 1062954526829281322) (lf 2105553) (lf 2105553))) (node (node (lf 14161207443) (lf 878294295977984016) (lf 936846584397054000) (lf 14161207443)) (node (lf 1089973376418857106) (lf 8265105194513416765456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 117112149942421) (lf 1116992771199598646) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515448) (lf 13154902084) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129237020685) (lf 927848736896958504) (lf 111063023042616) (lf 51129237020685)) (node (lf 66524816023593) (lf 14630469656) (lf 66524816023593) (lf 66524816023593)) (node (lf 1135030266232471708) (lf 9298167929425630068808) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105567) (lf 9127198728) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2617434119) (lf 3211569) (lf 9002857866071852417044) (lf 2617434119)) (node (lf 1026913085091496068) (lf 16644595832) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1026937276696404162) (lf 9150404808059149271080) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16711983305) (lf 14966489108) (lf 16711983305) (lf 16711983305))) (node (node (lf 1171471) (lf 3440987) (lf 1098969576328527910) (lf 1171471)) (node (lf 12684976269) (lf 900799095143563280) (lf 12684976269) (lf 12684976269)) (node (lf 53331750412305) (lf 9298276001523035996206) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 1826864) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840616371454885892) (lf 1116982327450206224) (lf 12616958000) (lf 83418980840616371454885892)) (node (lf 64325255864357) (lf 92362466721816) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 1116994970222854202) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 14094426194) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914654638221) (lf 10939269172) (lf 129754989428796) (lf 103914654638221)) (node (lf 94905178124558541550665770) (lf 783712101364776988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1013431976714698912) (lf 138553095848026) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658034785) (lf 7748515291257270468616) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 40133852274697) (lf 3277113) (lf 7674593222366639472676) (lf 40133852274697)) (node (lf 100616656707719) (lf 1135030262339436640) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 116559507521576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 891817740586237988) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854089) (lf 3244397) (lf 107763280150566) (lf 26939175854089)) (node (lf 91277957943850287122169870) (lf 7896044212248988041232) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 63228026216531) (lf 116553870213172) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 12819251250) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 123156241842200) (lf 16375513136) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 1135002771930857496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 13825065024) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 6051162634893771505672) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86441664369572614215221262) (lf 12215148598) (lf 115462277578826) (lf 86441664369572614215221262)) (node (lf 1548349) (lf 1134992876326256668) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 1004406080123928584) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 828739301008605196) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p36097 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x239440253158492191c143531381c20c021fdc42d07f54c46216876507f54c3e3ec86f10f094c3611a80d9024d0c36218830c8587090c05082c28d5f0c24356c6af0d5a184a22ac43f08a9341612180a10591179627787ef0bc933a66748fb702063ffa674c105020e3e125c0d22f17022e4c67183c119d12e4e1d483b11a092e069178b9317020eac5c1530b809e059a984c03926054c1e12180ab05914c1638886d70a994c0e30c845a909f1864338843f0486028401c82c9109e116a451c8e51145097e31a805304bd4c06319870ea4d704c401d83690a5a49d4935815c9037239440d52ff87861bea97ec62b0f361c3a97dc43f037e49f495e92f9914a2076446881ca46b194491a52f782ae072297ac7dd086d1eae06c80d30f5601ac01452f3887e186422b52f18c2e1df434852ef919a20e2976c12b10294bae3af87e50fa91d3e3a4874f0fa9219e05582c68257247443341258256081409252e9848e013c12f52e7828a147a1bfc42906fd2276401889ca597109496552e58066115a971c44900da03dc24152e1805248ec19a8396a5bf02cc25a4859925a2162818d021052a40c296ec5c30bb2071c96dc8e925b32494414475f8ec21d7c3094fbda126435c14a8fbc8513092414452d7816612da91ac24924694b5634084b7096600843b38612a5a71d8c2d587a689a7174407b84d2a5a302cc25c52cf8b8608cc96585d9259b2254477c8f111dd4b2e119843aa5931d740d183e0a58f10b43b692c58d4a1f52961c5cb0b5e1782960c05108c54afe12f8053009e15520fac7070f4907ce0f9820103e94a7e2fa929f0d214af61aa8535025e057a95dc3bd075a34e223ac63f00c211d295cc295256f095495ac087251320ec401c91f100523fe08d84a101291fce35586c08c2b18543148627215e46c411f803f0fe64ad412c47ff86ca09623fcc04902cd1fce42087ff11461fe43f991a68ff321043ff88a3107a1fe447f8627236210fc31490af007e18948e88623239e18543be845b0d224a2494cc66f237d1fce31391b10c52189431191cf0fe6403c21f90af007e474430a927d08b64164290804903c64a640b752b58c4e46c431486250c46473c3f9900f215e47441b4836506a641648d39187256704e402492b183c6059a957c7650fa94ab63f387a0a5574a3c41e52a991a224b440f52898a6a14bc2949059239a472409d9288a54f1dec3485267a4ce227a952c8a711354a262fe85fb0a4214a494452a38d1a4a862fa929f91f6247447a529d8ef614cc37e529b847e00dc12c5299887e49f422d90590a5204ec8e452978ce21a3294ac11b23854a4e22b86912523227c947c91111fd4a3689082fb22a14a161b288b38efa1bf2427d285109d1fce857803723a208fc30a85ff0bf610fc459928d24ea09648c3905906ca04e419f91a707aa0f9c89080a10ce20b2442787f3113623ec22d86f70d2122ce21f86150bfa17ec41c88410fe61ffc45988a308b649f4290852f0a5241648e691c9027614742b68579237e028c33784aea51b091430a86290c4a42bc8e8835304b14a2e39a8187072d4a268e485790a394a1e4599285923a226a941cfd302024542940c66f0d1949fe00b800f012549f630e803d0a6a116a93dc6b90d661f5293cc6e10ede0cfa93bc52d0262057a93ac61f06d20962939c735030e159a938c22703fe175c418892d11cd49be22286c902621412936c15f24d720fc40cc905103149a641e92678ff223fc34652659166247440352638e8e1d2c3ea5261809a118a92fc17b0e3a065c92ec74324b720944788918a4b31aa436052578d560c320b8c42902f21c7c1c0874310ea24b4489416b8ec6161a04dc171002205aa04cc09b001a026292ac5cb0bc9493e225924e8d27191c158838900de0a2a347c6930bd21a3a929c13702cd49463378690a49f1a1405e84b6826f04dc09a821c89a71ac4269430b88620c2a90fc5d10d62135a3d5c1cf03b2034c10e8135243d1ea63d487b90f55487e12480dd0052073c0ec921ea45b093491648ad8ba2134a425c84b11ca22b2924d249109d493648e88b2914f1fcc453524b848e097a921c4472485233648e884e8feb1fd445a40038006000433882c68ff71fec46648a98c4e49123fac7f51151211e423891f10d1492648e88faa48f247c4235245888e127423152438c621524233430788620c1a920c4470922118a45cc7ff117121ae423891f10a1211648e884490a721ac4888852a47f23b4408c9071021035611a80d503d948f60c08185005148ee0c1817f005148e60708313022148de31186c0a46b01cc1454921910224b44904439884a10e2918c13906791c5e045808d00511c4638b85fb0e2148be917923124670eec1d28b94a46348bc69f83a3175d48be1db839f076a2e72916c1390db20cf2911c1a9034e488a915c249003a18141465229840a08340f8518987060f3212ac23f04a946168c49185245242d41a2918ca31346241ad834306ae4292914c34906be4272913d08f06a644e2912c56f14a946168c49184a44704e4014860f067d46268c4834f06ca426a8c4d0b1069646228c2d0a7230a0d4c8d54983876a0edc4c1522180d6487e037821ca43b0134233521b809205ba7fad219243600b40188ff4a43748647c780371ef94866017803500763dfa90bc233086d) (ReplayFast.packedGroup 6 0x1eae02487aaa53b10bc97052718b8649c2949c43f25254a16124935e8d5f10c43575275844e4b72935c031257148e612392be8baf1f7c2eb52238c2e4a7290bc61f25092e4e30b92a696db10949674171876205c25b0c24d244524c62e5934a925f171499f492d8ec24b12495c42b262524961d18b9292472d845b6491f884a4bd248ec23f24d5245e21f9302922310fc972490b807a4bea433c67310cd241e01d927491ff112c96a48f1807a4af2472c04111fd07d63f281f4865309141944251847e094221dc42508750bfe21582fe858b090c16242c984860b22163c243058d238611792388bb3170c2ec438188520e0213cc24104f109d6120827484ef090413b4273848209ca180c42b06010bf621582fc895b110c256437d88520df21bdc42906f50f7e21383de84af08fc12b4253847e094a12cc23f04b10cbe122832e865709141954899884a485a21bc425086d10d6212843488af10fc22b4453887e114a22dc43f08b5140e222850288e7110423945738b8a15ca2bbc5c50aed13062e484c09067226441948979132225a443c899110d21f644c887c83ff23c40ff482d91e220b2461c8f11185223647888e0902723c4409482591e22092005c88d0015222e446888a90cb22344324843911a210a407c88d101d1ff647287fc901b239440648c1920e2302458c9071161216e483885a90e3245c43848d5922e2352457c917115d2416492892291bb249446e4883924a220a437c92510dd23d649688f4900324b440048db925a236a468c92d11a122f649688bc910324b44404875925a21d247cc90512152226482888890ff241443f48c79222231a45bc911116d218648888609013244440448c5923e231242fc91f10bd17d648e85f48fe324743f848c9923a23223dbc92f0f6d23de49887b691eb24ac3db45f591ea17d241bc8f90be920d647b85f483ff20d40ff4833906e07fa418c83303fd200641881fe8017200400547fd8ffa002a3fbc7f700151fc63f8800a9053089c2e185d911d22494414819b0392248c3ab878511ce24b4440835507c11ffe11f86170ffd4dce028854508cd0f9621383e487bb109c1ee43e1884e0f821f1c42707c515d62e285748ab3171c2ac455b8b8e156a2aec5c70ab913162e484c48987172426144af888612ba282c4450a094dc62e185d68bab170c2ea5355888e4d529a6c23326994cf6216933ca677111c99d416b8b9a05aa2f2c5cb0bc94c961249324a43b111c90e4b9d888e2e72636c24b18d94c6e216931aa657113499552cb8fc64b2a983c673260d4b7e22592dea5cf1b8c97352d188964b4293ec43f24f94a6e30d929aa58708dc9615279849a49e2964c42725914b5e22592d688eb110423a52c1888e4b02930c44724c1495e2189256861310c418444d78ba2135a9b7c44b24391196223846488c7111c23145838b9a160a230c44708c1119e223846688bf111c22f44bb889612ea25ac44b096912ce22584b2a463093491844d18ba2134226ac5d109a90e562178394873310bc1cc439b885e0e6a28bc44d0a2d0ff621683fc87ef10b41fb43f5885a0fd2145c24905150a1e1248286851b09241464339849a0ce219ec24d0679147e226851e8a33113428c4481889212022b5c5cf0ad515a62e785688acf173c2b34393885e0e4a1cbc42f072d0d0612683408677093419d433f849a0cfa16bc24b05ad120e224848288ff112423f447b889211ea23ec44908f912de22584b68973112c25c451d889a14722b1c5cf0ac515962e785648bc3172c2f0458b8b9a162a2c3c5cd0b0d16162e685848b1317342c445df8b96177a2eec5cb0bb9178e2e585e2a6a711249a95323889a4c8a9b6c63325d1097e123825ea4e7173c939528b885e4a2a9b5c04d11511a4e1248692a487014492153698c4a1c3a976c12f065a4bb40af536782524d960358288a6c7064c9b0c8eb1047245c411535f8c8e0a2a9aec58d0a95213648b884c91b323c446c4879922e21e29adc6fb08b2228c4865359825e317a9abc81b12194d563168466a6a701cc3288482a6a303cc077802888b310fc22c534f8c0a0074144534d8b861f8c2eb534b8b5a17829a4d3490a5a14a48305349a0da14d48f44b97a6922e5c5b283a918b52e5e1de8b96a6932e8c69b83ad18cd146e226851aa68f10c40759256a68b039c10e53438c4619aa9a0c22711e60724417c899105d4cb6119932ca67f068c3ae84fb0ae94cf63b283f68bb7170c2ed533b808e119299cc6470cd54cde7ed8f8b037a3e6a62cc6a70d4a184a5cac8eb122b245c48a4b638b86089c2cd85d696c32e5462c8b6307562d8262cc3c1076231625cac3c3075e0efc5ca53358f761f0c3d04c5f887e00f40ae92f908b1146e371851a96db317c5b65333834e034c0f553318fce1a743d151799cce3dac2958f46a2cf459c821852b22f1146e0a2851aa65f1f9c96293210c254cb62e187e30bae4b3421c4c6d88961a1430943f9885a0fe242bc88d10ad317e63683bd0752317a636cc6d075a34fa5cec05308cd2db65ce8b6d074e2eba995c13b0a394ca600a801d01214c9e8618523216d4c96033828aa64717342e78516a643193c32587d4865b0914196531f8a563f8298ec44d0276146a98dc76507f14c666c48c31080635aa962c7e725894c5e226851a972f2e5c1d38ba2900b)) (q (ReplayFast.packedGroup 6 0x20f2a76c6250e2553ae0f2921aa9d31b5c3cc8714a9cf07ac0de94e597e62fc42028bfea9c71e7c21054e18e720f32a6fc6450901537636881330a05536e3e087cf0ea1536612c86fb29af23e441f54d5885a10bc19d83390bf6004492554d3808e534624f8462a99f1b5c99554cda99a0e9c1d68b82a99b2d7c1d48c46a9970114319924aa82f13aca0b530389da4c0aa64c40f123d531e213875711e95316a628cf9080a33baa62c409081e355aa61c875111d53065fa8d11081633baa5fd3d904a952ee301847f297552f61258249061152ee289856aa7ff1b849ff4d3d9a7a34dc2708aee8f0f1d5c3c3544180524d44a2054b980760942a5bc63124c152d6185830d059e09f430944f5847213d4a0b540381ca500aa59c71d02f615729bec5910eaa1f6c11393f308264df2a58c1b30ede161aa57c7e50e0e1d42a2bc7db28ad52b63f68750a95708b403f84e1282152a607380e90051529e2d794a58fda4e3a9d2d3a50875528e0cd875707c14c4620d9310a9431ccc1cd48ed8fc6527a408c22311ce23b4400881103720432a4fc23109c2176aa4ec59d0395526e0bd871d0ab552664218836a79716749e5534b8336102c9a553cb88164f2aa4bc5911bb94d2e9a593f090fb176c1c0887d11e5525691e8568a73b089c0ce8593273a4dc20a1c3b102850e061d881790e3e0e02a49c1870ad552463aa937ea91f08b40cb548b8e3a1cfa0a1c179291504fe0a1813f043952365e2859d16b5522e3ef93df845a4f7aa44c22b2911177e11b85af0bbd522620787dd076a10daa43c5a50bc511de07a86a908ed52160d483faa9071ee43b4876d246e184aa40c07f282551fe58984df1b1d51f635880f709a9513e0be944ea8f7516c8c253a184664e82a3cc669163d51de59584e11b5d4c6e0d4931aa88b1b6438952f7833a165497b534ba88a072a141c0f305060c32415c5070acd063e2e1817b2696176a07fc19b084e088c07f81c501fa04044188823031d03fe41588271046200407f818ea8eb016413c547384260e6aa38c07f032d51be0fc83e2a8db0724a35c1f9031d51a60a782210391519e3aa8786a8cb51140e4546386a63f12a30cde10b3a30c293cc33f24f21b8c2c3545f8086024aa2ec8c111d9516e09c8338a8b3061c2b45457a6e24df69be8784a8ab038c0708cd2a6ff1f6c9bf5453a6a20c32a28c44d08961612a27c72306fd513600c8166a0eb1bdc0ab9074a7574eac45f544ba53a184aa24c1af0439511e41781caa88b20b444253cb83361d5c9e581caa887208c41848298b3a20a2a20c2cd061550fe213888110020f840b9831f072d50f613d8309060e1f2c1098398a877141c939543984c60e84867538781ee4e1aa1bc0c9286b203c45254338ffa2152a18c6ab06160b8c3f9542f846e177aa16c04d26a950062169400a8574df49b85429841a04a2a07c69d0d812d8e1138151281e2d8a9ccc2332731509e09c816ca84b06cc1fc54238bf21824389447788ee1352a10c8dd11d1507e21c81cb283b20b444a541ba7b21162a0cc2b905ed505e3f79254a82b1f9c34e87f2a7471fa49d153ef83364fba0d3c077032d06960d281a700514fbe20593eea82705e40cb54118bb6503e9b08198a81b203c481540b85ae0bd2a04c0f724ad501e156936ca80b1cb43ea54038d461302a00c76907f24ffe36e87d485ff1a8c17f53fd807203329fdc68305ad4fe63f8883904b14fde16593cd041a4c429fac4110fba10e2350c22327e6102c35053f38b3a1f6c2ec53f183364fbe3ab83e2a7db08cc3f185daa7d71f749f4c4390f0e4f9e4828890a7cb22342ba48b1916223b29f1c27b0732084c92b53ab91aa15720fdc0df03f64eaa9f0c23100fe4f7e2ed9361032d4f760268460a7b7066c0e592d911d217529ecc84311494f5e21b9391032d4f5691d8398a7a7023c09253d181ca130a9e7c76f0b154ae634d86128e43035c06880288d431d5c0cd84270b3a1f6c11385c311ce23a444092d9120a0f8c1f081c903961e1c3c292b9014219c4365812f0d1a23ec466812b0bea0b1c19687210d4223d2087c31301c2043a19bc04901b9043e21c93a5021d06b63b481ad066e0ff29e6c2cb06154f2e3c3882f905e24a29e4c1a30eba0f8a9e3c2d705e14f16075930ca787019c14453c185120e6a9dfc4d5093604a29bfd37f0bb14ef63238288a77718b422f53b9846e49529c1c6a901da48dc9c184d4a76f020408853b58ca212029d9c19d0b2e1d542bb53b1a5364ebe9558690a75b1f2c2b453ab87c60afc18553a9a7424e9e44a88ef0bb54e964098894a74716c49c753a18fc610e29cfc04524954e7696d81caa73703ac9c453998fc610e49cbd2cd0bb14e563f8889aa72701149af44f189e208e492a5391904a22529c7c2370bc14e36235848ea71703ac16593898d560c2a9c3c6b106154e163518300a70719143355167a692459a9c0c62708bd4dfe3c3937d920a23a29bdd23f02214de644a88ef26994dde451883490af215c41b5375809e4d7e314924aa6b723d4473534b9002239a99fc06300ca0872997c7fd10694c4e0ff88f6a6071aa426a52fb802e024297ac61d26b54b960718110a5c316749b852dd80fa3efa96ac6ab06114b3e44388f2a58b0514371833ea57f24143c452bd817e049295cc7850c2e1e1a953c249265d) (q (ReplayFast.packedGroup 6 0x20fc40d88f902ba057c37d86fd0442072a48ec1610522385a2e3ce5d0b8e1ce401f950302c2552c29a836924fa2294450884311f2095c37d82910d923b622e3d5030b8e14ac29a952d1ed1171e01f9503085e171c70c891d06d2095c420881b1cb206dc93b8b811e1d3966216842f1dea0ce248ece19007e093c0b08261085a10bc48e8e5904ae210440d88a302be11640db84851dea0d0430185fb1daa3d6e02095109deb004400f80dc9cb310b4217835d2a89386677a81609c0b499c22d45c7aa9610b421785c70d860cea699c29504ad171e21783cb06d20e7401f9503085a0a3c15d82570b8e210441f8e05114623e422c86fd091a1dcc7ad86bb1eca485c9118f271ec6209e0f484208d8f3cfc01f947b2a060584a91839d0526209c72c952d1cca386429486c904ae20fc47c86c6904f0584a9182931e7e00fc1ae8257107e23e471688271a6534ee2958f5e9a67058401f829306ba095c41e88611a652476096891c9a670584149952501f6058430486d91dd63b8c76082fb0635072e1d883c10396102c69948278a6a549436186c78df61ce4aac41cb8dce540c18f842d085e0ec41e08d331a76066c2a9858d0396209c44083e129461b1c37e55239e7e51eca91952aaab754b471945c786d2095c41c88c90262029c36485c70a05552ea968f74aa5754ac72e5545a9ee3c6aa95d5032a5a00fc7ba8ded1ebe029e1b480a704ad548e0b08291051e10bc1e48ec8814f1b242968131088a058412084231072210441f88c9103623e4281850524ee057437d86fd0e3a05ec3aa8597033a08843ec874324be246402c888d03fe1fc40538576916714b436488b2aa3f0c7caa1547b885a10bca2d42c184da0b042fa4ef585220a4c7644eeb885a10c4a9f4ed5857a19aa751c609067539fe21684310cf654fa5c9c6711725394e2b784ae9c4f49a41294def9bde00cc0168e249bdf380401c8dee8feb1fd42564e1986be0da47244df98f0254526fac25727b2115a0b0cea3085e10c4a919315055a0accaad8161082e3cfc6fc803f006637d26fcc42f0862191c1468019001a4c5415982ad2a3e37e473f8e6f1bea3a4c2448e191cf210cc3348d729c3310bc9168e711bea10b410c820702ce078c090947b15c22bf41908af09bf310bc2188647051a006402b800d262a0a3c159951f0c42389c1ab83452a8a3bac77a8df91d8a12240b381e32a563862713c621085e10c498a828f04ae2104451842f08624c541598e072a3e557421784310c8e0a3400c800d1daa11626f8c1e51ed9105e20b955a923b04c46f84417885e10c498a82b3082e397448e818d1c0d37c6216842f2a060d0436c8f68923b0d745c34417885e10c498a82ad1d110586aad842f0862191c146801700ae003498a828f05660ab4a8f8417123a18740b08e7f1bea38dc2448033031a14d4aa5889d08b105860b08e07031a39720b0c61d007e0d7c12b8841100a206c0b080fb010a37c429a815d025e04c46fc95031c09058630e803f06be095c42088051036381c0448e270912037472981b70a6a058248ece7d1c023b44727861f06be00c40c682571082206c402808501f6040471280dd036e24740ac8f3b025e540c7784417aab6105c79f488b8142028c75995371e6d105e21784310c8e0a3400c801700ae003498a828f05620acc156951f2abe3b5430e95670066559422c9561114a03ec421888b082e51ec1af8256a8f739bc0808e10882f1b9c216842f01ba06dc0f1825528f639e47378e8d08661dfc20b5565806618742448e7f06be5592ab3c61d1bea0d7c01f956584ae558e42088a308b5557e30e842f0862191c1468019002e015c0069315051e0acc156951f1daa557c0f280dd01f6381caae956180665582aafc61d2abe39fc7378df51c2200cc24481012ac3116444e8086aabf18741af803f04ae210445184591c0e55762448f4a9dab14840b64e27811202142448ed50202389aaadc42f08624c541588f1290af19cc42b9306aab310bc5c05557897e369aaaac8c111ad554e0f38168aaa305eca45954fa4b6064aaa6c67925ad5336a668c42a6b314d49ac554b80b60222aa4c6090e1d551ea0d8256aa8b10b4217843106760ce4301801905193bd6216842f1de9550e216842f1e8a53dc7784f4f85ae0bba77acef529ee3d3aaa0c16f083e1c52a9fc0b105ad54f60f482eeaa7702840645539a4d20962a9bc42d086254d634280bd05ad236646c88f6aa47189ca9155339036057aa98c6730959548ea918ea2aa5f24946a75523885e10c4a97952308c554be21784310cd24c52a96c42d085e53daa95c101256d4a269448254aa53172407281feaa4f2a241d58a8aaa4b10b4217833aaa470034323828caa431ff4420551f885e10c4a8ec65100e60a32a8dc0170519546633c92d0aa2f125499d55158c3609649559250aa27189c24e92c0aa23024ca87c01701b954362bc92d0aa1701a42405509815619cc2575507885a10c433d9355001e0b5aa82c6310a864872a81c42d085e54060a286e30681011e0238462a9ff189c90e54d18c465342a7ec5790b7953ee2768128a9f30eac1d494f890db1b2c09794fb065a21b4095881b12124bfe97f815ca9f70eb41d794f982ba4d5c37d54f78db20ceaa7ac40319ed53ce05080cca9e31dcc38a4d0587ae19c468254ef9012) (ReplayFast.packedGroup 6 0x22842578001122d549668d8bf70b263462a91c62d26e5547e2e685d1017a1a1425d55118f3a16e2a7ec6d9067d53c62e585cd0ee616eaa74c5cf0b9a3e3aa6ac03f297e116aa49c39b07994d5e9ab86fc85ff039417f541f8b9e17346ea85911bb14fa61cc833a9013107c3d347f790121fda9dac1f70bb54c8e11987e30eaa164420794c925cf4f9c3c252af8f32151c3884e2b8b9e17340968131025e38ac70d86e30a3d3e8e2e785cd1f454a7e09c930aa4471b5c991521783d616da7d1c13b0a313e4e7158e1b1f1f1134973462f8c5e4e7a7c4c5cd0ba23de633c84b29ed301a423e47898fb61e227b2c43b1ec7224c79fc9150e853cc63b781b307f53cbe3ee875527d13c9e3378e058c323812367c6cf0eae0cba78dc07327693c5e27384d49e1f1f9c9574f0580c209da775c66b0d521d3a771c6471cc1394e0518e529dc3220c1f04ed99db20d4c1aa8f8e9db33e4c1b48fa29dab191423f4ecd86ca0962762c7630b053b062b78dcc9d7f0d8c0de926d04b13af633c84b69d6b18041444eaf8d0a12e204fc09f03fd3aa63b9868e9d270404747c0a301913a360d5858a9d0b49a412a4e79907a4a3c9404e6b814619bc2564e6581460332486c367116606f4486881b24ed39861c1828a9cb30e0c19e4e4b8e6a524a724c03f04b1391601b80311f113906099834b065e09d412c4e3d84ee0c6c43088489c6710bc14783c89c630a4412a4e29a48e20ea710c42d03ce388269dc40b0df9328e0b08e111d710b067448f3f0582029c6514ce192121cfa651cce11946390472283691e0933862908ca30c4200fc22d88a5108638cc7188e449947188401f852119c10b061608f3e97df187c3658257065a09d609588388397072c41c82570bd6179c196884704e9072e422812b03950b065f78e89014e38b477f82c1194614c472e4ca3858239747b6853506a2328c310803f1c52095c41c88cd1eea07a40b082410f3a3b7417d88671a7653f47aa4e2982c20a447148ee29c6f0894a0f4ca385be3ae2160c2df058238f416f8ea906a23832160c2c11c6e391478283691d8a058421882fb19450b0671b82c11c830d4c1a88e649c670d4471942c18c4200fc21f82c09c6f188401f8e371c8a558c7184e178266385a718c621007e10bc12c8255068a0a3c7188e489c6f188401f843f1c660d44160c259058220e2719c621007e10bc22d88a51086096412a835d051e3b9c718c74d079538a621681e91c431e742104e178da214125f7cbef1e550c9e3cc862b0e290b060b08241085a10bc2188ce519e6328c19382c097df2fbc7164e1582c20904216843104da09ac41b87f10cda027416b4bef9d12029c5f78f3e858b0b14708c2fb1db938363108de9807e3386ab1825897df10b45f78de91c8a0d2c67983d719c137a61b18d1497df3bfc1a58bef19c214ac29a85311c22188401f8e0d1ee2096441e928f1bd1384673f8ec11d6a3af431594e89bd319bc6f44e0d9d7254dc7aa4de99d721a443b98eeb0bf2182438a8f7499c3188401f8e3d1cfe3bac730866d0bf2182412c883d251e4bc434894f11cc92fbe1a5891d87ae10b46784909912e246a37cc16104821f243e0842f08621b9c3be87a3194e4a7c1368cea8d8f1f8421d45c78d120bba052c241014a01740054553885a10bc6708ce308062fba0e5c2750be20cb2053c0a70b8e072c70895031cfa10b421784310672516c19d801f1c6e182436c82d71d2639ac2a986f9084207a417586c71d1a1dec74746f99d2639f471b87730d8f0bac74786710d8e240434546c7914649f22a9c42d0c1210c416b8e6b1d263a1473e8e370a56058473c83670aa60bec7374553885a10c46518c991936154c2028403194e16cc5ed41cb82c210b4217843128f654b419c833b29aa007c30482d7039639947198ec105ca3cc477182fb0d8e0adc78d46c788620d6436341cb885a10bc19c833b0c1210c400f82d70d8604b40e5952d28f6171c0b08de91c1a1be41728e251c2a385c17d89088df351eca9681cb085e10b419d860908620ce400f82d71bd23834361812d0d12171ca8187c90f821e8c37c8eb31d6a247475746f986c2058433886f90efa3c7c48482fb1d99242629a803d06c210bc2188c9729f2326a37cc161048210bc2188ca71a0e33ac4fb826d075617d448486f89c1b1a240b087c90f8210c47068e3d05ca1e8c7258e4106b638726f4d4d528f637a415b8e489bd310b4217833906761824218801f05ae04b4a6a81cb0d1254b42e3950302c21f243e08de91c4a3acc17287a31e3e38847684e1d8efa0bec6534de98d1205843e487c10862387417287a31bd23b647938eb51c430bec1b3877d194d387615b8e1c9bd31a243e487c10f46247415b8f08923b14d401e842d06ce1df44598cf71a0e24342019532839754b405381cb28f637a47308e311c423c5c1b08161085a10bc218833b0c123bac1728ebf1e5e24747704de9a8f60ba46f48e1d1c430adca6a4e19908a09da6f4c2e71c1a0d8416e8e1502c210c47108e17123b0bec363c4331935171e05385c70c3a185c73e8e2505d23d0a2e3c0a7085a10bca8f861929ee072e7498e3305d23de2053c31f014e188430f9542814f51ec79f86c70b8e556c79f947b0d8e171c70695031c5214ac0988de9007e10b421783690d92247412b80a71082)))) (q (q (ReplayFast.packedGroup 6 0x7e40e4563f86d258fa96dc59d27e64b6c0e656418de2053c82f563f8a6a3832414c7db105158f69a992e3060d58ee23f80f3060d58e6b1780730d6256dab1bcbb31ae60f046d755278fc2427a1d1c3a32a4e2bde1d883bb15b10e8e57b8d1d07462a6a9ebc3bb156d42ee037828aa13f08ac9eb5029a17640a41aa909eac6b4b141cd56339f4a42fc24690b6ac6306cc1fe562f80e60a2283cd0791f49497638f925d29013ea676c8fa887031f841158380ac5b08acb15cf63086d57e63e287bd2bf158a61f4833eac4f08b438f81790fbe176c475882310f22454ae6819306aa1cfab12c1530de60dc2b11c7d90de21cfab10c00f002e025ab0fc7d90e3e05e4989561984665862b0ec6930439586e115961989b657eab0bc06700ca0e6ab0ac7df045a176ab09c58d0f4141e614c908090d70d5483c427790d609dab08c39b0791530e7d290b7091242e21c0c381298610da458c8b10bb5583e3ef95f2ac1b08acafd560b83ce026ab04c2332be5581e11395f2ac0b4d8c2ed560388d61572b00c19303f20712affc2332bf557f61098120a59b4d349668898abf71f8c9d38898abf316b43d055f780b62272afac13f0a3d57ce41985da9e7f203474740cb8196176a067c71f0e85032e475871f1e7d0006067800101952276019889cabe3126c0348ed4abdf128404c489d810e227448855ed972a176aaf5c0eb060d57a637883b72355579e100820d02415796034847eabc7057c00480ccabc308d409054b5825e564a3d5c2490f55021601880849c4f186c7134e418da2390242bc44310ad21b61b0886ca88352f4a2046ad8d5a52d2a08c22d2821520e3e29482831f08b40c7529d8c1e4a72949c6192525556630c9558838702840e1557f807a55fa459c36711652fbe1a98bee9d7f00dc75f490d8c2e2432a48c59129215276113949ca90308a4a40410f845e043a83ac59f20e94f8627093e09053102441455ad828256b2ad3c2272b4d3c3e2168f0eabbf00e422d52518c324942a94c42b2a51175e2e185d6abbb1884aee55b1830656c278bc6a91e2d391601f8e44a9a30134a6854a38816528aa43c237290d4fd611293f4a7e7089c9f949318fd224c2984c43f2611219e1218866920f08fc48348998fc62262a67c541299d4c0e076930288ef139c23b55dd807e115aaedc201041a049a50bd5db2bba285c20189a6abbb10142088990abb7283c51a840b132537a631085311bd1237e29688deabb331f426f8c84abaf028433882c6abab15e425c55d3809e554a24ac0430a9218c424a8464a8b31cd4a2c55d18c82190c3ea54d38c4e534aae7c62724c1570e2d495c2ab9b1c7c1bf55cb8c520af2ae4c5a5285d571e05880ad061557162ec945d0985570e28395beab83007c008811d03c20372adfc1ab0b0d0eb604183ad291d56f63e587c50dca3162addd5bb091a122c8f155bb9fca121c7f055b98416080c0f654bb80320604a5d55b78c9211faadac06d043956cead98b2909ba3712ad9c4e109b62c82ad8c27f073156be6c684dd1af146668cc9393a726040c0839004a7273e2c0828fbea33345d48c9cfe902024062835d06b209a0d2c816506b86c60d348515065846a03a410e504ba0960d441b49198a09741ac1a9904aa09341241a9835120c94126824836923254a2615c9392810b0a549448084ab5b084410795aba7fe0cfaad4c22b0325569e2c99370ab4b0894117822b1501568ead195a519fe053c5d455a582ae05445c155a396ae2fcc0a98c16ab433e947e4834b1fb5567e200840317f95676190836e8b571a1405e85ab0971566e353828c96db1f8c5b645818176160425c55998f7a1f143d052c98336101c3ef82270b264dc447588e711d2245444092d90e8a4b241aa81c8a8931734a245597844e0722acac7df2915237e01d836911bd3d667ac951f1d85564e365832c9bab173c2e685931ba956462e78c2aab1f1b5c28f558d8db21c3a936c03b24da095aac5c2d9061556264688912ab0f1f7c9ce5585856a025a977c23f120e4bbc4335583a5de4c1aac0c5cb0ba213daabfc52b08b5205ea6b82569007200c40b557d83ca16daaa3c03f2a8d3c2e0f1921a9dd33ba41a283571ddd3ba6785834b1dd13b062918ec0aaf718b493055799cae547c71f55778f4616eaabac1932ae74e4421b41c383860332911c53924452e4e21f852f17264a44984557185f638f2ab7c01f02dd49ae02c926aaadb04e40b34b9d8c6a2e72ab5c133065d544625f88e29a77101c69d45b9836e1dcc2dc543583ce172c2e685472a213e8e29d8fa2a6f308cc3f1937908754d5ea1a8456a42f172c2e6854326ae485aab4cc310b263782ab3c50108e21fc2ab2d4430321558e2e785d11d4a4d4c7a6556180860abc0338096a6ab01449aa555f8b9617342ca859b1bb5557636c955b82720cfaaacc78124a1552e15a939e9c9318847245545801e007ca99c1b702cd245ea799435122d54ae2e685d125bd4fc62e585cd0f3216ea90bd5050b96082410885cd2486485a9abc79d0b69238e030863f08e5237e364935724ed232e09084f6910f08b43ef937110672e543a146cf8d96207430e843f06aa23c409786fd0df608840ce86cf065e0cb42cb8575081605e446f88e310f2221c4198381014a4fc245bc17b045a1f6c9b193708ff719bc46587fb116e) (ReplayFast.packedGroup 6 0x1ddc6188d1d081a46da3bbc7e30466170c21287c50f7a1a7c38e87431232244c48d88ef11ea225c9a684370b1a0ffc3bb87a72d114e7626d8a3aa36f30c46f087e3259a4e742c685891bb91c2e3859598a35b439417d911a94eb3f448e291ad236e016c244889d8c322272533c40f2bd12906112840d2dde50740e24a0793aa281c5338a412d0629d2b97c7c50f96183c372850f0051364e6c98da31a0641d460d572d881a10045ee572b9af6366c6c793ab1a7d5ca6206840f17d95c9e1fe8420ae4b19f425b48bf8e3a22fab91c6d926014ed61199360917f11ac26188bf117a235447393b52c055c8605780ad043943068608abeae3f2b1426d8ac0ae3b05041f48338ae3701b423f5719844e4d82a14c20128515c5e2a685550dae1c3ab8ad6a50aa15c4e6c38d7f09b635cab88c027027604e462c87032b795c3e35386a9024a57943e58c59297615a4a548203024d5c361e682af1c96061cb52839aae17305460884db18355c261169360ae0f092c1268a2b2c62283a4c3c98713123162b66c2032d995c161e08f62ae070f04b70570192421e1a2ebd6bf0bad5bfe28895bcaa9f053c11087d90de2553a417c7550b2e067441756fd8b22346239fc6f10fbe1cfa938c593033a49c29b3d3670735596e0bc871f045a1bc4b1381072cb55bee26f8b94831301940c454b18fb252c2602c14f02a63012a58c22102a21bbcaa7450b8b42142ca5856f9812e010409356f78dae5aaa419d3630e3a20cab7ac22d0fb64d8297bc40d25ed5a163e595b12516061cadb96a50ad551763cd8714a6c3136c235945d0bb517562cd8151045201fc27085d526c223a40fc9684a8bb51749e856f3803611fab78c0e509b64eaab77c225081a10dab76c249048e0af2b75c5110dc95ba611884df0bb55b9e14f8faeacf71664b3d565f876e597ab72c14f081a590ab71c2030bc93d8e38e822b0fc210447b1891eac870884b218436acf3162c92783fcab5308ac3f087c50f7a05e4aa795a90dce59e2b70c151045610442cf891f2c87224c44a8823105a590a417c1c9105e4c3aaa7c1790e3e553ab6fc5092dbb080c2b356db922a1d02b6cc4110eae066c9f78783038a186cb2356d78e1e4612b6ac397072a060c14456d3842604a2b66c213024d33861e094890de233825cac22d26c62e54b6656d18de61d02b67c40701fd5b363ef80cead9714242b3534182024d02b64c09b20b15b163ec96c4ad8f0a3415e56c5844e5aeab61c7030f415b06124824d07295afe5ca8740ad77104cb5d56bd84424dc447588e910464b64b21d64303255aee2ce86f10e7f1cfc9b856b98db21d42954c22925514d862cd81510baa4d840c856b1830e5ac472556b7a0c2418c2448f9aad6b0ed4aba56b3a4b656a2b3cd6790f4555d6115957482fb24540be86e729155ac6371839aacc70e7cb315575829e1034aba56af86660e6ab56c5092d57159c2b1818508fd5aa622684490ac55a9e0c3839b24e65a96126844d0dc6184ab51c3ab019d156e020809682fb1c8c0be87c50f96235443c855aad430d54851569f80e20e6ab4ec61b04a9513e0a9944eabd7092c12495eaa89f1bcc0cc455b8ab6513c27c831f0dc91d1636b87128e831d143d78740ad371e7438856998e3a1d0ab4bc50924e55a06b408cc0ad2b03e410e56938fbe581a39fc8eb11d22454482873f0f624c3ab48c3b716dd5a3e1da8d1cacd715a4b358562ad1b37943798d1ead17440c17d9130ad1336c426d8dc8ad0f162c105856a875b05e41d64cb199ba337c653962719615a1696c9596ad0703949d5c17d27555a0665f86ef19791bde37b8d1cacff2ecc26d8bb8a85750ac3c3560d87825832b3ecccd193e589c65653ab88d61c8c9d5567b881e4b329efc17b0fb64f7a95fc7d92912103c37892bea6cf4f0c9b3567990460ffc4498436abf31c2cafc52a980fe4aa2aa7d54f0e7d59de38f94c6aceb332c26f8cc6a5b7053c96d4be7829e054c5f353638fbe176a1bdc87506f50f7e0f38fa886f722041bd82fb07bd49d69b185d496c7166c11483bb0fbe49d40808b62a4eb053c1dd87df24ea5812a08c18707354d060a7841327e6167447588e910464b640c881f92b2d4b6e20992daa183174caec50a182fa156a825c22d0bb623a496c814f2c0a50440fc8101038940ae9a085d89f53412c860902b06aa428276cced91f5159ce3ed859926e159c61e98614acdf08042c353aba756130a954c17b20924aa40cb566d8b3a1044966566b83021472b34c46928b141260bd9048a4eb07e493a566784160e6ab32c1792b994e5e3f19397113121f63ef887ca09311ac38e855c90fb08b443e5029a09240a2b31c40d2bfd598638f83b10e8555ce115814f081a55cc0ca52bfa57e2242b2fc40d259959768f9848923cd596e3ef819724b61cfab2cc1870731595e46695d69c33386441c56558032024ab29c6ef0e89594627087df0219593e338964d0d19592601f9648ac9b23ec48188cd1086000c12a410d8462176c91f810c9e0b18fc7825629828258a2b25c2250822247ab24d4bf2bb9591e01b94672a75591601b800128cf53bc12a5447833a511ca334fcb9fe247b424491f89db3093c76c8f9f06a23f2a0fbc03b04a906663a28919104a06560cc81f7032951b6111859d27e64b6c47588e90202208c96c946cac87)) (q (ReplayFast.packedGroup 6 0x91c12d82b718b2119448d80df140d282e35494950d6e5974ae782f6940f3f4c8e1848b2371280e15883cd24765aba3fbd39323251ddeae7850fae9a041c82a4509ab9e5972157c00d2a1d0aae77a833e81cf1b2cab540c78f8a1ef4b61408f89ea031c3bb80d9036e142404786a901f61adc32e828f2cfe011c944850e818f1ddc06c8509018e0aac27a80e685571f2c1258249048e09346a296cd0735039e3e585090eee031c06c81b70d52023c04680fb051e1adc986865d2d9a039c02382ab0a1e281c62c8717066a0abc94e450fa3ce406485f86212c89037e06f83bb0782341c67e8d03193633e468087d92e11037e68e83b51b1e368465f8d7b1b365bd46d240c7818e0364047808b0d5256dc35b96cd2759031e06c80df09ea031a06fc7d30f8a1f443e5927b2699031e287808f0116566c06c86a92b6e023403b80fb0d3e1adc230930d01be039cb9280c7140652a2063c1b7025a031c1e68b8123725dacaab91be818f47cc8f39103203247f422080390482018405187f7018d143e04780d90d52023403b869f0d6e4c3432e96cd2bb6037c023850f1407281c5018a0a940f29649ce8a4a9407281c0a18a028a1f1a943538c592952143c0b19715028d1dde27a877694bf1f143e596868eef1424047808b0d5256dc35286a714be1ddc35b865d1aaa59fc8f98bab176e2f1c2358bcc9757142404786a90eee4d1435b967f2e1e5a74284808f0d521a9c352808b2b6e297c3bb93450d6e19746aa97492cfe1f7c5d5970eacff59fc5e0570f8576470ab4ed73117452eae34f8bab076e2e345c4936116dd4d165e187778a12297c04786a901f60a3c3bb86b70cba011c9a283bb07820c74b89885f23ce20ec7249289217d4d1604786a90d4e1a9404595b70cba3554023934505765dac6d653458cba011c3ef822d00ee0aec92f976b1b551dde2848a5f0eee34741da8d888eef023c04586a92b6e1f4c3e287d10f961adc32e927b008e1ddc15d976b1b7935563e5970d2d091dde02386a50d4e1aa415d96852ed6470c3bb8d7a94bf2e0452f4d4582361ad41784a5f8a12297c0478bb30a12023c04586a92b6e1adc9a24a5faeb22e042848a5f088e023c04586a92b6e0a3c35b82bb05725d3a52fc50914be5db407d828f1a8a0c7442f883b1aa950663ec8da29aab0a3c15d82b9201e42bc8e78d53806e5a726a2d76d04561f849a686a9011e023403b86b70cba5cbc92f94192e1e05e41ff8d451aaa586c6a9576d811e046cae782b905761aa404595b7051e5d3ebb5974e94bf14245c08a5ea67728c41d48a0894bf297cbb6808f267635246bd8dbd02f21f8cb97c07728320ffc84f533b811e022c35495b72676047c9a2c2bb29a65daa99dd76d269a023c04586a92b6e023435b82bb05721974b66812728320bc462c934501ce0f9cbb590af230e4cec68e83512e5e152482c576d811e022c35495b702360aecae78daf2ed7470cbb4d1b1090e46e271ec0611c79355e2038d56a8571674a1548098f8a1ef420f87a70f4616cc38945b18f8a1ef42d88808a68b1f4c3e8971901724d129d5c7c50f7a1e8c3d385ad0e250abe15783cd24760e6a155c2b505560e6239dd74916ae2ec49d586f10b3a1cec3d8945691630e5c157839a817302e4b8c448f9162123abb3c03f00764182bb2c7e1086d5d8e60d8d5d0816368abb0c5931b095d7ebaf8c33080a302abafd66d080635b2baec6b502495d6e1ce8a768a131424bacc7d30f8a1f443e5927aaeaf19242415755aeaa162ab15c7e12c555d562c4850d0b7d2fbe0188beeaea71f1416f83f92e315d4630d805b256f00c495b562d8fc258b2afbd1cf236246e47e986192bed5d367d28ff12e9a3f82ba7d0af239e46c4ba6c61b2c915d2e02d805922015d261198227045a2d5aba3c42105dd5d1612d8462a053530c8148ed909125d0e8f78353231d5c6633f82d6acbb56ecb2e8fe8abfb003c12d93c6a98315442db54958c9211eaa49c2032bf901d6074818300e9512e00d8017001a09fc91d8074a7572e0c5ab8413176136e63f096e492371f143de87030f45142627a97370d521a9496b80d101ae036405f86690d4e03ec35b96d32b9e1974284942912351dde6d587771b5d246e14787cb14ea11ec82a971312360e745c096c114ed246eadd891b1b71415685f920923e63fa48f3861b0912592253ac7cb2d5615a4b5295b700e6524c15e45098cba573c35286a7051e1f2c12382b7055a0b9416d8a770a1229d4add90ed22420bec66145098d4a1a9c35487c50f961124adb847b0c260064b5581672d4a142436b83f7266241548e191a723623f4c607848d29814156b8995a320a92eae5d78b73174e2d5c5d587df2e3135160bd81791a894a76ad8929c94ef2e044c18a69ab62512a522d6a92929260e52289831a3a0f044b74a4593c228cc1dd8974941729a453b8a452756282aba0c24d0c260cd4390573f93c228cc3788a36981f1004206840f181d5b4e10196d29ae3567c6b88c0d082633d2b9ec41905ad5cee115822504662d72b9ccbad0442306ab9bc6b7024936e65db8dbd1a1e30946dc87e12e6b05ecaba5733879a0aa41cd573187820edc5c257158db25c52b44cbdf27a23052af4ccfd27a2326a9a6c24b048e0bc28dbd1fd23ce48147609206839b1034b77941d0399246e3e295bb1b56) (q (ReplayFast.packedGroup 6 0x53c1da81cd020a51b2580c28f14ea368c5888b4b153250645a68ae9155e569465f97650de25cd40a79703112622544478891167e20bc59c8871105a22044828b4506de0dc4283831f2db22c040d996789b4729d4ba48da3154a2c5458996c515b9368e65f87e3086e22544778b2b165a4b845544cdd9b460c4c66e48e980fe06520e3c2290b260674ad388eb11d2208c96c81950202071a970c7d925c1543ea878aa508162bea770c14f02f20ec4190819b2d9e59943d98ee110ed5806b8093ee9763101c2048c1e954710342008aa296ff2dfc1898bb090e71bc41b88873104a0654aabc07f1ae552c611587e12eca2cb44498ae1122a1bc4aab45b18d3a16c266bc6b5277128be1898cdd2962335a4eac95d13aa0c4c5174ca59a060c4c652549ba936522c27c86e72b7950663f09418abf7038c0708cd0abf32ebc5a555f780820372af9c413105d07360a781ccab37516468052bf97da2f6c95f858d0bb955ae5f187e1193e5ca4b778893112a208c416850eaaaf522c592554f8b5a57e40638c58aa1f10142088aa2a9631bc43ec822f076e5324484948aa90f07a49c754778456088455254758e2241ca9dac23126c54e765d883bb1a0d48ae8c9922a998f137c6639393862635fa9a2cce32cee33b2915c231062657ecb948bdb2cda329a8dec8bd2bd2341c6768469298e392c38e8d009c53061c91d8a292e7e56526d2c231062657ec6d294c9080232da6d2cc99080a329a66fc7df17be3304b5d8c9a960708cc9d382332bf62c0c575840515b52c0eafd94c908022c0a65ac3132bfe100465a49d793ae2582666c4df1b8d30766c48beb86263332525cc1d06262faa419ccdf06263692084c669021119063ef8832830b3bd43fc4109830a023c3e581092b6238a435b8a4b0c821fde8de97310fee2e8a8decb7d1a3a0ed46bd46418d521f2c0c281092b62197435b808f0c824984904847f2cb9464e1e083132d21292e9048a4a9c5306143e581092b621904047828f0d66197435b8a750d5211fc90492611c513d8e0a2851c9a7b168c3d04b099a0633e464d8d0119fa1f7c1189360917f2c4c5828acf16122c4458680e509b61f7c45f4af79a3a2ba456e8adf15962b8c57387df276929d653a8af716260eec5454af7876a0edc54d4a759a3a2b741e08a86834f12fc8de40cb99fa340c67187df09be08c40654109834e1acc0848d3d0d6e2e040c28641011e29d457b4d3d834e1aa435b865d0d662e040c2808f1a7a16c40c28641011e0a3c3e287bd15ee0ae417287a70b5a4874157847f1c535974afb4d3d8d522e047b141a78d6e2e040c281a714ea19040c286b70212023c3de93b9268929d615c8a4a834f042435486b71702023c3de869f1656069c5778a8b162a2c2456e84290e3e1f64aa785c92c462a94489948711ea1d5458741a78f7a023c35b8109030a069c17293b9170232fc8d341a78f7a023c35b8109165619740c2864124564ee465f95a5034e29d2084c6a90d6e2e040c2808f2726464c8e18109273a34f471495aea73b0c4cb3a51938d6e2e040c2808f23262eba9c9c6a90d6e2e040c2808f1ec7470c5e6d5b3162d2bde2d8934495eb1c7c1d5962a94eb2a2c1d18bcd1511069e57b86a90f96069c4a28af9154231647b1841115ea5ab453a41a784561f840bc81712d46098448c82bd104a069a915c01d2456482415e5345855e3d6cb6352098082024a8f9c6410cba1a943549684a32751dc8e150558fb657127fdc6f10de62cea714c71f0fbe38a40678d75123223bcb744e298fbe1384af94caf862634745d7947717d6598c6574da18fbe136cb034cbf997e103c2088a9e997f2acc2068aea94eb286c3f0822b2eca58ac449871f122a2bccb298af894670c4c117976516a610445bf49d794660c4c4eb4a1b95de2c5458594b1154925d6157847e92db25d4189896c93a327441898a1a8a1f08840a79600821b1f7c03f84e127c207f40864185856e0aec320808f051e32fc06d86b30cd2197435b86a50d52118c287847b08fe061453a4d9b891247ea6aac2fb25dd32fe3598cbe99b72eb41898b7a975f336c1898da096fb2ebc1898b7c9a8b3514189972919493516574840d155d32fe15b82bb0c82023c14786690cba1adc35482af24c211fc287d65d0a1e2c5a5e6c71f2c552f1e09d854a975759f46654b1ba58a55742a64a0b8026008406e4a078f021052284c7d30f8a1f443e5927b0a11280e7fc82fb1ff51fde1dd8cf88eef0f343e5971924760cccb9945098d52525404786b70cba1fdc28487771406282c9c98b1a94070a3c15882b714160f349c9837314051dde3fb8509011e0a3c17286b70d5252543bb8a0a8a13197435b86a9292a5974ba286a90d6e1fdc32e808f0a12281cad98b1ba69a1a94354869f1fd2470c06f818d083641a4afe809b2e22059a503c6a9292a1adc14782b1079a0dccad98a03a03248247f490bf23e6440c016861b0c7e095471494748a131aa4a4a86b70a111fde35b808f140e280c15b82ad14161fdc16d8b1b020e58dc7e94b1ba3b2470cb4584331971280e17782f701625c641258a070cba1adc3549495011e0a3c34f87cb1416143c223804d18b2119448d8a0301be292e7e981072385282e58f8aa716362c7456f8b0502f61f7c1dd9574940f197435b86a9292a1a7cb2e84471416) (ReplayFast.packedGroup 6 0x1e9c2d6809b160e103482e48bf811e2caa13cc08f14ea1aa413c8a9915022a445438a8b151a1034b0c42799212023c53a86a9129609e45578aa515562a9c551961a84f3023c354810901961a7453a8909129609e49a686a70d4a1f143de814f12a20ffc32e8953162222fc3ef96132d79254e08480cb0d3a4d3435486a70f8a1ef43e587e12aea55ccb72817300ee163428487a12dee4eb42248c5892a3023c084869d14ea4d3435486a70d4a1f143de817d26621e9c2c68db9117d252e5748a9f15be2b8c56d8add0806586a484c08f0212032c34e8a75269a1f143de841b02fa1e9c48493ab0b5a183c04d850f0d6a2a3c3de87c50f4e16b45958ae112962a945568aa102a656a24a5c14f20a21034583490981961a743de87c508361e9c2c6808f12122a645408a9b150e597c545490981961a743de87c508361e9c2c69331021205f40478a75269a1aa435386a504f2242445f87e12dca2abc49d8aab154e1ad426d8b95154122fe34f87cb117e252c26049098d3e1f2c4a18af709835bdc3094279abf22ac42608d1d16262c7c206961a82fb097434d82f68197032c0be8b7d04f20c4c5d2427996fe2dcc5b7919304f228ca46bc9092c4523065ab831316a521ce5bc8313174d20be5cf831316e1032e047817d15022a7454584112b4a2a6c3ec8935126e032c35486a70d4a1f2c5438a7529921bc44498891122a241432e86132c46522c3d88a95261e297c2cf8a928d6b1a9c35281090f960bdc179850f04b609741688a688a1f1a9c352810905ee0bcc12d825d05a21ddc309417d8196023c0be850f149620bc34486b518261ef418992be905f05f404780cb0a1e292c35486a70d4a04243e5934d0cd220bc60f8995182a2fcc60883bb0de201fc9548c190cba184c52f809b0e22568c82d8f9f2bca5c32417c3c106262fb41b78bda8fef5b6c449450f954a2ac45598a9f14ea0dbea4482799126066648a86f10e8105f6359865d0a1e05f413c86a90d4e1a94084869f269a19a4417842103320e744c183bb17021fdc3098cfd06664a2c26e8d01209211ac46b88c12bd1066613c817d06de1f64287866919f61bc40a79557033120be04786a70a1e19740be82790cd204249a6836f0d521a943e582f705e6096c417839d07762e043fb8a7719fa5a1403f82d124fe3404a4a8ced08d6102c7eb482f849e20ba419d00d02023f42417ccfb029e104c439450f84f20dbc3ec817d06260f0464f956b020255ca1b7c0cb04f205f41b78a37146a1a9c35286a90cba184c683814f273a36443e586691afa01fc95481951b3a209452f89192da2365a285c5a10b110dbe1e083130fc2329cb9496ef039b224c44a8823105a55cc080850e82fb09e411080cb0d521a9c3528109011e0a3c3e58a7510662b5c3ec865d02fa25244a58add0c261bc40a7882f2aa22c3c586851114be286c3888a2f2b7a0ccc210417d906629d4b8181cd08420dbc4a6817c86df113400a8447004e183c4a981670e1e15420bec221123e224c43897030fb21aa435386a50f9605f430986f1029e5cd41b7882f063e142c52f87112dfe2cda285cb350a162cf20e6c951039a2b9e125824705d9254600a80270c1e250c0b3870f2c8107363e586a50d4e1aa43ec970312a21724110891f112224144478881112a20b444988710c262bac57386f1029e5cd40e6837114be5b6457f4ae78fb21aa4353869f0f962b9456d8a5f298e1c745734aeb8d4e1a943098221123e224c43897030fb21aa43e287cb02fa1bc40a79735039a0dbc4178a5f063e509459e417d8d4e1a94309891511aa1aa43e58ae514be2b9c0be949b06662b624a8cae312a22cbcb9a861314be2cc256bc08f106629d413c822101961aa435386a50f96258c58a896515d61f84bb2814f2e6a224c44a8b4310e220b432e861314be1c447fd8b3b06de4bdc18f96ff1691297eb5696df0bc928be7fd81cc906732fc39dcb1508262b7213ccc1d011e29d40478279162610443ee895f13ae088406587bd0f9610dc44a882d0e76136432e8c591a3a053cb9a8b4124aa17742c681c9040606742b38511168d1cee04782791626104411087dd086e225446186a909822b5c072869f0f96130c2348d1d0e762d042b481732ae91cee235947889832ccc66983131b1d09e64198b4e839b026c388905e81bf4b1472540cb8d52023c3e28b010196336c04786a90f8a2c040658baf2832329466e8d87077608a4afd83131a8a28bca448be919a2224c44a9703029e208c4618cd5105e336428380df020a041ca358a4081bf1a7c26184c108d2129452f40cb8f8a023c3548b01039a1f7c0658b7f01be2e9c5ab8b8309be4fcc47589150e75071e030827881bf464c1898a3316a62de444a84df11de4fca065c69f011e1aa43e28b01039a1f7c3e58b39038e032c5ef8c1517e6038426f96e907761bc4b2d88eb11ce300448a88bd2916130cb348c188197032c5c0839d0d521a7c33491f301bd032e34f808f0d521f1458081cd2e921f2c59c81c70b3a1f7c66f96bb01c233f426f95c508d2032a5a2c7df021a06f4a554b3f972a338a065c6a90d3e19a40658b09030e4eb20e3c7df2e924e746838d91183e137c0a78b632c0a071c6cb817302f6367c4158d9c9673331c91541cdae9234745be8a4b10660734a3f934125b507362ce87db0826))))) (q (q (q (ReplayFast.packedGroup 6 0x8720bed5cd02e707e41f041098b4e1e82065c6ef0b32515a047c0cb174a032c0b9808e819705f404780cb033216c433481091b161f643de8cfb1ae60eec03f92c3289e36020bec1090782066433480cb011e0c4c2d887bd199e327c66194891126208c96188e902a63322084cc1d011f023c547808f160e1ef4065819919ae023c4a780cb033219a4084934d0d4e1a943de8237117e0f0411582d102fa1974309808f2bfa1f842d886a90f962b84a64840f0de23384449889129621ec438f8871120a4b0ca5d930f02da1634adc81ed01720bc4127836d2c4a0c7c5799733251505f60658109269a06642d8808f0f8a06a420c850f02fa0fe4570958d14cd0b460cc80cb0b62023c5964279881235620ccc6b30f7a032c3548109011e1f143e58199083e05f499887a705ee0bcc40485b304b61b6498d80b92e32007c0b681eb04065ccc1cb81c9170209e460e82d10626361c6bf96fb1a710b46b3a8baa84f329d42eb8b2b04f22c445ca8aee84f32ca4b068b9515b210045764199811e06640e4c1c9151d066613c81991b0e07361898cca833309e435481992cea137c9c9419984f230743ef85c304520734354869f26c6239c1688199073a0eec9ce8b8119da531c8de871d258a4a2c6804199839a09e460e82d10a12362c1149363033223aa284c1cd04f23074168822926c6239c45e87df0b861aa434f8ced1a0e4d14af494c708d21c74acd42d184524d8c47988970782369213cc1cd0d52023c59585d7160e29d459487e1160507360658109269a1aa435386a5011e1f140d48419290a0fe40be924f2d4a563474681cd04f22dfc5be896d0a12143c5338ba484f32a7453a8a8b152e2a6454d8a870de24c8a0e6c6a904f20734b3a83130cd25c4a0e6c279183a07343bb8d87077608a43e280cb0832521435286a7021205f40d483f92d4a0bdc12d82d1269a1f2c9b1962711d624546c58d390de21ad47149595089215ac5144777839a0eec08480cb083205f40d487c507f256349a6808f06261ddc533840f0a1e58344ea477781961064084934d1962276435a41cd8212032c20c82f704b605f43e2948505a24d3435386a50f96073213cc6a9011e09e42ebc669179909e604780cb02121f1420c81a907f22cac53a831f269a2ca4116936311d621e4b328b072c1a09e420789650d6a2be213cc0cb083204249a6808f12861ad456c40cb8cd2032a0e6cca5105e143c35a8a77167e2e541898c96819709e406581c9974a05ce1898b76819705cc13c810901961a749a685d70eee13040e481cd2a9e304c1dd822906261f845f0972d17ce10dc9c888e8839b2654189898883930424065869d04f205cc35285d72bfa1ddc260934d011e053c439809b039a35cc084869d029e0eec114808f0f8a1ef403f88e91042209496c891911820ffc4a8858d0b4607240ce8d8491831a74179971924fe4cda0e6c3bb04521f8420681cd2ec921ce290954f0896111c00e802713a2024c0b3807f1efa3e5c7ce8f9501863c9a417c9cf062627823bbcc1d04f1175e0b982790212032c34e934d0d4e1a943e5841b02fa0bdc17993ab1236096c168860f01361ddc53b86b5183a13042eb95a320b1175e1898cad17ce56a2260ccfb0626327a0b9c2790d5205cc5be8873118213044178509080e2e948c9831316f658645ba450996de0c4c5c144c184f205cc460822312da2df408480cb0d3a4d3435386a50f8a106c28786b502fa4cc45c086130db2461c2eb8909069a469a0b9c2790d521a9c352869f098219740b9839d23260eec5c09685161105ce49b865d0a120ffc260827904521aa434f893b12965c2c60d8c1518224d8c3ef92a911ce4f8460c88bd02e6260cb44494b86262fa45f2961917c124ee13c84c1126e197449d850907fe1aa434f814f12a6252c6ae95fb1b1a35e4ad785c9255223a407f8d99103e05cc45e84c3130711a49d6494b829e1f7c82594ab09be35d2284c10901961a749a686a90d4e1a9404787c50f964cc41799719004649fc30996f70a1124ee49d8bf306262f6a49dcca50d5233ec1898ca1193a2d14b0d49378212032c34e934d0d4e1a943e5841b02fa0bdc179825b05a25d6c26081090196106c13c82290d3a4d3435485d7126e24ec189970b18362654b1386b5180124ee49b80cb04f208a42608109083605f42eb869d269a1aa45f4898917ca261c35a890909be246c5ca8c04926f032c13c82290982042420d817d0bae053c4a98a2312130424065841b02fa1a749a686a70d4a143c309891b2d91175e34e87bd0f8a106c3d3858d26621b9c2eb8ca4898309e408480cb0d3a1aa4352808f0f9657e45258ccd28aa1304afe8909073a2e04ad895b70126516428449099a3a053c2e18229196a35ec6af807f2956101c07f819b032a1eb40b98179103e34fc440943f07c20f8c18f82bf2e660bc2260c2790d52515404795f9199a275c08480cb0d3a4d3435386a50f8a1a7c3e5841b0d6a05f49988caf09825caa13cc10901961a749a6808f14ea09e44848a81126e2a6c5438a8b2a9e569420697651526260c449490984f22424047810901961a7453a934d28ee2b8445f894b154a24ec55197652a9e224c5568983922a5b424a5d4770d3a252c1ff8b070f8a1ef43f097652dca224c2c6891512a31e8437387409297053c34e87c50f7a) (ReplayFast.packedGroup 6 0x98c8674fed8ce21a427f1cc291ba616746e74d9f80a6367a401c24301421fc2044c15d10060222550c24115413f7e2e785d1092606c27ebd43712213e3617d85ee946728ccaee48178c3e205c51b4e19a3f614a48fa4913809a03722f7c0a104ef17bc2f485e704ee0b1a2f7c255074a20e42f788cd058d0e9670c825482fb0e94190871f0eae05f4489962282fb21d4440817c91bb2c5407b8d3e91a7167411394568e13237446947018e121c043094f83846a03640f84f7f9f063e341a98f7e8363191423d41af836206ba6d1c0411b453f463c293e72ec912c63b38613096216227d5c1b30ede0fe27cfc6452a153e7647d92969f3318943864f9799a61b5c36982150acd3e5628885669efb1aa426841af835e00a27b1c3b124b93c565a487292db9307660e8612993b1fa464e4e799cf24a6a789c1b3279d1d9e3b3876b0c253bae35488ac9d5f187c292877f06ca28da232c05108c902ee05d84b89c7b03b49864e31801e55ba714c6430e5a184a6fac7e70d81377602680b301b9231e025924a9157231c4554dcd86ca3832462c0452b0922d646288b49b7319c49d74da58a764caa6d1c0b30051367e31a84629b370a3c04b4d99827600a20cfc7ef0bb902a646680a90592067c3f8432d8da20cb2161c3d705f60b0a6c7c5231c19363633784ae9af718847184d7584664e5a5e6cbcd1b5a137c6d34d71885e1cac3ea4d658d2e4ae26afc0bd1d5d356e27680eb24ae34fe0398d3e9a93196432986129a8b48841464d3f8ca211fa543c08301022a1a69bc7310ad1340630085f90cd533f69ff833a99c7187ca6c4ce1833651949f74cdfac3a495a37bc6ef0ded03be92780ef096d1b6e36f86db0fa915ae39687d50dbe15aa66ecdd31a2a1bc46e84cdb9d7a493c077c0ef061533666d48dc108d6372a66bced50c8a5c6c039925692431f643ab93ef12421e1266acb1718e201f45d944e589ca231c44f4cd38daa1b4c3ea4cd185624ce2666c74d2d35331e18a822f09ba4eda65ac7eb0fe532c60729384995f3c54789821c92571a8c131892a994b1c9c392861283fb10ec0fe889310463182088c22f022132863788cf096df1cd45b74c9d8b5a177263cce8f24ca39aa637c22f00fa0c54088d3a5022131861149470983f1f943d04c1d804212e260cc561182b01c42404c058e5215a25f9c3b52ae52fb632687d4974f53145d34be9a3de366c7f94be79e360c34358949497cb52f4014935100ce0c325f0c013003602525efc5552b1e15325e9c409081e356a5d7c22f08712eaea7794f2974f35f42008d6492a308bc4a84b9f8dae145a525ca4b22c92e5630396f29707180cb8d4b7f812a018c03484d496fb120403688ac96f301a404a446180a211825bac40f0fba4b9ca444b738d0212ca5b8c6550cb61d7a5b7c18728b249cc58a963496c71f84479c23311e52d663e287b90d812d4e32c86530ebd2d3e1e98394969b0f4c1cb4b4b8cae19743af4b498fda49525a3c23f052a0164a908250968b0a7c6a94b43840a495a57fc44915fd2d065e98c6f0816318259fcd712ec52cf629a8a9e967736fc6bc84111849237e30f88de9167185c459490d806a243259cc7df28312cde1149476966b1cb4b654b3387625992598c7352d612cbe35193d089e31fb42784b1f8e6a596258ac6512c5d107620e931a8df3185c37c4b09873e53e2581c4412acd2ace2e88eea875f2acc58183af077e34da325c64b2c712c0e6a483a71af5133626695b6960343fc14990b695ff19243094a97952e2bce57f8af31b112bfe1df83c317492be6948845295ef55a46ee4af3877a2f0a576c0110032025a575c84d11252ba6009801b012d2b8e03495b695b718b40234a7780ce29da56cc621007e37d256bc0eb02412ace6338c790756316a558c66f0ce24472557cb6718d20ea462e4aad82a2590a555c22d24e92a9e0418196954702aca984aa180c24cba54fce490c4200fca0d4a9d80663c9a54bcb67190e0f046344a95a0a6416c294905695270a847d54a91826214ac62f4a8d9c924f64aee4a818c3e460a53bc64b051129a653485350a56472a534d1b50a5a46ba52fca5f1f2a3e642948f9e94bf297c29a852b1fd9297e7f1852d1fbd1fee3fd8e1693af0a544eb4a4ba2fe14d481e4a378d921bf2519d287095928be2948f2694533efc86c82952129286e8b4916509123efa4eac9d522e9021602c808493c33f4c857829521d927666b983bd1765275e02c89ce93ab3efc246916493a340b40c690ae939f00c495a8256932b00f429a92f49313016c02c90d2930f1b8c7b149838c3e591a4bfd147229212247db4953ae76254a4b8c3c1178125b611393da92cb164c6e64953ae925ce24a8c7e10fee10ea4a7c22b0782252e38e962a92871f2c32496ab292924ee1198937845625fa48dc22b044a2d6248cc6212c9124268bd916522d63b048bb48f3a74e4b2a180c8590601230699d8980917f0f041d5897090e708cc3f193a8905f080c10981228ab31c742ac48258892111c2514821828a1542404c2cb035210641fd4777817e0bb235ac44d002a111c013869f82ce15322ebd3f3259e4fba2d8c82b0b75143e0d797548a1318fc71e437b983a2caa1b6c41f25a505ce447888102e60dea168c7df2bda56520ccccbf2a1e2c5205cc7d30fa219fc16b80b9016a)) (q (ReplayFast.packedGroup 6 0x49f4052c355025e1b2c01e843f0482226c45288a1025617d440e80a511f2564c197863911e2057437d86fd03360f6c110961e80073ce47448b93000638b25c9c13b2a063bfc5c9884f1eda0f5c29d8901aba63caa001cf391d1218640b08f4311f6240476e88cd11460bec001845a9e8b3ce47448f3b1dfe1b2c30c816102663d1422d93091c5a3b7417d8003119a23ec7a14f458ce2186421f81610482226c44f88cd0bea4a3c7a18e2d0142575c13780390fe13d0e33892f11e7f0b947954f3b8ce21864227843f02c20904a3d9503014e39747af803901424c2409886c911361fc446685f504de575a79cc42d085e383479bc36906a6397479ad45b1dfd3c7e30185fb0cd53c362e794049de302fca4e4ed1a7fe0d02766cb811ae93ace31884669cfb10fcabf86d126ed39e630f8ecc9b33010c6cc4e4f8fba06742cb8e369c4b1cbc2ecc3d3073115de2ec94210aed38663d883e088130d5484c417d881205f2700c315077e4b2a549c293052a3eda3adca93219d15d636583d7065515ce2ba85730eb612b26f7cd8b1b1231a469c8ba519761f646f74a958c3639e2534ca69152937be131817099bb1804304833f2da91bde66e86f72d1936365118a1f005125ee4bd8979005132ae655968f178532ae1db83c1170d0cb6099832c995319e425c4c97861e3fea63cd1b1239214ac82c4c3b952e59c261cce1923c530068ea91d9097e475a519c4bf14652f769399234968f10c43f786ab0fa92b363958396921b189c32284930cd5222e3f0817b2d665a623e9c4eb285d0f163ee87d90789072e29694e119c503161a681bd17e1001e0b0842d085e10c476880c51d6641c40e58e25014e3bc43e98e010532001c1728f1f07ae32a461d8375056e3c32003ced102c21f4c7008299039638940038f43018a3acc3389071085a39f416082ef0c3659340f184210ee61a2a3e9c7d31da20314838842d0862222c56682bb121a30ea566ce7d018a072c0538ef11da241c40b0842f08623c341ba8345192d243606281cb014e3bc47689071085e10c461c8321186d222e3e981cb014e3bc47128ed1018a41c4759842d08620b9415c8f1f07ae30ea3e9ced102c20a4448641cb818a001c7688161017e0bc40e58299251238020e5c0c51d66001c7a18ed120e2575c428924702c23c1479a81cb1e6e031400380bf05e21f4c4459057098e57c2445c0c51d66001c7a18ed120e2575c42a880d111602fc7008def020203220e5c0c51d66001c7a18ed120e2575c42a88b9101a02fc73584bd2be238046f78e92818b3b440628e2503960404700890d018a38945668431085a54d479b80071e862b3e33785ee8397072c566ced102c20a64148890d1c012a1601a81bd019924369448e7c8bdf186c9348d52839703147128431085a54d479b80071e86072c73e8d53006e0c5e79f8840839710c421695351e6e001c7a180c51c4a19bc16c8f1f062e3bc49448def03963a3c7a2880f12064bc218bc42d085e5404a96947b1e763d144868e4e84e73a3c40789030d19072e218842d2a6a3cdc0038f43018a3894445844302c209047008def00b23a3c403924d0fe23634099812f0ada3ceca678e4e818b001c7a18431085a54d479b866f05be0b6c78f8e7d1da2058414880bf014e3bc41a580071c4e3d0a003c5ef07fe3b44103820f0862001c16e82e91d6641c471280c51de254b4a3d8f451c9e07ac1b381bd17b5031671283ff02c210b4103820f085e10c41eb8ca906ea3c3415b93751c9e07ac0de8bdc800f17bc768842d086239f400390710cf60b8c16b8e25018a0d941a59542818b39f401b801f02c20a441288839108220345668ef1018a551473e8037086210b483895351cca3cda062c431085a41c4a9a8f370146110c1ff81610482081c2178e4f266606f409780c50fe20c4c1358c00800f39f42f7842d08622a1475995350cf60b8c79b82d71c4a110c0518e25006e007c768816105222b34778834b062e09440e58839000e21141394acd885a10bc19c43179c4a3b442168431069632640b08291006e0d2c1288839108a3c1479a8325168e380418b80fb020a49fc24c8f38862f20f44308841101a0c5c20180c4950b39f41ff842d08620afc17680bf014e3bc41eb834b193117be76881611e3e0b847599071150a380402c829905d60b9c7128def0bde39f2542ced11e3e0b840b087d304320bac1738e251cfa2a144458037159a018479a911d2be12a16a9b80bf1cfa00dc44581610432081c2188ed120e20a4456680611e6a57c454284c71e1a3ce409382bb020a2ad2566ceb302c241c41488276950b54dc838842f086257c42638f3918f22b3c2198f1f1956041456683a9150932ae1758e24959f0584217843119562b3c1ba8105014e3bc263cd0d32be2086410391af098e46d415c82bb1cfa3b440938f0d086631e478f82eb1e8546d6af884c700d2126c10c82072df146beaf887d30432464e27688aca1a757c43e9821921a6447635d88aca1a7058410c8207085e10c42639537024e41c405f8cab014e0dd47784c798f821a2486980fb097a1f4c10c88ad1e6e046c712803718f1434e2639258a0e3058417d8eb2a0af191424d82b90c5219ac3f586c0a0a7011415c8096a09741c48f6852b241d2a66115822f15310fce1f995aca01b1a8cb414ffb874e) (q (ReplayFast.packedGroup 6 0x5ba096c34b04b220e409588cd01420f5c1648e41260e17cc7af8f55065e1b5c29c8579025a14720acc1591d12002477f8f2b00063dc402f862b007e18842278e2d05820b8c75c83d71c823d7c36b85410e29056674480091dfe3cac1a5805f007e18840018f71089e1dcc3cc80a71c5a0b0417182591d7220fc1eb88891c8210547af81b70276150490d40a79eda3a240048eff0696017c01f86210f92083c12c8d8f1bd221047af8e5d101a533c0e185892a6e3ae202fcf751d12002477f835300063dc40b0842d0862017c0538e2d05c63ae41758f2b07ae0562053c0031ee210b479c852f1eda062c0538f2a83173ce42948f5f027614840048eff007e000c7b8842d086239e441c8841119a20340c58eb90cf60b5c007809d034305bc0db80cc831705841618edc814f079ca71405f9d12002477f83530c42000c7b8844f02c210b472e82c10a6a04bc4858ebf1eda3cac3cf8421036e3b74148926c801310b4217952d1eea00241b4945b1cb90026a818f5f2a5a3dd43648529089e00fc3108215085a0864103820f085e516c19c8e5d0aa204b46728cff1612072c6574003885a10bc0018f75001253dc77f400980063dd410a8219040e083c0048eb900be029c744863300960b94795818b06860f6a0c5c2e5123a3caa0acce111931029e05388cd1072186401f815904b1029e02f80091d72029c7448f3f0ce205841eb82c4814f017c05f80091d721864227824f007e0b040ac8259107e222405381b703c607947958f6d07ae281a053c0091d72186401f815904b220f4947805f017e113c12782c100063dd47f68773014e3cac1eb87811c824c1c7b68f5f1eaa15e4a67415980be02fc227824f0582002475c803f0c3208542168219040e083c1a583451e5632bc0f184211c661dcc6dc8254814b34141a588cd10724a6a02fce2d0072002475c86190d12017c0db82f302c210b421087731fda3b7447d82fb2cad017e0b094f3100e233402ece112bad00260018f750c32113c0b08215085a0864103820f085e1f3c21895351eaa19bc0048f2b00be01740db81591c5a07ac05180a5019a3a24403880f26da493445284af08b615b415b94cf195e159c7af8375068613ec6734159886210b4a9a8f55017e0b6c74482c1069637e46f8405f807200fc71682db1d1101760048f2b086210b4a9a8f5500063dd430c8161042a0864103820f00ba017c71680a51d124db415b8caf06ea0d0c2a940a5814619bc1a5929b276220e4420924d101a12bc066856d0816533c7208f5e80bf00247958431085a54d47aa866f02c20b6c744834b1dba0a44713405d80123cac218842d2a6a3d542278e5d025e0d3402e80bf05b60b0202ec66f1c5a028c0de80cd100e202c407924d1032240c257815f24a255642b685210ee616f47b64009886210b4a9a8f5500063dd430c843f02c2090421782df1c5a00e405180091cba04bc02e80a70f3a3db40df853117c6300caef826b272901760018f75086210b4a9a8f5502c2090416f8e2d001239743378619014a39f47af8ded042a08642118207041e06dc0f68539199a32bc1ba81a1068e0dd409780a3007219bc30c843f04820334403880b101e04ac92685f50fe2206443f8903065212bc73587590d9a017c02e826502b249440d186a303160f1498940a5886210b4a9a80091cba04bc16f8e2d00063dd40b080a50f3a029c0db826d04e209bc0d0426d886210b4a9a8f55014600e421f816104821fc440380cc834310bc2188cac814f10b421040a59cba38b40b08207041e10bc21881ed1eda06fc5f1826d180500267aa80031eea1f241078e210b123db4a678f5f0ade148c3fd4003885a10c400185210a5214d42978f5f1cba3db4a81813b1dfe02940538e890aea3cac0048eb92a6a0b7c7aa8a951c5900260538e89007e000c29085351cba14bc7b685291ebe04eca818eff014a1b2c30c843f02c2090433882591072233409585f50342564c0048e11058d06860b0826d2bae06822bac0a71d1200fc00185210a6a39742978f6d0a523d7c09d95031dfe029436586e70c321a2421f816104821f2421687c108620ffc3be87ff0f4620e441e812b251e49447aa95371d7219c41eb85750bea09b465b40a7800614a47af85351cba04ec2978f6d0a42029c0d0d4eb1c59029e00185351cba14bc7b685291ebe04ec29095d31e561df4a818eff0c32029c7aa95371d723fb49248d04814f000c29a8e5d0a5e3db42948f5f02761484ae98f2b0d12540c77f80a50d9610fc33786f8814b0d4c1a789011d11000e30c843f085a10c40018eb92a6a3d5433780a51c5a00e498480a311362294450924d103a210c47c84af1cd612f40538e5d120e3a240d0836705b23caa0d0c8c90cde05841208ded0846068477f95031ebe1b240988503146e15c458185f50df6057438e94b30ef218e446c41a182560904365812f0bea1fc41389592814f210c0b082411bda108c0538e89009e51ec77f86cb0bea18fc31e86391e9657c47038059001604cc0d08b930df61bf43ec87750ef64f9447b4b938c52085410c8207041e0d241edd24b056e32ba053c42d085e4a6c1a98f34814b0b7c16d8f2b1b9a3a22001c0a500063d147af40a58ce218646f68161084639740539309014a3cec77f40a79cba19c430c844f1bda058421180a71dfe) (ReplayFast.packedGroup 6 0x1bfc382861291bf00fca5f845891b3502492748b388263582444c42105e521fe01c8456856b0ad4a6548518e720f4a405c105037a00023ffc72b07351fee3fd8311061e2c2a3fdccbd062a2b523e0c5bf0b7615e42a8450f8a1e16ea3cfc5472c15125630484948eff0c541878ad2858f44841638775a1da0bec890475981a638c237cc6ab011d1b3617b80b105dd1a4634e82ee8c7b0a7431cc6212a8d0b1e01c80a10192201c40788cd114a0b1c2f484568b7b1aa4bab457f81da1aa48c945758e52159a2a9d41709d60814456867924b1150639a94108a73450c1a89042892b0b3c357447997ba4d4a211c85110be0c6a20ac4b9064a3ad21edc6810afe12e21e2c4c71a7d0ca632c8ca4864b357c9c384b4859302dc26584b4858b0bec62042c38afe2dca138c28b262a01ac185426f8086019c159809684db15e428e426b86a60d941b490468397072c1a883632319072e82f834b209d070e13d830c8383165ca2340df8d5211e426a40c581be4a2a02fc00f008201149e3405d8752504a004d3050e1d000e0018f7100123a2402f8f2b00ba38b416f8eb902c23b7430d829105f6593a02ec05d1db902962a1969a80bb000c7b880091d1200dc02e8161085a10c41488d5310722104466880d04ca3ae4a9a8e651ea9002602f8f2b05ca38b40018f7105b23ae40b08edd05f6575c42a880d00ba53cc01692891c0d000e02f8f2b00060b9c74440038006001c316805f1e5605842168207041e02943cd84211dba0bac1488e2d006e002403080591e96381c24a95170a8607b2052c4311eea070464f805f1e560b84651405d80be3cac0b0842d086206dc210805d1ee20b84173879b1d723a2476e8f7503820bec64f405d80be3cac21681b708421dcc0b081c3018a3a2430d805d1c5a0b7c75c80a51db901760628e890c360174216805f1e5606dc21081c31eda1dcc10a8219040e083c21781bf27621a4472e890328b6210c77f8d53068a38cc65740c58f920174216805f1e5606dc21087c10d121e847b68003000e0b9471681bf1cba152404d405d80be3cac21681b708421dcc0b0879f0f3a3dc47ba8617018a38b40e1868b11f6240c466884303963a2416c805d1d71099617d95d68397070494d41c3885a10c4338866f1d7254d47aa41c1885a10bc79b40c5885a017c79584210f3a3dd43cf8f710c2e1dcc0b082df05ca3ae47448edd0ce2029614882fb2c9a1a2a02fc003000e017c72e80a5018a06f40e08e2d2a0a3db2096c1ef2a0a07aa062c0c507fe1f243e0812d02b31a743d3412d825a0314052805f1cba0ffc0018007085a10c4a8287991c5a3dc401a81591d120bd494d953510823d544068e6482b3000c00380a50a862e72096c0a500be39741a6952d1dfd0316052805f1cba0ffc0018007085a081c10780c52a0a38b40f581bd014d031602f8e5d07fe10b4103820f1eda07bc0e080a7a9ca303c5d88c06814b017c72e842d085e10c47ba8367025a3a2401d861f014e096441c883f108623e40528f710efa22cc67b89f719d6329c7af95031dfe04bc36583d70189029602f8e5d1eea0d9c0968e890076187c05380a504b2210440d8003000e10b4a1681590efe3db429b8f5f24ee10440c5c40b19d9056673f8eb902c210c47088ca6814f04b4744805f1cba3dd41b383ff0006001c3e487c10ee61e943d1862d02b2487405385371ebd05663e483ff0f821e8c3d28773025a3a2402f8e5d1eea0d9c0018007085a081c1078e2d03d606f45f888df1ebe540c29b8eff2a0e0f5c75c412d80be39747ba836707fe05843e487c1040e083c218812d0f460b741748eb91c5a3b7417d81bd03d62f6a096c05f1cba0d9c0b08431014a0ba416d8f711d72387476e40a580be39741ff842d040e083ca738e2c80bf000c003805f1d1218d49b9842d085e516c77f80a51eea0d3c02f8e8907fe1f243e08207041e3db43d2877f19ee341c1eb84031d722ffc16d81f0814b000c921800680bf000c0039243085a10bca2d8eff06960ffc3e487c11eea017c7b687a50efe347a02fc003000e017c7af853f02763dd430f842d085e516c77f86cb06960ffc3e487c10862548ca758f710f4638b43be8cf7006e39e405289f719d6329c19288391086031670a8eb880bf3dd4216842f28b63bfc1a583ff0006001c0b082150f921f043e7843109f2159c0628f6d2a4615147b887a30efa33dc6838d271a56100c27d805f17fe34bca9a8e8c818b187c1ff858d0efe3abc3d28ceb194e243c131884304a5029e364852d0c3e00ec37e94d704b1017e1278003000e548c2a294ff05e900260b082e11d723e3476e4003814e397402f80bf0012000c7b8844f040e083c1738f2b03d603140de8eff2a5a540c7ba855126920d9c5fc40c580063dc400482e71e560b7475c83d7014e397402f80bf085a081c1078f2b03d60312053c05f017e000c7b8800905ba3ae40b0842d040e083c21882e728f63cac77f83d71dba0bec64c8cb3069e5cb42078f7503e21e6465b405f80063dc400482e91c5900260018f710012017c1758e2c80bf000c7b8800905c23ae402f879b1d1200fc0b0842d084206dc76e8bab1af5002602f8e8900123bfc01f862100063dc421684311e560d2c0ac80a704b2210440688a3025a3ae433d82d7001e027400f95df0a422a140668e5d036e)))) (q (q (ReplayFast.packedGroup 6 0x12bc256856f097e431485f88fb08ae114c01c8521120253ac7fb48fb8c321aec8634257889611348ff852b20cd033e0678a3b088e112c12b91e50892597435d91ed0cde25741478fe1089a47a48f1843d138242dc15690ff048218fc47d91ef0d92185c95148fb84ae111c224895d1fc20a3cb2e86bb23da112c8f2866f138242dc15690ff137e478c307802713761dcc34788fb108a071c1b98375067a463a4ddc9bb0c1e17f438749c1806227024dfc95d051e111c12b8fe10896479422491b1056e42dc01889bf2cba1aec8f6866f1383186c74249bb8cce257622382571fc225742fe801513760a7c92590b684af095c4dfc0cf14752586225844d217a15bc8614957a1660a7c7ed48498c321ac6933845688a3040405186191fad095e30785fd088e1124225844d2cba258412b8489006647c48fa86bb1f963c9c2908c390a56339c831425792c2095c224844b1fca3f9c358845112ae0a3c1568faf038e21249478449088e597435d92811f9525be2198a708d63112c7f3844d1fd6258422484472cba1ac414786bb1f96272c793936d263e3e6a358c4491fca2584226896f055a37b49a78e4b0d62270423589be92df112c7f384491fca095c223965d1f5e071c424928f0d763f2c30c928092c3095c224844712ba530c4b0896f104a288c2448faf038e211441c8d7a944725bc2249101089647c422394c30c422584b2e895d0d763f2c33792691af525be4b084470892597406785fd089611344b78cd10e9a1aec7e589cb091247c461c8f269397112c2268feb1fce28bc7f9496f888e1124a61862112c259744ae844b1446122414f91f12372272c1ae835f068a0d5c83191fb23224754aae83e707aa25bc8974a23888e1124a61862112c225742258fe71fa60a744f2835d06be0d141ab8f9b1fe63f247ed955d07ce0f547d9896fab06095212bc449088e007430283731bf2530c6f8825705160ac4511896f1fa5095e22484470c1e0dcc013833d1bf2530c6f88fc908963f9c31089612cba17f46f7825706a6381c7f94df98c1e0dcc013833d0bfa00549258ded056e37ba6f8c4490912183c1b98027067a464422591f10066111cb2e895d0bfa0a7c6f88def1bf20d4c8fd8e078e9a1c4c35d85211e4e3f2a6fcc449089647c422389cb2cb937c6224848906e60074302828b0562288c8dc896f873e0ea44b74257889a3fac09986d108963f9c2248fe5047e2574305843d104a3ebc12b806110721fc4422812b0156028c782832f1f663e2c17c83d52a7d37be2248def091246448dc8375220137be7e48fd306ea3eba6f6c01d0c0a37a6156828a93971aec8fc866f1c4d271e4669306936315443ce854c92c300cc01f8fa492bb033c2238449143628ea4abc5fd002a492a412d07905225b9a067c825019e26c426c84ef09e619944b0895712ba1f7c53883bf2c1126c606789b1062a288a4d8c0cf1f7e01f4013801d004600544bd40cf8cd2033a4d6c62104a925ae01394ea9223186434692911221255e38c871d2d52255a49fc7c30f721d42067c825019e29c44b583b51359033e26c8449089a13bc2798665138e24fc4e582310fbe4ed432088eb1382245472580cf1361071e31f81c69b9b111c2268db9a69247bc839852b2421363e0f385509ac3112422586a909d61342538c027003a008c00a8d8c8b47168c4ce438b87160a2a39fc22d0e7d268e2c88a54933b112c2268ec48b3f26742cf859d14e126764ce8599134523f642f88fc8f0f102c3c346b18d62112422580f709ad356e39496a89a5f48348f58529242533ae223844d241a47ac295906e99cf4db43338712999b0ae49b64ca38356514246ec0f7243d10561b290a2843f328c64241878936087c6738ae3297a01a42248ceb1a7e194491a864d030e588446e8d65199a10542bf4d2b8822029a607c0a7181e53d220acf950829237610f849b19d6237457193cd00d233346ad930d282a156c82988f69a0b362c18a8b2c99ef2ca418a8d86819710140654ceb843e5024af84ce79e3650247b44ccd8936026265eccbd06ca072a65eccbd205e0d3c8114cbd869a0d9c85245b18b6216fa65bc40b2c01087e24d821f01311dfe3bf8cbb06222c1a659c6db0a3930f6633831318792c265848abe995b1b043229342994f0edcaff4ca397aa59b4644464d8c9a1cd4a854c99a3ce482c29a90689757089c2c9902a8faf10143c343ad81da13b4093421f97562c5424d80690c8a57c4680934315c619ac2769057246e1f5c3dd87ef0fce156c04b80ed024e08d410f96cd05ee0bc402f83ff07ce0e6c4918def086e224c44a8c99104623bc1d68c89190e4b845ea43ad861e330c65683ad16ed3266665830f1909301eb1082d697ff1674113937e97e31934394950a87db1a0c1f682d697bb15ec3b84bdb98fe3224625907517a92eae5d584ed2be12eae24d806908921fac57186c10c8a57c4a8580ed17552b8e3548ae2975715fc33c87eb0ab62ba4b6681271a9215d410386df1e192e4e034855a8ceb19d433b87d496e705e41d8948e961331a41898c3e935326d449e831313512c0eb90969495ab311c55b8313186d237e31088de952b1cd4b534a07a0e640b41a9904c92175024b92890a93ef12e4456491d8bf25522487c14524e5242e9278308920342dc861852b205923de21082f68dff) (ReplayFast.packedGroup 6 0x13fe223826f23de00040ad860f004e17f400a85470ae246c4aa0859f23a509be226844723d212bc85b844b23ca11248f1815b090a033c21e861f06a613fc83085712362168c129826f1601168e226844723d2033c41c812b065a0dd413790fe8ae31214067801d002a140615d809689e308fc2d144af888e42dc22691e90896479422491e30002056c21e918f09e247bc27f90610a020d948e981e7095d1406223843d02b611248f1844b23ca11348f490b7231e13c48f784ff0c3e08fc000860f004e0cf419f8e4b1e2627ac4f7846f0a0215c480a85a3806e028c9fc4571888e009c830801503ca059a27fc6c90c3e08fc01d8907026220e442188c90a061414236846f106e12ae25587f089e3111c00084f120c242dcbb3815b090a033c3078027003a17f400a84490896113419e833f1c963c4c27f958d0ae20d748d883c7012d15c6226844b1e261b9c22391e923ca11248f189eb08d6279c2d191d3083235842b845a3888e1d348d8859f92de4592293c23f0c3619bca4c825889ff111c85b823f089a47a422591e50892478c000815b087a1e743cc91d323da0d8c30d866f13de27ac12c84ff08da5262278c547149d00060ad8485019e007400a8001012505a631094d4800313c40ad80cf088e1124225844d01f6000485b90bd21724c9c24390bf02363fdc01c80a30192201c407924d114a2404aef400181f613c40ad8485019e009c00e8447002a112c2268097051e05a48f291e90ade149c2cf854d02ce06dc06c90152c8a00042f48807249a394a2cfc44b089a29b44ce94511946160c53982010f7217842cf4527889a111c8f48027002a1484293816d20c105a60678015090a007404b828f01f6009c224844d0c4200fc12a88411146116c29085230a6247d4836848702d248140db811b2c8a406a278c15b090a033c0138447002a112422590c523d647dc9008621007e121c90384f101f6046c80e80a30192203c452845b0a4205b467544f1819e007400a809288eb183c2fe85210e2a3732238cd2b181d056e2388027088e0054226815b08ea18142788a590b461a7c52c86e713320ffc225844d0f3a298c2dd88d31e261d5c50945a39332279430780270bfa0054527816f0e2a055c2cd879d20dd13c630284751332279430780270bfa111c00a844b089a13c4527816f0e2a055c2d1879d20de41848368ec120cd13c64cc89e51476033c3078027003a17f40118447002a113435a854d0b5a1c3c278897b2652053c147891920c11ad6013801502cd181623a8027088e0054226860502ce1542302c027002a293c0b78dcc88eb009c00a841f08ea296430286b5149e05b46e646b5888e11342d7854a8c0b183c2fe84a78e1e529c38a4475883e298c20c8a130eae29c41ff823308ea1b9ca2b858d0b22328c52a447594e2107c53189e507fe111c2268475073a59ec966935d149d11d63078027088e112c23a835f068a467c90191ef067e57741ea83e71136271c89a44758c1e009c223844b094e46c419f95dd07aa0f9c44d88cd08e915c64c689f913de27cc2b888d2894f461c1a991d088eb46fc983912082b711c4253844723a6577445288431c92227c947881d1136229c48c828f007e11348ed844923aa009c00e80230c0a005435a815b23c20d7c294890706a6469c527918b1cc2152c2d990fb12f616342d78a6308ea22dc52c415b8c1e17f445c8a630e2a1c3ca538a5902b6328c4d191dc82b7148437381b7089a476c22591d70b1a151c2d4905d14aa04c40ad8571045a515a35ac44723a639243078027003a17f40118015133221548f088b90e2a1ad42a3905d029e25ea45cc44d23b6112c8eb844723a61dcc92891df0f3247744ce922490ab009c00a890702ce4172253c4a713ca26642068a70906b1d34ac644af888e00548c7956d20c1129e23880cf004e00742238015089620d425391e51232577414788a5108639241b2834b06c6480c8ca84af20cd20d60678027003a111c00a844d23d22464aee828f114a210c724836506960d8c908919b20da12be5b0816d2652151c7c144a788e212bc4f2823f0c1e009c21e84470892112c226835706ca0d2c1b1885520c241ac82c90630c42577419f833d1136228c7898e4b0706229c52a8a51206613fc31f88e3094e20d242ac58d0c1e009c00e8023002a1124226816d12f616cc2a385af14c6467c52c833d116e392c52844af99464894067801d088e00548f589192bba0a3c45288431c920d2c1b1919d20de2d847c1932888e312bc42a90b3089242e422590bd088e42dc013801508e23fdc05188b9100e203c92688a508ae24062f480a3095a12fc47d90be91732a140669533205911c6238908910aa112c85e8447216e0b8c86386190cde1ac242ac447216e009c00a8039007a3fdc8168167039e0794a2890c512c22952257c447216e009c00a88b9095e11c4844844b217a111c85b82e11e4e431a257c027088e00542268521264e24040b781e7218911c622490b9089a430c22590bd088e42dc3078027087a090c0558673095e215498383d5067e428c1eb90b312ba11c42909327218a24044ddc027002a554a238c13308aa226c92688c90fe212b423894dc92bb111c85b8027002a22e601c803d1fee4ac481644af889642f433980ab089242e422690c3088e42dc01388a31172)) (q (ReplayFast.packedGroup 6 0xbd44ad80e1045e042c8688295211d0bd647d8025003600840098233129a0384085807d12f509ae47d82f9061e26a457380d91309072e21c93a1126d07060d488fb036e285c53083f50382066c50789b3142a167422541c1835206dc50b8a6107ea009412380130382221444a89270396283c516875729461f6c2ce878504d6277c1a9855684d70d544ef41cb91f6091c12587dd044a4fd41878ae705de26cc4e280bf0d124f2a0e0c82d035206dc50b8a6107ea091c12581c1145a1ddca4e41c1905a0934123824b0b8e4fd44488905038228542ce949d2b2e02fc0a482f50d121e2437389dd04d6072c84e41c1905a07042e3c8fb061e2b9c77889c4838307042ce8a568aaf059c81344c58b9222f4a6388010aae13121fac1b709ea183a0e0d3f5112224143ee819b048e092c3eb899b1c6d06a60e089cd133a2834126824b07ea06a44d388fb04c628d4187824921a210344fa41c1849a092c1fa81a90382171c4c9840f131526eea8c90d4934700e4a7945c78382104450f43a1800218442ff860d0c0e30720e0c8fb0b8e0e8413181c08b8f093412583f503520fdc3a9899d036623ec12389fb140a26bc4c7830f044a165c4d143a1849226740e085c707420f2487241c1849a092c1fa81a9036626d44e189850fba08940e049a39c9e266c9f545c7849a092c1fa81a91316092c12683f70ea623ec2e389a3143e0c3c11293ea934706cc2cb8a528b8f091c12585c6933b0934124824b07ee0fd43e1966693371a2405f82f49333006c0098090931b0a6c840496f81c604424b5c51f0a9d25864b08a7913421654537496192c2267c2c7899a92c3164c2cd8a6a92bb02040418934894f18442ff84a6925f277c4fa840513b924061de8c6e91f7274c479c24904964b52384c709125d23b62708b628383091c12582ef05da1a2405f81c091a71a74505934c8f6b0934125841b2679072e0a4835503950076126824b0832007234fc0d915cd16be70c837e8397093412381cb216906ce0d9869e846f148430a846718f107b611b85af03d9130e23588bd11a2130c3da960289ff13fc47648b98c8e0acc992486d807a187443648b781da53ea451d6992b1252ca434c1e510ab02cc19b463f80b618fc14c957090a736fc61285971b7520de6878b6d19f11e7e2078c328eb700043b4876d1a911c8e1a98ce28da3102c68346b599f62ec46ac469f849a092c3b783fc8c1f282c573460b8b1616143b185be8c0b1814207840d18691816693841117f117f66468bd718d659b464845e9831a3efa2d1c61d08b1167e35196f08ae31f8c479446f8e4611ba293c0e309be4decb74450195261d6a27fd23f11c113f63958398895f1d9420d933081971d5c11980ca895705e41d89443290111d63f083c1155911be27d90a085a308cc1db82d088db08d406c8ad688b7103c1db8898889b1a8c9b0444b861e4cb2224c3bf2cd9028e36880a2888f1f74088443d88d62cba193c41128d25074a44426f84221f5212bc54702d908fe3a6870e8343068414e82972101068684a829321b1056e3958394819f0dd41968869248e071a051c13307ae0cbc4299306804f121c25f887f250e39aa00ec1a907e9005694690ec800300042fe8015003a492a011c867119a3e7200ec0010572033a000c0cf003a00540ad84850342000401180270126033c22482bb2372403c2439294804f033c00a8485003a025a011c00102b61214067801d002a008c28090ae8047068401c800102b61214067801d002a112c049809701f60a3c15d89ad062e46fa000c1a10002056c24280cf003a00542248093012e03ec147823f004642e4310803f135a210440688a3004e3a3c80b4027889a11248fa802708b6148429594eb20c5008e067801502b6121400e809705660a3c0d084870146008c8ba9019220642fc030863f0c4200fc1d282fb22620b7c4b791d88147056c0d08487047e033c00a8485003a025c159809301f600e412b80a322ea440c85f80c929de35ea11fc44b22d625bc11f4023819e056c242801d002a024c08d809705660a3c0d080230c1640147fb8ff90c4200fc4d680610c7e20e41d2884505f2280c0e382d706ea401c1f3896f2025095e067801502b6121400e809705660a3c04980fb0342113401c80a30192201c407880d108a229442089ad2186420447d957f038e577c816837306ea14a4851922d219108fe0d08001089642f48eb8621007e0a7412a88411146116c29089bb04ad06860008027088e005422591e5216e08fc290826f087a11b480a80370146068430784470c36187c8f6832723dd11b611f843d000214844b541a184b2210440681a0887b056c00084470892478c22591e5089a47a485b823f04de5d9c6e685210c1e17f421e8447089a1c4c1938d5b209627ac23684fd0a4d09be290844704de41846e6847506c61e748e9426f804e00540b6423f888e42dc00084af04de47bc11f834b06a2474c3cf9060847f111c13791ef095e42dc000815b0956186c8f6823f0a8e27a211fc447047e1214067801d002a5d9c830846f1072366ca5c446f889a111c8f481330da2112c8f2844923c610f4464850308de1fc405580a3225a0b8c80a44ab889a111c8f484af02661b4485b823f0896479422491e302b610f427f976704b220e44648e170a0611b423784ab0be9) (q (ReplayFast.packedGroup 6 0x10ac21089df07aa06cc18987dd27ea27b444a888f11221d542cb8f2f111a230c42c88f5120a1e1430b93b3165e0bfc31d86c50aad02a630885ff047a1c3c33285ff0c2208f438a86e70fde0074126801b0c0e092c009847f0152177492a858d0a86108410080932cba0ff4523897714321d4c5ba43238036004c049423d849a091c1d58fa90153282c35d934c80c3253400e841f094e01844ef80a9269a1aec00e824d048e0f7ca1740a98fde521c00e406180c2007420f8a6080c323ec189801d07fe1f740878baf112a223c40988c310b22204470802d1492007420c81b707fe23ec11e9403165e0bfc6588443015619cc0308a1113c653cc3ab880701521fc419183e094e318aca2e4a6f8c4a1c52536c0712b6929aea8c84b90d021e9a531c0f5005129661fe821d06064d922bbc0db01a62682113c19d044e15da52ac6790c5a19142498463001a003c24084b913e61d9c93d4317820200c418b8b4494a30adc97444238846575a282c1310a09293e30385ff0cd528ee8818faf091a43fa519c6590eb61d9c0da4a2f8ec61e8a511c53b2639285e4968612942716842f08203105507ce20f81f2941b191c12486250e96498c66988d78d06184a425c6d90c6653f419d801104f6492a324c64917d91c264258f0488df1c2423746ff876e235ca64400180021bfa504c00128a50ca60008328892b000424a4a0580023662380c0010e01280e0008da293f3000460e44b1800212c23b3c0010ecd27ce0008e28835f00040d749ef80022f920d2c001034927ae0008b4a93d300045a949e7800232924f2c00127a927760008b7093b700046a449d3800235924e6c0012895272e0009740938f0004a2049c3800252a2356c0010d5926fe00094828e43000439049bb800231624d9c001254d1abe00086ae8f5700043d549ad80024baa3afc0010ebd2696000923a9343000491e471780021c5a014c0010051184e00086128b5f224c4478879110216ba4cfc6df0af6147a4cec00124c61a0c380499b8ef61a3a4ccc36111f2206497f44098812422a4c7c01d0f6a107c4c8472380761b2c391486b849a091c124836910d5261621f887f00724e52137c20f04dd1ffe12682490ffd200611388008faf17ec3eb40278c32009a12bc04304ad259e20d93f692770ffc65e49378822393a497c291152524ae2e78f9682131d8c084403f807e35ea494d5b31799249e0718cc6923f0c4449547898fc21e22460c0b12ea51a7e308869e8c9b1cb432648bf807e26b206fc0f501bd070e35581c2912f08cc54c485d8b962d1a42dc00105f223ec9a846cf8b8a1b3a42bc227205521162038ee090031f6ca1547d78c065c523dbc3bb289d1e261e097348eef0f04b16469f8e5e4a72348c3b52dc9193630196ac8c731f64b29460f8782549a2e3c61b2c99155e1218856894b10045d8438187520e02225d3872c790fde1dd962687eb140483b908d05363e8211fc6110bfe08fa085c8bf021628221d5c0250026059a1bcc85d10b607fc1bc87b6803b092c00e82470d210e861d5859d07410eae4cf859113410e862cb8a7883971d4c3aa87572e0d042e1d483ab1301007650f810b039600741248247057a199c1d083f5089627d21fac611049a091c2ff96d687432b9c00d801301b209ae33480928397042c50f801d048e092c1778ae704920af4a68828f049a006c30381cb04d60e841a283f521a2455c1ba8e49107221140e39159093612042a083f687eb072c0858a1f003a09ac1d08345048e092c1778ae704920af4a68828f0c22093401283f521e6392441c812b07ee0dcc2a08395065a43e498b85210c72121435d864d21ee121c87a43f7917e199c46043f5868a0a3c47d824d0492181c125837505f644947248839108a04ac0e3832d224e44a424d8c190726276a1d0c8fb048e092412583f7211d09ae47d8249049646b48a2401d94c209ac00e83a1081e24ba1d0cae704d606dc3ee839d048e092c177868913c60e8425287570f0624a444b83f5123d129600e8a108743072c47d824d048e092412584a484d70e74225826b13c6072c123824b05de23ec126824907421296913835307ef421c17d907c8743592c44889050fba1a241d0878284d7112c0e5898b04d60f1c4c7832107ee2642135c98b11f618442ff824904961c3c13589a48897103c208898a88731fbc96143f7803a265a1fac22f045624d406c89668743093412587530eae0fdc50842f5849a09241e3815a84d71bc48b090fd05f644aa0e5c8fb049a0924125911922720bec87141a982fa277a085ca1f021612940d488fb048e092412589b9061e072c57382ef01b2285c2bf90d1211e0a5435d8fb922ba57c48ac84bf1491072e4dc810b035223ec18782f5048e092c1778ae70036092400990d1211e442414a867301563ee404a88e529a2126c242915d22ae28cc8ac41c1927628b41168972821706a40e0810b0396264c4da88fb0d3e252418882470492092c1d041cb848e0924125826b07ea285c0e5869f07432b9c17789990d7657241d089bb21220a547dd43f584d6008430683f50472456ca0b84b687eb09ac123824b15ce0bbc8ad954d2a32282c2d287d2821706a40858a1f05eb29842028a108397273420289b28217287c53081c104d623ec12382490fba072c44a881313722b9c05f899701b2) (ReplayFast.packedGroup 6 0x522444a888f03fe54a444081fb199518463e3821107f2106c20c83aa8c1b085c2e587cd073a0e5c6a6839f1a35181e2b78ed68bff04a459345dfaec2304a2eec5cd076a11322abc5db0aae17745c383bd0cce312a2eec3b50766199c5b345578bb62e9467d83b90aad176e6558d89174a0eec67d45578cce31a2293c21b042e08241088cae89d32cb42c88b26894f525c6f2444d9b0a16446c543f59912164464143df802e02521ecc5cf0ba2345c689846b1a110eae2e585cd06de378c6ed8597185d0dbe1b78c330b2230b21d0cf0306aa3dea1bccbc50b222efa1b7c5930b3a377a03cc5cb0b9a01e468f432386a23a2a180c5cb0b9a5492168c5cd05a20bfe17f859b12c90bfe616858f18510bd679e94e91de50b462e58c2f0b96557c6e7426b9baa5642076c0ed09d24efa11ec3bb06dd089e1158af4839719744dd86c10cae274a0e0c7e7281d05ce20292cc82ab003c97d414dae1e3fa2087c62914a10336098852b0a05024e312883480f35bf468d406197fa165c696401393c605cc0498061019a007412680250036091c2ff8249002602440e0814d021e24f44b489c900f20eec1e9908c821f043c14d83d302a9070604981c082e719940b941c191f60be4303417381262f8406688fb05f205cc303814c82e7024c4dc895d1471024e333809282ab23ec1268247049205540b982fb20f643c41a990e08127024c1e6801b0026072a049c669049209342a08227003a0ffc00d80130126070450c89771486253c51e41c1819a018400e83ff038225244af8935129e25520e0c01d07fe070403f8973130225f4117894a8383007447d824d004a091c0098ed9029a059c0f3831303c61f4c5188a271efe070451681050c81089e00d8013073a072e13596ec83530da48224173849a091c1259117210a0d4c891410f849a091c124810e80f312f48bf807900fe0d4c1b4861f219a40d40b3816d03c614847fe8103227e095446f88392276229c471924122790536126824702990556126824722aa42341a99136819b0334030801d07fe1aa40b981a9039605544af84d9194e25220e5c1a9019a23ec3338557127906a606681a90cce0eaa0d4c0cd11f60c4c0b9823100c21aa4123824902aa13642738a4f06460af41ce823c82e701840b988fb12b60c4c516417389d6089a066c0610d5206a433381550396018435481a90cce055427380cd048e09240b98323057a0e744a48231047b28c4320824d0492289cb0785410e3e27ea0e5c4eb14ad06a60668061049a006c1248013137208f452780950e9a06a40ad81cb13f508f6354866509ce05520d4c24704923ef40d484e70e9a293a066c4d9019a0184113c01d0c22008430686a90fde055492c8a710bba2d242d0820513ed033626c8061019a1aa43338154839723ec1249438819b136403082470492004c35481550cca1d345bf80cd07ea24f427089b68353091c124850107664232066c0610d52055433289c5019a0ecc5164155803a18442ff92fd1bea1c3a066c9c512b601840098b7f147e293c040874d1f6d018603080cc829b3e84a318fb4821f433483b835321bd033601080250036004c6c64061821e253447d831300c2136400e8611004a17fc009841f019a177cae4942f094e119c526851d03ce459a087c94d00c203344a6899713c601840878a4d0fde1364012801b0042004c4bd8c9d0bba29842c685a1064e0674529410f91f60c4c01280130a42055c0b78611049a091c8109035068a0d4c81b85390e9a53b2066ca4909be295a054d043206a0d4c810406180c202a4066810f14ae05540d482310b8623ec070801d07fe10ac4998a25141e1a8c0d987b5145628d411e819d0b264fcc3ed81cb029a52420d4c01d07fe23ec18993990b3a164c50881b30f6a29ea0aac01d07fe23ec4c8898f0366269c4c983a106264e620a6d05526fa239c1138bab0cde23d437a814c821f033405480611272256c0878946829b1bac43584a902aa053431d8aa0821f06cc4ac8593033a00741ff87b51292258c4a087e31aea4df41b08baa819b0f54054801d0842234c054c0a900c200741ff80cd12b621cc4a440cd803a03340878173083e29fa0b9c01d07fe21ca087c01d083e28d2066c8fb01c2093412481a914ae170c11887db019a28940e589fb0d4605cc2a089b5144e113450c85db0a4e239c180829b0cca190451840cd8fb606dc00e83ff11f64e849cc810f112a223c2c88813118621644708a49005a23eca0182ff0156542445d880f019906a600e83ff11f606a45168a650fba17243518baf111e216448f89c505a2106450a42d1a98e1c7c3338a7c835300741ff8873003a28940d48419141d06a647d86a303961f6c11885c301c210ac1268249049606a45188667136a098c48f90cb219a0f641bc40a980c2007447d80a906260eac5128a2d0b921a8c20c841f141e28d44ef87570fb605cc4fd817d0cce28c20b9c8fb08560934124854105ea289c518871d26b64ed2054c01d11f60934124895b12920c3c20c841f127a251c4b189410eae02a44a2854105ea25544af86f105a102a600e83ff11f60e7c190817311310186030802100260f7c0544607875626a42abc30f12910f7e34e80dd269902a603080a8875723ec17c8311135102a605489e2847b23ec35185c91316088c4fa801d07fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38d47058f471ef63b94303845086030c8c132c74d07a507fe191810f0b9e17341328f8f03fd09960168eef06ce391a0ffc62906460adc925800d08aa012c944810f04be15bc13283671e5237fc7908e231e4607fc22281310a5a187402d84591136229440788031d62547c7928e931d9d09963148323056e492c006845500964a24087825f0ade17342e88e4d1be639447078e551cb61874294848908b2227c94783011cc63de416e8e571c7e390c0558264860318743be92511fda55e2016c3010436085c1048211005a0d3c1a6834b07f20e8c65743f987f2399a1d1c74d1d160adc1e9402d9e5a0c0410d8217041208440168cae86470c04293402d805a0d5418f87d104360c8c9448629056e0b64172825f24960b9c185800d08aa091471a81490ade0e847618ee51e8e382c3038619014209960808fd6848b01e47b782170f9a1e743a6870f079e180c9e0402d9e5a397c122830100f23dbc7d183a30bbe3c4473b844502664a2417385dd1bfa0b9416c8f191d36387c7568ecb00b200b4050943304c9177e1d1810f1d1511be006944c87f33c740878e94874701e47b7943506a63dda180c3011dbd0d1e0278547284d0c0610483012512086c1d183f908de04842ff8e5f042e0e743e6839706024a241a385df1bf604040c68a89073e2a2a2ffc5ff060218a43e8821b0c1a191c156924b001a004414493cd29f918362ff86d90602085c1ce86290f9a0e64917833d0022199c925446f8bfe0c04314839d0f8e085c10887cd00960b9416d924b1c9a0fec1568347073253dc77743f9874617fc180862925120e743e3821704221f341ff8359068610cc72386d907f2012c16d924b07f60ab49f443f99be608241ce821b1c1e048408081f115150e8e104839d0bfe0c0494480791ede1f1c10d82170b9e08443e685cd009e501c2a394350732509c1fc83a3068610cc6fd860d0242386c0808b0b15de2bec587846f1619183603c8f6f0a8e172c2e6957c8747501c03c8f6f0a8e0e743e68217073250d49b692890b961734abe8dff0412086c0908e230202199c1d146079c163d1c2448f508bff085c1ce87cd0bfe09841cc87bf0ea248ba2ffc30100f23dbc2ff836106920d6c30385dd1d323a7409c81e72615181e31487d1043638ec72682ad0c8e0b64925830b001a0a222ffc3010c521f4410d8ea70bba0ab43238e6724960d640068f332b160a22180c5ff0c1a3a2c1ab839d0f9a085c180839700f23dbc303879d1e59181e36c80791ede29bc2a38e5e8603181c180460d86ba3a2a303c39d00f23dbc91694351dd239cc1a18e7a8bff3ddc1af8e8a8bbf3bbc1728e1a8b230d549ac406180c216742c88bfa8bbb18a415692e88adf15bc01e80331be515be728802f1c0513161ba832c88ab173c2e88454894f191c6f444558c8a120a226c21b042e08241088b81195d0ee614f89c0876711341dc83b3174511365b283b518cd07c610d8217041208440f843ab9c1212247a043019d160d7472f42d19c12122c7ae426b9f1e3d220b3c04302cd08ce2e785d1036107fe6ff84891e45057e01e815f25f211520fdc5cf0b9a3be47c78f5283eb173c2e68f031f1e3d9a0f8ccaf1c12063472f4193897e3d5a0accef91df612fc77b40e584661c7437f40798b1a07c403c87c70f7e056203cc1f101ca163410482110b9a17441b7941f00f23e0c0f7814906f208b40bd81fb0326208c44988eb089a52249f68dc909be2cb20f8c0e5043608242e685d107fe07d420f844d283e08cc3f181f11b8607fc21b889511de0de40bd909f2bfe5ba403b84d90bfd07fe0fa841f03f701e42e680e5089a0ed41bc41f183ea107c03c80e50b9a07c42ee837883e303942c881f5083e0ffc2e6844d0ba237240f883792c3619946d841f583e216343e387bf05a207fc1d541f187fe03942e585cd03e2177c57b80e504660c04135871d076e58aa0f8c3ff01ca086c2e685d1083e1134a0f8079094e08cc38e83b70dfe57fc6e484d909be4c3459640e58b96346c6c386071ad207c40fa81fb01ca37820fac5cb0c7507c630885cb1b0e346c3038d69080207d42e68ddb0b1a082410885d103e23ca496f860c81cb18442e585cd1bb6181c6b481a31b0e10940fa8d1b0ba237142e78dd70fa2086c20f8de30fba1b141858ccb01ca1a8c375856f098a1902375c5cb0fa2086c1858ccb1db60c3c3338c848d8b172c20f8de3080217346ed81a30eba0afc1f188810c832f0444794888c23172c3038d691b0e346c2c687c70f7e0b441d58c2f044a07ec0ff8de083f7100421285cf0b96375c38e83b70fc25d940fd888e8c0f172c6c381f51a3617346ed82110c0e0eac617841b26221034a8f8f290c1b15bc79246078b9618346658d8703ea17346ed858d041208442e884191f0607c459492df0626181c76d460d8f8e084440482cb26220eaa0fac5cb1b0e172ca7486111ad2346c2e78dd7084a183420081f51bc21c743f081fb111e10dc31dc22b178107ee2e585cd1bb6068c3ae85d11b8a086c2e0888111ea0f8c35182bf2712332a0fad4e90b9618446b48d1b0b1a1f1c3df85cf0b9a07ec6f1863b0f4a07d45cf463b8b96346ca7486111ad207ec6f1858d0f8e1efc20f82d103ff1c1c34e87a083f7100421285cb0b9a376c0d1875d0ba237142e78dd70fa217045e0817b0456) (ReplayFast.packedGroup 6 0x116445088f9114a207444d812b042e00b42e086cb011204bcac988f106ee0cbc37e82210852099c0dc93ef130a027c44241bb81921874108803d0a6a1164452881d113623244508217005e01dc01681310d9249dc54880cd132a26640dd925e84670b44064861d042200f429a8459114223e4452881d113604ac37385d1005e57c40f8802d056a3d34013823311720dcca5a81fb2a3e07fe0ff8eb685a3032430e8211007a14d422c889f251e4a5a12bc5f30959091603c8f6f1eee488c7b04217805e4a2410b42339d3e547c74b42179d1607c4064802f0b9e17441228485090e3da47a641f183e208462e885cf005e12147b48f4d005a0f62104d289005d07c601781f109423d720f8c1f10466084410d8217041232bc01787cd04ae3a2c31482b926720e641d74257848a0a7476f424592320322119c0c9005e08cc72f810f2ac23a2c7528edf05222462119c0c9007a00bc03b802d0b9617346f5824504ae3ddc29a85a311362294450812b103a23e415a8f6129d208cc78086cb0d9e52d44ca81431b750ad60648535007a0524227802d00f23dbc2e585cd09f249dc51b85510b71095e064802f005a01e47b79223056a3d84745852b153d0916064802f0c42187474582b51eed08ce06480791ede488ca748f7701123c020f8c66700f23dbc0f892231ec20324119852b0e9a3b7c064802f005a086c10b8209042232bc31e92891d1508ce0178aed03e201e47b782571cbd07c63df87cd0ea20e74064802f005a01e42e585cf1eee34349448d0f170a3a2c0bd8a9f0a6a2aaa0c9c06705664ef2091cdc71656137c6f040c99e82534c017c21b0412064c0948123032607c47a08f5d048a38240178e8b006200b42e685d1046638bc08182d11eae3e2425a8f73013a0324a77929a85a3040c01680791ede174490b8b211eee12fc30f89d72ac508ce091819303e23d041198fdf1e9908ce0c9952b1eae38247ae85d1097e2c840838ede83e30914704802f1d1600b422784a308d2558c14a8ad88327048c1228e09005e3a2c0c9802d1dbe0a7c56c4193893a3d02091c2451c1200bc745802d04663d3402d812303e23d04310958101f60b444e741238b9617447ae89291eba09141198f4d0436082409185cd0ba24b7c0c98da685a30a7c76f4245890a091411981f105a23d3217ac0791ede3a1c7d18e38858b3ca4a748eee83e3086c2e582090ba24dac46540898c3a1642017c02f0a4e02240178629058a4ba40f842c59c1202240168edf05462d7a044c089005e085c3df87cd0ea22e0415683988113022403c8f6f244600bc10b87cd1ec20b140f8834726da0e5c333844c858b00b42e785cd17162e3c27d8b8c81133824017821b042e08241088caf00f23dbc9118f6100f23dbc2a182450a8e15bc0178521005a0b1402c829b1cbe07c40988088858b00bc03c8f6f0a8e150c2b7824506021484222802d0b9a174472f81f12ac604c462f805b02ba17b42f585e70c3220547b988a711921fc47bc84730a0a12a47ab402f856e00ba122c48504660c8a017c62924960034025825f021e01e47b787d1043600bc18682c507420bd43ce972304890e863a682f5842e082410d8121073a1f3417a94e92c210c8e1d58f4c85eb0ffc01680790b9617446dc855115ca349469084df1aea33fa162c02f0c52492c025825f021e01e47b782170b96173c10482110f9a17340f583d307921d3422a839a805f082410d86292496012c090800d04be043c12387d104c2191c9de830b059e184c36183d30e9a00bc1d59562805f1ce4016802f1dca390c4ca8ed2805f19946248cf9062a2b7a016c02d064600bc1d187d104360b6415b86290616492c00693bd1d4900b676f826104361f44186832307460bd401682b704bd07fea748eaa805b114414c8323005e0e8c08781ff005a173c2e68f011f1e154416c82b7058a3aea17ac3a108a20e841d182f525120c8c1d1810f03fe00b403c8f6f0b96173c2e68dfb08ab3e3ca6043a186460e841d142f586460e8c17a83a18c6a552c70442f5805e01e47b781e91c5e00bc1d182f505b23aea17ac323005e0e8c0878e5f006a06dc0ff802d08aa154427c94e905ea245c17383a088ab01e47b785cb0b9a107c2da445186460e8c08781ff005a173c2e684511e0e3e3c8bc445186460e8c0878e5f005a14b429a82f4888301e4a788f6e87f306f40f3846e874700b478083a31cbe00bc03c8f6f03ce0fe47048e8b0646582c23785210a8a3d0422a81bd1e9a3a941d5829511bd0fe6017802d00f23dbc1d18f011cbe04e40f38166874707fc7bb83691d1507fe01780791ede1e74191802d01263c02017c02f1d1607fc03c8f6f0746151c79683631cbd0e8e31283230e9a00b4a228f00860301e47b785431e8107fe7bb8f2d005e0d9474541bd85623b8a017c02d00f23dbc0ff802f244653a4783402f83fe0c8c01683011e0e3bf477782b50c6637ec191810f005a391c0178131088a0adc12f924b1de6003402584551c363bdc0de848900b60e8c755951f05ba3be478184511d8d0c060ff8323021e1f1c1088f2d06020fec94482b70c52097c925856f001a0044025845529fa3d447338f6b1c6a3b0c7058f470882016c09881bd0747200c40389a286030b6c15f81ff0646043c94482b70c52097c925856f05ba003422a83011eb2)) (q (ReplayFast.packedGroup 6 0x3474672887d1a4908b61168a8a8edb1db430947978ece5baa1d8c797013d0ea61d483b11a7114d629a853323d51cce399872f0c251efe340809e8f6b19ec309419582a60652262c4c523a51eae4f587a68f4b12348ec47859f9a468424491a28efb3e148048489201504a68d28fcd091a468207cc207043204a205ac0b501f11d763ae90108ef300743f389dd0f451d7608281011fb10e2e327838a8eab09840b08211071e0bd4309460b8c1616da3a7cfdd14be3f8a380c7e50f451bf600c89ee83df083410281ee8deb07840ea80888dd722ac27146e3a3560da482846db820e2af2367c9e702e10fee00e83fa8d8b38941e846a38d7604921b0c36121690fee4df83fa8ceb07c41464209803a195c31186b90412184a29cc1390051102629c84088c931f94320c75f0f4112ee3b384ba8c7b18d41cc4127840e0864093410b821628c44b983b113f518ee3b385828c6b1eec3e586c08c6700d440d880d2bc518461888315193518363e485888a730da429c4607a15643a414891488bff4aac4cd45f5820a00dca3380371d1d17c639496aa807b1c0401e45eda2a242bc14890ec8bd742fc9058353232d179e856914d052243aa2efd53b1006201a2eec297053a41fa2e8cad1160a0c3c55e45cf84220cf200dc0190036005c3298a3289771a0425d40a3a40a465c89891d9014647f222bc3a704c6115a2e6c7670b11172e3358d01043610b416b40798ece01e22e0c42d0eb6027a1a8d095207a0d448a045b9975a2e6c5b58c9716f5168e50383690b230d448cf456fa0d242fc1a891968ad722bc418452dae3e13742708c8a8a4f064c65a933889f7123414f8918898b3f6c24491d487530ea41e08d4e895b573ca698124895313b492c414782fe051a247c4e10ae111ce38c960e88b31f7c1188081091d115e1538aeb259511564f98a44885310a40bc956488a70f9c962434986921312228c3531a65113e037806b011111360a286e31cb1033636480cc888b010c097444181ee3c5a1ecc7df2cc2496c5b943af86d22cf2182c3052e31069604481a5025d0eae4e88fa487471b4c36a86b70d7e027a129c61b04a500160028a58874300145364377800a28321a3c0050c910cbe0028a16865b001452a4323800a267218fc00519f90c060028b0285eb001433a42d1800a32ca162c0051da10ad6002856a84d70014ad54269800a337a133c0052e41091600286da848700146694241800a3512119c0051ae10876002906484370014ae84217800a3c3a108c00527fd04fe002813e84130014a0041ff800a4cfa0fdc005125907d600289b283e3001499041bb800a1eaa0dcc0050e9d05c600289ac82bf00149314159800a49ea09bc005258d04be00292528193001409b409f800a1f52044c005043901e600286db2be900f64f38750805f00140e79252805b0014536847e800b00f40648621000a00e4016821108ae22944218e48800b00bc7178521000a01e47b785cb0b9a55f472f402f811207c4064802f0ba257c404f84871e99027e04f80c9005a2a7a04fc0050192027c30c861d025e38e41748e62825f00bc03c8f6f03ca04bc15c82e926da3dea097c0791ede3a449f88e94813f00140f880c9005e1744af8812f090e027a097c5d1005e57c4a958041000a07c4064802d0fa204bc45c819306e605647408e831c720bd422984bf113604ac926832d154639cc7368139016227ba0acc02f03261f4410d82db061504be2e8802f2be200140ac812f013f395404f8e8082b300140178e3b1cd2027e666809e825f54ac10481f101923a0c22992a52a21027e03c8f6f03ca1f1c3df85cb0b9a0ba41729576811300bc04492891c250226064802d1c190016064802d000a14ac706803d84123a2a002c245000a032430e8211007a14d422c88a111f2229440e86e70569001600280c90c3a084401e853508b22294421889b005a027c04482091c9239ca044c0c90c3a084401e853508b2228447c88a5103a226c0958217005e01dc01685cb0b9e17343658089025e21b4ac988f1065e265437e84291a7608843ec86cf24be20046f3409f914e174401795f1042e08440f885cf0b9a0c7c7c781f51e923de40fd95111d42019c0de8f111db60a749448e86800b032430e8211007a14d422c889b249a174401795f10b9e173404f81b9000a090c338815f02b254ac7c9415983e213642e785cd03f62a8c0ac84bf04d5057e064861d042200f429a8459114223e444d812b042e10fc01686cb011204bcac989950dfa17d43ec826902e1001604f80c90c3a084401e853508b2228447c88a5103a226c095802d00f200143658089025e23c419786fd04424d2a002c1b901921874108803d0a6a116445088f91136493445385d1005e57c40f8802d03fe547c0fd866f02be1bf42f88f4d097e12b4002847282bf06e404f80c9042214d401680791ede1df41628441036e07a4715815e8373032430e8211007a14d422c88a111f2229440e889b1192085c0178077005a04c43649277146e2a444cc80cd132a08843bc925e813f032430e8211007a14d422c88a51086241c1688233013e09043bc81bb03710906064861d042200f429a8459114223e401686fd0be64a4a0dcc5d1005e57c40f880c90372547c0fd802725123a020dcc02f251239b204fc24101921874108803d0a6a) (q (ReplayFast.packedGroup 6 0xf622f3c5e7228d26be18b91be935726ac4d7839f13692a7e625840f191115d62ba8d729533378498c95ff1b1127b64f68d72952725a48d346b5aebe1ad2548c923043d2a265448a911a06101c6ae4a91ab3e103467a4a899836567c6064a859a1236bc6b18db102fa350a1d6c4ed07591e963d28b5c9503378c61796e11b9d1e965e78b9120ea2f22113c6692b9e036432b866709ea0bac35d82e328520fec59f822723a61e947ed422796762edc6a38dbd044e35e253fd28905ed29ee00d888c94f3257c1e448b3817e573c16046d18da233b2252c4a5116529de23892cc94e7182434189a7013d18ee122863a94e326842b3495989e64f4a2bec5d3036215f4add8994928326ec4ac48878ba6347444389408afb57fc2be45998ba616fc2cc920124264414862917b226635548374a6d8ba616fc2cc8a6d242644148bd913305f65a02536c599259926f600e89e90e9a4cc2414cdb11ac620a461049999a3a345c38e8998936f30c46f288291ad5253e4a78fc121b60a5484b45998ba616624cfc54d027e2f7a49dc99f0aa915f669c8cbb1b0635cc8068d7e83170c7c05384711276062c2be496988e22d022cdc01d07fe26dc4de89692c3626d22cccfe30b32166c6194a6587da0bc22bacc71061e330a1d6c7eb0afe4c0c35484a9075a19e491b82070ca61d240ac8a61024a15d4175801c94c3588457487670971297e4f5809e94b309ec9a34a559a7e191458f847a94a7470c8dc91b1215e121c48c4a51a3863e7c7e98125091a573c8d84a4d83262c7c7cf450985f61422524c11f022e0222398c731013d291e4f481b888b71bc43fb845a948710bc3f386950d8128ce0a48408925f1f9c3d345018a0224bc14f829d1f590a4676482911ce9278ea698a33090e179e854829121cd17762f385dd13c528fe518915094533fbc862829f22f5253e4a78fb105223e9a412c825145128f61f5826a946b06842f64a33a9a657c48a38487229128c67e9829f215d22de30a9338875b0eb49818b93116d28ae12194ec93f3000c0af49078eca2212261c7c50f4d065e0bd81970986207a25dc4bb046520be3e189068aeb1d9c34089f909724b4436f8017105e15d42404a278db226ea512c61915f21a32385c2a105263eba063c70b018d2866130828703e305840f840c7818e26ea50bcb150c8a5a7c24047838fba1e0c9f39488942b44248ae90d122b202ac8ad4a0f8bb20f42506c33307911836107860c80c330048ee80611a45282e28d8db8940f13d42dd4595835e02ea090d71b005a074c090457d9afa36446a08d9d0b3e33020ebc5550aa2075c2be85ba85ff0bfc6ed8dcf0b2a30ba48dcd731b62246c9f5470d84861c324eccc7113b2330a4fdc5bb1b1e16d24fbc73f1b1527be0bd860e8bfb1aac53b421f843e31a2224cdd30bfa36046148dd10892373a4f3c9e70b8127b66618c71192e350a4f1d09321ae0a4c8a649dfa20e4534867914b0156452245ac49b195921fe00e80010f45120e58f839913ca01c4059857f09051396272887e8feb1a1c19446eb9f66123489644e3897e138c45a8aa28ce7544425f86ea815719cc05584bf0fea54424ecc2631a85275e19489db13a3090c3a849cf93b231c24e4c42f0c261ccc10896d487b331746428b6707b2321a4dfcc4918ce0e7c62d49b398a2310c61b8c550b3e31324d6cc5d190a31f461f859f190126a62a08d3f28b10fa61f4888c933f267c2a849a78c861cda442c7e70f45214e246889c8d334c0c2bf8f9f0cf227ca34ac6950d321d7c442436f86de214a4d1cd37051926765e28ba102fa2e62027c247009e4a7c0b189c32bc1266e1cb89850f761f2c91b49999a3a2fdcb498d1a932b36ac6d88d091ae636bc0728dac9327186c54043a9875254ba4c8c21113b5263eb558213115926163998396930349fc15e497d8e3258aa4bdc66507a51a4e1098693061925de109938892e751cc92b49658e660e6a4b1c2e50579257e33383cc92bb0044135495b8abe027a4acc6870c25090612082bc92ab31dc8148c54929f0a7c14c9082929b4ce4a50494983fe156a4a3c003013d0fde68483f71b59251608980c90e2d1db61fe87690ed91c3e31282430e1d250668e8b8916aa2e146d08b90927b02cc26b42418c8e090249cc243048a154249ac6d70be101e603c809e92671f2c3de8750925b2814160813e923f243c94548038c8a34da09bc42d013e04dc40149178f9e08542b449078d0e27ca47ac76907f923c68d891c3091a3f4a470c0b3072a230e3e188c291a746cc7ea84892375232e85b84872171230e3438732915f1dbcb1848ab80062212453c5850ee122860a795f28e7f33ec5d2873f1b110fde6a18bb307ee36ba44fc2070432048244dc243260122661d084808f9b0a8c14b8fae8b0715542c18db90f9906d6446826703690ec63c883b0911b047408a8088910b1ccc04f487d8f860fac1cb486d80d60a2a37ec0170df921ae5b38bd5029e312a41ad0b121360d54812483198ce57fc63b481d8fca08ca40dc2f911f610c404f830d0e66193c14548158d560be447d84310fd6279c04f480d83e20a2a403c67710071da430946fd801a1bf2398cf0d0e62184a3f8c59d17ed168e50385a32d4243223eac4df1afd1f4eaff8b288fa32cac5478b0707022bc23e6cc231b6e36d4ac38db28f8f) (ReplayFast.packedGroup 6 0x46caf88969251226e42ee8a388243048409284f3058e29e44f18121024a13cc1638d0101721a7453c89ad1b3e189c23182f705e2003c204c41b05ad0b1e090812509e65cdc44f80b90d3a4d343f38a790ca619644f4815f0d9e12bc2f3831f262a0b1c6cf92c113c222d2163c6530242227c05c97370d3a4d3432c86cf0bce1f9c254812509e605c4394847b14f245447e991b1237212242ba412191724d1c05c869d0fce12a4a698a7901f60b1c4da8d0102421adc20482170006027c3b184b32c420b5c8e78ab104e51026680869d0c8619ac314862505e212bc603412181721a74a698b592512102409049b581721a743f3934d14f2194c4f489690d6e251c53c80b90d3a0b1c45c93470fce12a434e934d13d21d1c9989289136925a634e87e7038218d435280010ea10b1e45c80b90d3a534c03b934d14f203ec242866513ba0b1c0904607990a57fc63441218d3a2214a6582f68173048449180b8831325a485340b983124d1c45c80b927360b6c53c8a3f0c0d25a68a2829f1f9906260c486068feb43b48a882991fa5062605c80d726be0622303c12101720364548418994f2062214bd1851895062698a8a34824302e406c87eb0ca61964090843127361aac9a385e705c61b0494290bb14f62052090c189155e04820d0c7eb0ea224fc3fa4189817203643f589690952068435b811d0242062414b826f262a1994ae78b970f9a286a14bc16105360a5c6fb426f8ca619943f581b11daa00b4394801b04dd06860c481210fd625a425480b90cca573c32c8a790c6a1b043528751172e59745ca89430dae2bfa0c4c9690fd602e408d86c10d4a18d409084a90cca573c32c865301ae034453c8ae92be24c540d0845515da0622090c0b90cb2035c925860712d24c5405c865901b229e44f089bf05de27b435b812105a62a4a4f6c7eb003a18d4360942913765ae446049bf87fe1fac4b484a9262a199453c8a568c0f4a2430346b58d6a2cfa303c0b90fd625a4254811b2be24c5433295cf14f2181c4dc85dd13d9181e05c87eb14f225a408d80d109521b0435295f1262a1994ae7865901ae115457681890c0e27b24b4c69701720bac00e8a790d661fac00189d6824319643f5801d13ce275c784829112d102e605c8125113e13cc35d86bf024226fc6cf862708c60bdc17893390cd6003c9a383ed043526fe53c80b9024a048449184f3137e278e45b9346937f02e409284f3024229e44d649b39b121bc46c549ad8c2a4c54335864523623f4c8dc848913d916e65e08ba1178a175c5ad41218cb2194c05c81250d764d3435f84f309da5cdc44f8a7913ae179c98a85b9172e0d0409089ad05ed0d0698a8609269a367c9c0846325820bc4191801105a60d0441285a32999048605c812509e629e42dc8b970d764d34b9b86bf113e275c2f393150ca613b44d982d905a6108411a812129861c2c55749b3817204942798a790b722e5c35d934d2e6e1afc44f89d70bce4c5432c84ed05e226b6925800d1daa232e50d87cd155d22d62d18c4a8b7329e405c81250d764d34b9b86bf113e275c2f3931509e613b445a89e105e21a0c2dc48b594f202e409286bb269a5cdc35f889f13ae179c98a865909e613b4a49924b001a3b54602829393da0a4c4d680831fa5179e167939a8b73027c4f687291359009e8d891b9201e473c8e18027237d02e605c85b914fd177e747940d250109ce8d8900f239e46fc30c803904e516e634b80b9003a1aec09386b30d7229e44eb88b907b301dc1ec92891469115e09985de8343184c3a88c050db24e7c0d089bf1366115c85f8345232d115e46583452322121c8c740b988ae02e4491459f974a0e9c5cc4293977a16e45dc8b990b3e2dda0d9c16105260a5c73740b9a51202e453c866511724d1c0d987eb095257c432c865308ae4d342f386b713c604dc21045e793da5b3445a85e6817329e445c934703661fac25486590ca6115c9a6823508324a2417880b90d6e278c3a889ff0e2a000c19149ff8006090a4f1ca790cca22e49a389ed0e5206844d640b9ad9a02e43604457a9a64a2422b49d18fd61d4222bca790366115c45c9347081213b44dac8b913da0ffc51a89fe85230a440b0440994f20bc445c934713da0ffcb668607081257c42ee89fe881338f42bf93032a6a061c3228aed07ce42348a3866b02ce189481b8a4b08123832303c8b9268e29e43f584a92be217742f3cc05135917762ee85e7090e181a22bc8b900ee29e407d84850cca127c163c3d9201e45448d88a3505b20b1a0d9c1b3124629e40d988b9268e1aec17389b508ae15fc45a81270ca61ae4359869714f226ac4e9832913a122d62ee971313da0e9c6a684db1a95115e32986bb024e1a6c34b89e3260629845f88158836726d435d82e70d721acc1ff88b9268e29e40d988b52706115c52bc9ed13ff321463e961918d1278eb108ebc88af22e42ee860713c627b20d9c9b50d721aec359869b0d2e22e432981b308ae10844dc89e688af576c09396cd268e29e411a8e3d005a27b44dc89ad056a274a0d9c9b505ce1ae435d86b30d361a5c45c807714f2177455089e7004223ec0d984b90afe5c4c52b89ff061e115a550c8b90d760b9ca6989b50ca6108453c85e70bba576c0939347046a38f40168607090e27b24dac2e7117201dc53c8665146a)))) (q (q (ReplayFast.packedGroup 6 0x176c80791cf22a23f4c4d790ae8217162c29b85cc80af2954a2c934d085e0e4c1cc82bd0dba1ccc6cf810b00ae1a1417981210e1e15542a885791f1d048620d92c51361042e28d87131b72176c66c91b881f30eec6ca40b9876e0ed45e5404f81f64b0402782ad011b0bc4043d24f00af176c093404fa9260e4c15e813904b6013c0b6402b876e48ca00ac121170229e405c80150cd200acae7812100ae4d1c04381c1011e4542043ca790056021c05c80150d3a19a4ae7805712c65bb44f593310fce1e9c15e82db0cae572c25481210d6e023423d892b0c2653b434385a725bd023607d91511fa646e4876863f2241015e05c82ad0172005434e86690fce12a469f828f14f2294c05c8a79010e1974b76801513d6191c13081610056035c06c869d0cd21f9c254812109b2047408a86b7025e027c02b87370da60844122893918f2168c3e38b8a80af0454323826102c234fc06880d7051e03ec4d082b50d5a0a3402b818a8057021c0928a790172048400a869d0cd22e0435b889f0fce5bb44f5865d0ee60a3c04682ad05ee106c18f80f92702118c9608521001a00ac33a80eb0d5a090c12291d10b46472440b90ae81f3005434e8a79017204843348087024a2e0404687e7095234fc26c80f8811b29e405c8087024219a40928b8109b20af46cf808d01f346c47e991b909120fda046c0b9002a1a74334808714f20af46cf825b268e0494090949317021adc44f87e72dda27ac04f86572bce12a407d81b108fe157c00b8019043a4c2c11b808d0a9a169c25a8272811b09cc8a8924f0eea3322043c0b9002a1a7433487e70952048453c80fb011a0344159811b095a57c40e086f92e4a2e048a690cf228e45248a584870ce5005605c86690216573c090828f14f203ec07c8015010e0b9416d82ad1702082435f86b70006473c8a89121234e226c3ba867123a20c6c47e92f08413473c8d890ed1fa6470c02c8852810f29e405c80152dda042c04380f90cd2573c32e865702420a3c07d82bd044e1eec31a872d095204543568d3f0411089e06b80d114e22914039951d0e4203ac28986ac810f005407c80b90cd2042cae78121051e29e407d822705b60ab45c091cf22a246c48768fd322421dd4019861900b21424011831b237246fc43181b1098e20145288086844f02e43348121000629e400a96ed0216573c06c865d0cae0a3c15e8f1b058e136435f86b7044e0b7c53986130422090c8c28b811331089e0858a7901720a3c09086692b9e03e400a82bd0cae03ec9cd8209851a015c5c0818ba39e46c47e990af2372186c24492b6802b03e405c86690216573c06b80d1017e048453c808b05660ae408d8119022618d40c580150e2e24b4538418b8216046c05c82b90cd2573c090828f14f23e7c16340f9817219a408595cf01b2195c0908a790d2e1acc35d86b905c60bac174939b003a274c211942901f25b4c15e822704120914121828d2a3a4c0c2b28b8108de062c2be442382160bac00e82e90d2e02e433495cf01ae034405f865d011604640898717125a108c280c9f314e1108e085811901720acc32b82eb003a274c17182e90d721acc33495cf01a2036453c8f9f2606000caa68211048625148c289390b32346a085c08d024a1aec27680b90cd204841478a7901f6042c1568d9f170209cc80791cf22a2493c1ecc77508464482085c08d024a1aec2768a79017219a432e8657024203ec15e82f705e2493c1398463001a0a349c5846d0841023608580b905720bc49a6812114f203ec04694d3249e09ce5c0812784e64a648e7408d811a022c334865d0cae15fc98184ed18da02f424086350e2e144c538410b8172048453c86bb2d9a049c085866915b61aec15c86572bca0a3c163cb8114a5042e05c808b0cae19a49818481056619740908a79058e005612588fb02160052163c6b90d66274c34c8293848a159a137c99d178506d685788df2361068653b8d8b0e7e304c2098cfa8243199c05cc121124602e43298659058e02e409093150cb2199434e87e7095229e40d081b501ae573c925826f172a26ac28094c3172d09be05c869d036a048432c865301ae492c33281a12b9e036498a87e7095229e44b486b7023a04545cb8a35299a09bca61835f06ba0a4c1a0c00302e10a4e3e78747025e41ca137c66504de3b5423788b2836b068405c8121262a196432986650d3a1f9c2548a79269a5cdc44f859b03f62e5c1a087290362232a0d0c121262a29e49448a35155d048605c812103420a4c06c869d0fce10c49cd941527164d1c16f84f3023a4a1432390bb267200643128a2f03690a4e98a83d90342048406b80d101721a743f384a914f2177452786150cd619143218a450525177606b869d01f6121432d924b13c243b48e78fd3215e016430d92b687b329e41ec81a18172194c32c81a1058f10c4af586ab0bce1b3a0d0d3150242035c32c924b14f202e409082c70ca6199434e87e7095227842ba81a10d6e25a20d0ca7901721a743f384a90cca15d432c86530242035c06c81c109b2047408a859b034252bc0fd809b1165068632986590cca15d42cd860913d2573c34e87e70f9e1d1c99a826f095e4cc42c6833b07fe0b7c09781a112aa4b7c6ba81090af208dc635459b8d9e0004a6d45758b362712163c6652b9e194c34e87e70952) (ReplayFast.packedGroup 6 0x54049808d009e019c068824d01ae269406c8009085e015c279865b16b218d49258399018a0ccc0fa80d5822609fa062c015011a034412680d7134a013c049805709e618d41cc80090cb6492c033942916b20364ab692c508f20314177924f060a162c0e085bb2b1a128c2a78466818b013c00a8009011a034412680d7134a024c02b84f30c6a0e649628479018a196c925806716b2036421783ff08421f9c0fa86d90f42163406a811395e628fa06acc4b152e31a49668c9517b22dac3c48c9280af0054049808d009e019c068824d01ae26942178a5500ae0e3c06a888d0d6e1afc08940d5801200540278093011a09340338a5500ae4ce40b6801514aa0024ae7965d01aa18520b6caf30c29019e068824d01ae2694217811b00ce18f2046c0930012005407d804f044e13cc0b69493049a0a040469338850334041cc8733011b189c314808c82db089c279804f0012340404980fb29a6588425b816c84ff2a5c10f427385e20f9c17b4227809e024c00480152d9a049431a83990bfa064c0e0938b278a051a0d2cc8f18d60f045b4416d952e049a0a3d28911ed024e00a842f0d2e024c08cc7eb049a1acc4c8409381260b8c9cd801501a2093406b89a50d361a5c399800907a603a41cc411387e6027a074c6b30d72191c4e44067849a0464089806702da0222049c01501261a6c12686970e6610bc35986b90d760844b6689d30c8e0e6206fcaf301ab0ecc62440938d36005412686970e6610bc02789db0dc2056203acd150c0a365c2098c1680ab26ec119404f87a6002600a804f078e015406b80d1001200744d2807509da15fc04980d50c6a037a06ac65d01ae03444d286972a321ccc1cd88b1050209fca1489d30ece1c8428a8587028e4abc37240938cba15fc00e8a5901aa195c15b82ef18da0ccca9a40758cd2005402a80d701a2002400e89a501b2013c1e3839d01d2024c03a87e70cba0ac415b89eb07360bbc99887a70e3218d439787330e2616342a382d30b4e069483588871511069626c80d9044e09ca03ac015009e0f1c049805501d20aec06b80d1001200744d280d9073a10bc32b82b1056e15041cd847b0f761f2c31a80750e1e136408e8115034a168c4cc4093809e002400e8015085e0e1c04986570cba0cbc4f586d92661024e074801500aa035c0688009003a2694027842f056e0bbc049888d0d6e1afc1f795ac8127015400480e9009e0adc177924f002a024c32b95cf01ae0364ab68387078e462415d801d017e50a45ac82c70aaa16244c391b724e636e4b89847b0c0a59742c142c781ae03444d280d90b62143c23d80750e4103a600a805501ae0344004801d134a013c34b869b0e66035406fc2b10735035621786570d661ae410889d280130054027805501b20f1c1ce8a5907fe0bac16f86690576002427693030afe12a432e96d3285212b431a864505621f9c1cd842101260934959833306621f0439084b10aaa037c7c78a6d1b72373a004c04f00aa0aec33482e507fe005406c895301ae0f1c1ce842f01d2136408e8115025e00243f380d51352573c32e82b10d6e06c403a82730b46090c3c687130f3a027c2a68719027e1c8416395ff143d0b1e516962b14f909ce26c808681ab002420d87e701d2013c02a8015085e0e1444686b72b59002600a842f00aa035c02780e9023a036408a812f0cd20b9416f83ff078e0e7452c842104e626a445785bb2b9e1974158899f00120352139c42f070a0fa2074c04f00aa0bac15d8669002a10bc32e96d30c6a195c158839b049a09cc0fd8a432d4a272c4a180e9139909ce02a8015009e0bac15d96d30c6a0ac41cd92b3049a195c5ac8669095a197416f83ff01ae03641e3839d14b21084ac68333066226ec309872113861a1c4e692df0f8206c44158a6d1b262a043d24055809e0aec02a40d594da168c06a40558d46015211bcb390d21079e96689f681ab34745fe8d291a622e44b828d02814b1f647e84055a69a256400a804f078e0e7421786570cba0ac415d82b7024a5cdc17884ed0d7e01541c3821111ae027a02ac2f705e2493c09284d92926579c9a6842f0a820e6c0d887190f861ccc39780750cda0b4c13980552702042c96083ff010e089c2d180a501a9015600882f707fe4d3402a8087058e147c113841f02ca079c11b42c78b16288c2e6427385e20b4c16a866d05ee0ffc9a6842f08c600a40438273028e168c48e94ed083e1434113427387fe021c09d858b044e107c0f38163046f1c3c4ca86f71212530c7f983b92429089e4a98a992c5636146c38d592592304a043cd1b2bfe33ea027c015009e1a5c34d808701ae0344175869f003a274c399828113c9021e00a804f010e2964104c69b0d2e064c35d96cd07260e641268732810f1a6c34b96ed024a524cbae87330d7a26141cc82810ea9013e00a804f01ae0344043811b056618d40c5d6c113c9021e333808682db05043904087802a013c06b80d12dda26943348657010e13b49818635090656c41cb8f1b121e1c82043c015009e5bb433495cf051e03ec52a8057055a176c02dd1b91fa6016c0c5405781ae03444d2842f00ea0e641c987210c6a0504446404f8cce013c00a866914b203ec944865d149a0bc40239303010d013e333812509da524c334801501f65cdc32e86bf009e015c15682f1249e)) (q (ReplayFast.packedGroup 6 0x1bf412182450122010c49c8a690dee37048e081a7238d051657981a481f7002404c8665004e002404c84770122010c354869b0d2e004c35c86550936274c78b84410432272449c8245124603ea0a0c9df025f1dfc584412587862c4a08fd28b050a5a9208ec36306ca416a08bd095151a4592013d289004d045688d91a90ce22892089d1eb23de14cc83040fba2a231e403c40eb8012004c4a040d980820abc0484027804e034433283d301b101e63fd807881b3034424d8193093e199454b80d6804f034424f849b0cca00243558441004d035e2f68a52804f1bf4048804105e20b3c1e980ef152e009a068c009013103168be9165221e213c802408789c213fa03ccc6b15860c4c62040758ba20c4418a8cb880cf010406e800f07bd018618a8d72801313d400440258ece056200dd2bb0b3d005611088a08013009433280250fd6018434e84a9002a1cac217801b00121964033807501b2035c06895cf249603ec1ce874d137a0ffc16f939b00f2080c10996d30712269409786b70aea08cc1d8894f0ec615544b04079935206c432c86530e5610bc0fd87ff07361b3c9de86b72b3211bcb2e858d1b5a4b34b89856f19f101d601286590ca6018434e80150e5610bcb9b934d02e1019e01286590ca60054395842f00c207ec34e801b0012585c2ad8ae92c42414c367800105e21aac257971880c3005401280090cca019c35d806103065b4c2ad96cc80c3019c35d80250cca12b400a842f0e56056432c86530036002456687ff07360eb43b38d3f00c20494a1480eb2cba0ba4503836f145231c2030c0250fd6005421780670d66194c3ff89d30e56056432c801b0012199456683ad11fe0e6c69f8767026e1d341ce86bb095a585c8299561032624e49cd93c50b7e0b842d186b500c1019e0128665002a1cac00d87eb001212a40338075030605fc03c80d701a2046c39080fb0492091c1ce88250ae901e600a8075004a1fac33281830426080c10580670d6e08cc004842f269a524cb10905305e20bdc1f6868304d2275a03ac0250fd6005403386b7046612a432c86530cca1cac00d8009085e2b343ff839b0e9a1d9c69f8c0500ea036406b8115023a4dac503935f00f204bc4cf8db90b46345203ac0250fd612a433280150e56006c1cd8d3f159a301432c865300ce1adc11987ff0ece04dc3a684d9001210bc04395e701d6108450382f305ee0afc9af8d9f25d248e40088519018a2f6c2dc8db9010601d43a740eb88da08749de4087873a0e6c26c842f00ee534cb0b9561118a045c524811f05ee01e40eb8db91ba6372c6e793df1775019e0128665002a002421780670416080cb6989492d99019e01280150e56006c0048653196a1fac3608b590cb219941cd8113277a149c1008235001a0494460935f2e4e0bba027c47101d5009601280d101ae006c0048015009e1a5c34d82eb003a26941e98092809f019c00d8009002a021c27996d3009d04866c5859d1825044e00d8009002a18d49b340fb872e5b044d24087804a034406b801b0012005452789a507a6021c076ca970c29019e01280d101ae006c0048015023603b400e89a500ce005401280d701a203b400e89a50236006c004804e80cf1a5c03340ed804a046c17580090036005431a82df2736064c5a740eba98a35f2062cd09105236b2049c98504920e4a033c3d3133500960128125002a002400d949309e6021c314862700cd021e4a6866a80cf009409284ed0d760bc4927800901f62a5c1e98126804b002401284f31a02293c08f81170d7e1adc35d84d900360054217962100ce024c17882f72e7a021a049c62920a61cccb0b4087ac42340417882f705ae0ffc20d870f088a168c54b808680cf00942798009268e30ec99c402580ce1a6c34b96cd003600540628093004a064c1238964818b019c0048015278a0f4c104402580ce1a6c34b869d0d125b34aed801b002a024c0c9820907361f0c399824b004a007411f83fd07fe28440b385a313ea262c40089f08127019c35c80090d661a6c34b869d2d9a534c00d8015050652f49a380eb050a206c4c286130daa1b7c3b3839d0b76152c17f8d2f0891019e00480152d9a006c027c6351699006e0338093009e0054217872b01b20454068824d01ae269408e808902821c843f586b70036027a049c067002a013c39587eb01260934004842f0d6e027c10885c113b61a0c178895d26bd0236178827305ad019e004806726be4a24025812480cf093400a804f0fd6024c360865913760cd436c83330ca61a94b528665196a2d642548009011a0364ae792d72a7e1fe41778421183e019ca14858b024216da033c04f01262d643f586c1049a19644dd86d9001232d433286a5002a0ccc19a808d01b254fc1778421183e16341ff87f90952573c32996a500ce0e743eb8db9018a03b46ba8dce81db568c83440c59b8236a426d8dce811b049460382f0809f024c0048015009e13b498186a90c6a02340628b152716013c0049303002a1aa404984ed0c6a15fc04680c5162a4e1c2f380731c7a07045ac824d022603b406b92d100ce1c8416d82df0b2a05145798587031216340d08b3e8227013c00486a909da070471e827e81db013c2768e3d01261aa40e08147024903163228399163e080c0c180ed090102361c183850bb1015e14e8fbe809f) (q (ReplayFast.packedGroup 6 0x14640b086b7050e1d1c1bb824304d205c413881a10aea081410985e1159a212c178882705dd068602d80fb0a321adc00480130ca60a1c3a38269027a09840b0837704e21fbc121849513b503ee02d800900260e9435b80fb08624b5411a851281f7002407d407580ea06822c1c6150b050fbe0d083ef228d160e09e859b09de13ac33593390c8a002414d91511fa646c48dc84890b1206842c192d48b37185409e87ef0fe60e9458a84a326710a4e401861313e60a4a2ccc61b2a71165612285168b17090c7cc41258b160ef4092458b95160efc54d43638d560d8a2bac00900260cc49c442a385461c1cba3452d8e660b5406e43a5853645447e990ed00b2166214dc29b0fe90c5e8d290e51f9a45148d091a900b2041c44e413d80b6194c1d2831700b61fac001829b027a14b412f86590012004c2ba89bb0db2056c55745758cb2002400986530cca0a8c93082f0827b0c5c14d805b0fd604f4296c93f126608cc557413d862e016c32c86650012004c09e86b70d5226ec2ca94950db259740ad8b96827b016c3a380030cb2002400986530fd60a8c241826925aa00f4296815b09fa04f466e452d862e0a6c557431780b6194c18b83a58a321adc1d282868a33196400480130ca61fac65a86350d824c54b6a8a270ea10a1e3f58009002624fc3a88233065215d414343a58d6e09840b08009002619943f5874706ee090c134827113b612549c384f6862f016c32c86650fd60024009800322a23f4c8e783a504be42bc28c86b724c2403c17883170a261a148df4519a2a23f4c8768299239e00248e192590a5a14621d2d0ed00b2454414c91cf0012004c32987eb2362166435b83a50ea20ca411a858a874b000c32c87eb0012004c12183a513b516668d891cf2386041c42945958012004c32987eb0d82496449a89ba8b17002433290ed053213ee04381a0874b000c3a3852307be44843ba8023237d068661e8abc80b72a5c0d088b70342016c314825f0afe19ac32291511fa6473c87691b1201e46e4ba582990912040444e405b83420024228800322a218547e991cf21da42bc335803100b2186c31b8645074a46e417c877500b6162c8e186bf24c2086c80782f709f60fb22c5c48b0db5016e02d915087332c7c31a965d0732191460a44fb862e02f48df405ba3723f4c8d8805b09120c4c63341a1952e196c24291511fa613ec273849d0b12160c0d0458980ae154a27dd1cf1fa6454424291c3020e16248d3858b2386473c8d8803309f64bcc85788a525d215fc40790591016403a2c4d1cf1fa6454424281070b12162e249825f2372015cba890ae8b133f4c8d884fb215e0b640d042d581660b54343429b8f9a0a6a2c1d24f05b6403c08081268aff012c9af457d82c6271a2bac2cf04e108fe355823e8a3343b47e990af08a2186c28c926a810f32146348abf187e2d9c03f80868adf123466a42558c3617fc12a456796fa06c22b2d3af04a906868d88fd3239e06848904553a36224648574115822a468223bc62d08ed0a861508b5e8a8f52b4395801a8a4f1a0c3b8452384960a8a28dc00909ed146663984df18ed14563e1872501d5144e3f586590ca60ca415187508647191444c42a38646120a14dd1511f7e0a6c86c42a1a2a217a481e4057947e015c51f82a30541143e26a850981ea4ef227fcce91066453227ac21b0c25114622889e089e71ccc1cc44f18e521202276ca8327ae2b1a26dc5510aaa157c2d842718c8e09c225cc623267112b63998394895319fc341815e890f516424342a19f7e0a8484a44518e16114224ad3bd00323372243d23521763012241c74b0e8e05c41218a6e88f318c423bc54308bd116693992350ac6159432790ba80af015c7d24451931a3e92225c6e3214d09e613c8d8a889310042078d6c888b36c46b984111841110e2028c62884753145d38d10882706fc319440bacea2b4a0abd743216d054e0ab815316b50ff61fe8cfb17ee104468f43fd87fa362c2098c1287fb10343cf429184160a420d7c1af0b150fde0ef81d301110246004809087e71f2c46143ef91be4232064c003019109b6aea860904d90fa625c83df8cfa1efa1d6d72507590f0e119880c87731c140b843b5827220821d9d09512324592054ca3301510ec648b8730875f242c1c943ad91fe027a198c2cf06610e4e6af8fab2a690e262919210870b24ec0dc401b80362aba1b7d17f22ca14bc8bd43638506271a199cd811ba22eec4f78dca815745348a390cf2292441c055914a86630a1430943118e66062a182cb150ca2112a17fc52114150b1e3ee896e853b1bdc8e84027801257bc0134291840607aa140c03108a109a63f585c08157121c055419587760652123c4e108b108fea5e8a08846b17e424a41938d4a064a113c3c11115087647989ea843323cc356420991e61aba0d9c1b3052107d624d8f9e83e315e429b85f90972007c2fd851c83af09840f841a7888613c20d0c6711221008e30c802283271fbc2a94189881624820b6c40b19c1059e81b9147211a0ebc8aa4155960e1f546c34147a18232120a0c65513a5009e00480990cca0f4ca69802681f704bc8a84027804e18bc01386970012055407d84b70132199454b869d090a004c35c86b30caa126c4e98147032604bc0a0908d228e3b241708a8d048608448c241478862) (ReplayFast.packedGroup 6 0xd4c85940bb8cf202ea151c52523d10a6e130816103c2075422781e103aa0c020d8c34306ae39c20c5cabf02ff13846424171a28e2464846415b899e00b2097c75f0f4504a61d08089005a03c401441058eba04140838f86820740048ae81031f71049e6238c5717a224dc629402b9b1200ac67d4125827209aa08acbcb17520edc5c54053a506403a011c0230fde002400980530d66188c08a86670cae049434b89d3170222ac39986e1072904960298115057a195c33480230d661aec3f78009002607044e982dd05ce0ba40b892d509fe04949dc84da824b04a428a411580a61acc0048013024a049c34b83290229049e54b812580a61aec00481250cca049c478818a81eb06c4240801701ea32a44564127824a1994329802300a61acc35d800900261434174812713a60b8c96a812f0fde0024764914708ae42342c4815b11bd049601180530d661aec3f78009024a32b40bf965d031713fc58b417f824a014c35d80230fde1acc656800905c64b540978fb712fe3352093c05305d2143435d80090a420b8c96a83ef025e115a092c0530d76049c27f8655090a008c35987ef0ba6002400985e513a608141039257048604bc09241278046049c029415b848a0a8c53441278a1a195435986bb0fde179417593b903820b8c10083fb152504968a3914d22aa3ffc30e84e480a7158402941158cce006c217815b09fa05fc26340538bb6014a07dc12509d9014e07d83d900a6008c08a80fb024e1adc3f7800900260a744f58885000628aa093c7ef00121fcc21f829b025e125207dc0230fde002400981270c520b9402582db05aa014c33486570a8e2e041cc84eb0d6e062c2b780fb271e169496f88c285ab008c3f7812705ca0b6c0298669062e1adc27592d5009618a408a800922a20b54197851486e3002400987aa85ab1fbc8d382d527460a76388829c85ab19a40048013055e03741fe8ed513d60b541d84317851e4b543608b59011e115c8a38fb722a6441c18b80330ce21dcc94942a38eb20e9404d81d90bc50a6e00484ff0d821fcc58b808f08ad04562ed80230fde4b0c011829b09de13ac02982bd049e0dc432b865d022a1adc2cc82a3065f06c47e984a923610a8e3f785e1040e080c290800900261934149866d065e1df446982a323610cbe23f846f0a9a5c5c2af832e8b3316b41fe83d9234d0dc65d98c211ae636bc684840d0fc21e240a796ef1b56224c58f88711a860dc41b583210dce1bc46b184af1b6115be21780131dea037413588e0822b0a6c01184ef09d6014c15e82e505b615bc2ed85210fde4b0c00482af07fa3b543c281148adf1fbc00480130b5a1eaa28acb171ae60c4c661429b8a2a014c334865d0536008c3f7800900261b0492c87f3011e26ec32685db292a45348a38fb722a613fc4c488528537008c29087ef0012004c0e586c124b21fcc304864d011e525496b965d2c6e0a6a293c9bb0d811456147805289e31c9c27844fb9cea0d2c77343f187e2149a25ec7270a29008e01187eb097a10bc39585890ea1131e3f58009002609a413544bd8046199c00d856f0d76454426384fb097a4b5227dc6650cce002427d44c793c20b7496a84c68b13194c33387eb0012004c02986b30486274a2c1c3df25a115d6004812e8adf008c2b0c66700a514b633885988047176c011418b8012004c0c581370f8614b22a3c6692c6d02b6056893c810f3f8408090148047008c35d88f1010d131e004877e810f008c35d808709fe131c28cc009162d115e8a384571f6d021e01184c70012143417482e3057a4b540438c708a1b0ba44f044c78046002400986bb0d661ae43348655098e4b5428689d3025e05c2289cac515762b240b98ab88a1b19a401182e913c2131c96a86bb001245447e991c30eea041c55a44c780461aec25ec2e309fe002416e89e1157d0ebe05e83ae874b079419b4127857a014a011c023074a10fc0048fd323624544807810109ee2c5c09384c7095312248dc402380460e9214dd1471f6e454c54e914a804710fc00485831fa643b48d891cf0536454415e82db22421dd401191bf09ee12f426391b909121c244714317862e108ca4284a889b732fc39d8aa48953111418b4495a28e3edc2b7914c88af12348a6443f8cd2014a1ecc5831fa6473c14d9151201e0af408082d907b10a8e01c8e04850f2a7c6344267816e02220d0cd8712e237820c9c50d2b7d062e0048013026e1f0ca424171a28e3b247db90cf229a3ffc883843f048a0844019805919d2453c22b9136827b15442b084da81f7036c069818a80b7099c06e405380b6194c32c80090026014c13081610a321adc143848300b60024009813d0fde014c13081610a321adc32982870486276c1bb82710e8e09a432c80fb0bc21254102857480a704f4029805b0a8e05c4029805b0ca619640048013003610bc0ad86d91376120a0b8c13d00a6016c3f781710bc2080c27e801a82e304f402d80530a8e03ee09e85ad0012004c02d86590ca61fbc01e86a525861d1c13484210006148c151857f05e5014e07d813d00b619949c086652b9e1964231805305ee0bc402880110ca61fbc0048013258600f4304819305a61a143418171034217841008207021612a44b541a18b5a10820b8c7290be214f4a5640fb80b6194c32c813d0fde002400980fb04c2))))) (q (q (q (ReplayFast.packedGroup 6 0x42541b2827f07f2457a09cd17f22ca4254001836f1c1a0d9413f915f037a0e0c22681392e3a0034227854b03b605ba09ac6250e9a0b54668411f9e3601cc31482ad094e4ef41aa8459059e047a014c0291fe20b8c21985b92a323cc47d98fdb026a56847e483d719e104d600481392a3221a442a81cf24f100a621985b9003a02cc02480030d120bbc9278029027214e409a8855039e07641d086a901e104d671e956c8053493c6af80b300920ebc1c980f728fa00a409a944903b216c22dcc0b30092078c2d8c00901b910ce172810f1f7e3f6c7f48fd308660ba47f8800910d23fbc0cf878102aa362c2d0c6a90381141e2d08507142617843e1966e8b53134426a821301750fbe37796bf2ce50e1e4ea83b2863f027c1c3831e85730ab415c8022851b54741f7828c812b004400c80948b4f48247ad806500c61bd49c7459f97c62aa41898c12876315541d88550874b0cdc1d2938e8b1f189c23144e99c2e49bc82643f184220fc404f44718f7a1f143d14347868e12020eec47109d210340ee457d952e181a014c24900e600a22bdc63108c913fe104849489d3355c60844c1a9be286a224cd1f0fe2346a1cccfb310ce3f9a1c2c74d070902361398ea3011908b644b822c862f225c1cc822916210b4e16982ee84f3167c18b4237889209e20f3c3fd03ce346c6178de11b0e08dc5e0445da91a2f021ccc897045a2eb21adc27b28110ce67c8857d1f890c1667f8b6d1a4908b6118822c85ab19a44bd42978672173a13fd17f22820d4c84a420f99b619e4a8d84b6840f4e244368308839b18ac38640e9a38603a48a841b3ab4a2d5a0b1cd87039a2ca20a0c4c115c103a680790af237e15ec8e840a78cd21a7401386650d76029c00980e905c21ae435981410bca4ee410082070842084447a40e98d76188c4bd80a705d60b84173868900261a5c32a861301d22a5c13f84ff0832058a074c6b30d72188c0d98451042209c4074873312ee0e5a0b1cac915722a0c5638ab715761bc43ab835a825b51846f2410b840a24c2053c69d02c6042c0098297248619a432a86650d721acc4e98243041e081c09680a6852f19a4009810b02c6009c011826102c219544e986d30daa05620b1c6690d2e042c009862b0e9a4da435c86b30daa1492085c69d0215021e0439164824f13a4594411d817a0c92085c669004e042a053c42f014e248c784410b82c619a416a869b0cca004c1e98305017e0ba417182af1dea061408e86550d721acc4e9826708ba377401483fb015e4ef4085845115aa049a133c0031271058e33480270b4e0b8c17482d50cd21a5c34d866500260f4c54b8163023a195413391a700ae163a0b1c0d301b6058c228831107320a5a2d3c669004e0c163348665152e0f4c35d84ff0609169667d8d751a35058e0b181ba8b3f184456a4317956e2b741878aca860b2b845838b2b14ce2cb216ac66505aa19a41e942d58d3619a401382d505ba2e749258023001a4a1418b83050d76128a16ac6650cd21aec54b802705aa50b49aa84ff023a015c55b42d58d76009c34d84850046128c91a86510d721acc22d82d4816b0c0c05a458f988a315c2028c468a7719642c744fb885e14ea017c20f005d06c60d884fa86c31ee41b042818c3e0a021d8c6770761064e2d48192846b23cc11a4539849a14e22cec24b0f69166e004801283cf176c0f34005885a00122ccc7cb105d042e3b3810a8b1f1fac4f3453b8fce1a5222dc24d0ea900be100802e889702cc5354367876e116a08fc11f163d0d863e28a3c86bb1f9443f435b881e1e0a133c807290902ee05d826719510d2e1a58d14837709840b081ba86b3347c67d840519e1047608e835d06b20d84813435986b60d64817411d88960474858836720490d761ae835706be417a1cac53b07290c5e18b928a8b13180c306863a8afb0da47d04533a07a45fc299917a8af7187c2fa44d39a7e134c22b456f938e0a322b0c2bb004d0c06008965481e303c426a42ed875e0bb216ac6f705aa0c02295c561207645cc29591628ac3458c0b49092867310b419c413d827a16fa2a0c0692411147e7e4918f0912464227ed55b0a8111f6183951c887f152c27e851e860f4e1c21f420997ce03cc07b847c835b08240d68306887f10fc69f85f72c75153684c90df052a3f12292c8ab07a1145e00181b882070414081450d92ae457a27ecbc70aa913b67f985291fd513969de800d26bd0d3e46c9534869b0d3c8f09073069a467a183c85b060d0d5621f8b14869f0d3c1b3835523150d3e826834f20b9136e28b8db88953003c9254395848a0e52252d2e3061908e611c8ad6892b4e1c6af88dc82cb05942be447f81a6036c014447199de33e42018bf488af3c6c939951c887f4e1c69f820917060c1a20ac5b303e507ae106820503d50fee42d830a814f10b41fd80a708e212921fdc4710da2029a078c0f114c50fbe03584d487b333ec60984071ab107762008c0883a307740e88088862f0c5c93943b18f1e1b7c5ee43959b4a15ec4ad83948733516c91886e129090e56122931c85470a8c697438997a6365c2008d6e85470e2429782a287130e248f7434b9a32163c68d4343976a31d403e8b18865f1eec3e187cb0e610c5e4c38f3125890c068648a8d23dd0b5616a8301069e1052180d19f0696432216ad1e12316) (ReplayFast.packedGroup 6 0x3b542408b350426085419688ac80b310c41d78209048a1162014c6bb2cba121404e8029021e047c011402980061aecb2e86450d721acc311800900261214014867b0b3a0914121821100b20ebc10484d3065e1e5c08e4059ac66597424282e308ae209451d808500b21234276816880b339140ab91e9231e3f848f7901504a204cc02c861f1072069c09591e501ce0f54a9a40298d7658cc04e800313aa597432286b90d66002400984850292209451d80850dd60bec014831b10be274c41d8243042222fc8c78fe1050247ba014c9d52332041c7f088bf107223340148398813b000c35d89d52cba1ae43598485013a58cc06681490046209451d80850262041c7f08f9b02d258fc29085311fe63fbc3a681cc819b121435d965d013a000c32286b90d66188c00480cd05c6466204ec2dd0d76092417491990c8a188c33580030d721acc00480130292008c173874d0e9206e413482f513b60ec408c8245069a0272098c0030d721acc00489d50c4659743228485049e5d9c06686eb0292209451d82fb0261052618386b90d66188c322835508ae3c6c23e82b11832157c22d83968263093c00480130636217c4e9883b048608442d18250819b16741228939048608442d1809d9b722b92042c0030012004c35c86b32c662754311965d0c8a11a48f38fe90066188445f8839107e20f446688c910c20214834809d23320c6c17d91310b3a09141218211240a168c9058c990262033204ec00305c644c417d886723fa546433c856d0c2609141218211240a482c64c84e8810b22fc41c88cd1fd2016401980030012004c0a4808523320124171913105f6219c13b91fd013a21a4a8c80dd13a606ac3b382450b0d021645f883d10c220e446486210066000c18e808506360bec898859d0d8609141218211240a482c8cb85eb0a52338c11394dc82631b24098881911f228dc0ae86fb0fb2063445141b1a672008a0c1c009157d05be15684e482b70adc9af4139893a367a097c619091a1ac2017c46f00c6003401781d903fd04560ef815b07ed03e663d8443106102e608a812f017203e2097cd1d078233fa076d6bf2c29024eb2e8d08803b1e4c3c5824309e9001e20f801d0fce1a7409789dd0f4e4cc42d980072a0a2e7417b40078fce1a7420f801d025e27743d385b32662196c33486650126508c34e87e7083e007400380ed0a49024e09c841f003a04bc4ee93310cb61954334866502de184c36c935f0afe4e7c006829107a6024c145802282df107c00e812f13ba4cc43f3869d0f4e16cc332942282731f9c34e841f003a04bc4ee87a7266219a40f2936d05ed04be34e87e70012107c00e93a304ca04e427b8929025e0a3c333837113d619740e581c10b664cc422f86d70df20924295412f84ca05bc9c0812e82df16cc20a857f036104be09781eb251205ba097c009274604e427b94150d3a1f9c20f801d0c8e4c549de8183001a005c0f787a9120e2214097829b0ec207520f7c69d083e0074312866b0ebe4d7c076881c83d7107c01189bd1e3e53b409c869d083e00249d184f703c32d6444241d58c52502a0afd66b09b504e6132841f03de16cc9c081390c5209240af88c703d5057e20f82650d5207bc2d99381027216840af86290d3a1f9c1b6866b1a02191426b85ab25a20bca0afc6290d3a1f9c00e866713d226f4380815f273e105c01141398d3a107c17b826503de16cc9c086a90fce107c05f82c103aa04e499841d584ca07bc2d99381017e0b040f081d501a61aa434e841f003a1d943b083db03e6022426b8577064507ce07b8f4e83df1aa434e87e706da107c00e87a90f4e07cc312875f089619140f784d684cb0b5c9218265057206c216bc69d083e00743d4888503ca27ac1eb42b983ca16cc9c0869d083e0bdc132d37504930adc15c41b1883e00743f3869d0f4e27a41b887a90c4a277499c816f0362099401141b1a58252dc0f9416fa9a61a7420f8007137a0aec1e940ed800e107c00e84710d4a1a9c00083d2800f001c20f801d08e21a94353800102de16cc35582ef0d9a0b5c20e86d929d9001e3f3841f003a001c0e082f70cd20dc44f581e5116616cc0af9330800f002420f801d094e16cc07680070cca27a432980990e02008c3a38248800f1f9c00e81b113ba19549988a2b284610bc00341b180121132076c65901d9001e3f3801d025e00043098a2b0cd6248c36c8007090a3c2473a81b11519129e3f38009083e00743d487a70c4a27a44ee844da67210f604c8022886701fc55f43f98c36159201bc03700623e021ebd37505ed07363cc81cc87730a3ca0483b91252440c14c8fe8877300243f79255168601d21d7d40919ad0e8e275925887435a5c27e424984c2058412483b8872b0ac41c543938872146a1c3c17b18c10dbeaaa843c86cb05ec55341fd845201fc3f083c103fa0442045c08b004d00e601c935727f909fe013828f0aa65da4b8741dba36205a4857416f8f7a130a0afc6b70273057c51540218c46008433c86470c2602dc05e801f002e003c35d86b30d724e242b782451156115c07888fe826b15848b29095000604d40b483b3070e148450d813922fe0dbc29491770d7e1adc1ca41398e9a0e8ca764135a2ca4254001828f104a04d48bf813902de38345468529090a275450d91770c961afc1ca416fa2fe)) (q (ReplayFast.packedGroup 6 0x59ec57041eb80061f9c52f41e580122c8c0ef8b2b160e2b843f083c10de61fdcb77948915524e8c59641df8cce15d20eac36715c107365f58b2a8397000c10d406180c22c5a0dcc6a928fa143a0d9c659097506b62979072834f0b2c0d6419982f6510c1c3418d8d9a57dc17b40f581ea2cdc0d941878012008c332809881070a3c04141838a7a1d12041ccd50102020c54741618d7e1adc387415d85aa146a0acc6cb25d9055e6bb8c75062a2c620a6c1130a6a14c49094149862a2bf209fc36f2091025e37e8096826707c429b8467001e004413640e78ec6039c087402f800600ba087c7e9021d04c63f783a282570f1c01340b5862e174c116406b80d602d2093c7c906c1048e3128482823f1894291411d84960cc208bc23706b1043e3b18d3c820b002428a401d8cba1a74216841b095e0dc4169801c8207008436040a588221f84b2580a511261ec448a873c81f31aa428d405b8092078c02d4095812a0a5a07ac2210446089454540f185ee102417840e9aa1a15e430482c90a3a570409f40e581762cb2066c0092bdd01be1308161055e01ac03786f48177333c1898d8a8173084c1cb886c816f4ef401140a3aa3a268a050c4850981027615793bc812715242bd4085801209e2027d03d0a6245ea01fc67125424a5a01cc25f0c524a240d8402587b20094605840117ed0096201840d19e100860128021009e257a010c0250cae19a400186bb0d721acc311800900261a5c0e58075048a08441218085012600fc1978797007203341f480211301024e2a592c10a9d00fe35c86bb004a002400981cb0d660214311804f0cae024c03a8003048a0844121819f0cd224a401f82bd041e16249dd91b6807f01d4a6988b9238642fc8ba92052416465c88191e7007e09d41a4409380061acc35c86bb004a013c04e4085812602140128075009e195c33480030d761ae43598009013a3af41078980813b002400981cb0486091403a86570cce19a404e82bd29a607d418080f1008636e449c80b904fd027678d947d0519024e34b80850b021acc35c80030d76009400480130396090c108824500ea013c32b86690c460cbc149879707d25aac101802124fe5024120408580061acc35c86bb004a002400981cb048a1a5c3348623010a1aec01280030d661ae400480130396090c03a804f0cce19a414780932af60272049c6bb004a195c33486b30ace3df400186b90012004c0e582450486084403a804f0cce028417182eb230a028c2d38092814724a405140a1851e02765c080e8810b0cbc066856280eb19a46cf8248809f01d41b980250cae19a414780030d761ae435986230012004c34b81cb0e6622ac122821104860e5cad8876724e612b410194df0b520ab415992551252013c7f440758012004c35980250cae13ec1b986670cd20a3c00186bb0d72188c1ce82b1056e1c3c34b81cb0e6622ac54a824504220e6c3b3820301ea16a492a8929029a013e8cb920b217e48140998bee80730cbc2b14025804a00240534029824605541df8146804b000c35d86b90d66188c00480130d2e039c3e180250c8a274c3b38245019a32a4013800f24960212012c0750052000c34b80e70d3a009435d86b30012027401c804f05d2028426895190ede108c8af40a19252458c8ae90931b6235cc2078a8c809f0094001869701ce00a403a809d00721a74004804f12522c5c6d88d731b4e36b463887db01c624045d9404f80061aec35984d509a2081410980b701760f6c3b79229009e457a01cc6970d3a000c35d86b90d66188c00480130d120ffc17382e105d600e426a84d1040a084c05d82930ece194c6d88d731b5a36ac6d780e5022d00e63a989292006424c8b1910d0c4202846d88dad17fe00e204ec0750052000c34b80e70ea61f0c34e80250d761ae43598689033e4ee492a858d0406081426a82c3013a0ffc48d409d804e1a5c34e86bb0d721acc0048013013a0b8ca1882af277a008c50a804f0a76283a04ecb17088a040a03ac0290d3a1aec35c86b30012034403a809d27724954102938928624f34170804f020a2c5a04ec6bb0052002403a947d0d2e1acc068800301ce1a7401286b90c46004c49480f90ca6276c3b382450486027431186bb0d3a00a4068800900ea51f449480f900061a5c07380130eb6108c8ec40f9801201d499c80df07724b5463382cb01f100a601286bb0012043c00486bb004a00a408cc09913a900a60c38028821f0264b2e40e78d72188c004801302b2086c194866a804b1a5c31186bb1b3e00940cf93bb0b5a1ae49dc957b0012534c00186b3002646640738647267200f40dc875b033210842868abe81cf1aeca69957b2332367c08740258d76534cabd91990c464b0423193bb001a009423b80e7021f20940c140e7804a163434b869d010a000c35d86b90d66188c00480130c8e4ce49de803d03721d6c08c947d073a168c58b851312522a1c7f440258d3a000c31180090026060c41280571452191c1c58025024d03363228567131e0a4a042c6450c4619ac35d86b90d66002400989d30d3a1a5c02c8b15010a008c01480cd08f603d43b38ab30466039a066c6230cd62a5406680e793b20582066c74d0e4a188c00981b9048a084414987672d563c5410988ad2a320bb404ec9fb0546152c6d440858c8a188c23193bb001a) (q (ReplayFast.packedGroup 6 0x1f42040c00b0046001413d8b810a420a3c03a81da80c307ac2104059965603946f040358c4e127499c400580b21ce400283cb0239001605d80ef000a002c01a851b00421fca01ac00306e6002405d80ef019601840028cf700161aac02c8739270e0afc1658081016a2a5c01a9415027e1364239809e806b002468283ef02861d5c3ef8739160e2e94270949f27c20434a5580ed0bae239c0fc8035136622040ac83e482870c540ea413f80164e1c165800900c233dca0a80070ec6136401284952bfe11a41238b06823b0474065c0bb01de002400280590e722afc6428c7109c215f400586ab050e259c003802481770014005805901761ce454b80ca817702ec08e40cb990a002455f82310fce322463487b9043e20246328405019605cc303976518fe16341fa817f2bb2224cadf95c318e2110446a84f9190211a42ac40ef8012029c077411d804e0164004813f160e0efc7e9829921da008408e87e7165a2a3c11e8ae0827f0c5402c8739004e2a5c5d2807d1fa5047602c873901de22da079c3d3004503be00587f309ce1aac24e84a1090a03cc08e91cf1fa646c401988490cda19bc07791be823b047402c412b9462154a079c00b0fe6139c0ae80058012002c3f7800501cf029c27787f2800b016439c800b000a502425c8130800b016439c80e7152e001405d80271461039e1e980388177214402c408182923562002c00b0d56020463282cb061209c4001800b0d5600249e680f30426081410682cb060e0c2463887ef11e60a1400287c30ed204dc4e986250c52189c17882ef1896156c02d83eb20510016142885d071e0012040cc71001631a435580590e7223cc0408c83017634040738c89080a04aa073c0030fde039c3b18625115504ae0048abf18d208bc3f7805919120474bb28893122a18e463f85071296320208ec739152d02ee0048abf00b2317463487e11ec62d9a040c009157e31f407185c918d2109463880590346020462e819516cd02060058c7d00b21ce466b8c7100122afc26e80e318d208bc5b38a9700fe065ca2c8c8080b3002c47980bb00121aac3f586590cca194c0408abf18d231c4212822f023a1cac119828300b209a43b38ed518fa319464185c901c613740d18b6700fe5164640817b0ad64e3208ec003027e020463487dd00122afc11780bb0ca619643f5800b0d5623cc10382bf023e0b3c1658329102a31943b3840519064f24440888f086e0e743a84081827e02ec00486530cb2002c35588f301022c1c3ee811d040e2bc415f82cf05960e9c40a8afd0ece101459393c91102223c21b822b151d047600480bb0cca020458b800b0d560a0c02c8b211daa0474095945901062c942358fe4823b002c00486ab050602ec33280591daa02045908b07162e5164592846b004e020c54783bd1f9d020600180bb062a19946b98081001623cc355872b04d2356421386590ca61fac11987671b0a17140d1828300b23b546bf80e3023a274408f9389061202e4425802700ad04761ce9459174a360c114819880b3196447986530fd61aac11987670cca4e1ca04849500b20472040c31500161aac05d8653040e0b2c6ac865911e60b3c40a89db0dc219946b98081004e006c69c8cfb07920c847e3413f801204fc6c58b2d062a32220a0c021196904860908d86827f02ec00588f30d56196432989e9102a2074167820681cb30c46b58de514ba296c4db86a08177321c0048b2b062a3622047c4ff0a3500760db809b003a1bdca3a401d836e00745dd8153170d00760a781511a2900560a7840d2d6a2fccaff81f900ee136495e8a40801715d43348009039a00540b187df003a077c5838105293e23ac48a800b0b3e001c2ed814113661d02005c009039a00540b187df003a2c1c082949f11d6208c2708ba500fe170c1148cbb01c210ac0058d8302f620440c8400b803a041409f800b1b0a00240e6801502c62c1c5d284e100fe050c69c943b0175002e004801d160e00540b18cbb01c207345d2807f2ca2030c06087df03be527c47388db09c2050c69c842b1442287405d85210b3615d4047819d24e2164c0c7817502ee360c00587351176233c0f5857301ca140c12b93b2827f00240e6801502c61f7c00e8b07020a527c47388bd174a138403f81431a7232ec09f8b2f2cd2360a00ac009003a2c1c65d80e108562e9405d81cd0b3615d40ef808f0fde040c26c84ef09d604146bf85c9027e360c28392c31b0a167c0ce81951a721cd40f58141002a03920cac229095500760048195039a166c2ba81df011e01d40e48141047a03943f3801c839300240ca81cd0392039411e8140839315d4004859b03be023c0f580070e3200940f740bb801202ec0e441cd83be0dea0cacb7706262a3a05dc5750cd207940f880bb0012077c082807f032a36246c087d90f6e05020cac10500fe02ec0ef8313039a332464f9489272206520f8c1e5045200242cd857503be023c3f381c103d6136438c866900ea007400381050b3e009403f81ef1b1232ec6c08d5901c217540a8819b1b0e13ac6bf85c9027e10a46c187351a7107be3bb81cc83cb00242cd857503be023c5838b2b04560f040f287190f7607bc03a801d000e0094b1541ef80122cac583822b165a1bfc57041e583be00245958b23160e0f042cd8575011e079459481eb165a) (ReplayFast.packedGroup 6 0x2de0018376816b000c16840a580060b1204fc00304d5022600182448103000c55940778006084202ec00303f50166001808880a74d7c12f800d016d0116053957a8057011404b401d8a6206b200ac22b00b9002e0048928800b001400588f3002a01640038d8b0012014c11a8077042603946c4801d0fb22e94334865d1ae613cc015401d80b2020469c8015000e362c6c4800b000a008400e408180b236241ce800b00a650246bf8235000a002458388f3174a19a432b865d19ae35cc30992a91662360a03bc00b24ae014e00a800505620acc029401d803a35640be8cfa80b3005400380030016001402c827b25aa0b2c0e18213046a1aac1ad800901ca005447986690cae197427989650c26176c08b82bb066a08441b187ef0d7e036c49491990fa5016600580e5002a001402c8053170201dc334807505660ebc35f94d301ad01de001800500161aac081801500b2014c37e807701ca2e0400488f30cd2195c32e82b3075e534ca2f9209281208d496a92570a36184c165820d0426045c0b081ed048a0ad45348332807f125428d401d88320b2c00e82ee802b002400a402b9b122c1c7b18d38802b001400588f30d56027c00a802b0b1a00fc13d80ff038608d496a834f041a084c00186570cba1afc2e6873307e2259201fc00300561634072800b0d560014479803f0fde1974040869d13d61e84515824302160862040c0e5079a020400280e5007e0054275800b0cd202d404f802119ae23dc5c080251eb610843c28a848103001432e8669016a027c930802111ed016607283cc807f0394015858d002a136404f800b000a00fc00186ab11e61f9c34e89eb0f4219a432e82430176146a01fc02500b2048404084492c1a032a015c00500ea027c01280f501ca0014147800b05f202fc061802b04f603fc96a834f057e00fc06080a51826356418c8d8b10ca217c3ec8cb702da0624481883b0c2e053c940825321790296005800504f64b5415f86692eca223c44080a51552302c6198c2100fe1d5ca37860e814b5d9444788810016001413d92d5057e070c106834f08ea03b46b68ca1014903b60cd93c907c64fbc6ef87530a16374a01fc00b000a09ec96a82bf16b62e845e281890de22e1a015c09f007e2d6c5cc8ba100562e1a01fc0c3002a02fc27580050cd2027c01f8c131ab22c1c6b98d7f1a72109c0cd85c901c6065201fc0e51702030c04f802501ea5d94449888f11222454440890501da1f84b3087410eee34d46018a0113fa354437686e90e361e1c01f93ee81db002c00286ab11e625f40f540c3813e03946b58c311786066c0618d4f01da3472061cd89000a002c07f8de5064e3472060c005001623cc1ce83a9287a4f8c16780ee817f005426c809f004a0394002800b017e362402c8de101fe3b3205fc0e5013e005426c80bf0fc200940608c2f1782068434885a48183005426c809f004a03942ed95fe817f009407a8005051e002c17c8ba5182628745108d59160e361c18c8427033625b42e187df26e2218c42b80c1020203f4061814b0ffa05dc408401581ca002c35581030fde07040f38449025a048400a823d08b9027e072800b0d56001414788f305f20b2c4b393cd270e4b54106827b04fa2e0405f81030cba1fbc3b691892b1a027c3348075125242b488f91c7238a187cb27409f800a002c35581030fde4b5413d8b81270e029c04f40bf800a002c16592d504fa09ec35593cd041a4e1c479810d0a361fbc05f80750cba0bc43b68ef5052d04363348004817f1a5c34d86ab11e60b2c9e692d5041a09f430981370dba1db200ac01518650076154825d04b6069a00ac00b003a00543558966802b007407285db002a001400588f3004a35646b582250fc25d9444989150d561a740e081eb043a136438c873d0dce1bcc23992ad1ace16b46b4401d81ca00541fe8d6d1bca002c1658d8b000a4b54130827b1aa20e045e24015803a00ac0728407033600142ed810d0442053c08e8d391a9e1f84bb28a41112602fc411801515e223a43348d42802b34e43f08d3900162fcc00a80770472353208ec00501fe002a086c00500162e6407fc27b046a23cc35581eb01df1974399402b86e6039407680ff01de0e7c01540ff844a2e92077c19b080e03b40778321001603fc447888107ba0f8415f87b106fa098496a40ff880e03b45d29765178503be190887710ea220c44783e10f5a10dc5d240ed8642101c0cd8005051e08840a78179124a16bc077887701da220c07f87b307c103beae6837f1b121ebcb7740ed8642101c0cd887b10ee20b44378883038a56741b5898307b903963338004803b101c1ea84211b1600746f280e51aa20e7c1908bc5029e05e482e945b00123bb407f8b2c81cb001400583c70e564f8a00ecd8b044a0f542108407000a002c39c87e1076e10dc449887901ca354413d8bc5003a053c3c4905d07423762072c73907aa0dcc1908b330101032e6a68b29185e37844228d68817703dc10c40538016001c00280530cce02d415e827b17020a7205ac0750009014e0028667000a19a421c8052810309bc5c340538a42002c236800500a6573c011827b170202049c3851b013f24a48e1408180160014ae7802304f62e0414782db03b5014e005800708da00140408d9f057a0084130827b05e22e04165811700a6)))) (q (q (ReplayFast.packedGroup 6 0x6cc1d2807105be01ca03ac06f294a0aba039c6b70ca6002400980ff0cca19643f5872b0466516413487510ece04741c18db902a6131407440718cb2194c3f5800900260bbc25e8269068201a62108151271d007633286b70cb2194c01687eb0012004c28d80ad003a01a4077872500da0ca200ec02d0d6e199428d86530012004c07f857f26d60334a0480ad0cb2194c01087eb0012004c01185170e92030c3ad876727f603bc2da82ef09ae0814109805b003a209463f406d80d2035c34084cb18da1cac1858a1880d3135c46e850880ab152c044843e809f013c8b2402f80120612016c497001200bc0c28009005e194c00981d9039e040401684cf019211fa017c4970ca60154004802f294e13ac4ba402f8ca60154004801301f2146c33384cf0cb24dac046802f0e9a030c28b85550aa21d9c60c8174805f1fac011802f00e61f0c065405580aa007c03484970042194c0048ef50032046c3f584cd00ea120401781810afe0f2408a805105dd015603480210fd600240098055003e194c32c84970d6e3b5407f857f11ca537c03a89470262048c1a08767016a16d422c82a30b46313c1a5894e80ab0154034c49127b9015600487eb00e201b40348073055e042c0068023271e199407c866707920d8c02a408d80822de203ac7c30e5204da02ac72b0012004c1348653003e2dbc50b84810032048a028c0090026194c32c87eb04661d9c3958341003e1a0c09689db011249cc50b8f1b094900be32c801f0fd6008c3a880b706a9007e017800500ea007a017c0050cd200bc6cf802f207a00848be865d0cd20a3c84a803b24c240142f78d530be619bc338883922d6443c464805122fe09548bd813308be357c8bb852101a50146010917d051e19a432b865d005e498484a90051aa620f4947868f0ee6002400985ef0cda184c420903d02861b64290854306a2104c8bd402fa07a00848be824922ca4254310828f03ee05a441e852114964a3c7548142803f00bc00f82bd0cd20084147917d212a3efc09a803108c2024c2a2917f04aa45ea017c051003e197433386690042195c147800900260aec021950b22fa425486c915122d201542f9866d0cde19c48b5910f24fe0c4405e8019047e54d41ea802f22820dd41a281c7108e0caa017c02f011902f60218539140a45048bb8345019d01568be909522a2389c1af834506ae45fc8a0915f00aa5632028c01f0cba19a4010828f0012004c8be90950c3601444e08e270d1a3efc48182bb1086454445f835f22ca024c8bf40518cda19bc33889f322d6443c05e813d057a04d40b6805114e104f602184550a0201a450240ef928e1d9c077413b96721d0a076c1310279034e2b685048177002400987730fce05cc336868a814b16b4494406380c603b2050c2730149021e002915080931d9c2c385110961007e024801f055a199c32e866919a20acc14792c102b1012600f86670a8d007e024866908c2007c15686670cba33441598021051e021c0029005212a45f4567916a810f028c04383c50141028e00289d48143002453a80a0810f46641e28061800a286a024c0210cd21974159866719a20ab400f80611e360284290828f0012012453a406185e20bdc0438061170202867e991b909124b048d840618012004c78d8d3f00e61aa4043951d02ca0b3c16589f300c1021e93984532515012696094c302d2021a00fc04900120cdc00f87f90093012415686670cba19a466880210012004c0f181d9039e02ec05081bb01a615dc177813b123e140416780a2814307640e780bb055a197433482b3051e4b0400280a10765050e3338710827f0034249858e818b0a7c14c901e80b31c1c1e94055849a1b6402c87050f2a1e3402a841b29ed0166312879b018a002402c40c580121e6c3ce86d90e262c6c1f383d50a4205fc00280c480b31b6402c833f06765574318817f0f3a1e543c68007049a26ec119817b027e22ac336801108c60e3c3b9849f0cd2492c54b8ff502860eac22883f9239d050e2289059239a050c807405980b2004436c8631049a26ec92287950d8101660c786d9067a06241f386312c521e743ca878d000e09344dd823302f6060c1c883f302d60b2425a805909d608ea0c7c6310f2a1b64126852683131b643ca8631049a003c4dd92450d8105fe20d86d9000e0aaa0bec1d7051105ee3ca878d128d05e628b83d282ef27a4119414d93d2032a089c3431f7d0076089814d003a41ba0bac10b0b7505ce31289ff0c2504560e981148237046c24c8540820301c400c8049039e076408041718c4a1afc4fc81cb0cd505b629f846482c7006c5668a9682c3199454b415d890a12740acc12b02e1054e1c48cff19e610146934151aa7a0bc20a7c4eb0d521fbc081414b845605ec1b2881f10462344449855d0f5e10ea0a4c83502921644839414986a606a20a1c1bf16a103a668583431db1000e00180e880b7000c02d41158006045209fc003063d04de0018346825b000c1f8412980060e12092c00303a1048e00184c68243000c092411f80060a4a08ec0030b29045e0018582821b000c2c5410b80061bd2080c003025103fe001812281fb000c08f40ef80060fa2076c00307ed039600183ac81af000c1ef40cb80060f0a061c003148d0306001870c817f000c36740bb8006113a016c0030059) (q (ReplayFast.packedGroup 6 0x1adc28b4057807a0fb2028c013035e3a341574045803e19aa021c04d01ba01143664025804a2f0a01fc03d07a500d600f8026803300643f387ef003e00f40138035007e012c06d80d4807f00d400f802700321afc010803d152e3f4c8e79151238600fc8d8848d006604bc095867105b6448201fc0190d7e1aac01e801f006a571c54b91c3004e1ee4004890d0c4e51f48dc803f237e3774927832526de064c1fd403f9fa6122c8a88107003e002427184bf22422b0416d8056806b007c01380190d7e00f4004919901f6021a00cc01f003200ae0b0808680331aac00f80210fe600640158629007a04e40d8402b894200aa00cc0210fe6007c3558019006a12840218096806b00640108035003200843f98009007e03dc0359513004500fe01f9257007a007c99c8615007a2a5a01fc01f00421fcc01e8a9700ae057201ac00927120bc417782050426016a00cc01f00421fcc01a8019007e00f454b80510c2a06c2028c485000a059a01fc01f0199006601087f3003e033401a8057001200f4312801f0d5627fc00980230c8e184c16793890032084c0b1801f0d5627fc31280090026008c3238613059e06c4242802105f246c489081b5239e42bc31085c70a4202ec0604035803200843f9801f007a1aac004801329a61274486862726d600d40318d011e3e19ac178830d28121144256864303960b2c1068213249e15a4491803f02f6043423c853d114d00fe0a48d1d189231445af8c4d25522ada00cc0210fe6007c355803f00a20a5c0088019250a22a4011405180421fcc00f86ab0012128404a403f80421fcc00f80cd0d5601dc01087f309b2007c01e8009002600fc24b865b0caa127427794590c26008c167838f05e20bbc4a3805d25660ffcac6876705fe3e3c2a8814500ae181a01fc01f007a1aac00480131a0200fc18680230426189c279403f803e00843f9803d0d564ce401a838d071e18944a3803f059621f4177403f8242027c9628db9076a015c0d28614807b1aac00480130fd6007c01086530cb232d400e803f00a200f4036872b046609a44e8868327124b5405c884b05e1014600480130d56145c3a48269018600fc0108cb5003a007c3f5805111121a0c4ed842105ee097c9ba826680a31aac28b803f004232d433294a700a21a0c9c3839280a3194c32c800900261aac28b87670d26008465a86650fd6047c047403f80e2007c1e4807106e6194c32c800900261aac28b87670e9209a43a680c30d26008465a801d0cca007c3f58061059a0144341812d00e6121c4ed8303023a1b0c03a809b024a4e3c01f4075803e00249c080271b72054c03a84c50a3e5adc21082d9243206dc81492ec80c3007c03880270ca6196400480130d56145c3b3874d004232d400e86650fd64b541aa82f1090e097c9ba811d1b72018403ac02702ae044a038c6590fd61aac004801300da1cac0bb823313a21b5438a406d8cb2194c00f86ab040e03f449f82cf102901a600f817080cb1d1c06b817280c700849b582f680ab007c004865b0c4e10f2012c7ef09de002405387f316ee0014547822f0e7219a454b86c7111e2164449891510f221343f0802516ee00141308b15037232c45dc402580122a3c07087390cd22a5c5b380a7000a00945cc83d10e3e098c877873d06fa0a9c15282fd06a601ec29640258e7219a4b7185d90e32007c54b8742802b304c5ad80250fc2015400a8c2b0e3a00141158f6480ab00945ad83bb17ed00560128c13002a0f045ad4015802a308402a8c2f182600142478009155101563f7800915520054610802518262d6c00281fd09ba309c35484d9020500560048025000a304cad287e116b60f0421d8893104601540319459002a300a031c669004e0024609802516b60f0400287e100aa569421d8893109a1ce400f8bd5121a0a9c13080f280ab00245ad8aa900fa007c5ea402580c6309c3548c1300122aa402a8c31132e00140328c2109c2123c4398025003e09a45ea872b074e300a032c6651861018e618866700122aa4071805509be304c3f18bd512022d6a02acc31000a30bc5ad800915521994610807f00aa30cc0318c2709ba038c00f8bd518261f741de811080c719946108b5b0fda13aca0b86a9040608146098eeb09aa11a44cb8005003e19645ea83bd029630ac39480d7023d015633287ed132e01540cf801f0042194c32c89e90d6e05c4320405596b600245548665184201fc00285ad00aa007c0668fbe80ab19946108009000a007c9c08118803b007c00e402d855e0194031401d805a00843f580090026194c32c936b0d6e19942bf801d00d2145c3a4874d0eb61d9c08b806d0a3602b424a84d727f6081410982ef180a016c094805502a23bd2036d36b0afe01a43a680090d6e1d2400e85210cca00b439c94a71dea03640c2812300da168c684406da9865adc28f872317d101a600e857f0cca1adc9b586590ca600843f58009002600f4034839301320abc01193bd01960534167875b2e8d01a60048013003a196432987eb007a182435b936b005a01b40c3401d8afe199435b936b0cb2194c0048013003a026403880230a2e1d24061875b0ece0f2401087eb00d202c4039406980d20bba039d3fb025a25ca038c0090cca007427580990d6e194c009857f26d600b401087eb00ea4ef4942814d2b8e) (ReplayFast.packedGroup 6 0x3c2c5258da8801700840f04003803e15fc00380210012000c021877903c2025c0c6801d002e008a001c00700120abc00f802d0fce00843c882df00061aac3f992d5128e4dac472839500b5000e0038009005a3bd425780010b1a1f9c001818500a1000e3f3802d000e0004257879100120abc00f93bd05be000c01081090082072c075802900ee002a014c01f0fce002400980210d52496427380b080170024157801f0016199403c849b2bee534c472809b005201a203cc01f0012008c228800d028e01a203bc02d0f221f9c00f81cb12f6015202fc54d06720da403f4055803e01da020c1cb00120abc77a801f0b1a004c6ee8a0310d24b7c011805105aa0202001c009055e007c9de81cb1dea1634009802129d653fc02880410c121a9419f80eb0d82280c00184d9004636e41ce807901520c12020d4ff00120abc00f93bd03963bd400980210082280c05984b700464964273808080a3007c01085fb0cb6196419f803f01be002c054925909b220da020d4ff001216dc157801f277a072c01080eb00820144305805f0046015403bc08100150156011820b003e19943624041803e4ef40048511011216f435486b7001601a4332840b028e00a40aa83d3061e02aa016c00700120abc020801f004200b43d4892f0012004c02a862513d252dc2ad81b080830084016808f0f5100b600f8009002600840168041255a27a41e94041811e00b603b802d0082024203bc0090026008400382af05be01dc011804d1bba020c95689dd2b9d020e004801300423acc3188707018e1c0c04f817a80ef1f9c041878d00ee05f2041c0090026008495689dd13d2005a03bc08f003101766b980771b5a01bc1ce801f00d213ac28c80870a3201a42758009011603d4037839d003e00fc049872b00ba10d444a881300ae00fc041405d80420ffc02e81dc8127007c1e9806e8117007c03b808b18ee002458e8bb700fa01bc1ce803f07a6001c6df844701c200f4662408b803e01bc1ce806909d64e8c28c8087807e002402b8da7058e36c2041d2e51b4d01de2ab803f0ae1002e005851b00d1012e025815a80eb0024009807513b501c64bd95ce80a701c4944801f00a501c6049801880df155c043403f80de007c01f810480df041401e801f014d019e25984b50bf212a2031c061092604fc27889d08087010c17b405593ba24ba023d02102d240e2022c02105dd005e3238045002e0ac432c83d2802f005c043403980120abc02d40178002005c01c865f139d00e654b80178cc61984b1b401180120aba000c011003e191c01c8485282a4f0c58a80012672189cb2e4001803e004401c84850c8e00840009415277a005c98a800900261964324872b02de01bc03b40018012004c00080630d4a002400989e913f100460088039090a011c02a808b193a026202ac0710145011e0108039090a002400987e70d821a94353800103c2566431a9259003e3c7c0228627000a45d4052800b008e02b4b05810f15c6020a023c03900421f9c24286c10d4e011431380a28023008401c800900261f9c24286c10c6a1a9435380010ea22d642428055002100060008062807302d4036803926d612140038009003e011c0338022808f00e400c8007003e002404e4039890a02d402386bb003e02dc00c803901724ef400b80f08173121400680b7003e002421e4039803e00e205bc01f07a602d635b800900261f9c00f8177007a030c0669315001a008a058c6030c1217ec05f8f1e8093002402440618c4e124c03040ad803e31fc00280091646009c96e801a814f037c04340a1804e03ca04fc59907e6269a04dc0b1000a02aa04cc06d0fd6008492c800b00d1021600f8b150109025e4de806c812b0024009874904d1024e01e806c811f1d34036405d80ba1d9410b86a706b9023600e83d2811719949c04085803e06e2038c66500e100b6045802c810714840af407f818a40c2024c18b18e100963f7800901cd006e00d80250cca01fa00dcba517820214024801b010501265d28bc10fc6007c5b38009151e00145e18a971c02225447788ed17660124b748bb880932e9400f8b6700122a3c5e08bc31c02224c48a8a9712f2001432a865b004202344a8937900921b9c2c68640811b2f0c3f3804997822e944bc800502764de438e858d291a0de45de81ab009102160048a8f000a1aa435b8bb909be45d200dc01f0e561d2400d80868107002454786651766138432986590fd625e40028341128e09a45e2876717420de4202939880ff007c0048057013200147df4025974a00945d2801f152e0024547822f000a2f0c363889510262d9c5d98927029e2ee203dc2f9277901de02e80f080b7016c01140758cfe1a0c28b4073899203ba038c01f01a101b600f83d280d71484759853280d300148ba40638c4a0112030c6450089016e00c93bc80af3354041843316cd011e30085f9008900460e58044801b016c35f86b7003e015c35d849d0c4e118c008800f001a367c02392c126d6006403193bd05e211441f685cb0466028400d8149010a0a8202dc6b700ae1aec24e862708c6003c6cf936b00d20064532806280af127435d8d9f26d60bdc313849d00ae011435f81cb003e190c66886bb08c600440078d9f26d6049c17883ed12e60f2a02bc6bb093a189c231800f1b3e4dac17b82f100ae))) (q (ReplayFast.packedGroup 4 0x4a004c665003e0f4c00f802a800300040f48009285e0074036400980da001e01086650cb200743298b5900a9000600f80710002002404680272cba128c01f4001811e001c017802112f60044ae78ed529be0004076400980e20024017903d011e45fcb1f916480130b9484a4007804e00bc17282df002200140048029000e42540478021132600540128fc11f863e4419c803b00590096010899300620a540128039208200b481f4039932601040169111129e45b401c91808083460c889916f21ba00e603d92ee805b096441c924d005a1dec2cb91152a1245c2016c259107a4a3ca8a8fed221500a6027808f0aaa02b2012c05f037a02a2004c005005e0b94004804f10d6011a004c005005e0b9416f8021000e002402680af00d6009400a8c7f005214f42c28c830b2e01646444029a2fa425481e910f22fe19c401d877b07f10096002917a8013002448940178b3601ca009c59b00c9002e0048056800f00246ee4003890a2122000c001003e001c016802100121e7400194cb0319000e016808f2a0a007c00380388003007c003802d0fce002400980030b5a0abca7f8001004a2774332817d0141000601680030b5a53fc0038009055e000400f855b0016136400e805d079e016a005c007001200b40018001007e16b4a7f8ef50016) (q (ReplayFast.packedGroup 3 0x247df916b200a42548be8acf0c3601f42ef4009806e4252003c00f000e002401a801f003200140088085262a2c5426c800d14360172008c00f000e002401a86a9003e008c6cf800d00d2004426a8205282e114402440118c8a01840088062801f01b400a86bf000e1aa40008021012a194c3a48659007a54d4009800f02b60bc200ac007029e002404c40078042493c003800105e1001e00f805300ce001c00784b70ed65c940bc4007803e4d7a000c001003a024a000c06f0002024c00a800700dd0056037801f07a61fbc92a820100de012c00f80210282011408186cd00ea5c6450688c08027005c07240118e96) (ReplayFast.packedGroup 1 0x35003e00140038021000245947df916b22fa002c019866f0005000600f801b000a001c12f80010042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36097 : (runProg 6 (evenMask 217) (s36097,get4 s36097 0) p36097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h86 h88 h90 h96 h102 h108 h116 h120
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36097 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,(R Z6948 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R (R Z4435 u38 38) u102 102),(R (R Z7808 u44 44) u108 108),(R u79 Z742 79)⟩,⟨Z1501,(R Z5116 u96 96),Z1501,Z1501⟩,⟨(R u113 Z2530 113),Z5990,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z160,Z3589,(R (R Z7183 u44 44) u108 108),Z160⟩,⟨Z952,(R Z4733 u76 76),Z952,Z952⟩,⟨Z1815,(R (R Z5279 u38 38) u102 102),Z1815,Z1815⟩,⟨(R u113 Z2743 113),Z6200,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z365,Z3816,(R (R Z7365 u44 44) u108 108),Z365⟩,⟨Z1154,Z4845,Z1154,Z1154⟩,⟨Z2096,(R (R Z5536 u90 90) u96 96),Z2096,Z2096⟩,⟨Z2994,(R (R Z6432 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z551 79),(R Z4114 u76 76),(R Z7563 u88 88),(R u79 Z551 79)⟩,⟨Z1366,(R (R Z4966 u76 76) u90 90),Z1366,Z1366⟩,⟨Z2330,(R (R (R Z5718 u38 38) u96 96) u102 102),Z2330,Z2330⟩,⟨Z3197,(R Z6717 u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3433,(R Z7039 u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z759 15),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5148 u38 38) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z6058,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3637,Z7220,(R u1 Z200 1)⟩,⟨Z984,Z4755,Z984,Z984⟩,⟨(R u116 Z1863 116),(R Z5423 u90 90),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u63 Z2824 63),Z6272,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3873,(R (R Z7429 u44 44) u108 108),(R Z400 u88 88)⟩,⟨Z1236,(R (R Z4868 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2136,(R Z5559 u90 90),Z2136,Z2136⟩,⟨(R u63 Z3036 63),Z6496,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4174,Z7633,(R u15 Z631 15)⟩,⟨Z1396,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1396,Z1396⟩,⟨Z2375,(R Z5748 u96 96),Z2375,Z2375⟩,⟨Z3224,(R Z6750 u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R Z7093 u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4576,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5215,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6114 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z249,Z3684,Z7277,Z249⟩,⟨Z1038,Z4776,Z1038,Z1038⟩,⟨Z2001,(R Z5463 u96 96),Z2001,Z2001⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6346,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3994 u90 90),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u65 Z449 65)⟩,⟨Z1287,Z4892,Z1287,Z1287⟩,⟨Z2172,(R Z5607 u96 96),Z2172,Z2172⟩,⟨(R (R Z3095 u44 44) u52 52),(R (R Z6552 u44 44) u108 108),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z690,Z4232,Z7666,Z690⟩,⟨Z1413,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1413,Z1413⟩,⟨Z2401,(R (R Z5789 u38 38) u102 102),Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R Z6802 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,(R (R Z7132 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z917,(R (R Z4618 u38 38) u102 102),Z917,Z917⟩,⟨(R Z1760 u102 102),(R Z5247 u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2688 116),Z6162,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3739,Z7320,(R u15 Z308 15)⟩,⟨(R u86 Z1111 86),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2048,(R Z5509 u90 90),Z2048,Z2048⟩,⟨(R u113 Z2956 113),(R Z6394 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z485,Z4044,(R Z7521 u88 88),Z485⟩,⟨Z1304,(R Z4924 u76 76),Z1304,Z1304⟩,⟨Z2230,(R Z5662 u96 96),Z2230,Z2230⟩,⟨(R u127 Z3152 127),(R (R Z6656 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z712,(R (R Z4380 u90 90) u96 96),(R (R Z7726 u44 44) u108 108),Z712⟩,⟨Z1470,Z5092,Z1470,Z1470⟩,⟨(R Z2503 u108 108),(R (R Z5812 u38 38) u102 102),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3271 63),(R (R Z6843 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,Z6972,(R u1 Z12 1)⟩,⟨(R u79 Z746 79),Z4462,(R (R Z7825 u44 44) u108 108),(R u79 Z746 79)⟩,⟨Z1507,Z5128,Z1507,Z1507⟩,⟨(R u113 Z2534 113),(R (R Z6012 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z165,Z3602,(R (R Z7197 u44 44) u108 108),Z165⟩,⟨Z966,(R Z4738 u76 76),Z966,Z966⟩,⟨Z1822,(R (R Z5284 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2753,(R (R Z6214 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z373,Z3842,(R Z7400 u88 88),Z373⟩,⟨(R Z1177 u88 88),(R Z4851 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2112,(R (R (R Z5542 u38 38) u90 90) u102 102),Z2112,Z2112⟩,⟨Z3005,Z6450,Z3005,Z3005⟩⟩,⟨⟨(R Z562 u76 76),Z4132,Z7577,(R Z562 u76 76)⟩,⟨Z1375,(R (R Z4971 u76 76) u90 90),Z1375,Z1375⟩,⟨Z2345,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2345,Z2345⟩,⟨Z3203,Z6721,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,Z7044,(R u65 Z34 65)⟩,⟨(R u15 Z763 15),(R Z4532 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5158 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6078,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u1 Z211 1),Z3644,Z7228,(R u1 Z211 1)⟩,⟨Z998,(R (R Z4759 u38 38) u102 102),Z998,Z998⟩,⟨Z1886,Z5431,Z1886,Z1886⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6298,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3879,Z7438,(R Z404 u88 88)⟩,⟨Z1256,(R (R Z4872 u38 38) u102 102),Z1256,Z1256⟩,⟨Z2144,(R Z5573 u90 90),Z2144,Z2144⟩,⟨(R u127 Z3050 127),Z6512,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4194,Z7641,(R u79 Z647 79)⟩,⟨Z1400,(R (R Z5005 u76 76) u96 96),Z1400,Z1400⟩,⟨Z2381,(R (R Z5754 u38 38) u102 102),Z2381,Z2381⟩,⟨Z3228,Z6763,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,Z7098,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4590 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5225 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6122,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3697,(R (R Z7286 u44 44) u108 108),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1048 u22 22),Z4783,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2006,(R (R Z5474 u38 38) u102 102),Z2006,Z2006⟩,⟨(R u49 Z2920 49),(R Z6354 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,(R Z4006 u96 96),(R Z7503 u88 88),Z459⟩,⟨Z1292,Z4897,Z1292,Z1292⟩,⟨Z2182,Z5615,Z2182,Z2182⟩,⟨(R u116 Z3106 116),Z6580,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z694,Z4246,(R (R Z7673 u44 44) u108 108),Z694⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5038 u76 76),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5795 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z6813 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3555,(R (R Z7153 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z926,Z4644,Z926,Z926⟩,⟨Z1765,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2692 116) 120),Z6172,(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩⟩,⟨⟨(R u79 Z331 79),Z3759,Z7334,(R u79 Z331 79)⟩,⟨(R u86 Z1121 86),(R Z4822 u90 90),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2063,(R Z5519 u90 90),Z2063,Z2063⟩,⟨Z2966,Z6404,Z2966,Z2966⟩⟩,⟨⟨(R Z507 u76 76),(R Z4054 u76 76),(R (R (R Z7534 u44 44) u88 88) u108 108),(R Z507 u76 76)⟩,⟨Z1308,(R Z4930 u76 76),Z1308,Z1308⟩,⟨(R Z2240 u108 108),(R (R Z5676 u38 38) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3163 127),Z6670,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z717,(R Z4396 u90 90),(R (R Z7754 u44 44) u108 108),Z717⟩,⟨Z1479,Z5098,Z1479,Z1479⟩,⟨(R u49 Z2510 49),Z5879,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),(R (R Z6864 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z6985,(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R (R Z4478 u38 38) u102 102),(R (R Z7836 u44 44) u108 108),(R u79 Z750 79)⟩,⟨Z1516,(R Z5138 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2538 113),Z6034,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3615,(R Z7207 u88 88),(R Z188 u76 76)⟩,⟨Z971,(R Z4743 u76 76),Z971,Z971⟩,⟨Z1845,Z5297,Z1845,Z1845⟩,⟨(R (R Z2778 u22 22) u38 38),Z6228,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z378,Z3854,(R Z7407 u88 88),Z378⟩,⟨Z1188,(R Z4855 u96 96),Z1188,Z1188⟩,⟨Z2121,(R Z5550 u90 90),Z2121,Z2121⟩,⟨(R Z3014 u90 90),Z6472,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z587 u44 44),Z4142,(R (R Z7600 u44 44) u108 108),(R Z587 u44 44)⟩,⟨Z1383,(R (R Z4975 u76 76) u90 90),Z1383,Z1383⟩,⟨Z2351,(R Z5731 u96 96),Z2351,Z2351⟩,⟨Z3213,(R Z6734 u88 88),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R Z7054 u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),(R Z4546 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5163 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z6094,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3656,Z7237,(R u65 Z226 65)⟩,⟨(R u116 Z1005 116),Z4766,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1911,Z5442,Z1911,Z1911⟩,⟨(R u127 Z2852 127),Z6308,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R (R Z7469 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1273,Z4877,Z1273,Z1273⟩,⟨Z2154,(R Z5583 u90 90),Z2154,Z2154⟩,⟨(R u127 Z3061 127),Z6530,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4204,(R (R Z7647 u44 44) u108 108),(R u79 Z659 79)⟩,⟨Z1404,(R (R Z5011 u76 76) u96 96),Z1404,Z1404⟩,⟨Z2390,(R (R Z5760 u38 38) u102 102),Z2390,Z2390⟩,⟨(R u63 Z3237 63),Z6775,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,Z7107,(R u65 Z70 65)⟩,⟨(R Z885 u22 22),(R (R Z4600 u38 38) u102 102),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1728,(R Z5229 u90 90),Z1728,Z1728⟩,⟨(R u113 Z2636 113),Z6132,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3716,(R Z7309 u88 88),(R u86 Z276 86)⟩,⟨(R u86 Z1057 86),Z4803,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2024,Z5484,Z2024,Z2024⟩,⟨(R u49 Z2932 49),(R Z6362 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z472,Z4020,(R (R (R Z7507 u44 44) u88 88) u108 108),Z472⟩,⟨Z1296,(R Z4904 u76 76),Z1296,Z1296⟩,⟨(R Z2186 u108 108),(R (R Z5624 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3120 u108 108),Z6600,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z704,Z4332,(R (R Z7681 u44 44) u108 108),Z704⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5059 u90 90),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5800 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z6822,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R (R Z7165 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z937,Z4660,Z937,Z937⟩,⟨Z1783,(R (R Z5268 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z6182,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3763,Z7342,(R u79 Z341 79)⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R Z4829 u38 38) u102 102),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2074,(R (R (R Z5523 u38 38) u90 90) u102 102),Z2074,Z2074⟩,⟨Z2978,Z6410,Z2978,Z2978⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4070 u76 76),(R Z7545 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1314,(R Z4954 u76 76),Z1314,Z1314⟩,⟨Z2312,Z5704,Z2312,Z2312⟩,⟨Z3175,(R (R Z6682 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z721,(R Z4406 u90 90),(R (R Z7771 u44 44) u108 108),Z721⟩,⟨Z1491,(R Z5103 u90 90),Z1491,Z1491⟩,⟨(R u49 Z2515 49),Z5958,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R (R Z6876 u44 44) u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R (R Z7017 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z754 79),(R Z4514 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u86 Z1534 86),(R Z5142 u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2547 49),Z6050,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3620,(R Z7214 u88 88),(R Z192 u76 76)⟩,⟨Z976,(R Z4747 u76 76),Z976,Z976⟩,⟨Z1851,(R Z5419 u90 90),Z1851,Z1851⟩,⟨(R u120 Z2790 120),Z6244,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z390,Z3863,Z7412,Z390⟩,⟨(R (R Z1204 u22 22) u56 56),Z4861,(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2131,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2131,Z2131⟩,⟨Z3018,Z6488,Z3018,Z3018⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4156 u38 38) u102 102),Z7617,(R Z591 u44 44)⟩,⟨Z1392,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1392,Z1392⟩,⟨Z2360,(R Z5739 u96 96),Z2360,Z2360⟩,⟨Z3220,Z6742,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R Z7085 u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z793 79),(R (R Z4554 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1630,Z5209,Z1630,Z1630⟩,⟨(R u49 Z2607 49),Z6104,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3668,(R (R Z7260 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R u116 Z1012 116),Z4772,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z1922 u102 102),(R Z5454 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 (R u116 Z2896 116) 120),(R (R Z6330 u44 44) u108 108),(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3978,(R Z7490 u88 88),(R u65 Z440 65)⟩,⟨(R Z1282 u90 90),Z4885,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2168,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2168,Z2168⟩,⟨Z3071,Z6542,Z3071,Z3071⟩⟩,⟨⟨Z676,(R (R Z4218 u38 38) u102 102),(R (R Z7655 u44 44) u108 108),Z676⟩,⟨Z1408,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1408,Z1408⟩,⟨Z2397,Z5775,Z2397,Z2397⟩,⟨(R u127 Z3248 127),(R Z6795 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R (R Z7113 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R Z889 u22 22),(R (R Z4608 u38 38) u102 102),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1736,(R Z5236 u96 96),Z1736,Z1736⟩,⟨(R u120 (R u116 Z2684 116) 120),Z6146,(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨(R u86 Z287 86),Z3722,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u86 Z287 86)⟩,⟨(R u86 Z1107 86),(R Z4813 u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2030,Z5499,Z2030,Z2030⟩,⟨(R u113 Z2947 113),(R Z6378 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z480,Z4030,(R Z7513 u88 88),Z480⟩,⟨Z1300,(R Z4911 u76 76),Z1300,Z1300⟩,⟨(R Z2210 u44 44),(R (R (R Z5654 u38 38) u96 96) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3136 63),Z6628,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z708,Z4368,(R (R Z7713 u44 44) u108 108),Z708⟩,⟨Z1464,Z5069,Z1464,Z1464⟩,⟨Z2478,(R (R Z5806 u38 38) u102 102),Z2478,Z2478⟩,⟨(R u63 Z3265 63),Z6832,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z152,Z3575,Z7175,Z152⟩,⟨Z941,Z4694,Z941,Z941⟩,⟨Z1809,Z5275,Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z6190,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z349,Z3774,Z7347,Z349⟩,⟨Z1129,Z4837,Z1129,Z1129⟩,⟨Z2083,(R (R Z5532 u90 90) u96 96),Z2083,Z2083⟩,⟨Z2987,Z6420,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7556 u88 88),(R u15 Z518 15)⟩,⟨Z1357,(R Z4958 u76 76),Z1357,Z1357⟩,⟨Z2326,(R Z5713 u96 96),Z2326,Z2326⟩,⟨Z3188,Z6710,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z731 15),(R Z4420 u90 90),(R (R Z7789 u44 44) u108 108),(R u15 Z731 15)⟩,⟨Z1496,(R Z5108 u90 90),Z1496,Z1496⟩,⟨(R u113 Z2526 113),Z5978,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3322,(R (R Z6927 u44 44) u108 108),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,(R Z6952 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z743 79),(R (R Z4436 u38 38) u102 102),(R (R Z7811 u44 44) u108 108),(R u79 Z743 79)⟩,⟨Z1503,(R (R Z5118 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2531 113),Z5992,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z161,Z3591,Z7184,Z161⟩,⟨Z960,(R Z4734 u76 76),Z960,Z960⟩,⟨Z1817,(R (R Z5280 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2744 113),Z6204,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z366,Z3817,(R (R Z7378 u44 44) u108 108),Z366⟩,⟨Z1167,Z4848,Z1167,Z1167⟩,⟨Z2107,(R (R Z5538 u90 90) u96 96),Z2107,Z2107⟩,⟨Z2997,Z6444,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z555 79),(R Z4116 u76 76),(R Z7566 u88 88),(R u79 Z555 79)⟩,⟨Z1369,(R (R (R Z4968 u76 76) u90 90) u96 96),Z1369,Z1369⟩,⟨Z2342,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2342,Z2342⟩,⟨Z3199,Z6718,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,Z7040,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1553,Z5150,Z1553,Z1553⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6060,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3639,(R (R Z7222 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z987,Z4756,Z987,Z987⟩,⟨(R Z1866 u108 108),(R Z5424 u90 90),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u63 Z2826 63),(R (R Z6274 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z401,Z3874,Z7433,Z401⟩,⟨Z1241,(R (R Z4869 u38 38) u102 102),Z1241,Z1241⟩,⟨Z2141,(R Z5565 u90 90),Z2141,Z2141⟩,⟨(R u63 Z3037 63),Z6500,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4176,Z7634,(R u15 Z634 15)⟩,⟨Z1397,(R (R Z5002 u76 76) u96 96),Z1397,Z1397⟩,⟨Z2377,(R Z5749 u96 96),Z2377,Z2377⟩,⟨Z3225,Z6751,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R Z7094 u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4582,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5222 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6116 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z258,Z3686,(R (R Z7278 u44 44) u108 108),Z258⟩,⟨(R Z1044 u22 22),Z4777,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2002,(R (R Z5464 u38 38) u102 102),Z2002,Z2002⟩,⟨Z2912,Z6348,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),(R Z3996 u90 90),(R Z7500 u88 88),(R u65 Z450 65)⟩,⟨Z1289,Z4893,Z1289,Z1289⟩,⟨Z2179,(R (R Z5608 u38 38) u102 102),Z2179,Z2179⟩,⟨(R (R Z3096 u44 44) u52 52),Z6562,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z691,Z4234,(R (R Z7668 u44 44) u108 108),Z691⟩,⟨Z1414,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5791 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6804 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,(R (R Z7140 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z922,(R (R Z4620 u38 38) u102 102),Z922,Z922⟩,⟨(R Z1761 u102 102),Z5248,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2689 116),Z6164,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3741,Z7321,(R u15 Z309 15)⟩,⟨(R u86 Z1112 86),(R Z4818 u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5510 u90 90) u96 96),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u113 Z2958 113),(R Z6398 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z492,Z4046,(R Z7524 u88 88),Z492⟩,⟨Z1305,(R (R Z4926 u76 76) u96 96),Z1305,Z1305⟩,⟨(R Z2236 u108 108),(R (R Z5663 u38 38) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3153 127),Z6658,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z714,(R (R (R Z4386 u38 38) u90 90) u102 102),(R (R Z7736 u44 44) u108 108),Z714⟩,⟨Z1471,(R (R Z5093 u38 38) u102 102),Z1471,Z1471⟩,⟨Z2504,(R (R Z5813 u38 38) u102 102),Z2504,Z2504⟩,⟨(R u63 Z3274 63),Z6847,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,Z6973,(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4464,(R (R Z7826 u44 44) u108 108),(R u79 Z747 79)⟩,⟨Z1510,(R (R Z5129 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2535 113),Z6028,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z173,Z3604,(R Z7202 u88 88),Z173⟩,⟨Z967,(R (R Z4740 u76 76) u96 96),Z967,Z967⟩,⟨Z1825,Z5288,Z1825,Z1825⟩,⟨(R (R Z2775 u22 22) u56 56),(R (R Z6216 u44 44) u108 108),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨Z374,Z3847,(R Z7403 u88 88),Z374⟩,⟨(R Z1179 u88 88),(R Z4852 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2115,(R Z5544 u90 90),Z2115,Z2115⟩,⟨Z3008,Z6452,Z3008,Z3008⟩⟩,⟨⟨Z577,(R Z4134 u90 90),(R (R Z7583 u44 44) u108 108),Z577⟩,⟨Z1376,(R (R Z4972 u76 76) u90 90),Z1376,Z1376⟩,⟨Z2347,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2347,Z2347⟩,⟨Z3209,(R (R Z6726 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3454,Z7046,Z35⟩,⟨(R u15 Z764 15),(R Z4534 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5159 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),Z6080,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3645,Z7229,(R u1 Z213 1)⟩,⟨Z999,Z4760,Z999,Z999⟩,⟨Z1891,(R Z5432 u96 96),Z1891,Z1891⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6300,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3880,Z7443,(R Z405 u88 88)⟩,⟨Z1257,(R (R Z4874 u38 38) u102 102),Z1257,Z1257⟩,⟨Z2145,(R Z5576 u90 90),Z2145,Z2145⟩,⟨(R u127 Z3051 127),(R (R Z6514 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4198 u90 90),Z7642,(R u79 Z648 79)⟩,⟨Z1401,(R (R Z5006 u76 76) u96 96),Z1401,Z1401⟩,⟨Z2384,(R (R Z5755 u38 38) u102 102),Z2384,Z2384⟩,⟨Z3229,(R Z6765 u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,Z7100,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4592 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6126,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3701,(R Z7293 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1051 86),(R Z4799 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2007,(R (R Z5477 u38 38) u102 102),Z2007,Z2007⟩,⟨(R u49 Z2921 49),(R Z6356 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z460,(R Z4008 u96 96),(R Z7504 u88 88),Z460⟩,⟨Z1293,Z4899,Z1293,Z1293⟩,⟨(R Z2183 u108 108),(R (R Z5617 u38 38) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u116 Z3108 116),(R (R Z6582 u44 44) u108 108),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z695,Z4248,Z7677,Z695⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5040 u76 76),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5796 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),Z6817,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,Z7157,(R u65 Z126 65)⟩,⟨Z934,Z4654,Z934,Z934⟩,⟨Z1770,(R Z5261 u96 96),Z1770,Z1770⟩,⟨(R u116 Z2697 116),Z6174,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3760,Z7336,(R u79 Z334 79)⟩,⟨(R u86 Z1122 86),(R Z4825 u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u120 Z2064 120),(R Z5520 u90 90),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2972,Z6406,Z2972,Z2972⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4056 u76 76),(R (R (R Z7541 u44 44) u88 88) u108 108),(R (R Z508 u76 76) u90 90)⟩,⟨Z1309,(R Z4933 u76 76),Z1309,Z1309⟩,⟨Z2241,(R (R Z5678 u38 38) u102 102),Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6672,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z718,(R Z4400 u90 90),(R (R Z7759 u44 44) u108 108),Z718⟩,⟨Z1480,Z5100,Z1480,Z1480⟩,⟨(R u49 Z2511 49),(R (R Z5934 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R (R Z6869 u44 44) u108 108),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,(R (R Z6987 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R (R Z4480 u38 38) u102 102),(R (R Z7845 u44 44) u108 108),(R u79 Z751 79)⟩,⟨Z1519,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2540 113),Z6036,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3616,(R Z7208 u88 88),(R Z189 u76 76)⟩,⟨Z972,(R Z4744 u76 76),Z972,Z972⟩,⟨(R u116 Z1847 116),Z5299,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6230,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z380,Z3858,(R Z7409 u88 88),Z380⟩,⟨Z1190,(R Z4857 u96 96),Z1190,Z1190⟩,⟨Z2125,(R (R (R Z5551 u38 38) u90 90) u102 102),Z2125,Z2125⟩,⟨(R Z3015 u90 90),(R (R Z6474 u44 44) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4146 u96 96),Z7604,(R Z588 u44 44)⟩,⟨Z1388,(R (R Z4977 u76 76) u90 90),Z1388,Z1388⟩,⟨Z2352,(R Z5734 u96 96),Z2352,Z2352⟩,⟨Z3215,Z6735,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R (R Z7063 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u15 Z768 15),(R Z4548 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1617,(R (R Z5164 u38 38) u102 102),Z1617,Z1617⟩,⟨(R u113 Z2576 113),Z6098,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3661,(R (R Z7243 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u116 Z1006 116),Z4767,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z1918 u102 102),(R Z5443 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u120 (R u116 Z2886 116) 120),Z6310,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3931 u96 96),(R (R Z7479 u44 44) u108 108),(R u1 Z426 1)⟩,⟨Z1274,Z4881,Z1274,Z1274⟩,⟨Z2155,(R Z5587 u96 96),Z2155,Z2155⟩,⟨(R u127 Z3062 127),Z6532,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4206,Z7650,(R u79 Z660 79)⟩,⟨Z1405,(R (R (R Z5012 u38 38) u76 76) u102 102),Z1405,Z1405⟩,⟨Z2393,Z5769,Z2393,Z2393⟩,⟨(R u63 Z3239 63),(R (R Z6788 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,Z7108,(R u65 Z71 65)⟩,⟨(R Z886 u22 22),(R (R Z4602 u38 38) u102 102),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1733 u38 38),(R Z5230 u90 90),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u120 (R u116 Z2678 116) 120),Z6134,(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R u86 Z281 86),Z3718,(R Z7311 u88 88),(R u86 Z281 86)⟩,⟨(R u86 Z1058 86),(R (R Z4804 u38 38) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2027,Z5486,Z2027,Z2027⟩,⟨(R u113 Z2940 113),(R Z6364 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z475,Z4024,(R Z7510 u88 88),Z475⟩,⟨Z1297,(R Z4906 u76 76),Z1297,Z1297⟩,⟨Z2187,Z5626,Z2187,Z2187⟩,⟨Z3124,Z6608,Z3124,Z3124⟩⟩,⟨⟨Z705,(R (R Z4334 u38 38) u102 102),(R (R Z7692 u44 44) u108 108),Z705⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5062 u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2454,(R (R Z5801 u38 38) u102 102),Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R (R Z6824 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,(R (R Z7166 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z938,Z4672,Z938,Z938⟩,⟨Z1788,Z5269,Z1788,Z1788⟩,⟨(R u49 Z2719 49),Z6184,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3764,Z7343,(R u79 Z343 79)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4831,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u120 Z2075 120),(R Z5525 u90 90),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2981,Z6412,Z2981,Z2981⟩⟩,⟨⟨Z512,(R (R Z4078 u76 76) u96 96),(R Z7546 u88 88),Z512⟩,⟨Z1341,(R (R Z4955 u76 76) u96 96),Z1341,Z1341⟩,⟨Z2317,(R (R (R Z5708 u38 38) u96 96) u102 102),Z2317,Z2317⟩,⟨Z3177,(R (R Z6684 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨Z722,(R Z4408 u90 90),(R (R Z7777 u44 44) u108 108),Z722⟩,⟨Z1492,(R (R Z5104 u90 90) u96 96),Z1492,Z1492⟩,⟨(R u49 Z2518 49),Z5960,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R (R Z6877 u44 44) u108 108),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,(R (R Z7022 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z755 79),(R Z4516 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u86 Z1535 86),(R Z5144 u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2548 49),Z6052,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3632,Z7215,(R Z193 u76 76)⟩,⟨Z978,(R Z4749 u76 76),Z978,Z978⟩,⟨(R u116 Z1854 116),(R (R Z5420 u90 90) u96 96),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 (R u86 Z2792 86) 120),Z6248,(R u120 (R u86 Z2792 86) 120),(R u120 (R u86 Z2792 86) 120)⟩⟩,⟨⟨Z392,Z3864,Z7423,Z392⟩,⟨(R (R Z1205 u22 22) u56 56),Z4862,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2133,(R (R (R Z5555 u38 38) u90 90) u102 102),Z2133,Z2133⟩,⟨(R u63 Z3023 63),Z6490,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4162,(R (R Z7618 u44 44) u108 108),(R u15 Z621 15)⟩,⟨Z1393,(R Z4987 u76 76),Z1393,Z1393⟩,⟨Z2361,(R Z5741 u96 96),Z2361,Z2361⟩,⟨Z3221,(R (R Z6743 u44 44) u108 108),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R Z7088 u88 88),(R u1 Z43 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4556 u38 38) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1631,Z5210,Z1631,Z1631⟩,⟨(R u49 Z2608 49),Z6108,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3670,Z7264,(R u65 Z238 65)⟩,⟨(R u116 Z1016 116),(R Z4773 u96 96),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1923,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1923,Z1923⟩,⟨(R u120 (R u116 Z2897 116) 120),(R (R Z6332 u44 44) u108 108),(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3980,(R Z7491 u88 88),(R u65 Z441 65)⟩,⟨(R Z1283 u90 90),Z4888,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2169,(R Z5601 u96 96),Z2169,Z2169⟩,⟨(R (R Z3092 u44 44) u52 52),Z6546,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z682,(R (R Z4220 u38 38) u102 102),Z7658,Z682⟩,⟨Z1410,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1410,Z1410⟩,⟨(R Z2398 u102 102),Z5779,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3249 127),(R Z6798 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,Z7117,(R u1 Z92 1)⟩,⟨(R u86 Z902 86),(R (R Z4613 u38 38) u102 102),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R Z1737 u38 38),Z5237,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 (R u116 Z2685 116) 120),Z6148,(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩⟩,⟨⟨(R u86 Z290 86),Z3733,(R Z7316 u88 88),(R u86 Z290 86)⟩,⟨(R u86 Z1108 86),(R Z4814 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2035,Z5504,Z2035,Z2035⟩,⟨(R u113 Z2952 113),(R Z6380 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z481,Z4034,(R Z7514 u88 88),Z481⟩,⟨Z1301,(R (R (R Z4912 u38 38) u76 76) u102 102),Z1301,Z1301⟩,⟨(R Z2212 u44 44),(R Z5656 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3138 63),Z6630,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z709,(R Z4370 u90 90),(R (R Z7718 u44 44) u108 108),Z709⟩,⟨Z1465,(R Z5088 u90 90),Z1465,Z1465⟩,⟨(R Z2479 u44 44),(R (R Z5807 u38 38) u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3267 63),(R (R Z6834 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z153,Z3578,Z7176,Z153⟩,⟨Z948,Z4706,Z948,Z948⟩,⟨Z1812,Z5276,Z1812,Z1812⟩,⟨(R u113 Z2733 113),Z6192,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z353,Z3810,(R (R Z7348 u44 44) u108 108),Z353⟩,⟨Z1130,(R Z4838 u96 96),Z1130,Z1130⟩,⟨Z2084,(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),Z2084,Z2084⟩,⟨Z2989,Z6424,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4088 u38 38) u76 76) u102 102),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u15 Z519 15)⟩,⟨Z1362,(R Z4962 u76 76),Z1362,Z1362⟩,⟨Z2327,(R Z5715 u96 96),Z2327,Z2327⟩,⟨Z3194,Z6712,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z732 15),(R Z4426 u96 96),(R (R Z7790 u44 44) u108 108),(R u15 Z732 15)⟩,⟨Z1497,(R Z5110 u90 90),Z1497,Z1497⟩,⟨(R u113 Z2527 113),Z5980,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R (R Z6941 u44 44) u108 108),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3357,(R (R (R Z6954 u44 44) u88 88) u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z744 79),Z4450,(R (R Z7818 u44 44) u108 108),(R u79 Z744 79)⟩,⟨Z1504,Z5120,Z1504,Z1504⟩,⟨(R u113 Z2532 113),Z6006,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z162,Z3595,Z7190,Z162⟩,⟨Z961,(R Z4736 u76 76),Z961,Z961⟩,⟨Z1818,(R (R Z5281 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u113 Z2745 113),Z6210,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z369,Z3823,(R (R Z7388 u44 44) u108 108),Z369⟩,⟨Z1168,(R Z4849 u96 96),Z1168,Z1168⟩,⟨Z2108,(R (R Z5540 u90 90) u96 96),Z2108,Z2108⟩,⟨Z3002,Z6446,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z556 79),Z4122,Z7567,(R u79 Z556 79)⟩,⟨Z1370,(R (R Z4969 u76 76) u90 90),Z1370,Z1370⟩,⟨Z2343,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2343,Z2343⟩,⟨Z3200,Z6719,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3437,Z7041,(R u65 Z31 65)⟩,⟨(R u15 Z761 15),(R Z4522 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5153,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6062,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u1 Z206 1),Z3641,Z7226,(R u1 Z206 1)⟩,⟨(R Z992 u52 52),(R Z4757 u96 96),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1871,(R Z5427 u90 90),Z1871,Z1871⟩,⟨(R u127 (R u120 Z2834 120) 127),(R (R Z6276 u44 44) u108 108),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3875,Z7434,(R Z402 u88 88)⟩,⟨Z1247,(R (R Z4870 u38 38) u102 102),Z1247,Z1247⟩,⟨Z2142,(R Z5568 u90 90),Z2142,Z2142⟩,⟨(R u127 Z3045 127),Z6504,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4182,Z7636,(R u79 Z645 79)⟩,⟨Z1398,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),Z1398,Z1398⟩,⟨Z2378,(R Z5752 u96 96),Z2378,Z2378⟩,⟨Z3226,(R (R Z6759 u44 44) u108 108),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,Z7095,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4584,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5223 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6118,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R Z268 u22 22),Z3690,(R (R Z7283 u44 44) u108 108),(R Z268 u22 22)⟩,⟨(R Z1045 u22 22),Z4780,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2003,Z5469,Z2003,Z2003⟩,⟨(R u49 Z2914 49),(R Z6350 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3998,(R Z7501 u88 88),(R u65 Z452 65)⟩,⟨Z1290,Z4894,Z1290,Z1290⟩,⟨Z2180,Z5611,Z2180,Z2180⟩,⟨(R (R Z3097 u44 44) u52 52),Z6566,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z692,Z4238,Z7671,Z692⟩,⟨Z1416,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1416,Z1416⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5792 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6805 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3551,Z7144,(R u65 Z116 65)⟩,⟨Z923,Z4634,Z923,Z923⟩,⟨Z1762,(R (R Z5249 u38 38) u102 102),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2690 116) 120),Z6166,(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩⟩,⟨⟨(R u15 Z320 15),Z3756,Z7332,(R u15 Z320 15)⟩,⟨(R u86 Z1119 86),(R Z4819 u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5514 u90 90),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z2961,(R Z6400 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z503,Z4048,(R (R (R Z7526 u44 44) u88 88) u108 108),Z503⟩,⟨Z1306,(R Z4927 u76 76),Z1306,Z1306⟩,⟨(R Z2237 u108 108),Z5671,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3154 127),Z6666,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z715,(R (R (R Z4388 u38 38) u90 90) u102 102),(R (R Z7743 u44 44) u108 108),Z715⟩,⟨Z1473,Z5094,Z1473,Z1473⟩,⟨(R Z2505 u108 108),(R (R Z5816 u38 38) u102 102),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3291 127),(R (R Z6851 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,Z6975,(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4466,(R (R Z7833 u44 44) u108 108),(R u79 Z748 79)⟩,⟨Z1512,Z5134,Z1512,Z1512⟩,⟨(R u113 Z2536 113),Z6030,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z179,Z3613,(R Z7203 u88 88),Z179⟩,⟨Z969,(R Z4741 u76 76),Z969,Z969⟩,⟨Z1831,Z5294,Z1831,Z1831⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6218,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z375,Z3848,(R Z7404 u88 88),Z375⟩,⟨(R Z1180 u88 88),(R Z4853 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2116,(R Z5545 u90 90),Z2116,Z2116⟩,⟨Z3012,Z6454,Z3012,Z3012⟩⟩,⟨⟨Z579,(R Z4136 u90 90),Z7587,Z579⟩,⟨Z1381,(R (R Z4973 u76 76) u90 90),Z1381,Z1381⟩,⟨Z2348,(R Z5728 u96 96),Z2348,Z2348⟩,⟨Z3210,Z6730,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R (R Z7048 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),(R Z4538 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5160 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),(R (R Z6082 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,Z7231,(R u65 Z221 65)⟩,⟨(R u116 Z1000 116),Z4761,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R Z1894 u38 38),(R (R Z5434 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2847 127),Z6304,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z406,Z3881,(R (R Z7448 u44 44) u108 108),Z406⟩,⟨Z1259,(R (R Z4875 u38 38) u102 102),Z1259,Z1259⟩,⟨Z2146,(R Z5577 u90 90),Z2146,Z2146⟩,⟨(R u127 Z3056 127),(R (R Z6516 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4200 u90 90),Z7645,(R u79 Z656 79)⟩,⟨Z1402,(R (R Z5008 u76 76) u96 96),Z1402,Z1402⟩,⟨Z2386,(R (R Z5757 u38 38) u102 102),Z2386,Z2386⟩,⟨(R u63 Z3232 63),Z6767,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3510,(R (R Z7102 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4594 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5227 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6128,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3703,(R Z7307 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1052 86),Z4800,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2009,(R (R Z5479 u38 38) u102 102),Z2009,Z2009⟩,⟨(R u49 Z2927 49),(R Z6358 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z465,(R (R Z4014 u38 38) u102 102),(R Z7505 u88 88),Z465⟩,⟨Z1294,Z4900,Z1294,Z1294⟩,⟨(R Z2184 u108 108),(R (R Z5621 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u116 Z3112 116),(R (R Z6584 u44 44) u108 108),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z697,Z4250,(R (R Z7678 u44 44) u108 108),Z697⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5043 u76 76),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5797 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),Z6818,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,(R (R Z7158 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z935,Z4656,Z935,Z935⟩,⟨Z1773,(R Z5266 u96 96),Z1773,Z1773⟩,⟨Z2700,Z6176,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z335 79),Z3761,(R (R Z7338 u44 44) u108 108),(R u79 Z335 79)⟩,⟨(R (R u86 Z1123 86) u88 88),Z4826,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R u120 Z2066 120),(R (R Z5521 u90 90) u96 96),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z2976,Z6407,Z2976,Z2976⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4064 u76 76),(R Z7542 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1310,(R Z4935 u76 76),Z1310,Z1310⟩,⟨Z2295,(R (R Z5679 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R (R Z6674 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z719,(R Z4402 u90 90),(R (R Z7761 u44 44) u108 108),Z719⟩,⟨Z1482,Z5101,Z1482,Z1482⟩,⟨(R u49 Z2513 49),(R (R Z5935 u44 44) u108 108),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3296 127),Z6873,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R (R Z6996 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u79 Z752 79),Z4498,(R (R Z7848 u44 44) u108 108),(R u79 Z752 79)⟩,⟨(R Z1525 u22 22),(R Z5140 u96 96),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2541,Z6042,Z2541,Z2541⟩⟩,⟨⟨Z190,Z3618,(R (R (R Z7210 u44 44) u88 88) u108 108),Z190⟩,⟨Z973,(R Z4745 u76 76),Z973,Z973⟩,⟨Z1848,Z5308,Z1848,Z1848⟩,⟨(R u120 Z2781 120),Z6232,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z383,Z3860,(R Z7410 u88 88),Z383⟩,⟨Z1199,(R Z4858 u96 96),Z1199,Z1199⟩,⟨Z2128,(R (R (R Z5552 u38 38) u90 90) u102 102),Z2128,Z2128⟩,⟨(R Z3016 u90 90),(R (R Z6476 u44 44) u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4148 u96 96),(R (R Z7607 u44 44) u108 108),(R Z589 u44 44)⟩,⟨Z1389,(R (R Z4980 u76 76) u96 96),Z1389,Z1389⟩,⟨Z2355,(R Z5736 u96 96),Z2355,Z2355⟩,⟨Z3216,Z6738,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R Z7082 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R Z4550 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1627,Z5177,Z1627,Z1627⟩,⟨(R u113 Z2577 113),Z6100,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3663,Z7247,(R u65 Z232 65)⟩,⟨Z1010,Z4769,Z1010,Z1010⟩,⟨(R Z1919 u102 102),Z5452,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2888 120),Z6326,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3974 u76 76),(R (R Z7482 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1277,Z4883,Z1277,Z1277⟩,⟨Z2156,(R (R Z5589 u38 38) u102 102),Z2156,Z2156⟩,⟨(R u127 Z3063 127),Z6534,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,(R Z4210 u96 96),Z7651,Z669⟩,⟨Z1406,(R Z5014 u76 76),Z1406,Z1406⟩,⟨(R Z2395 u102 102),Z5770,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3241 63),(R Z6793 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z87,Z3524,Z7111,Z87⟩,⟨(R Z887 u22 22),(R (R Z4604 u38 38) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1734 u38 38),(R Z5231 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 (R u116 Z2679 116) 120),Z6136,(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩⟩,⟨⟨Z284,Z3719,(R Z7312 u88 88),Z284⟩,⟨(R u86 Z1059 86),Z4806,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2028,Z5490,Z2028,Z2028⟩,⟨(R u113 Z2943 113),(R Z6366 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z476,Z4026,(R Z7511 u88 88),Z476⟩,⟨Z1298,(R (R Z4907 u76 76) u90 90),Z1298,Z1298⟩,⟨(R Z2188 u108 108),Z5639,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z6610 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z706,Z4356,(R (R Z7700 u44 44) u108 108),Z706⟩,⟨Z1447,(R (R Z5064 u38 38) u102 102),Z1447,Z1447⟩,⟨(R Z2476 u44 44),(R (R Z5802 u38 38) u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3263 127),Z6827,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z139,Z3572,Z7169,Z139⟩,⟨Z939,Z4680,Z939,Z939⟩,⟨Z1789,Z5270,Z1789,Z1789⟩,⟨(R u113 Z2727 113),Z6186,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3765,Z7344,(R u79 Z344 79)⟩,⟨(R u86 Z1127 86),Z4832,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u120 Z2076 120),(R Z5528 u90 90),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2983,Z6414,Z2983,Z2983⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4080 u76 76) u96 96),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u15 Z513 15)⟩,⟨Z1343,(R Z4956 u76 76),Z1343,Z1343⟩,⟨Z2318,(R Z5709 u96 96),Z2318,Z2318⟩,⟨Z3182,(R (R Z6686 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z723,(R Z4418 u90 90),(R (R Z7782 u44 44) u108 108),Z723⟩,⟨Z1494,(R Z5105 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2524 49),Z5962,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,Z6884,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3420,(R (R Z7027 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z757 79),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1536,(R Z5146 u96 96),Z1536,Z1536⟩,⟨(R u49 Z2549 49),Z6054,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z194,Z3633,Z7216,Z194⟩,⟨Z981,(R Z4750 u76 76),Z981,Z981⟩,⟨(R u116 Z1856 116),(R Z5421 u90 90),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u86 Z2794 86) 120),Z6252,(R u120 (R u86 Z2794 86) 120),(R u120 (R u86 Z2794 86) 120)⟩⟩,⟨⟨Z394,Z3866,Z7426,Z394⟩,⟨(R (R Z1208 u22 22) u56 56),Z4864,(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2134,(R (R (R Z5557 u38 38) u90 90) u102 102),Z2134,Z2134⟩,⟨(R u63 Z3024 63),Z6492,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4164,(R (R Z7623 u44 44) u108 108),(R u15 Z622 15)⟩,⟨Z1394,(R Z4989 u76 76),Z1394,Z1394⟩,⟨Z2364,(R Z5742 u96 96),Z2364,Z2364⟩,⟨Z3222,Z6746,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R (R (R Z7090 u44 44) u88 88) u108 108),(R u1 Z44 1)⟩,⟨Z811,Z4566,Z811,Z811⟩,⟨Z1659,Z5212,Z1659,Z1659⟩,⟨(R u49 Z2609 49),Z6110,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R (R Z7267 u44 44) u108 108),(R u65 Z239 65)⟩,⟨(R Z1017 u88 88),Z4774,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1977,(R Z5457 u96 96),Z1977,Z1977⟩,⟨(R u120 Z2899 120),Z6334,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3982,(R Z7492 u88 88),(R u65 Z446 65)⟩,⟨(R Z1285 u90 90),Z4889,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2170,(R Z5604 u96 96),Z2170,Z2170⟩,⟨(R Z3093 u52 52),Z6548,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z688,Z4222,Z7659,Z688⟩,⟨Z1411,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1411,Z1411⟩,⟨(R Z2399 u102 102),Z5784,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3250 127),(R Z6799 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,(R (R Z7123 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u86 Z903 86),(R (R Z4615 u38 38) u102 102),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1753,(R (R Z5238 u38 38) u102 102),Z1753,Z1753⟩,⟨(R u120 (R u116 Z2686 116) 120),(R (R Z6150 u44 44) u108 108),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨(R Z295 u102 102),Z3735,(R Z7318 u88 88),(R Z295 u102 102)⟩,⟨(R u86 Z1109 86),(R (R Z4815 u90 90) u96 96),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2037,Z5505,Z2037,Z2037⟩,⟨(R u113 Z2953 113),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z483,Z4036,(R Z7515 u88 88),Z483⟩,⟨Z1302,(R Z4917 u76 76),Z1302,Z1302⟩,⟨(R Z2214 u44 44),(R Z5659 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),(R (R Z6636 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z710,(R Z4374 u90 90),(R (R Z7723 u44 44) u108 108),Z710⟩,⟨Z1468,Z5090,Z1468,Z1468⟩,⟨(R Z2501 u108 108),(R (R Z5809 u38 38) u102 102),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3268 63),Z6835,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z158,Z3579,Z7177,Z158⟩,⟨Z950,Z4714,Z950,Z950⟩,⟨Z1813,(R (R Z5277 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u113 Z2738 113),Z6194,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z356,Z3811,Z7352,Z356⟩,⟨Z1150,(R (R Z4840 u38 38) u102 102),Z1150,Z1150⟩,⟨Z2086,(R (R Z5534 u90 90) u96 96),Z2086,Z2086⟩,⟨Z2990,Z6428,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z531 15),(R Z4098 u76 76),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u15 Z531 15)⟩,⟨Z1363,(R Z4964 u76 76),Z1363,Z1363⟩,⟨Z2328,(R Z5716 u96 96),Z2328,Z2328⟩,⟨Z3195,Z6713,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4433 u38 38) u102 102),(R (R Z7798 u44 44) u108 108),(R u15 Z735 15)⟩,⟨Z1499,(R Z5111 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2528 113),Z5984,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,(R Z6946 u88 88),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3372,(R (R Z6966 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z745 79),Z4456,(R (R Z7823 u44 44) u108 108),(R u79 Z745 79)⟩,⟨Z1506,(R Z5127 u96 96),Z1506,Z1506⟩,⟨(R u113 Z2533 113),(R (R Z6010 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z164,Z3596,Z7191,Z164⟩,⟨Z965,(R (R Z4737 u76 76) u90 90),Z965,Z965⟩,⟨Z1819,(R (R Z5283 u38 38) u102 102),Z1819,Z1819⟩,⟨Z2750,Z6212,Z2750,Z2750⟩⟩,⟨⟨Z372,Z3830,(R Z7399 u88 88),Z372⟩,⟨(R Z1176 u88 88),(R (R (R Z4850 u38 38) u96 96) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2110,(R (R Z5541 u90 90) u96 96),Z2110,Z2110⟩,⟨Z3003,Z6448,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z557 79),Z4130,(R (R Z7573 u44 44) u108 108),(R u79 Z557 79)⟩,⟨Z1371,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z1371,Z1371⟩,⟨Z2344,(R (R (R Z5721 u38 38) u96 96) u102 102),Z2344,Z2344⟩,⟨Z3201,Z6720,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,Z7042,(R u65 Z32 65)⟩,⟨(R u15 Z762 15),(R Z4530 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5157 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6066,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u1 Z207 1),Z3642,Z7227,(R u1 Z207 1)⟩,⟨(R Z995 u52 52),Z4758,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1885,(R Z5430 u90 90),Z1885,Z1885⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6292,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3878,Z7435,(R Z403 u88 88)⟩,⟨Z1248,(R (R Z4871 u38 38) u102 102),Z1248,Z1248⟩,⟨Z2143,(R Z5571 u90 90),Z2143,Z2143⟩,⟨(R u127 Z3049 127),Z6510,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4186,(R (R Z7638 u44 44) u108 108),(R u79 Z646 79)⟩,⟨Z1399,(R (R Z5004 u76 76) u96 96),Z1399,Z1399⟩,⟨Z2380,(R (R Z5753 u38 38) u102 102),Z2380,Z2380⟩,⟨Z3227,Z6760,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z7096,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4586,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5224 u90 90) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6120,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R Z269 u38 38),Z3691,(R (R Z7285 u44 44) u108 108),(R Z269 u38 38)⟩,⟨(R Z1046 u22 22),Z4782,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2004,(R (R Z5473 u38 38) u102 102),Z2004,Z2004⟩,⟨(R u49 Z2917 49),(R Z6352 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z455,Z4002,(R Z7502 u88 88),Z455⟩,⟨Z1291,Z4896,Z1291,Z1291⟩,⟨Z2181,Z5613,Z2181,Z2181⟩,⟨(R u116 Z3099 116),Z6568,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z693,Z4240,Z7672,Z693⟩,⟨Z1429,(R Z5032 u76 76),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5794 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),Z6806,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,(R (R Z7147 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z925,Z4636,Z925,Z925⟩,⟨(R Z1763 u102 102),(R Z5258 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u116 Z2691 116) 120),Z6168,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨(R u79 Z328 79),Z3758,Z7333,(R u79 Z328 79)⟩,⟨(R u86 Z1120 86),(R Z4820 u90 90),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u120 Z2062 120),(R Z5515 u90 90),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z2965,Z6402,Z2965,Z2965⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4050 u76 76),(R Z7530 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1307,(R (R (R Z4928 u38 38) u76 76) u102 102),Z1307,Z1307⟩,⟨(R Z2238 u108 108),(R (R Z5673 u38 38) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3162 127),Z6668,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z716,(R Z4392 u90 90),(R (R Z7749 u44 44) u108 108),Z716⟩,⟨Z1478,Z5095,Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z5853,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R (R Z6858 u44 44) u108 108),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R (R Z6977 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z749 79),(R Z4470 u96 96),(R (R Z7835 u44 44) u108 108),(R u79 Z749 79)⟩,⟨Z1513,Z5137,Z1513,Z1513⟩,⟨(R u113 Z2537 113),Z6032,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z186,Z3614,(R Z7204 u88 88),Z186⟩,⟨Z970,(R (R (R Z4742 u38 38) u76 76) u102 102),Z970,Z970⟩,⟨(R (R Z1843 u44 44) u52 52),Z5296,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6226,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z377,Z3849,(R (R (R Z7406 u44 44) u88 88) u108 108),Z377⟩,⟨Z1187,(R Z4854 u96 96),Z1187,Z1187⟩,⟨Z2119,(R Z5547 u90 90),Z2119,Z2119⟩,⟨(R Z3013 u90 90),Z6470,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z586,Z4138,(R (R Z7592 u44 44) u108 108),Z586⟩,⟨Z1382,(R (R Z4974 u76 76) u90 90),Z1382,Z1382⟩,⟨Z2349,(R Z5730 u96 96),Z2349,Z2349⟩,⟨Z3211,Z6731,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,Z7052,(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R Z4540 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5161 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2574 113),(R (R Z6084 u44 44) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3654,(R (R Z7233 u44 44) u108 108),(R u65 Z225 65)⟩,⟨Z1004,Z4764,Z1004,Z1004⟩,⟨(R Z1896 u38 38),Z5441,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2850 127),Z6306,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3884,(R (R Z7456 u44 44) u108 108),(R u1 Z414 1)⟩,⟨Z1260,Z4876,Z1260,Z1260⟩,⟨Z2153,(R Z5580 u90 90),Z2153,Z2153⟩,⟨(R u127 Z3057 127),Z6526,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4202,Z7646,(R u79 Z657 79)⟩,⟨Z1403,(R (R Z5010 u76 76) u96 96),Z1403,Z1403⟩,⟨Z2387,(R (R Z5759 u38 38) u102 102),Z2387,Z2387⟩,⟨(R u63 Z3233 63),(R (R Z6774 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,Z7106,(R u65 Z69 65)⟩,⟨Z864,(R (R Z4596 u38 38) u102 102),Z864,Z864⟩,⟨Z1712,(R Z5228 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6130,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3706,(R Z7308 u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1053 86),(R Z4802 u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2010,(R (R Z5480 u38 38) u102 102),Z2010,Z2010⟩,⟨(R u49 Z2930 49),(R Z6360 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z471,(R (R Z4016 u38 38) u102 102),(R Z7506 u88 88),Z471⟩,⟨Z1295,Z4903,Z1295,Z1295⟩,⟨(R Z2185 u108 108),(R (R Z5623 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u116 Z3115 116),Z6598,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z702,(R Z4316 u90 90),(R (R Z7680 u44 44) u108 108),Z702⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5053 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5798 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),Z6820,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R (R Z7163 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z936,Z4658,Z936,Z936⟩,⟨Z1774,(R Z5267 u96 96),Z1774,Z1774⟩,⟨(R u49 Z2706 49),(R Z6178 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3762,Z7341,(R u79 Z340 79)⟩,⟨(R (R u86 Z1124 86) u88 88),(R Z4827 u96 96),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨(R u120 Z2073 120),(R Z5522 u90 90),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2977,Z6408,Z2977,Z2977⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4068 u76 76) u90 90),(R Z7544 u88 88),(R Z510 u90 90)⟩,⟨Z1311,(R (R Z4952 u76 76) u90 90),Z1311,Z1311⟩,⟨Z2300,Z5692,Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R (R Z6676 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z720,(R Z4404 u90 90),(R (R Z7762 u44 44) u108 108),Z720⟩,⟨Z1490,(R Z5102 u90 90),Z1490,Z1490⟩,⟨(R u49 Z2514 49),Z5954,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z6874 u44 44) u108 108),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,(R (R Z7004 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),Z4510,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1526 u22 22),(R Z5141 u96 96),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2546 49),(R Z6046 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3619,(R Z7211 u88 88),(R Z191 u76 76)⟩,⟨Z975,(R Z4746 u76 76),Z975,Z975⟩,⟨(R u116 Z1850 116),(R Z5418 u90 90),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 (R u86 Z2783 86) 120),Z6236,(R u120 (R u86 Z2783 86) 120),(R u120 (R u86 Z2783 86) 120)⟩⟩,⟨⟨Z386,Z3861,Z7411,Z386⟩,⟨(R Z1203 u22 22),(R (R Z4859 u38 38) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2130,(R (R (R Z5553 u38 38) u90 90) u102 102),Z2130,Z2130⟩,⟨(R Z3017 u90 90),Z6486,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4154 u38 38) u102 102),(R (R Z7613 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1390,(R Z4981 u76 76),Z1390,Z1390⟩,⟨Z2358,(R Z5737 u96 96),Z2358,Z2358⟩,⟨Z3219,Z6740,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,(R Z7083 u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z788 79),(R Z4552 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1629,(R Z5208 u90 90),Z1629,Z1629⟩,⟨Z2594,Z6102,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z233 65),Z3665,(R (R Z7252 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R u116 Z1011 116),(R Z4770 u90 90),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R Z1920 u102 102),Z5453,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R u116 Z2891 116) 120),Z6328,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3976 u76 76),(R Z7489 u88 88),(R u65 Z437 65)⟩,⟨Z1280,Z4884,Z1280,Z1280⟩,⟨Z2167,(R Z5598 u96 96),Z2167,Z2167⟩,⟨Z3068,Z6538,Z3068,Z3068⟩⟩,⟨⟨Z671,Z4214,Z7653,Z671⟩,⟨Z1407,(R Z5017 u76 76),Z1407,Z1407⟩,⟨(R Z2396 u102 102),Z5772,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3247 63),(R Z6794 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z7112,Z88⟩,⟨Z888,(R (R Z4606 u38 38) u102 102),Z888,Z888⟩,⟨(R Z1735 u38 38),(R Z5234 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 (R u116 Z2680 116) 120),Z6140,(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨(R u86 Z285 86),Z3721,(R Z7313 u88 88),(R u86 Z285 86)⟩,⟨Z1075,Z4811,Z1075,Z1075⟩,⟨Z2029,Z5495,Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R Z6372 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z478,Z4028,(R Z7512 u88 88),Z478⟩,⟨Z1299,(R (R Z4910 u76 76) u96 96),Z1299,Z1299⟩,⟨Z2209,(R Z5653 u96 96),Z2209,Z2209⟩,⟨(R u63 Z3128 63),(R (R Z6612 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z707,Z4364,(R (R Z7707 u44 44) u108 108),Z707⟩,⟨Z1452,Z5066,Z1452,Z1452⟩,⟨(R Z2477 u44 44),(R (R Z5803 u38 38) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3264,Z6830,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z141,Z3574,(R Z7174 u88 88),Z141⟩,⟨Z940,Z4688,Z940,Z940⟩,⟨Z1798,Z5273,Z1798,Z1798⟩,⟨(R u113 Z2731 113),Z6188,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3773,Z7346,(R u79 Z346 79)⟩,⟨(R (R u86 Z1128 86) u88 88),Z4836,(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨(R Z2078 u102 102),(R Z5531 u90 90),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2984,Z6416,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z517 15),(R Z4082 u76 76),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u15 Z517 15)⟩,⟨Z1355,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1355,Z1355⟩,⟨Z2319,(R Z5710 u96 96),Z2319,Z2319⟩,⟨Z3187,(R (R Z6688 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨(R u15 Z727 15),(R Z4419 u90 90),(R (R Z7787 u44 44) u108 108),(R u15 Z727 15)⟩,⟨Z1495,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2525 113),(R Z5974 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3321,(R (R Z6912 u44 44) u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,Z7037,(R u65 Z28 65)⟩,⟨Z758,(R (R (R Z4518 u38 38) u96 96) u102 102),Z758,Z758⟩,⟨(R u86 Z1546 86),(R Z5147 u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2550 49),Z6056,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3635,Z7218,(R u1 Z195 1)⟩,⟨Z982,(R Z4754 u90 90),Z982,Z982⟩,⟨(R u116 Z1860 116),(R (R (R Z5422 u38 38) u90 90) u102 102),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2806,Z6264,Z2806,Z2806⟩⟩,⟨⟨Z397,Z3868,Z7427,Z397⟩,⟨Z1235,Z4866,Z1235,Z1235⟩,⟨Z2135,(R (R (R Z5558 u38 38) u90 90) u102 102),Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6494,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4170,(R (R Z7626 u44 44) u108 108),(R u15 Z630 15)⟩,⟨Z1395,(R (R Z4991 u76 76) u96 96),Z1395,Z1395⟩,⟨Z2367,(R Z5746 u96 96),Z2367,Z2367⟩,⟨Z3223,Z6747,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R Z7091 u88 88),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4574,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5213 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6112,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z247,Z3683,(R (R Z7273 u44 44) u108 108),Z247⟩,⟨Z1023,(R (R Z4775 u38 38) u102 102),Z1023,Z1023⟩,⟨Z1978,(R Z5462 u96 96),Z1978,Z1978⟩,⟨(R u120 (R u116 Z2902 116) 120),Z6342,(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3984,(R Z7494 u88 88),(R u65 Z447 65)⟩,⟨(R Z1286 u90 90),Z4890,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2171,(R Z5606 u96 96),Z2171,Z2171⟩,⟨(R Z3094 u44 44),(R (R Z6550 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z689,Z4224,(R (R Z7662 u44 44) u108 108),Z689⟩,⟨Z1412,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1412,Z1412⟩,⟨(R Z2400 u102 102),Z5785,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3251 127),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3546,Z7127,(R u1 Z102 1)⟩,⟨(R Z914 u90 90),(R (R Z4616 u38 38) u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1759 u102 102),Z5245,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2687 116),(R (R Z6152 u44 44) u108 108),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z300,Z3737,(R Z7319 u88 88),Z300⟩,⟨(R u86 Z1110 86),(R Z4816 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2039,Z5508,Z2039,Z2039⟩,⟨(R u113 Z2955 113),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z484,Z4042,(R (R (R Z7517 u44 44) u88 88) u108 108),Z484⟩,⟨Z1303,(R (R Z4923 u76 76) u90 90),Z1303,Z1303⟩,⟨Z2229,(R Z5661 u96 96),Z2229,Z2229⟩,⟨(R u127 Z3151 127),(R (R Z6654 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z711,(R (R Z4378 u90 90) u96 96),(R (R Z7725 u44 44) u108 108),Z711⟩,⟨Z1469,(R Z5091 u96 96),Z1469,Z1469⟩,⟨(R Z2502 u108 108),(R (R Z5810 u38 38) u102 102),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3270 63),Z6842,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z159,Z3585,Z7181,Z159⟩,⟨Z951,Z4718,Z951,Z951⟩,⟨Z1814,(R (R Z5278 u38 38) u102 102),Z1814,Z1814⟩,⟨(R u113 Z2739 113),Z6198,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z359,Z3813,(R (R Z7357 u44 44) u108 108),Z359⟩,⟨Z1153,Z4843,Z1153,Z1153⟩,⟨Z2095,(R (R Z5535 u90 90) u96 96),Z2095,Z2095⟩,⟨Z2992,(R (R Z6430 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),(R Z4106 u76 76),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u79 Z550 79)⟩,⟨Z1364,(R Z4965 u76 76),Z1364,Z1364⟩,⟨Z2329,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2329,Z2329⟩,⟨Z3196,Z6714,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4434 u38 38) u102 102),(R (R Z7803 u44 44) u108 108),(R u15 Z741 15)⟩,⟨Z1500,(R Z5114 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2529 113),Z5988,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,(R Z6947 u88 88),Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36097 ok36097)
