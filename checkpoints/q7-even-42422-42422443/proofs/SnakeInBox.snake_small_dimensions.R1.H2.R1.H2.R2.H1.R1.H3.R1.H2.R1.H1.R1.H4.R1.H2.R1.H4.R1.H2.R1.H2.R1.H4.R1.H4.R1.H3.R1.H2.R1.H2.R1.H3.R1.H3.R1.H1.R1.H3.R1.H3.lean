import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s39690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139548161054703804) (lf 801715503818473480) (lf 57349)) (node (lf 14698111115) (lf 131954482937968) (lf 1062950674377506872) (lf 14698111115)) (node (lf 33539064504349) (lf 9150548916650155622428) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 860290892316508172) (lf 1827023) (lf 1827023))) (node (node (lf 10268778631) (lf 3490077) (lf 828739302619283468) (lf 10268778631)) (node (lf 4362346521) (lf 8855139796094808195088) (lf 4362346521) (lf 4362346521)) (node (lf 15503843527) (lf 6863008546213539004462) (lf 15503843527) (lf 15503843527)) (node (lf 1621357445551800420) (lf 1062954526560845862) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9346855575561) (lf 3342663) (lf 91266444820518) (lf 9346855575561)) (node (lf 4094042125) (lf 8855401004873196158992) (lf 4094042125) (lf 4094042125)) (node (lf 1728595) (lf 1008926169741606964) (lf 1728595) (lf 1728595)) (node (lf 111225898279994892218925104) (lf 105015306682418) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3691192343) (lf 3309941) (lf 846777889042399280) (lf 3691192343)) (node (lf 93696104730989123407855654) (lf 8043708241229526974488) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885015) (lf 8855419057754612645974) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 1098987168514957382) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204359) (lf 2023647) (lf 846751503716155400) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 136347495333923) (lf 8707755018878469062716) (lf 85837127663780156267462668)) (node (lf 139101174472891) (lf 1008901985317683246) (lf 139101174472891) (lf 139101174472891)) (node (lf 843877) (lf 122604942589964) (lf 843877) (lf 843877))) (node (node (lf 2885787659) (lf 3408175) (lf 76972793921548) (lf 2885787659)) (node (lf 319523) (lf 6862972500923845558288) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 8043645202929371578414) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 990885382885965866) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 3162451) (lf 1062940778772955174) (lf 79724190736521)) (node (lf 131403384971407) (lf 7895909108658213191704) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443449555) (lf 8855401025763917086774) (lf 16443449555) (lf 16443449555)) (node (lf 16846332147) (lf 990896933730746424) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759301653) (lf 3506557) (lf 1062952873400696880) (lf 31337759301653)) (node (lf 66524279136309) (lf 9298167903037351002136) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626072694859) (lf 9298276029010826690656) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554745) (lf 129757338239056) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 8707529812508821061644) (lf 10000375941)) (node (lf 8117414157133615939724) (lf 1117012562409111619) (lf 1062970465587003472) (lf 8117414157133615939724)) (node (lf 1564855) (lf 1080966176425508922) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 81370236354580) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559947) (lf 3424567) (lf 828743699055116308) (lf 15944059559947)) (node (lf 10847144912192639614982) (lf 1080943082922737680) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15839494346) (lf 9298140893534214635566) (lf 15839494346) (lf 15839494346)) (node (lf 1135039063399416036) (lf 108858027065392) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10134659219) (lf 3539291) (lf 828755794488393770) (lf 10134659219)) (node (lf 62126769446929) (lf 783709901536215064) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426915254355) (lf 9298167921729048674362) (lf 65426915254355) (lf 65426915254355)) (node (lf 13724936103172250681444) (lf 105015977771068) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 119307280507029) (lf 79169333919760) (lf 118753162035248) (lf 119307280507029)) (node (lf 136902151184553) (lf 8043564128240474112028) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555816989) (lf 122604673695752) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 1062972122102333528) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208351879) (lf 3457297) (lf 8707628891700623392780) (lf 11208351879)) (node (lf 1269911) (lf 7600743184681767469072) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 1080987067146436704) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 105014500917286) (lf 7449944167) (lf 7449944167))) (node (node (lf 3154255887) (lf 3440961) (lf 1062930883168206868) (lf 3154255887)) (node (lf 1400875) (lf 8855274904083629555728) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 1135009369000722484) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 129749620351024) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004465157) (lf 3178857) (lf 9002920928561263624234) (lf 29139004465157)) (node (lf 31339638579221) (lf 981868287690702872) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571222) (lf 9150666030031676768320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 14966128708) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 963877532842246168) (lf 8707691962986127622194) (lf 1269787)) (node (lf 103916399648939) (lf 8855274910680699322396) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304989) (lf 122604674154504) (lf 15101304989) (lf 15101304989)) (node (lf 68727329366077) (lf 630578717843881992) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 548869) (lf 1056891) (lf 74772159791112) (lf 548869)) (node (lf 33537051025429) (lf 878301994572759086) (lf 972878680488017976) (lf 33537051025429)) (node (lf 68723570860061) (lf 9150566931048665137180) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 122604942295052) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 9731907717) (lf 3440927) (lf 9002839847275296391180) (lf 9731907717)) (node (lf 6510092321) (lf 92368640835600) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 8264961095818015064110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 105014769352746) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898505) (lf 3260747) (lf 7969822193439333613606) (lf 44531361898505)) (node (lf 1351139265865924620) (lf 9150566924451595370512) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 12470404365078690807826) (lf 1080987063388209204) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1974510) (lf 1099000916571226162) (lf 1974510) (lf 1974510))) (node (node (lf 10268893331) (lf 3408249) (lf 972878680487821360) (lf 10268893331)) (node (lf 101717107957911) (lf 9298086838244058185752) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040025) (lf 9150593984532266614870) (lf 2040025) (lf 2040025)) (node (lf 66528306077785) (lf 972888576562495562) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1597587) (lf 1126035162746568894) (lf 1098953083654373384) (lf 1597587)) (node (lf 103914386186381) (lf 1080971125167358006) (lf 8707836083671761879100) (lf 103914386186381)) (node (lf 138551351550138) (lf 100066832859188) (lf 138551351550138) (lf 138551351550138)) (node (lf 876647) (lf 1098983321835044876) (lf 876647) (lf 876647))) (node (node (lf 2885902347) (lf 3178801) (lf 1062926485121990668) (lf 2885902347)) (node (lf 1376388) (lf 8043564121643404345360) (lf 1376388) (lf 1376388)) (node (lf 14698537163) (lf 9298023799943902789678) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 1099000916034355242) (lf 1941613) (lf 1941613))) (node (node (lf 79724123619464) (lf 3359063) (lf 801734195516145706) (lf 79724123619464)) (node (lf 1071961176664260750) (lf 9150287705672744402968) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443400341) (lf 9150593966940080570422) (lf 16443400341) (lf 16443400341)) (node (lf 16577880243) (lf 1062950674377728056) (lf 16577880243) (lf 16577880243))) (node (node (lf 31338296188949) (lf 3408255) (lf 115454224400432) (lf 31338296188949)) (node (lf 35737953542169) (lf 783718704608559132) (lf 35737953542169) (lf 35737953542169)) (node (lf 104575551798932480008470554) (lf 14965792816) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905708437688) (lf 115455701016658) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 6789149493632830849036) (lf 1006706695)) (node (lf 270359) (lf 1117015865977405536) (lf 1062968266563846232) (lf 270359)) (node (lf 96718788228421268288241696) (lf 1116998271979421760) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1089999768121016514) (lf 122605479264276) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 1946296333) (lf 3178809) (lf 909808493555744788) (lf 1946296333)) (node (lf 127005338443943) (lf 7084369458605781860368) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137682572) (lf 9150666020136072118318) (lf 129757137682572) (lf 129757137682572)) (node (lf 7584210991) (lf 12818448432) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 3375457) (lf 828755796904312874) (lf 12013723795)) (node (lf 63225610018867) (lf 7600842268271616311320) (lf 63225610018867) (lf 63225610018867)) (node (lf 47834326425623) (lf 8855365002464456196160) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936103172250566708) (lf 108858027065412) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 119307817394325) (lf 864770297587589136) (lf 134148203872304) (lf 119307817394325)) (node (lf 1116998273120780456) (lf 9297942725255005323292) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1567305453124927516) (lf 860290892048072712) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315739) (lf 122610311299164) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13356032135) (lf 3195157) (lf 76970377740300) (lf 13356032135)) (node (lf 1237135) (lf 8855121781696298680336) (lf 1237135) (lf 1237135)) (node (lf 178125514752004) (lf 1135039058768003184) (lf 178125514752004) (lf 178125514752004)) (node (lf 7449927751) (lf 1004403883113906214) (lf 7449927751) (lf 7449927751))) (node (node (lf 5301985295) (lf 3547567) (lf 1062930883168501780) (lf 5301985295)) (node (lf 102816082649227) (lf 7896071233846752313360) (lf 102816082649227) (lf 102816082649227)) (node (lf 999912930287337614) (lf 1080969471201902644) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856913489) (lf 134153237332016) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182836929063844724740) (lf 3244397) (lf 9003074050948594499626) (lf 10182836929063844724740)) (node (lf 64324987412501) (lf 1134990677303001112) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769431) (lf 8265105228598277226574) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 134153237332036) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 1134990677303123992) (lf 97863514849330) (lf 6107144219)) (node (lf 138001394393259) (lf 8265006121918684200988) (lf 138001394393259) (lf 138001394393259)) (node (lf 2072797) (lf 860268902083624972) (lf 2072797) (lf 2072797)) (node (lf 114852675792889672658288700) (lf 630578719991365640) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 155659) (lf 1007727) (lf 1098953083654111240) (lf 155659)) (node (lf 51129505521685) (lf 1080971124630487086) (lf 972878681561825336) (lf 51129505521685)) (node (lf 4362575901) (lf 9150666010240467468316) (lf 4362575901) (lf 4362575901)) (node (lf 106390194929471084095471648) (lf 122604942393356) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 92919001391241) (lf 3162407) (lf 846753702739410956) (lf 92919001391241)) (node (lf 15100813469) (lf 963862688898400272) (lf 15100813469) (lf 15100813469)) (node (lf 1622152) (lf 7084387489496965791790) (lf 1622152) (lf 1622152)) (node (lf 7449960523) (lf 860290894329774122) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361882121) (lf 3457359) (lf 7305757421183091310630) (lf 44531361882121)) (node (lf 26941189316623) (lf 9298167898639304491024) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 1135039055815114804) (lf 14698602707) (lf 14698602707)) (node (lf 8255348851) (lf 1004406083345154104) (lf 8255348851) (lf 8255348851))) (node (node (lf 12282159251) (lf 3539321) (lf 1098979471933243440) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 9150548914451132366872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 8855446081551400173658) (lf 15101272217) (lf 15101272217)) (node (lf 66527500640313) (lf 122609103339594) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1409359877) (lf 8658067521) (lf 6272559594774731063308) (lf 1409359877)) (node (lf 121508719763613) (lf 1116999922857476160) (lf 6979977284) (lf 121508719763613)) (node (lf 138551351550108) (lf 123156577386548) (lf 138551351550108) (lf 138551351550108)) (node (lf 942187) (lf 1004393986301149204) (lf 942187) (lf 942187))) (node (node (lf 10403029131) (lf 3277107) (lf 7969741118750436147220) (lf 10403029131)) (node (lf 1867908) (lf 9297942718657935556624) (lf 1867908) (lf 1867908)) (node (lf 14698504331) (lf 9150512897748741242926) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 105015708942384) (lf 8389533805) (lf 8389533805))) (node (node (lf 1204243) (lf 3178841) (lf 891806189405732906) (lf 1204243)) (node (lf 3288719377) (lf 819747501359153176) (lf 3288719377) (lf 3288719377)) (node (lf 16443482261) (lf 9150449853951027707962) (lf 16443482261) (lf 16443482261)) (node (lf 9224480056519836713138) (lf 122608163520572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48932092846089) (lf 3539327) (lf 129749620391984) (lf 48932092846089)) (node (lf 11511308765289750364184) (lf 1080956280015552540) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 120410684874907) (lf 14966128703) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 1098993765584724050) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617368583) (lf 3178761) (lf 747674510937079820) (lf 2617368583)) (node (lf 188431) (lf 1135039060579942512) (lf 188431) (lf 188431)) (node (lf 869299194305118368) (lf 1117005968560816206) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047258181) (lf 1004423673115541524) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537246859) (lf 3391803) (lf 1062930883168043028) (lf 10537246859)) (node (lf 1035923583082487942) (lf 8264961079325340647440) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 61028331806795) (lf 981884780365135924) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194343) (lf 118753631862832) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161436819) (lf 3490145) (lf 846770193803214890) (lf 14161436819)) (node (lf 133603213631667) (lf 8855220865286147522584) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441748167) (lf 9150548936441364922432) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028069) (lf 14965932100) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 119309428072601) (lf 981891930814890000) (lf 1098997064119550000) (lf 119309428072601)) (node (lf 1531963) (lf 1008892084880834588) (lf 1531963) (lf 1531963)) (node (lf 1810651) (lf 1004411577682149384) (lf 1810651) (lf 1810651)) (node (lf 16846119099) (lf 129757338239080) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9739988966106397196292) (lf 3375385) (lf 990868890009862156) (lf 9739988966106397196292)) (node (lf 1826959) (lf 6420169578360718196752) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 864786790262145070) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 122606687125542) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892722831) (lf 3260741) (lf 7969759143044550311974) (lf 13892722831)) (node (lf 128654538793098) (lf 9150449830861283524624) (lf 128654538793098) (lf 128654538793098)) (node (lf 53331750412305) (lf 1008919572671742004) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695729) (lf 1004403883919212594) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876947) (lf 3408241) (lf 909824986230177840) (lf 10268876947)) (node (lf 64325524299797) (lf 9150404799263056248856) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549304248956297302) (lf 9150566958536455831630) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130775) (lf 1004413780866187334) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 1134992876326117404) (lf 846777889579302968) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 7896134290838605381660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 860280996711710732) (lf 1826911) (lf 1826911)) (node (lf 139105067245757) (lf 666607514862911496) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1138821) (lf 2056431) (lf 9002839845076273135624) (lf 1138821)) (node (lf 51131384569869) (lf 113262784528436) (lf 9003074058645175894072) (lf 51131384569869)) (node (lf 8389107765) (lf 864786797241565230) (lf 8389107765) (lf 8389107765)) (node (lf 1013431976714764448) (lf 1004421473555382284) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 6198790635083801870468) (lf 3162411) (lf 972854491232108556) (lf 6198790635083801870468)) (node (lf 12953329809) (lf 1116985076229275664) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 9150422825756193669166) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 122606955561002) (lf 16846266603) (lf 16846266603))) (node (node (lf 82208726765350394861289480) (lf 3211601) (lf 8707709970787567370278) (lf 82208726765350394861289480)) (node (lf 91277957943850287122137102) (lf 756690509505986584) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698569875) (lf 8855301946572114755638) (lf 14698569875) (lf 14698569875)) (node (lf 8255332435) (lf 122607895183416) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429905047) (lf 3391869) (lf 945859281344233520) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 9150566928849641881624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978131) (lf 9298239996915272777818) (lf 67626206978131) (lf 67626206978131)) (node (lf 113643491687329514818043960) (lf 122610042732624) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4630683653) (lf 8657969249) (lf 666609715228344332) (lf 4630683653)) (node (lf 121508719730829) (lf 1080977173353726030) (lf 134148204068932) (lf 121508719730829)) (node (lf 516151) (lf 864791195288076342) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 122605479002132) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3391797) (lf 7969759133148945661972) (lf 13624270987)) (node (lf 56628003266567) (lf 927820693310439440) (lf 56628003266567) (lf 56628003266567)) (node (lf 15906611403) (lf 9150548926545760272430) (lf 15906611403) (lf 15906611403)) (node (lf 16980484331) (lf 122608163455024) (lf 16980484331) (lf 16980484331))) (node (node (lf 5570207763) (lf 3359067) (lf 1062942977795948586) (lf 5570207763)) (node (lf 62125695688721) (lf 1008898685709058072) (lf 62125695688721) (lf 62125695688721)) (node (lf 134155184259220) (lf 9150548933142830039098) (lf 134155184259220) (lf 134155184259220)) (node (lf 68727329415221) (lf 1004418178241675324) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 84628054252200188107210760) (lf 92368640958480) (lf 1098987168514752560) (lf 84628054252200188107210760)) (node (lf 101717107875993) (lf 6862972507520915324956) (lf 101717107875993) (lf 101717107875993)) (node (lf 9224371956933029609626) (lf 1004393985495842824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 118760074444888) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9597689991) (lf 3326217) (lf 6789167508031340363788) (lf 9597689991)) (node (lf 1319063) (lf 684626311687372816) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 1117010366607327318) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1098959680724262932) (lf 16443613413) (lf 16443613413))) (node (node (lf 10537246853) (lf 3522875) (lf 8707691946493453205524) (lf 10537246853)) (node (lf 11342766217) (lf 7084387473004291375120) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929465414) (lf 1135007169977434164) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943791) (lf 6979838000) (lf 16040943791) (lf 16040943791))) (node (node (lf 29138736029715) (lf 3195235) (lf 9002857878166480322602) (lf 29138736029715)) (node (lf 133053390700723) (lf 837753097467363352) (lf 133053390700723) (lf 133053390700723)) (node (lf 119311441649815) (lf 9298140903429819285568) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982863588) (lf 122610042732612) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7969822190145161576596) (lf 1135014318145765392) (lf 129749620686896) (lf 7969822190145161576596)) (node (lf 94902964506261946789871642) (lf 8264961085922410414108) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14832853149) (lf 1004421473286946824) (lf 14832853149) (lf 14832853149)) (node (lf 68727732019293) (lf 1099008066416705644) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1188963496839159812) (lf 3375389) (lf 6789203536828359393292) (lf 1188963496839159812)) (node (lf 2214830097) (lf 7084252365015470014480) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 1008901980485484590) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15503777959) (lf 1004418176765280294) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706439) (lf 3211591) (lf 846767993437683750) (lf 13892706439)) (node (lf 3288686605) (lf 8855364976076177129488) (lf 3288686605) (lf 3288686605)) (node (lf 1513262256791076880) (lf 981902372551442484) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129454063665) (lf 1004411580500721714) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876933) (lf 3506545) (lf 990889780730806320) (lf 10268876933)) (node (lf 1499191) (lf 8855301930079440338968) (lf 1499191) (lf 1499191)) (node (lf 1777879) (lf 9150666037728258162766) (lf 1777879) (lf 1777879)) (node (lf 16577781975) (lf 1004423676470984774) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 113262785265742) (lf 846777891995222072) (lf 14698127515)) (node (lf 4362575931) (lf 9298086840443081441308) (lf 4362575931) (lf 4362575931)) (node (lf 778319) (lf 122604942131212) (lf 778319) (lf 778319)) (node (lf 139104664527037) (lf 765686706665242632) (lf 139104664527037) (lf 139104664527037)))))) (node (node (node (node (node (lf 90117) (lf 1139548161054572732) (lf 828737101985349640) (lf 90117)) (node (lf 14698373275) (lf 136352529449080) (lf 7969885253729721565240) (lf 14698373275)) (node (lf 68723570860085) (lf 9298122869240100470812) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 1004406080392364044) (lf 1843297) (lf 1843297))) (node (node (lf 11342520455) (lf 3522845) (lf 7969822179145682452492) (lf 11342520455)) (node (lf 6509830169) (lf 9150287701274697891856) (lf 6509830169) (lf 6509830169)) (node (lf 13893165191) (lf 7084369475098456277038) (lf 13893165191) (lf 13893165191)) (node (lf 1621361843598311524) (lf 1062972118746890278) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 26939175854093) (lf 3162443) (lf 1062940778772693030) (lf 26939175854093)) (node (lf 7315365937) (lf 9150548910053085855760) (lf 7315365937) (lf 7315365937)) (node (lf 63228026216531) (lf 1080983764853276724) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175186156) (lf 122607492726834) (lf 16175186156) (lf 16175186156))) (node (node (lf 5838675991) (lf 3252619) (lf 101159633616944) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 8265069170114444247064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384921) (lf 9150566962934502342742) (lf 14564384921) (lf 14564384921)) (node (lf 66528440393833) (lf 1099000917913403462) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1597575) (lf 2023615) (lf 8707709954294892953608) (lf 1597575)) (node (lf 85837127663781805736230924) (lf 136347495456820) (lf 103361072988220) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 1080959579355742254) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 1062954524816015372) (lf 942181) (lf 942181))) (node (node (lf 5033271307) (lf 3440943) (lf 1062926485121794060) (lf 5033271307)) (node (lf 352291) (lf 7084333429808762830864) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 8265006131814288850990) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 122606955855914) (lf 16846250187) (lf 16846250187))) (node (node (lf 88520417976457) (lf 3227987) (lf 8707836071577133973542) (lf 88520417976457)) (node (lf 131403384938639) (lf 8043483061248158040088) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564352149) (lf 8855419040162426601526) (lf 14564352149) (lf 14564352149)) (node (lf 16443662547) (lf 1004423675531460664) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945346069) (lf 3539325) (lf 1098981670956531760) (lf 48929945346069)) (node (lf 35737953558553) (lf 9150666008041444212760) (lf 35737953558553) (lf 35737953558553)) (node (lf 50033349713947) (lf 9298276037806919712880) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775325369) (lf 134155384815696) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1155205) (lf 3195139) (lf 9002677717688710758412) (lf 1155205)) (node (lf 8117414155484147122316) (lf 1080987068958376032) (lf 129749620686928) (lf 8117414155484147122316)) (node (lf 1564847) (lf 1116994973444538426) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 122605479165972) (lf 1990887) (lf 1990887))) (node (node (lf 1140957195) (lf 3473719) (lf 846758097833033748) (lf 1140957195)) (node (lf 88859811120685952352403462) (lf 1116971880478572560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14765605004) (lf 8855446057362144362542) (lf 14765605004) (lf 14765605004)) (node (lf 1957999) (lf 122608834625584) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3244381) (lf 7305739408983605051434) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 6715398552731947221016) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106587159) (lf 9150666026733141884986) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936103172250681396) (lf 122608163815484) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 119309428007063) (lf 107212047810576) (lf 120952453726256) (lf 119309428007063)) (node (lf 136902151184537) (lf 8264925057125391384604) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725718605853) (lf 860285394489851912) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 1098997069152944216) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355835527) (lf 3490065) (lf 801717702841729036) (lf 13355835527)) (node (lf 1269903) (lf 7895891089861657165840) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 1117015864165466208) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 122606686961702) (lf 7986815079) (lf 7986815079))) (node (node (lf 5301739535) (lf 3473729) (lf 81370840432660) (lf 5301739535)) (node (lf 3959808043) (lf 9150422809263519252496) (lf 3959808043) (lf 3959808043)) (node (lf 113813078204559) (lf 963875879145439284) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 129755190755376) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 3211625) (lf 93465468338218) (lf 83417800140907063963435012)) (node (lf 64325255864371) (lf 1008889885857579032) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061472918) (lf 9298239982621621616704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 129755190755396) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378259) (lf 1080971123154092056) (lf 846774591849726002) (lf 1946378259)) (node (lf 103916399648923) (lf 9150422815860589019164) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386013) (lf 1062972116733624328) (lf 16980386013) (lf 16980386013)) (node (lf 68727329235005) (lf 6789032397843495747592) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 90119) (lf 1056887) (lf 990866690986606600) (lf 90119)) (node (lf 51129237069845) (lf 878307492130979886) (lf 101162049732664) (lf 51129237069845)) (node (lf 4362575925) (lf 8855446047466539712540) (lf 4362575925) (lf 4362575925)) (node (lf 70925010280529) (lf 891789698409218060) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 92919001325701) (lf 3473695) (lf 846753700323491852) (lf 92919001325701)) (node (lf 10805813401) (lf 837761899331797008) (lf 10805813401) (lf 10805813401)) (node (lf 14564253833) (lf 8855256906177794457646) (lf 14564253833) (lf 14564253833)) (node (lf 7449976939) (lf 122606955397162) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398543) (lf 3359055) (lf 8707691956389057855526) (lf 44533509398543)) (node (lf 1351139265865973772) (lf 9298140877041540218896) (lf 1351139265865973772) (lf 1351139265865973772)) (node (lf 12470512451469747699730) (lf 1117015860944044084) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1974508) (lf 846777889243758648) (lf 1974508) (lf 1974508))) (node (node (lf 10268893319) (lf 3424633) (lf 990893079265738800) (lf 10268893319)) (node (lf 135802102669491) (lf 8043744270026546003992) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777817) (lf 9298167937122211463254) (lf 1777817) (lf 1777817)) (node (lf 66528306077753) (lf 1004421477716131914) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 873778601320824964) (lf 8658067577) (lf 1062924286098735112) (lf 873778601320824964)) (node (lf 88521223348365) (lf 981891934036115520) (lf 1062952873401057340) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 105564391079988) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 1098955282677751820) (lf 942183) (lf 942183))) (node (node (lf 5033385995) (lf 3309873) (lf 1098955282677825548) (lf 5033385995)) (node (lf 1867944) (lf 8264925050528321617936) (lf 1867944) (lf 1867944)) (node (lf 15772278987) (lf 8043708253324154880046) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 105015306240048) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 87970662170764) (lf 3424599) (lf 828755793683021866) (lf 87970662170764)) (node (lf 1071961176664227982) (lf 9297861658262689251352) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482329) (lf 9150666024534118629430) (lf 16443482329) (lf 16443482329)) (node (lf 16846315731) (lf 1062972119954849848) (lf 16846315731) (lf 16846315731))) (node (node (lf 31337759285257) (lf 3441023) (lf 118753161936944) (lf 31337759285257)) (node (lf 66524816023605) (lf 864783497901375516) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357961242) (lf 122608834625599) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521802424) (lf 122609640210514) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1543577607) (lf 3293443) (lf 6936723446222775697420) (lf 1543577607)) (node (lf 270351) (lf 1117024657037197347) (lf 9003074076237361938520) (lf 270351)) (node (lf 96718788228421268288176160) (lf 1135012670488936512) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876069) (lf 1004418175557320724) (lf 1876069) (lf 1876069))) (node (node (lf 9887580933094851559428) (lf 3309881) (lf 81369229557780) (lf 9887580933094851559428)) (node (lf 100616656707719) (lf 7600878292670588829712) (lf 100616656707719) (lf 100616656707719)) (node (lf 15839494284) (lf 9298239972726016966702) (lf 15839494284) (lf 15839494284)) (node (lf 7449731119) (lf 6375997488) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 3408225) (lf 8707691958588081111082) (lf 14161207443)) (node (lf 92487031301390908245950482) (lf 7895990173451506008088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003799) (lf 9150512907644345892928) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028083) (lf 122608834625604) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101715094446217) (lf 864770297789153296) (lf 1062964968028782640) (lf 101715094446217)) (node (lf 1116998273120780440) (lf 837755296490618908) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1567320846287716380) (lf 1004406080123928584) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16846315707) (lf 1062972122370768988) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7305658333200028598407) (lf 3277077) (lf 891789696731316236) (lf 7305658333200028598407)) (node (lf 1564823) (lf 9150269686876188377104) (lf 1564823) (lf 1564823)) (node (lf 1459221259480481796) (lf 1135043456814514296) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449927719) (lf 846767993639108646) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956875) (lf 3178821) (lf 9003074038853966594068) (lf 9731956875)) (node (lf 129205167055019) (lf 8043645186436697161744) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998050958) (lf 1116998268757737524) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856913457) (lf 134148203995184) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182836931262867980292) (lf 3211631) (lf 828760191729549360) (lf 10182836931262867980292)) (node (lf 33538930286613) (lf 7084369463003828371480) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348761) (lf 8855401038958056620110) (lf 53332287348761) (lf 53332287348761)) (node (lf 113038991888536552793096246) (lf 134148203995204) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3959644179) (lf 107213659275292) (lf 1062947375842721842) (lf 3959644179)) (node (lf 7010609527555859234970) (lf 8855301932278463594524) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810589) (lf 1004384090159480844) (lf 1810589) (lf 1810589)) (node (lf 114852675792889672121417788) (lf 630578721601978376) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 286731) (lf 974959) (lf 6789203534629336137736) (lf 286731)) (node (lf 33537050976269) (lf 1116999921649516590) (lf 8707836081472738623544) (lf 33537050976269)) (node (lf 8389140541) (lf 9298239962830412316700) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471083827036192) (lf 1004418175020449804) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 10268844169) (lf 3211559) (lf 8707709956493916209164) (lf 10268844169)) (node (lf 10805780625) (lf 981877087407915024) (lf 10805780625) (lf 10805780625)) (node (lf 14497136776) (lf 7600896323561772761134) (lf 14497136776) (lf 14497136776)) (node (lf 8255266891) (lf 1004406082405629994) (lf 8255266891) (lf 8255266891))) (node (node (lf 44533509398541) (lf 3490127) (lf 846767994779959334) (lf 44533509398541)) (node (lf 25841409253391) (lf 9150666003643397701648) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 1135043453861691444) (lf 16309215443) (lf 16309215443)) (node (lf 7852679251) (lf 122607895085112) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642899) (lf 3187075) (lf 103358656905264) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 9298122867041077215256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711884953) (lf 9150593986731289870426) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445950943320) (lf 1062972121162809418) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 4630585349) (lf 8658034801) (lf 666609713886167052) (lf 4630585349)) (node (lf 103914386137229) (lf 1135014321366990912) (lf 129749620490308) (lf 103914386137229)) (node (lf 1564735) (lf 131952670539828) (lf 1564735) (lf 1564735)) (node (lf 876579) (lf 1004396185324437524) (lf 876579) (lf 876579))) (node (node (lf 11476770955) (lf 3309875) (lf 765693303735009300) (lf 11476770955)) (node (lf 1368103) (lf 819734300642934800) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 9298086850338686091310) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389501029) (lf 122607894986800) (lf 8389501029) (lf 8389501029))) (node (node (lf 1543675923) (lf 3211609) (lf 93463857463338) (lf 1543675923)) (node (lf 7583703087) (lf 864783497632940056) (lf 7583703087) (lf 7583703087)) (node (lf 134155184308434) (lf 9298023806540972556346) (lf 134155184308434) (lf 134155184308434)) (node (lf 2007157) (lf 1004411581171810364) (lf 2007157) (lf 2007157))) (node (node (lf 84626873552489231146975240) (lf 878285499884830736) (lf 134148203774000) (lf 84626873552489231146975240)) (node (lf 106115288719529) (lf 1116985077034582044) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675210) (lf 860264503768612872) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615731) (lf 1099000918718709842) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 4764852231) (lf 3211529) (lf 8707610877302113878028) (lf 4764852231)) (node (lf 516111) (lf 5756068777307456864272) (lf 516111) (lf 516111)) (node (lf 106115624304824) (lf 981902377785966678) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852630117) (lf 122605479460884) (lf 7852630117) (lf 7852630117))) (node (node (lf 86321394720901) (lf 3440955) (lf 1098959680723877908) (lf 86321394720901)) (node (lf 1035927981128999046) (lf 8855256889685120040976) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 61028331806791) (lf 1008906378532012084) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194319) (lf 122610042732592) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 8117414162626811232298) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 9150368770466037219352) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804250415315) (lf 8265123235300205346880) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980582645) (lf 115455096930372) (lf 16980582645) (lf 16980582645))) (node (node (lf 119309428007049) (lf 1008913528579162128) (lf 120953259130928) (lf 119309428007049)) (node (lf 33539064487979) (lf 1080949679992504348) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 909801897895477256) (lf 16980353243) (lf 16980353243)) (node (lf 9298289549712696230074) (lf 134148204068959) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1188959098322862084) (lf 3408153) (lf 76972793659404) (lf 1188959098322862084)) (node (lf 8191210140627507527822) (lf 702640710196887568) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630687948871) (lf 927837185984856110) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 1004411579695415334) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222795) (lf 3293509) (lf 8707628905994274553894) (lf 11745222795)) (node (lf 128655344099466) (lf 9298023783451228373008) (lf 128655344099466) (lf 128655344099466)) (node (lf 62127843434513) (lf 1080977167783411764) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084186193) (lf 1004406082942500914) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10537312403) (lf 3441009) (lf 97861903990832) (lf 10537312403)) (node (lf 11363464596172608782356) (lf 9150422813661565763608) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1549304248486510616) (lf 8855446074954330406990) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16712130743) (lf 122608834707526) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 107214062026798) (lf 846777890384609336) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 8265069172313467502620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 1004396184787566604) (lf 794719) (lf 794719)) (node (lf 139105067180221) (lf 6789068426640514777096) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1204357) (lf 2056415) (lf 846751501300236296) (lf 1204357)) (node (lf 85835946946058649289785356) (lf 131948911951907) (lf 103359462277180) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 927837192024866862) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714764448) (lf 1004423672578670604) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1138699) (lf 3440941) (lf 76972793823244) (lf 1138699)) (node (lf 15100813457) (lf 1134999474738790416) (lf 15100813457) (lf 15100813457)) (node (lf 50033081278475) (lf 9297996778346138517550) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726091) (lf 1004411579963850794) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907429036952849072140) (lf 3244369) (lf 9002857875967457067046) (lf 82209907429036952849072140)) (node (lf 91277957943849737030778894) (lf 6420169582758764707864) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605361377491) (lf 9150449851752004452406) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 1004418177973239864) (lf 8255332403) (lf 8255332403))) (node (node (lf 7896026202252887867526) (lf 3416479) (lf 972880879511109680) (lf 7896026202252887867526)) (node (lf 1515577) (lf 9298140881439586730008) (lf 1515577) (lf 1515577)) (node (lf 51133398278171) (lf 9298276025712291807322) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445145505848) (lf 120959097602128) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 9463472261) (lf 8657969217) (lf 666609716033650700) (lf 9463472261)) (node (lf 6936696433977169445004) (lf 1008923977362178134) (lf 1099008059235991620) (lf 6936696433977169445004)) (node (lf 516143) (lf 1080963977402253366) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1004400583371014164) (lf 1925349) (lf 1925349))) (node (node (lf 11476885643) (lf 3424565) (lf 765693307493105684) (lf 11476885643)) (node (lf 56628540137479) (lf 963849490866274320) (lf 56628540137479) (lf 56628540137479)) (node (lf 14832722061) (lf 8265123225404600696878) (lf 14832722061) (lf 14832722061)) (node (lf 16175177957) (lf 12818350128) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570224147) (lf 3391835) (lf 1098971775351783466) (lf 5570224147)) (node (lf 4362477585) (lf 1080956279747117080) (lf 4362477585) (lf 4362477585)) (node (lf 134155184308372) (lf 9150566947541339553850) (lf 134155184308372) (lf 134155184308372)) (node (lf 68727597867109) (lf 972882535489667132) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 84628054252200188107194376) (lf 107213659176976) (lf 111056043720752) (lf 84628054252200188107194376)) (node (lf 136901614297257) (lf 7084333436405832597532) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956382669815962) (lf 1004396184519131144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332411) (lf 122610042863704) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 10134560903) (lf 3326221) (lf 6936741460621285212172) (lf 10134560903)) (node (lf 1319055) (lf 6715299469142098378768) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 1080983768611553370) (lf 581699) (lf 581699)) (node (lf 1941733) (lf 1099000914557960212) (lf 1941733) (lf 1941733))) (node (node (lf 702640716170477700) (lf 3350935) (lf 9002839851673342902292) (lf 702640716170477700)) (node (lf 101716168335497) (lf 7600896307069098344464) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 864793387331960884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 12818645040) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004465171) (lf 3260771) (lf 909820588183814186) (lf 29139004465171)) (node (lf 133053122240658) (lf 864774695634239512) (lf 133053122240658) (lf 133053122240658)) (node (lf 135804116164807) (lf 8855446067257749012544) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 120952655151172) (lf 2023543) (lf 2023543))) (node (node (lf 7969822186296669536392) (lf 878287699444989976) (lf 134148204068912) (lf 7969822186296669536392)) (node (lf 94905178124558541550665770) (lf 8855256896282189807644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053766813) (lf 990896930509520904) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558125) (lf 5460866824533992112136) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 92918464454791) (lf 3391773) (lf 6936804511016068513804) (lf 92918464454791)) (node (lf 4362346525) (lf 7600761199080276983824) (lf 4362346525) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 1080959575597154350) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 1004421475300212774) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13892968591) (lf 3227975) (lf 91264028901414) (lf 13892968591)) (node (lf 7315267627) (lf 9150512881256066826256) (lf 7315267627) (lf 7315267627)) (node (lf 1513271052884099088) (lf 1008923970718318644) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 111225898279995991999184976) (lf 122607492530226) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10537312389) (lf 3539313) (lf 97863514603568) (lf 10537312389)) (node (lf 31339772796967) (lf 9150449835259330035736) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 9298239990318203011150) (lf 16711885015) (lf 16711885015)) (node (lf 16577781943) (lf 122608834904134) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 117660831776854) (lf 8707709980683172020280) (lf 12550627475)) (node (lf 35738222026781) (lf 8043744272225569259548) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 1004400582834143244) (lf 1843423) (lf 1843423)) (node (lf 139104664395965) (lf 6789167505832317108232) (lf 139104664395965) (lf 139104664395965)))))) (node (node (node (node (node (lf 155653) (lf 1139548160517701820) (lf 846751500763267080) (lf 155653)) (node (lf 1286173) (lf 138551552704636) (lf 8707755016679445807160) (lf 1286173)) (node (lf 4094124061) (lf 8265123215508996046876) (lf 4094124061) (lf 4094124061)) (node (lf 53332555800657) (lf 105012756250636) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 84122371432581) (lf 3359007) (lf 828739304229896204) (lf 84122371432581)) (node (lf 4362346513) (lf 9297861653864642740240) (lf 4362346513) (lf 4362346513)) (node (lf 15503909063) (lf 7600878309163263246382) (lf 15503909063) (lf 15503909063)) (node (lf 1621361844068098150) (lf 1098983323579875366) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 44531361898509) (lf 3195211) (lf 1098969576328527910) (lf 44531361898509)) (node (lf 7315267597) (lf 8265123208911926280208) (lf 7315267597) (lf 7315267597)) (node (lf 50033618214931) (lf 1117012562409111604) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175186156) (lf 1062972119552196658) (lf 16175186156) (lf 16175186156))) (node (node (lf 3691175943) (lf 3277175) (lf 909828284765110320) (lf 3691175943)) (node (lf 93696104730989123407757334) (lf 8855364980474223640600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843417) (lf 9298140915524447191126) (lf 1843417) (lf 1843417)) (node (lf 66528440393785) (lf 945866978798223434) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1204363) (lf 1958111) (lf 74773770665992) (lf 1204363)) (node (lf 86322065875085) (lf 136352529055796) (lf 1062952873400860732) (lf 86322065875085)) (node (lf 139101174472861) (lf 1116988376374771758) (lf 139101174472861) (lf 139101174472861)) (node (lf 827459) (lf 1062926485121916940) (lf 827459) (lf 827459))) (node (node (lf 2885804043) (lf 3506479) (lf 1098955282677628940) (lf 2885804043)) (node (lf 417827) (lf 7600842263873569800208) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 8855301942174068244526) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 1062972119015325738) (lf 16846250155) (lf 16846250155))) (node (node (lf 720655664502898824) (lf 3277139) (lf 1062940778773151782) (lf 720655664502898824)) (node (lf 855780147877691534) (lf 8264843990133075312664) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443482323) (lf 9150566945342316298294) (lf 16443482323) (lf 16443482323)) (node (lf 16443662515) (lf 122607895380024) (lf 16443662515) (lf 16443662515))) (node (node (lf 48929945346057) (lf 3359103) (lf 111055641018416) (lf 48929945346057)) (node (lf 66524816023607) (lf 9298239960631389061144) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626072694811) (lf 122604673818632) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905641107641) (lf 972892981051457618) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1220741) (lf 3219847) (lf 6272640659568023879692) (lf 1220741)) (node (lf 8117414157133615890572) (lf 1117015860944044067) (lf 134148204068944) (lf 8117414157133615890572)) (node (lf 1581121) (lf 1008911880922333248) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1004411578487455764) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559941) (lf 3506487) (lf 81368424251412) (lf 15944059559941)) (node (lf 100617059377319) (lf 1134986279256490000) (lf 100617059377319) (lf 100617059377319)) (node (lf 15839346828) (lf 9150593962542034059310) (lf 15839346828) (lf 15839346828)) (node (lf 7584211047) (lf 122609103093808) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013707411) (lf 3277149) (lf 828755795293700138) (lf 12013707411)) (node (lf 1466419) (lf 6862972505321892069400) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 9298239979323086733370) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724918087124272316468) (lf 1062972120223285308) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 88520954912905) (lf 878301992559493136) (lf 6979977264) (lf 88520954912905)) (node (lf 136901614182553) (lf 8855220867485170778140) (lf 136901614182553) (lf 136901614182553)) (node (lf 68725987057693) (lf 1004400582565707784) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 1099000919121363032) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11208417415) (lf 3522833) (lf 828739301008605196) (lf 11208417415)) (node (lf 1564827) (lf 8043465042451602014224) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 1135030262674980960) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 860285396503117862) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301723147) (lf 3506497) (lf 1062930883168305172) (lf 5301723147)) (node (lf 58827831894059) (lf 9297996761853464100880) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532684431) (lf 981890277923356724) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 129757338239024) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182728842672787832836) (lf 3309929) (lf 1062942977796210730) (lf 10182728842672787832836)) (node (lf 33538661834773) (lf 1080947480969248792) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 9298276011418640646208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 129749620613188) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946378251) (lf 1116999920173121560) (lf 8707709977384637136946) (lf 1946378251)) (node (lf 138001394393267) (lf 9297996768450533867548) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101304989) (lf 1098953083654496264) (lf 15101304989) (lf 15101304989)) (node (lf 68726792364093) (lf 6936606350433440595976) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 155655) (lf 1056879) (lf 74773770403848) (lf 155655)) (node (lf 51129237069837) (lf 981891932828155950) (lf 1062950674377605176) (lf 51129237069837)) (node (lf 35738221977629) (lf 9150593952646429409308) (lf 35738221977629) (lf 35738221977629)) (node (lf 106390194929471084095537232) (lf 1004411577950584844) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 10268778629) (lf 3490079) (lf 846753701128798220) (lf 10268778629)) (node (lf 10805813393) (lf 864783497096069136) (lf 10805813393) (lf 10805813393)) (node (lf 1769670) (lf 9150404811357684154414) (lf 1769670) (lf 1769670)) (node (lf 7315742795) (lf 860285396771553322) (lf 7315742795) (lf 7315742795))) (node (node (lf 18143082815497) (lf 3408207) (lf 9002839861568947552294) (lf 18143082815497)) (node (lf 1433647) (lf 8855446040869469945872) (lf 1433647) (lf 1433647)) (node (lf 12470512453668770955282) (lf 1135030259721961524) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1990771) (lf 860290895269298232) (lf 1990771) (lf 1990771))) (node (node (lf 12282175639) (lf 3449251) (lf 101162049536048) (lf 12282175639)) (node (lf 101717107859607) (lf 8265105198911463276568) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711884953) (lf 9150666042126304673878) (lf 16711884953) (lf 16711884953)) (node (lf 66528305946681) (lf 990902975072010314) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1089541) (lf 8658067569) (lf 9003074032256896827400) (lf 1089541)) (node (lf 103914654638229) (lf 1008913531800387648) (lf 1098981670956892220) (lf 103914654638229)) (node (lf 1135012671898730652) (lf 117659019165748) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 843843) (lf 1099000914021089292) (lf 843843) (lf 843843))) (node (node (lf 5033517067) (lf 3326257) (lf 9003074034455920082956) (lf 5033517067)) (node (lf 15302197380) (lf 8855220860888101011472) (lf 15302197380) (lf 15302197380)) (node (lf 13893197963) (lf 8265069182209072152622) (lf 13893197963) (lf 13893197963)) (node (lf 7584194667) (lf 122607492284464) (lf 7584194667) (lf 7584194667))) (node (node (lf 87970662170760) (lf 3490135) (lf 846770192460939306) (lf 87970662170760)) (node (lf 8781505959233624260750) (lf 783718704340123672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836757) (lf 9298239977124063477814) (lf 14832836757) (lf 14832836757)) (node (lf 16846315699) (lf 1099000916973879352) (lf 16846315699) (lf 16846315699))) (node (node (lf 48929945329673) (lf 3473791) (lf 120952453627952) (lf 48929945329673)) (node (lf 66524279119897) (lf 963862689703706652) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357895706) (lf 14965932095) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905708208312) (lf 1062964968028889170) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 2617319431) (lf 3326211) (lf 7305658327697637818380) (lf 2617319431)) (node (lf 221207) (lf 1117024657037197379) (lf 1062970465587101788) (lf 221207)) (node (lf 96718788228421268019740704) (lf 1008919577503727694) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315726437) (lf 972882532805312532) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321394720907) (lf 3326265) (lf 990873288056373268) (lf 86321394720907)) (node (lf 127005875314855) (lf 7896026197850478526480) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 9298276001523035996206) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 14965932080) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 3440993) (lf 9002839863767970807850) (lf 12013756563)) (node (lf 92487031319405306755432466) (lf 8043564126041450856472) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215151126) (lf 8265105220901695832128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114419) (lf 111057050353732) (lf 16712114419) (lf 16712114419))) (node (node (lf 119307280490633) (lf 878307490117713936) (lf 118754235842608) (lf 119307280490633)) (node (lf 1116994424628641944) (lf 864776894657495068) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1567320846489067548) (lf 74773166587912) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16846250203) (lf 1099000919389798492) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1122313) (lf 3293461) (lf 76971183046668) (lf 1122313)) (node (lf 1826967) (lf 9297843639466133225488) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 819750793317351470) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986798631) (lf 860290894061338662) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731956871) (lf 3195205) (lf 765703199339659302) (lf 9731956871)) (node (lf 102266259726474) (lf 8265006115321614434320) (lf 102266259726474) (lf 102266259726474)) (node (lf 1071978770998018190) (lf 1135012667535654964) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084186217) (lf 134155384815664) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10182836931263069331460) (lf 3285391) (lf 846774590507466800) (lf 10182836931263069331460)) (node (lf 64325524332597) (lf 8264961083723387158552) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426882073) (lf 8265123242996786741326) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130803) (lf 134155384815684) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959644171) (lf 878297595318222876) (lf 1098976173398556722) (lf 3959644171)) (node (lf 9224227824150620029098) (lf 9150449837458353291292) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353181) (lf 860278797688422412) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792886373586534460) (lf 8707493781512778776584) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457138689183988937637950) (lf 6936804508817045258248) (lf 77978150488493595035746308)) (node (lf 51129237020685) (lf 1135014320159031342) (lf 9002983986652628320312) (lf 51129237020685)) (node (lf 68723839311901) (lf 9298275991627431346204) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890961569) (lf 972882532268441612) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11342585993) (lf 3309863) (lf 9002857861673805905932) (lf 11342585993)) (node (lf 12953329817) (lf 1008898685172187152) (lf 12953329817) (lf 12953329817)) (node (lf 14497136776) (lf 8264979110216524578862) (lf 14497136776) (lf 14497136776)) (node (lf 7181262891) (lf 105014769516586) (lf 7181262891) (lf 7181262891))) (node (node (lf 44532435656713) (lf 3539279) (lf 7969840207837843128358) (lf 44532435656713)) (node (lf 61026049777679) (lf 9298239956233342550032) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 8855274924974350483510) (lf 14430134419) (lf 14430134419)) (node (lf 7852679219) (lf 1004411580903374904) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159239) (lf 3219847) (lf 891816085010481200) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 8265123213309972791320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 9298167939321234718810) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 1098989367538212938) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1409392645) (lf 8658034785) (lf 6789068428839538032652) (lf 1409392645)) (node (lf 121506572181645) (lf 1008919579315667022) (lf 1062968266563715140) (lf 121506572181645)) (node (lf 532543) (lf 136350717116468) (lf 532543) (lf 532543)) (node (lf 942115) (lf 81368088707092) (lf 942115) (lf 942115))) (node (node (lf 13624254603) (lf 3326259) (lf 6789167512429386874900) (lf 13624254603)) (node (lf 30239724199943) (lf 837748699420852240) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416439435) (lf 8265105211006091182126) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 105015977410608) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1812111379) (lf 3227993) (lf 972870983906361386) (lf 1812111379)) (node (lf 35737416622097) (lf 963862689435271192) (lf 35737416622097) (lf 35737416622097)) (node (lf 120960776290452) (lf 8043708259921224646714) (lf 120960776290452) (lf 120960776290452)) (node (lf 68727597867123) (lf 1004413780195098684) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 84628054252200188107210772) (lf 878287698908119056) (lf 108857020432432) (lf 84628054252200188107210772)) (node (lf 106115288719513) (lf 783712100559470620) (lf 106115288719513) (lf 106115288719513)) (node (lf 8191345281055680184474) (lf 1004379691844468744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615723) (lf 990910678095855704) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4764917767) (lf 3260681) (lf 9002758782482003574796) (lf 4764917767)) (node (lf 86441664369572614215221262) (lf 756688309945827344) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 106115624304800) (lf 1008923975550238806) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315693637) (lf 1062930883168428052) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731940485) (lf 3473723) (lf 801722102901522452) (lf 9731940485)) (node (lf 1035927981531652230) (lf 9150404794865009737744) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 43435743043599) (lf 1080963973643681844) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194287) (lf 120959097602096) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 3539297) (lf 846770195413827626) (lf 1220629)) (node (lf 133603213598867) (lf 9297942723055982067736) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748119) (lf 8855419045659984740416) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114405) (lf 122609640030276) (lf 16712114405) (lf 16712114405))) (node (node (lf 6789122479188201341064) (lf 1080971122617221136) (lf 1062970465587003440) (lf 6789122479188201341064)) (node (lf 67623924949035) (lf 1116978477548339228) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 1004413776705437704) (lf 14832853149) (lf 14832853149)) (node (lf 2072701) (lf 134155384815720) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1188963496369373188) (lf 3424537) (lf 1062926485121531916) (lf 1188963496369373188)) (node (lf 1318945) (lf 6715317483540607893520) (lf 1318945) (lf 1318945)) (node (lf 47834057990151) (lf 963865983540690990) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 1004413778718703654) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892706443) (lf 3342661) (lf 801731996492890150) (lf 13892706443)) (node (lf 1053944579064422538) (lf 7896134284241535614992) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 62128917192721) (lf 1117005965339246644) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722499121) (lf 105015306387506) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86321931657349) (lf 3457393) (lf 945853783786012720) (lf 86321931657349)) (node (lf 11363716799950966136882) (lf 7896071238244798824472) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549304248956297240) (lf 9150593980134220103758) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16577880279) (lf 1004418178912763974) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 13087604788) (lf 7969840217733447778360) (lf 10537361547)) (node (lf 1548349) (lf 8855364982673246896156) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 105012756086796) (lf 778331) (lf 778331)) (node (lf 139105067049149) (lf 747672308155727880) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 1597573) (lf 2056383) (lf 846751502105542664) (lf 1597573)) (node (lf 85837127663781805736280084) (lf 131948912074804) (lf 103361072889916) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 963865989043896366) (lf 8389107741) (lf 8389107741)) (node (lf 123709958095008) (lf 105012756545548) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1006739467) (lf 3457325) (lf 1062926485121695756) (lf 1006739467)) (node (lf 15101075617) (lf 783705503489703952) (lf 15101075617) (lf 15101075617)) (node (lf 58829979607051) (lf 7600923345159537033262) (lf 58829979607051) (lf 58829979607051)) (node (lf 15906726059) (lf 972882534281707562) (lf 15906726059) (lf 15906726059))) (node (node (lf 82209907429036952849072136) (lf 3260753) (lf 1062940778772856870) (lf 82209907429036952849072136)) (node (lf 96218744414351) (lf 702645108243398680) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 8855364996966898057270) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 972882535221231672) (lf 7718199347) (lf 7718199347))) (node (node (lf 1253401) (lf 3441021) (lf 990895278289027120) (lf 1253401)) (node (lf 35737953558581) (lf 8855446045267516456984) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626206978123) (lf 9150666047623862812768) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955257345633878072) (lf 122610311200848) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 10000343173) (lf 8657838145) (lf 7969660049559096819724) (lf 10000343173)) (node (lf 8117288054694580748428) (lf 1117010363385823267) (lf 118754235842640) (lf 8117288054694580748428)) (node (lf 1581247) (lf 1116992774421282870) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 1004403881905946644) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 3359031) (lf 9002776801278559600660) (lf 13624500363)) (node (lf 10847144912193109418018) (lf 981863889644191760) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15906463885) (lf 8855419035764380090414) (lf 15906463885) (lf 15906463885)) (node (lf 16980517101) (lf 6375899184) (lf 16980517101) (lf 16980517101))) (node (node (lf 3422773267) (lf 3440987) (lf 6936777505910978658346) (lf 3422773267)) (node (lf 7583834161) (lf 1116985076766146584) (lf 7583834161) (lf 7583834161)) (node (lf 1761367) (lf 8855446063959214129210) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 1004421476776607804) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84122774184073) (lf 878297594512916496) (lf 111057654333488) (lf 84122774184073)) (node (lf 136901614297241) (lf 7600842270470639566876) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810525) (lf 105012487651336) (lf 1810525) (lf 1810525)) (node (lf 8255266875) (lf 1062968272133914712) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11208302727) (lf 3375377) (lf 765688907030675468) (lf 11208302727)) (node (lf 1564833) (lf 6862873421732043227152) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 1117012565630582874) (lf 614467) (lf 614467)) (node (lf 2007269) (lf 860280998456541222) (lf 2007269) (lf 2007269))) (node (node (lf 1171471) (lf 3375425) (lf 846758099175309332) (lf 1171471)) (node (lf 12416524425) (lf 8043618164838932889616) (lf 12416524425) (lf 12416524425)) (node (lf 100949364644900102929432590) (lf 1080966172666970164) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 6980100144) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 3309923) (lf 1062942977796112426) (lf 29139004497941)) (node (lf 133053390676114) (lf 927825091356950552) (lf 133053390676114) (lf 133053390676114)) (node (lf 9076798002144061571270) (lf 9150593972437638709312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147507) (lf 122610311200836) (lf 8121147507) (lf 8121147507))) (node (node (lf 7969822190145161576584) (lf 107213659242520) (lf 1099008059235991600) (lf 7969822190145161576584)) (node (lf 94905178124558541550665754) (lf 9150404801462079504412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843421) (lf 1004423672310235144) (lf 1843421) (lf 1843421)) (node (lf 70926889492573) (lf 6124949611188743929864) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 9731907719) (lf 3440925) (lf 828739301813977100) (lf 9731907719)) (node (lf 6509830173) (lf 8043483056850111528976) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 1116988373152989230) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044900) (lf 1004423674323501094) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7600842263877932630150) (lf 3260743) (lf 91264834207782) (lf 7600842263877932630150)) (node (lf 7315365931) (lf 9298086833846011674640) (lf 7315365931) (lf 7315365931)) (node (lf 12396716473473078771728) (lf 1080981565829988404) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225344864161882050265136) (lf 972882534818578482) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 702645114753925252) (lf 3178869) (lf 1062947375842476080) (lf 702645114753925252)) (node (lf 30239992635415) (lf 9298023787849274884120) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384921) (lf 9298276019115222040654) (lf 14564384921) (lf 14564384921)) (node (lf 16577650871) (lf 1062958370959122502) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 119859855032410) (lf 9002857885863061717048) (lf 14698111123)) (node (lf 68723839311931) (lf 8265105201110486532124) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 860288693293219852) (lf 1827035) (lf 1827035)) (node (lf 139104127525053) (lf 6936741458422261956616) (lf 139104127525053) (lf 139104127525053)))))) (node (node (node (node (node (lf 286725) (lf 1139544861982818492) (lf 74771354484744) (lf 286725)) (node (lf 15944730714125) (lf 107214061076526) (lf 8707773031077955321912) (lf 15944730714125)) (node (lf 8389107771) (lf 8855419025868775440412) (lf 8389107771) (lf 8389107771)) (node (lf 53332555800609) (lf 76972189843468) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 92918464454789) (lf 3408159) (lf 8707691942095406694412) (lf 92918464454789)) (node (lf 6509830161) (lf 783718703803252752) (lf 6509830161) (lf 6509830161)) (node (lf 14430036103) (lf 8043600166933097791534) (lf 14430036103) (lf 14430036103)) (node (lf 1621361844068098148) (lf 1099000915765919782) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 26939175854089) (lf 3244363) (lf 6936804525309719674918) (lf 26939175854089)) (node (lf 7315365901) (lf 8855419019271705673744) (lf 7315365901) (lf 7315365901)) (node (lf 12470512453668972421186) (lf 1135026961187029044) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16175186156) (lf 1098976173398679602) (lf 16175186156) (lf 16175186156))) (node (node (lf 5838921751) (lf 3375481) (lf 101160438923312) (lf 5838921751)) (node (lf 101717107957927) (lf 9150512885654113337368) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272217) (lf 8855446079352376918102) (lf 15101272217) (lf 15101272217)) (node (lf 70926621122665) (lf 972888583004946506) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1597579) (lf 1958079) (lf 1062924286098538504) (lf 1597579)) (node (lf 103914386186389) (lf 138551552344116) (lf 1098981670956695612) (lf 103914386186389)) (node (lf 105565801365660) (lf 1135002774884286510) (lf 105565801365660) (lf 105565801365660)) (node (lf 827427) (lf 1062972117002059788) (lf 827427) (lf 827427))) (node (node (lf 5033287691) (lf 3522863) (lf 972854492306014220) (lf 5033287691)) (node (lf 15369314437) (lf 7895990169053459496976) (lf 15369314437) (lf 15369314437)) (node (lf 99740291233317385788735498) (lf 9150449847353957941294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 1098983323848310826) (lf 15772246187) (lf 15772246187))) (node (node (lf 720655664502898824) (lf 3342675) (lf 9003074048749571244070) (lf 720655664502898824)) (node (lf 1071961176664260774) (lf 8855139800492854706200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832787605) (lf 8855446061760190873654) (lf 14832787605) (lf 14832787605)) (node (lf 16577880275) (lf 1062950674377465912) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143619751945) (lf 3383707) (lf 5369266224) (lf 18143619751945)) (node (lf 66524279136281) (lf 9298275989428408090648) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961290) (lf 122606687084582) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905708437720) (lf 1004421478253002834) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1105927) (lf 3260675) (lf 747674507178983436) (lf 1105927)) (node (lf 270363) (lf 1117015860944044099) (lf 1099008059235991632) (lf 270363)) (node (lf 35738222010417) (lf 1080969474960392256) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 1004413777510744084) (lf 1990851) (lf 1990851))) (node (node (lf 1140957189) (lf 3522871) (lf 891794094777827348) (lf 1140957189)) (node (lf 96218610196615) (lf 6863008529720864587792) (lf 96218610196615) (lf 96218610196615)) (node (lf 129757137682572) (lf 9298167915131978907694) (lf 129757137682572) (lf 129757137682572)) (node (lf 7584211023) (lf 5369225264) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161191059) (lf 3318163) (lf 7969822195638356869162) (lf 14161191059)) (node (lf 32439284441139) (lf 7084333434206809341976) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003847) (lf 8265069192104676802624) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936101522781798452) (lf 1099000917242314812) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 101715631349909) (lf 878304191582781456) (lf 129749620490288) (lf 101715631349909)) (node (lf 864792845495894168) (lf 9150368772665060474908) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1567320846489067610) (lf 1004403881100640264) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980598971) (lf 120959097700444) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355901063) (lf 3178773) (lf 846753699786522636) (lf 13355901063)) (node (lf 1826971) (lf 8264825971336519286800) (lf 1826971) (lf 1826971)) (node (lf 178127595151426) (lf 1117024660258488432) (lf 178127595151426) (lf 178127595151426)) (node (lf 7047274535) (lf 1004400584578973734) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301723143) (lf 3522881) (lf 1098959680724140052) (lf 5301723143)) (node (lf 90068884532267569981440010) (lf 7600923328666862616592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071978770998051014) (lf 1008911876090232884) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946257) (lf 134148203733040) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182836931263069331474) (lf 3342697) (lf 1062942977796407338) (lf 10182836931263069331474)) (node (lf 64325524299827) (lf 1116976278525083672) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777753) (lf 8043744299713359953998) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 129757338239044) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959660571) (lf 1134990677302861848) (lf 990889780731052082) (lf 3959660571)) (node (lf 103916399583387) (lf 8043645193033766928412) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218653) (lf 1099000913752653832) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419772) (lf 630578719186059272) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 286727) (lf 1007735) (lf 1062924286098276360) (lf 286727)) (node (lf 18143888187405) (lf 1008913530592428078) (lf 8707809059874974351416) (lf 18143888187405)) (node (lf 68723839311925) (lf 9298167905236374257692) (lf 68723839311925) (lf 68723839311925)) (node (lf 106390194929471084095537184) (lf 1004413776973873164) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 11342520453) (lf 3522847) (lf 8117414146134136815628) (lf 11342520453)) (node (lf 12953329821) (lf 927833891879370768) (lf 12953329821) (lf 12953329821)) (node (lf 14497136776) (lf 9297978763947629002798) (lf 14497136776) (lf 14497136776)) (node (lf 7315742763) (lf 1004403883382341674) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175837705) (lf 3440975) (lf 846767993974652966) (lf 26939175837705)) (node (lf 26941189349415) (lf 9150593946049359642640) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020456222074355730) (lf 1117024657037197364) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986913395) (lf 846777891391242296) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429659287) (lf 3506553) (lf 1062950674377408560) (lf 14429659287)) (node (lf 135802102669479) (lf 8855401009271242670104) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 9298239994716249522262) (lf 16711950553) (lf 16711950553)) (node (lf 70926621024345) (lf 111057654505546) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 872488965) (lf 8658067553) (lf 6124985642184786214924) (lf 872488965)) (node (lf 103914654638221) (lf 1080971125838446656) (lf 9003074060844199149628) (lf 103914654638221)) (node (lf 138551150198940) (lf 119858042454068) (lf 138551150198940) (lf 138551150198940)) (node (lf 843811) (lf 860278798225293332) (lf 843811) (lf 843811))) (node (node (lf 9597722763) (lf 3162419) (lf 747678905225494548) (lf 9597722763)) (node (lf 15302197380) (lf 9150368766067990708240) (lf 15302197380) (lf 15302197380)) (node (lf 15772377291) (lf 8855364992568851546158) (lf 15772377291) (lf 15772377291)) (node (lf 8389501035) (lf 101159298072624) (lf 8389501035) (lf 8389501035))) (node (node (lf 87970662154376) (lf 3539287) (lf 93463052156970) (lf 87970662154376)) (node (lf 4362477615) (lf 92369177706520) (lf 4362477615) (lf 4362477615)) (node (lf 16443449493) (lf 8855301948771138011194) (lf 16443449493) (lf 16443449493)) (node (lf 16309182643) (lf 105015977476156) (lf 16309182643) (lf 16309182643))) (node (node (lf 48932092846101) (lf 3506559) (lf 6979878960) (lf 48932092846101)) (node (lf 66524816023577) (lf 1008898685977493532) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733439179) (lf 118760074371160) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905573990584) (lf 1062972121699680338) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 747674509326467084) (lf 4764803079)) (node (lf 221199) (lf 1117024662070427760) (lf 1099008059235991656) (lf 221199)) (node (lf 106115557171361) (lf 1080977171541786702) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852597349) (lf 1004421474092253204) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731940491) (lf 3359035) (lf 81370840170516) (lf 9731940491)) (node (lf 819750800968704134) (lf 8043600150440423374864) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 44535523139655) (lf 864791188308672564) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 122609640030256) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161240211) (lf 3473761) (lf 846770192997908522) (lf 14161240211)) (node (lf 102816619585683) (lf 8264925054926368129048) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215052822) (lf 8855401031261475225664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549875) (lf 122609103093828) (lf 16980549875) (lf 16980549875))) (node (node (lf 119309428007061) (lf 927848735286345744) (lf 1062968266563715120) (lf 119309428007061)) (node (lf 1116998273120665752) (lf 981870486713958428) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 15101305051) (lf 122604673859592) (lf 15101305051) (lf 15101305051)) (node (lf 16846250171) (lf 129749620686943) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13745036271623) (lf 3326229) (lf 972854491231944716) (lf 13745036271623)) (node (lf 1564815) (lf 756690508969115664) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 837765192095268910) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 1004406082137194534) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745239183) (lf 3227973) (lf 6936741474914936373286) (lf 11745239183)) (node (lf 128655344124075) (lf 8855301925681393827856) (lf 128655344124075) (lf 128655344124075)) (node (lf 62128917192783) (lf 963883575726948404) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 860288695843356722) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321931657363) (lf 3375473) (lf 97861098684464) (lf 86321931657363)) (node (lf 64325255864341) (lf 8855256894083166552088) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769369) (lf 8855419053356566134862) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130791) (lf 909835982755938374) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107127819) (lf 878307490923020316) (lf 1062947375842918450) (lf 6107127819)) (node (lf 9224227824150620029082) (lf 9298023790048298139676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353181) (lf 1004393985764278284) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245805) (lf 9002641686692668473352) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1106053) (lf 2056439) (lf 8707691939896383438856) (lf 1106053)) (node (lf 51131384569877) (lf 107214597963828) (lf 1062950674377801784) (lf 51131384569877)) (node (lf 4094074909) (lf 95668786331694) (lf 4094074909) (lf 4094074909)) (node (lf 123709958095064) (lf 972854491702034444) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 11342651529) (lf 3326247) (lf 76971183210508) (lf 11342651529)) (node (lf 15100813465) (lf 1080956279210246160) (lf 15100813465) (lf 15100813465)) (node (lf 1769608) (lf 8855274920576303972398) (lf 1769608) (lf 1769608)) (node (lf 16040960235) (lf 93464864260138) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398537) (lf 3178833) (lf 846767996390572070) (lf 44533509398537)) (node (lf 91277957943850287122169870) (lf 9298275985030361579536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309248211) (lf 8265006136212335362102) (lf 16309248211) (lf 16309248211)) (node (lf 7986896979) (lf 1004413779926663224) (lf 7986896979) (lf 7986896979))) (node (node (lf 14429642887) (lf 3375485) (lf 103359462211632) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 8855419023669752184856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 9150666044325327929434) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950812216) (lf 122609640030288) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 4630618117) (lf 8658034753) (lf 6936642381429482881036) (lf 4630618117)) (node (lf 121508719730837) (lf 1080977167783411747) (lf 129749620686916) (lf 121508719730837)) (node (lf 516155) (lf 138549740404788) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 105013292957716) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3375413) (lf 6936741465019331723284) (lf 11476787339)) (node (lf 56628540203047) (lf 864770297587728400) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 8855401021365870575662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 103360468844592) (lf 16175177963) (lf 16175177963))) (node (node (lf 3422724115) (lf 3277145) (lf 93465468076074) (lf 3422724115)) (node (lf 62126769446959) (lf 981877087944785944) (lf 62126769446959) (lf 62126769446959)) (node (lf 134154915823764) (lf 8855364999165921312826) (lf 134154915823764) (lf 134154915823764)) (node (lf 66528306159669) (lf 103360469008444) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 84628054252196339615170568) (lf 92368640696336) (lf 1062958370958917680) (lf 84628054252196339615170568)) (node (lf 136902151184567) (lf 6715398554930970476572) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 1004384089891045384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 990910671653404760) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4765048839) (lf 3293449) (lf 765688905688498188) (lf 4765048839)) (node (lf 1319067) (lf 6420151563962208682000) (lf 1319067) (lf 1319067)) (node (lf 106115624272032) (lf 1080981569588297814) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852564549) (lf 1062972117538930708) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537279629) (lf 3506491) (lf 7969822183543728963604) (lf 10537279629)) (node (lf 12416524455) (lf 9297978747454954586128) (lf 12416524455) (lf 12416524455)) (node (lf 61028197556239) (lf 1116992771199516724) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943823) (lf 122610311200816) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944596496403) (lf 3162467) (lf 8707709972986590625834) (lf 15944596496403)) (node (lf 102266796662930) (lf 819738698689445912) (lf 102266796662930) (lf 102266796662930)) (node (lf 135804250415303) (lf 9150566950839874437184) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 118753631862852) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969714099905612644488) (lf 1116999919636250640) (lf 1098999263142838320) (lf 7969714099905612644488)) (node (lf 67623924949019) (lf 1134992876326256668) (lf 67623924949019) (lf 67623924949019)) (node (lf 16980353243) (lf 1004418174752014344) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084845) (lf 1099008064269221996) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1188963496839159814) (lf 3490073) (lf 1098955282677366796) (lf 1188963496839159814)) (node (lf 2214830105) (lf 6862891436130552741904) (lf 2214830105) (lf 2214830105)) (node (lf 56630687883271) (lf 981880382318608430) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781927) (lf 122606687223846) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 3162439) (lf 828753594659766310) (lf 11745222791)) (node (lf 4094042155) (lf 8265069165716397735952) (lf 4094042155) (lf 4094042155)) (node (lf 1513271053890756686) (lf 1135020364117164084) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084153393) (lf 122607492431922) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10537345173) (lf 3482023) (lf 972875381952888880) (lf 10537345173)) (node (lf 11363716799950966136852) (lf 8265006119719660945432) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 15101272279) (lf 9298167932724164952142) (lf 15101272279) (lf 15101272279)) (node (lf 16577880247) (lf 1004421477447696454) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 107215269986368) (lf 8117414170323392626744) (lf 12550643867)) (node (lf 35738222026805) (lf 9150512887853136592924) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 76972189679628) (lf 778327) (lf 778327)) (node (lf 139104664527069) (lf 6936723444023752441864) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1138823) (lf 2023663) (lf 8117414143935113560072) (lf 1138823)) (node (lf 85837127663781805736280076) (lf 131954482479156) (lf 1062952873400762428) (lf 85837127663781805736280076)) (node (lf 106115557187741) (lf 981880387553411118) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709958062240) (lf 76972794044428) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1812045835) (lf 3359023) (lf 1098955282677530636) (lf 1812045835)) (node (lf 8265006124671490523280) (lf 6715398548333900709904) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12175328519692063694914) (lf 7896071250339426730030) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 990896932791222314) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849055752) (lf 3293521) (lf 91266445082662) (lf 82209907429036952849055752)) (node (lf 131403384971431) (lf 7084252369413516525592) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832836819) (lf 8265105215404137693238) (lf 14832836819) (lf 14832836819)) (node (lf 16577896691) (lf 1004421476508172344) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 3473789) (lf 103361072824368) (lf 13745439023113)) (node (lf 31339772813337) (lf 9150593950447406153752) (lf 31339772813337) (lf 31339772813337)) (node (lf 67626206978075) (lf 9298240000213807661152) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905775554777) (lf 14966128720) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 1122437) (lf 3162371) (lf 666609717644263436) (lf 1122437)) (node (lf 8117414157133615939732) (lf 1117012562409111587) (lf 1062968266563715152) (lf 8117414157133615939732)) (node (lf 1564859) (lf 1008908582387449914) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 1004406080929234964) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3408183) (lf 801722100888240148) (lf 1155085)) (node (lf 10847144907794593103878) (lf 1008885487811067920) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906611341) (lf 9150566940944269787182) (lf 15906611341) (lf 15906611341)) (node (lf 16980484325) (lf 14965833776) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570453523) (lf 3490139) (lf 6936804527508742930474) (lf 5570453523)) (node (lf 7583703057) (lf 1134999475275661336) (lf 7583703057) (lf 7583703057)) (node (lf 48934106587207) (lf 9150593969139103825978) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306044981) (lf 1004423675799896124) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 101715094462613) (lf 79168327147536) (lf 115454224498736) (lf 101715094462613)) (node (lf 106115288604825) (lf 7895990175650529263644) (lf 106115288604825) (lf 106115288604825)) (node (lf 68725987057755) (lf 74773166424072) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 1062968266563772504) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13355786375) (lf 3408145) (lf 765688909446594572) (lf 13355786375)) (node (lf 1826977) (lf 7084234350616960499728) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 1135026964140097626) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1004396186532397094) (lf 1892455) (lf 1892455))) (node (node (lf 1140973579) (lf 3408193) (lf 8707709960891962720276) (lf 1140973579)) (node (lf 101166412513416) (lf 8264979093723850162192) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644899552838074382) (lf 1116994970222805044) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040714415) (lf 14966128688) (lf 16040714415) (lf 16040714415))) (node (node (lf 29138736029701) (lf 3342691) (lf 1098971775351947306) (lf 29138736029701)) (node (lf 1089973376620322962) (lf 963853888912785432) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8191327264458147414166) (lf 9298167925027583557696) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 6980100164) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969822190145161560200) (lf 878297595049787416) (lf 8117396152626348228658) (lf 7969822190145161560200)) (node (lf 94905178124558541550600218) (lf 7084387479601361141788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980386013) (lf 74773770788872) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366109) (lf 6272523563778688778248) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 92919001325703) (lf 3473693) (lf 7305739392490930634764) (lf 92919001325703)) (node (lf 2214797329) (lf 8264843985735028801552) (lf 2214797329) (lf 2214797329)) (node (lf 14430101703) (lf 1135002771930906670) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860044900) (lf 122606687420454) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1187857) (lf 3293511) (lf 990883183661023270) (lf 1187857)) (node (lf 7315218445) (lf 8265105194513416765456) (lf 7315218445) (lf 7315218445)) (node (lf 1513271053890756624) (lf 1117010363385823284) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 111225898279995991998988336) (lf 1004421476105519154) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1237015) (lf 3277173) (lf 1098976173398310960) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 7896134288639582126104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272279) (lf 8265123247394833252438) (lf 15101272279) (lf 15101272279)) (node (lf 9150697582724241866934) (lf 1062972120894373958) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627467) (lf 123158389915744) (lf 972878680487919672) (lf 12550627467)) (node (lf 4094124085) (lf 8855401011470265925660) (lf 4094124085) (lf 4094124085)) (node (lf 1827031) (lf 1004403881369075724) (lf 1827031) (lf 1827031)) (node (lf 1139548161054703836) (lf 8707628889501600137224) (lf 1139548161054703836) (lf 1139548161054703836)))))))
set_option maxRecDepth 524288 in
private def p39690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d129a8c29303a9184e2f98612a69f1b443678648a69b11040c68390a69725344c5c98d131530e661c8b33074a2cc261cc3af074e30e29a4c8170ffd11b622c803902d24bf4236533da67a2cf29a3c2970b220762908d2110ce619229a2c5f3107a183c95f844aa687118c353864887df10fc1f7534184ae09840ea533f807e017404c533d98920e8c61e533b84be09b40ea5339a6620a2c130823ea66f19cc999533580420262999c05d05a519ce33b867310510d2e152834aa6630a2c0ea532f8672329a996c7c707dd4a364b28857928e215a44fd28d113d4cae0708318a65317bc99243f1887e0fc2993c43f0f8e0fc2992c1f704814c8e35380bd05e54956415873d0fd10cae221832aa12710f41478450a0c31974158505ba646418482d82fb2125418692a82f720c14c8e82b906705fa41d28abc30122ad4c863288682a63f0c9c98ec6dd0db2192298dc53f0ae54c6658780c918194c5e60080c9160540f681e81b1035a40d281ed083035640f298ac65108d94c4e16b839505a94c46988900302224192988c113022e3f8a667cffb216a06b48a34b5796d62d5c9888ccf075e335a988c3a3074e33aa5abcb6b16ce2d5c1d28b5aa61f01140be530d905a1fa2985c18f0ac14c2621f87210e4a0fca235c03708d523ce4a388f2a60f19743ac486d928e21b2982c04305514c0e02182b0a60319643fc8758a5ff116410a92ab23ea4bf647a886f91b621ba3e9c63b0c7a1f4a937c67924dd4bee14e8454a5f31b2421d833901c20c5a97bc0ef02554bd62128454a5e71b2435886fea5e320c422452ef8be620e427a8610a5db0a6422a52eb88b211ae32a846a8f871f0c41452cf88c218042ff8488a1330a6c9675039835a05a2457c993115d04be84c81ad207104a6097825b02510abe02282ae8c3f17ec14e861e83bf03c409341db83b609640ef52e982a214721c1c439070501c6019846b00e24b9e42988eca57710d495d52e5806611aa971c46100c603ec24452c388c218049618e76a5c30e1c9374353805649cc1a98394a5bf010c15652dd934e227a96dc94b25b3266c43d52d7852a4b560c781dca5a74a3448547c38f861f0432452d185324b3e077812ca59b1a7c3704457887a0edc22b52cb887a115a964c24f02354b1e2308299025a018c0788488a58b07a42d644eb8c0203ec27552c380d21222960c7c90a2e16da95fc8e512a3254c4a852bd853204b295dc28908994ae6020814300554ade0c68295076a077290ac7bf03e20f72908c6cf105148262c487a6a4070a7422b51ff8e5e05441ad424581de0a6409242438486095c12251f586d204dc0b550d78cde015c23e4853932a214a422c6d50e0d071690881c5092d210649489a710e107160e2865b2425119e22c8466838b482432586ef038a47fc22c8019108a119a0e2c8412106071486b446f88b211ba86bd1ff006e116401f864b08de211642288ec838b196c0e292129083210490191f492c71bc434048419e3e3c7401f88410c7e00ac95b90d723fe116432d92130cba485432592ab231223b43788845908a258c15482d90d02199c88452b7a56608cc0a1812101b5210631f80170042210490191f523fe00dc01c908321ae08cc06d80870551480e32d920324254ac606d8225045609ca901c303231122461f3827290834ac48a3805d221247fc02f92030cca116c023864b08d623ac4208891054218ec178830d057d4ad64778969930625a2958c65b2562484a959c22f0246036a958c2fb23112126424897f0e8d4abe3be819907294ab631e83e106b9240e481899311d507163789188837b07140de8272a557195c01c846ea55304e40b552a78efa06642b052a584fa09543078885134e2522951c45f0e2604e4286486b92da21aa950c1830ec206e43cd929f90ee254c4c7529d8da61c1a94dc25b04b20cac40f8396a5331b5419552978f8a16da94ac0b301b5071e2fd861e837f06fc0e3817c837f050c13981bf02f94a4e8fd82d722311f3e3e783eca2bf45043c5915e8287050c0a08272a5230b5c154497d915e264c4be5287a50e2242275c6df09d54a3e22186df06550ca62218328912f1804275484f909e225a47fc94711fd4a364d3896ea517264c48148f7908223da944c0070002199c15f527d800e00141b3927ca50f264c4b0489993262262466c84f1199456e347868d22b5249642489248013002400092858cca11ea941c683250321144b1527f8d0618ac3a0527d87a61c541a648b1909222c247cc84511f1224e4ca8892864b110c192527b9326224293cc6670d0549de4a7886192ee218293ac28d01a608f20cbc193032e00aa939c195032200aa938c18b031200aa22ac43d08a949be03482d2a4db17f425484eaa4d7107c147845484a7094c12787b907be1fac934c8cf134e265a225c4350895499e0a2835a810f01ec043802aa4cb032408c4d1b9a360eac1ce8c3c9a3731241d08c3896d7499468d83ad07422daa68dd2651a360e7c5bd526587560e741d48b70a2af0c1417c9156a4c71be437a9216a4c30514392835aa4bf096c1318240a4bb0e1c1e5525ba4b61bd4377919ea4b7468437c922aa3df496c8be86f923dd496e37a86ef22f54966030806504e5495e19b8341155d11a622c8468a4ab0c1c18182fd20ad494e3238083011e00aa928c2890891) (ReplayFast.packedGroup 6 0x1ac43e886ff0b721b1c9e253e581ae0a349f253f9895213aa9dbc7b913621b24171896f25ba233c9db831684a71ee43f58253132e4b7418b53a185224e829fbc4a927eb080c3e885b8a7e711fc27453f18b0a185a9f7c47f09da207c2b153ed85364e72380c29d27391bf6380880d0df94fae13e8610a7d309ec9f3c83b08954f96078812aa7c703740778c7d0d920b8c18b53e190c623929efc0ef06514f7641e844aa7b700fc15653d98d7e1d5c3ff53d7a5de4f5696d821ea7a713c427a8d0f27a333d49e7c6bd25394f3641e844b27974afc30853c981c6136a9e3c1e7043d4f162548cf4a7874d9c3a4497b91ce25ea9e0c83f11d54efe14d861ca77b4b6443953bb8536186a9d8d3b10c254ee643b88e4a76f093c1ef53b5847204a29d9c611276325444bc53af921621729d6c6df06514eae49288f0a753341424c8992a74f1fac9d2c96d12954e8e21e9202a743179430e532b8da649b49958896a73f23cc446539d8b0a071a9cdd18f22560bfc832539992b625229cbc1f91a094e56426894880b70a3c965405980b2016c139539382e600aa9c8c84b11194e3e12a895ea71b046c37f886512f54e2e32b9368a70725fc31b53798b164de29afc0d100554cf623f8562a657341424c931f8f6e264a98ac0e302394c4e3698708a5ff00fc15452f3905e171430752f19fc2403c17f8ff8a5cb41cc8ec82ff226d4b1694a80db01e60c92961c9750dfd4ace17083dea5630544397835ca54b403c32a9006a5431fa432987eaa537110c9af528580824ac293fd31305a10d4e2208352a4cb17cc95252518c9e49fa8fac443263d01c622c8070a07315b49504c39806240e24d8c82d25e526be13c9264935b0a3c9c1461b8bf6186a4d5c033262926a621d932a934f30e499e49a5886a4bc24cdc5ff2585266622c92e4932b00e497f49938bea4b124c6c25d2535260e22d928492ef00ec9594953807247d24a3c76f2411113621a844c862f10ec18b42e785460b9a253c45d094d18462f9861088f3116c23c447d88b611f21c2c43907090b0615082c0857b0a8415e42bf85420afa161c2a105850c6621d831889471174251438188720e021bfc43906fd0f6e21b83da863710ec18d434d854a0d3249fc43524a1112621a844891d300e4234450b88be142a23dc45b08f5141e22f85068a1f117c287450988be14222d4c5f50b5116b62fa85ac89b717e426d45a78bea169a444c8e91111239e47488e691b323a446c48c791d2231a453c8e9114d2196474886484ab254c12a488192a62202489c9531225236e4a9893e90c7254c431487792a621da00ac8db002922b646d88ac90b7236c42d485991b6216245ac8db1169212e4a3884a923f251c48f497592ee25d2488c977122122764bb889c9177263445d492b931a24aa4b6c99b133124ee4cd893a91a3266c46848b9933622e24adc9a712b521364d3884c9273269c49c4929934e24a2485c9a71215233e4d388ce917b269c45e476b92da1daa4bfc96d12fd25164b68944926f25b449b49439306250a48dc9831235241e4c189068d9b26543664933932a24ca48cc9951231255e4c98956907f264c41f49219326248240ac9ad102926164d8881492d726a440a495f935e20524aec9ab1029256e4d288148ed726143b546cd92d61b3231bc95b0c6d25664ac863692af255c31b488f92be18da446c95d0c6d095644682549117222c12a4889911e0952442c88904a921364428254802b213400a484b90960052423c8470029210e4218014907f20fc00a487b84fa17cc308894b133621ec0f3821d13321ee43f48949134e233c1b483dc87b310dc1ec43dd886e0f721efc43707bd16ae2fa85aa8a9b17dc2a6454f8bee153a26fc5f909bd13662fc84d889bb17e426e44a188ba1282252c45d0949127e22e849e8a1b117c286460f8be6183a306c5f30c194d661449358a6af0b649ab52978bfa4a5a99fc2d9267d4c2e2ff930aa65b10fc99652e18cf24b82977c28725dd4aee41e92baa5ef0a6497b52e98e5e4ba2955c4592555485621b9214a1af116c86b52c18bfa4b0294cc44325311f3e21f87cea5230114948432788860c9a196c443065916ce2fe85b2896f118c25b44e98c0213a2273c60109cd13b630084ec872711041c9439788820e5a1ccc44107310fce21f83f287db10fc1f643eb887e0faa28ec4650a3915962ff85648ac717fc2b145618bfe15821c8c44107210e562208394a4d710fc935448988c212222aec5ff0ab9157e2ff855e88a710f42294451887a1142936c6d324d916ee2fe85ba8b6f17f42db45b58bfa16d22dcc5fd0b7118662fd86188c2f17ec30b461d8bf618729aec46126b94e2632d92dea70f197415752f5851e4bd2953c5ff254d4abe22092aea66b00f499a817ca70b1b54384538381ae4bda9c0c12d00c20b429bfc1b526fb253443ac98d10e94dee9378492a6f305dc0eb4887910e09529bbc03908dd4dd60b59373a5fa11ba9b8c13908d94dbe462892d92a624b2460c98d11814db62c581daa6d70a4c09653698e8a11bc9b3c8f313014d9609b846ca6c70a3c22a536190da26029afc829064609ca9aec0690cf212229adc0f701e600aa9acc5f3107a183a30dc5850bbe186a838d0cd233a084c8385357807e4ccc9aac63905594d4e0f3821c910723a444153458512)) (q (ReplayFast.packedGroup 6 0xaa511c1e7144552060f981f5005551fe15982de94471024511547d8b8a10548ce52d38dfe4b4c26d493b92762432a3dc96f0dfd51e60fb9326a8ef204c37f547583e605cc11f537d8c264df40dd54678d92038448a890b10ca229c4b79466a8e71b240708949129e4b74430897528cf4be4a33811aa8e316f42f793cd0826344aa37c775105151b636584da8e531ca4414546b851e4c92a34c04520c1519e17f86fea8cb0114158546392a2184aa30c0c7050a0a1c67592fb1a15517e28885b7102e15829cbc0c70b7a16fc9cb8240a8bb0384364938ca8b7079c1fd821ea8b31054418844aa8af17144178610a8a3031c2de85c1100a1f14682544b83ce288e3dc83de86ab1a7417740c786aa288c063476b81ae50a208ec76b0c6d031e1aa80c72742342a063c11d158613c467a9313018d04761aa93a102394f8e22587eb278b25b446f411d9586047468552b382ea05bc01546fda6b609ca08ec11d2892031a08ec28706aa0fd437e8ceb107a4f349ee85bd11ca25443098567023a344c2df92b31a0a08b41458b670ad633fc2888534823b1bf4675883d050e0fd49ee88e512a2184c2b3891310c6031c9e28cf501c6047403686bd092a1c0c23886c309b94f169e780c6a5671bf4675883d050e0fd49ee88e512a2184c2b38863279a16f40638355144a16fc68281f927fe44cc67a80e3023a01b424b5133a4da12a466bc0f901ea16d428c802a8dfb031c1aa841f19be1c2436a86cf22651b164ae892b0a9d031e06393a106a907ae148861c818f343c6858cd706aa07ac2128ceb05120fd419e93e711ba4b742118cdf186a031c14680d727c6025409340c795860fd46878d0b06aa335c0f5842519d60a2419e93e711ba233c4728863279a16f42118cdf018e02fca25811b18fa037412780e319ea4f1436f8d0506521efc95940c79586343c685883919ae0d540f5842519d60a241fa833d27ce238c4ba93cd0b7a41b48d384cb018e11a435488ed0dfe1bf494086c526414f163e293b183f2500266bc355186a13d42778ac319ea0a3406b809503bd07ae0f583551447035ca148c3494434ec437f41eb9a26343c685835507ea2b0c14381eb19d650e41a085bd0b7e4f9c68288e303f225d49e241eb86aa30d41fa8a231442107c1478cdf0d620cfc3dc93b718fa4e9c2df8d05288e4b2c5b383b319ae030c9fc8cf48187060421b833f050e20e42f986c701c64e3437f80c7018625e44b78863122609544ad811d09ba07ac3b4876700de0054480847ca89f184ca17d37d03714ffe06c817b04794e9e41c93a725dd20260f481e71a0a337c3e2942e86ab0d5440493ff2776342a9ffc355289e51444048355186a13bc67a809501e204b414c8ceb067a4ffaa28c355289e30d4a28833d19d6202414c92cb06aa10841998c7d01de04b497b82db019e5156192832b0db20bcaa28cbd504fa20241aa8c3507ea2894a288ceb084e4fa49e687c711ca16f42e089131a0a080ca1785b9252e33d424c84b10a321b1c26c808728a711c4248545197aa0d5413e8809186a1084a23829919be2d9c965839b0766335c0c085e92386170468294510ad633fc04a8511025a098c94b54519072184c4a6894910ea4b740dc93e300da04b2a27cd0f289b1af4385480986aa2024a138d0a90bb178c9fe480995860d549e98ac306aa513468786bd253a33d407188090662211463e480986aa17cc5ea80c904f230d41fa811b10ba217c43088cf25b2253c47193dd19d61084a238cdf16ce10dc0f3884d043605fc0c18181034633fc66b86130efa0ecc1ca8809068a0f72a26c35517aa0fd49eb85c11a0a1f142de833f09ea4f64064930320d9047e08f92770c25512e19f80e105c6046c97c92dd10b9510e13481d4a86749cc1cb54278bc64fc2964c5c527ad0d566898bd52866342c218842f2886343c61a92c915860a6451280950e161c2409692d102521aec35b86d101d603b406a864905e20d5401552c98b8a20bc96484f1284d4b26064827d07ea18444a5894f25b22184964944986624e1463e5447852a0efc96554438b8a30d41fa93d715860a64a2184ef19ea511604a9424a8870fd42e293d715861ac4417827d186a18444a5894f12da25d43f588110dfe0ccc63e9441812a4b42a1fc1e304394f5e13e84f5067e032497793d7129e093c430811aa87b49cc1c8543b81220a4c092543989ea0d049e65437831a0e529e4c6c727910d563e581fb06aa0fcaa1ad1ff07e550ce3808430a86324e443c542f895250b610185b8a8574b6444349a38fd6220e44189a2a85302540945427a62633d2a12c0f10259508e3a787fe8b4f159c24c84a91a0a1edc2d387e90a021ccc2f58532a84307c42d6541f869e0e42a0ec49909524c7c682541b81264daaa0cc4810c91505e02e82d0a82b0bc41f95413897a225aa08d3a70c214b26964821e8bcf0a442f3861ca81f01b4249540d8cb60aaaa05c1f90b71502635484caa80f098c093540583d2170c3db85aca807236c4d053ff87ea2f5467593e911ca22042778cf50bd24ffc2e08d050f8a12a42dc8203084d4ffe5ea8ceb04f60fd49a284270f8e4ffc0f081e91a0a500625485b8a7ff159c1fa821f043a02fc0aa84cb0ff214ea899cc7d05de0b8c89953d784fa4f5a9fec29d0c394fee145817704794f16689882d0852) (q (ReplayFast.packedGroup 6 0x233c67a837f07b6206415982e1064d33fe13185b899eb233c48583dd09b6078424c85b892b34a044ac4c7d858a0c9c192881f18f933ae162832b18fb09a41cb4c3597ee16e407186c709324b4a5eac3b317652b0e1ac8357029a4b02512c511254d237e07d93ac90131ce43d9930c8b4f216c47a44c7a78211ba0adc15b287d07ae34180d3a50223b2063c06d28fd01f60698ac300fa342c14d861d03d6031c2f18d1283d701f468580d315860a6c30e85bd0b4d01f603e81eb1a1e2024063c0d31586031c97684c680fb07ac687807d10135134689407d81a62b0c03e8bd5051a169c06b939680fb2024689807d03d6522c68748098b8a01f62d380d315860a4c12d80c703d6343c9768ceb00fa237c1978c7d186a4a6416283cb1011237e0698ac304b6031c0f58d0f25da33ac03e8129065e31f461a82d92531169e0698ac3018e07ac68792ed19d601f42d3832f18fa30d40779299025a0b1416d809110132d5c38584bf23ed169e0698ac3018e4bb4675807d025603bc1978c7c83d701f40f5833d19d507ae06993cd1585034e46f85a701a62f540f58d0f018e4bec68593d1083a344a2d3c0c726c6237a069c0c703d6343c0698d130b4e33ac97d880881a72f5467f88df03d6343c512825b01a601f408980c725f6342c2e284f1211e33d494e86d3282533fe0f58d0f144a096c67f8cf50da6225c25c870699ff034c278948e944b031c22a88df99d6169e19d807c83d70cfc03ec1eb00fa2b0a0f5c1eb0b4e344a263c41319d507ae2638cff265607ac404d3d11a15169e26385a7018e104c9b18cea8b4f169c03ec4c7051a33fc0638a2501ae090c92f824100fa049a2d3c4c719fe4cac0f58d0b1586169c9e88d128b4f2b0c263880904b60a3c2d38cea9013034c2638cff03d6342c56184f119ea031c512901f01b203444048ceb0b4e098c07c9393047d169e06984c719fe4cac0f58d0b050e4f7446f896d11ca236c4a8882f09e233d4369926d112e34142df85a726b1202640484c6a03f4cac06984c719fe07ac68584f119ea1b4c0638a250486497c1209397211e13b40f981f50222120c015803d203d4cae687932b15864ea467a84c7051a33fc0638a2501ae077c121824100fb00f403e9480a753131c1468cff01a613bc30e8d0aa65733fc26380d309ea07ac6855329817a0bc267fc5eb098d337e01e80590055202606393628b534e9430744c7898e342c99593bf19fd131ea3e8d1326562f549948ceb04f6031c26380bf08224f7447288810b52343c35e880528a21f1ca2d8cde8b534ca46758bd519fe131c20880cf01aa02fca3e8d13107a4cac13d80d309de33d4078880928e21704682949d27a5131e9948ceb17aa1044a3e8d1326562f549948ceb04f6031c9ee88e511b616a468786bd100a131ca2887b10f8a4ea22d4d32b17aa034c2778cf50b521704a0e45a981a613bc67a932919d62f5413d93dd11ca220446d932b268a159c2618499095234140f4821d0b5205542808534a8fb4ca4675932b17aa031ca3e54a784c604b2a52c41128e14cae2f4932aa8031a9c44b532b97aa4ca4675827b1a26516446f896d11ca220446d8831082a16f42ee8d0b268a159c2de85d11a0a07a43db821d0fd216ac0aa87330a0214da67fccff26562b0c06394011a1e1af440294a390321c0aa00c0d309ea528a9e9c7c528014cae67f8ac301a6178c9e98d0a99ff344c561932b19fe528e9f88d0aa83b341425484c2a657523c67fcbd5265233ac13d945911ca236c4a8843501a6031c2f984f509e217149ac8d0f19ea4cac369941d01ba139c23f8cff294234142e8947ca943236c0f487b704aa150c2d5549f890613a2a4eca250b82514468284bd03fa13a4a4bc48300554ca699493cd818e4bb2044c09501120aa2994cbd515864f349948d12a79b525c68793cd27a3034c27893d0a93717a44025329a92e343c13c80d32652096c14e82951a162d9c278882f0b8a33d4369932b09da24e423f894919fe15ac307549781a613d49e6c7011a15034ea249497051a034ca4d8ceb186a0cbc19e8c7d1a1e03bc94c82d902594ca606384549d930a249e640d3a892525c14680c7144a3b347649197293633ac20983f91a26337c0fb87c707de4c9c99480cd01a6523417880ef025a09cc02c814900554ca61469328a937031ca249497051a1152a4bd449018e525c9768ceb065e0cf463e93851a1d526632e82aaa85b0bc417686a72859525e5ea9449018e4bb48cb841119d5525601f94938cb60ac2a47c5dd1a15522e35e9450a8e3112c10f888111c95186071811aa8932b0c063944919d60cec8cb841108260fe45ea8d1319be07dc993948b016652341789385289233ac5618d0f018e0cec8cb841117aa0fe466f81f70826344c993948b0166523417880bf0bce342c41e946128e20364a4786a9097a13ac67a86c72923038c9c6548fa0c2201aa46c63b2605522e063833b232e10445ea84131a26179c685946120da0c1c8e394710d7e51941215449818e4d8ca2454878cb61b02a24cac3018e521c687845504ae51245ea8ac30192031c8cb906d083a10146898cdf0d7a4c9c422870701661b3c17854898e9e4d3aa43cbd5018e2b0c064833f20da465c20e84051a26337c22a8257264e4a5402090cb042e17a48e15485925225243095483869e) (ReplayFast.packedGroup 6 0x2dcc64c94730c26159c2b58d3914832fb428888170b6d28fe19f84f5276e32341a391728d5f119423185b48cdb07e42f581730a3208f435785b481871ac419f84f50cda34ec9db8cbf01860efc62e40c39a7628fc52084f5173231741d98d2501862f746b84be3a6b617f41399273071a2f5440c832a949b17f49ad8273149a206436c8bd500560bcc0328324949b0ca41959323058e16d4288819a9363162c0ec481381f60caa3b3c4f317ba35d239cc2e325f20b941ef46af897a471a0f6c5eb0ae607b4357833f23391abe416841f1a7e0cfc35887b90fd6265c46786af0766318a357cd3f00fa34a41a3921522f22b0c6c941ed80fa114419f86b1231647540f690cd02ee2e7c1cf89b083db0dbc1b091d722f21c94980411d823a2e8c2c58a4f031605dc0ec83bf18cd062e2f58261031606249fd93ff26bd04766ce882f0bd601f408e8567259649ac1cd8d4303da16fc6cb81f910264ffc40c86af0e72344c6954739850e159c309894d118206041a383830ed215e46c646af949e13c46bc84a919ae225a0f6c7b907360a1c4178a4b149a01f43078c67129a25244a583b310ea2304467896d1a561fac95087e903020d1c1c186af0e7206d40dc83dd0ece00c40ac806f03da4e4208ecd9d050e20bc52785eb00fa04742df8d9703f24ffc40988170fa21f349658d4307362fb46c681830ad62fdc5f18613129a230463383b31a560d1c61ac76907052f8e2788be297ef350c66482ef06620b8c89a4bed8a2216d42b084b1032d204e0fc82870bd64ec42dc85b71af21264280851109e2038c6c681830ad6184c4a689491256242c2a6881309b504766ce85eb259649ac63383b31a8601f46958347023a45e48f3833109e233245f1cd7917bb13ac99188de823b47fc1ac87250a650306060811d273a30323d8c5910c3d0476060811d273a2c3a08ec0c10f6204749ce8d5c97ab12c410085b8948f00840be4a45a77a086a4d7c1870ed24e3a08ec11d0b8616f413c939d1b2626bc9fb833f0fa2080c6ba85b909e6038c363849909b6245498c8865023526be3ea89ae936334a4185939d18c526be2178454914316e4404c263112d047608e939d067e470c98c906d0d6212fc8e3466d8f721edc69d430b87664b2a08ec30b0239152e441821e861713cc9ce8d7506161edc0d28d9286174e7419f882d26321ac43f5899f113a0c2a08ec4f30faa01f421792fb1aea34fc3dc89b102390df644088d685cb2344450411d998a26bc0f38a47148a09e48ce8eb70ba2364c08e821f043a04440ae9005173e025c631411d8d9203843dc8437105a21e444092dd119e24e4426895b13424be44d483dd0b560df4336880925420b942a5811c93634fe46c981e711be13ac17084991a1526be416827902261bd44d1c1e70f72268c10f47b181824e746ce40c5a8560872060c82f018203146088a8309ea0a1c3d88bc701c20ce4a3385730b7a16fc60487d104064fdc2dc8bf7093251b23d8c4f5105e0cfc35885730b7a16fc60487d104064fe461a45738d620cfc27a882f25de4e9c4a7881125850316060827d018a2c4c5788573155e1ec4a2b894f12ea211e19989b08f63171413e84ef15f61ac43d8884690f719442374847955e1b2421d882f0be61fac4d0899712a2256c30785670eb6125c246848308fe120458187690ad62b5453583b5031a025c16883968f631edc0d28b088ae72c4c2e2827d105e1f54358857315f613bca2b894b12da1fac3d887b71612080c2e885b9248212bca434573a7f213ac58484990f6e264ca0187ea818b4b24062415b8ba216e2062c5c504fa030403e8d61018a515c4a592d90192088c0ae8c67288e2e8a062c4f11af203143db8572818b13c46bc85c504fa056c0628cc9108e038421d84f11af2344c0d28d971a5613c46bc85c504fa17cc43d887910ff032410f487b927221342d5817f0302061c2808ba31b1a162c23f855e818b0324062415b8b8a09f441780c9018a332421d80e10662056c423c1e90ae7365c0d2c5d127ed061602080da82b7032413e85f3043e21e443f92d9109a21844a5817f135e183c03681a50ace07745d140c5a7f213ac6cb849903d2264ca18821e818320bc03e80c115e235846988bed09ea171443d40c1905e03046088a8317c61ee406285bd0b7e30240ad8bc717c60ce427a93b682b70a1c27a8be300fa4fe45fb80e30d8e4b2c1cd8bd517ba0d1c0ad824d03c233d4960861306b2159c8b991e31766511c594856b18021444299930123d61bc48f4415b886e17cc1ee88d711a225444b586130eb6159c21b83dd11ae244c12a84dd02fe061c2388563180103163dc86b1274d030641785f300fa09f42e280c116262b8c21b81e70f7221ec2778afb018a2abc36492cb030a2b541a383dd11ae23444a8888112d6183c10e875b02b5061613e85f3076a29ac0ae821d10f24b644ad894b0eb6183c2b3856b1606066499e415b8ed2159c0ae8b0314d6063c99e40c589d6237c24c84a905c22c241ef8d050b5903062e2827d105e17cc03e92c9149a292c6a1843703ce1ee443d84f11af2343c66480e12596344c695834707ba235c4a8888104aa183c0ad821f030a06040c380c1018a15cc49b88469a270ecc6334d0f83ce13ac46f849909520b846cb8d0b87be264c682c8db11ad33d64a689491182)))) (q (q (ReplayFast.packedGroup 6 0x10f4736823b04260ff421f84411cc93a16717843f0882530473694cb1ccb0dc41b28e851cca53363928358a99753246f68e2f298239b4109825d04ca08ec21e94cb17995306a64843f04ba099421e87fd2981532ea64843f04ba0994736841104760fe45e554c98cb64c0a72ec0451cba524c7404e5d9cba51a47428441087e28fc732881d087a1aa4a648e6d10020d9c3f08ced17ae0fec67054c99cba10fc21e8426a98f1c543a34e5da8d2110421f8a3f1cca011440e8443087a0ac431d865b05de3a0472e94c7046e1ffc21454c78d523a1440e843f1cda20041b387e1298b0f4c67054c391e611baa60c23d084d0ff65e68bcb07fa2f5aa5fc78900f952f605982eca9771be456054b98f020f2aa5bc665009e11f2a5ac665264152ce38e813f0a1552c65b18b610b7e2da21e4c43f08820d641ab863d00360ab20e7c1cf079152be38a8744a95b25fc3a2536fa6de153aa55c8230f51073e2208823087a1ea43d381cf078d52a601f949d8cba0ab2167c4410886017416740c38d92030aa08c56d2821525e20789a4a91f10dc3dc895aa91722f446e47298e5a1ca2a3fc7b90fd551f63a7875726391ce62df87b7105e09f4a2b841b0e7102e605c80af0989335e14380e319ae184aa3dc0d7051a0902a3cc29508a151de026803300ea4b9c234546d8b16125aa29c76103060a0c0da88711252514c2a7546784061f442db54618ea61eaa46ac82f11a9516e07580ed00554f869f0844ca8a320bc2df8610a89f0a6c0e3543f850e13c4a3054318ed2061c1c2542b853250861e092caa83b49aca2a5419883a0b8ca2554138b8a087aa08c1830ec21532a01c8c111a55006468896aa7bb1bec4ba8814934710244d152b981664ae29eac27d03d217049ea860e86fb09f41be5393874e4e4a9e8c3a703021d8c1c253cda79a485c3c6924ea79b1e243c892189a6b1ee43db8d34a77b1ac43f64565833215929d6c5bf16554ea63db81eca74f0a0c0dc53978ec21e5a9c9c18126f1053e0a7814b04e54e465d3856917254c96120932503ea0bca9bcc835050615bca27520388820ecc901535f887e07dc139532b83ee0fc2011c0210046007c14680d7010e03b409344af83f212bc2dc53199ae213c4584530d974e16fc5cc52f98516062c9bc52ef8bd64ffc5f1802aa5bb20e435887b70b7e1faa969c2f10dae5002964c0d702514b0e9618d9d162613c46bc52c3a58613d42798d74a5872c3c2778afaa5431b7c07d84eca53b195c2379277a6ce1d0261ac1871869497e00c82b0a3ef08b40a151eb8166479a0f5c1eb08dd47a604a812ca3cf1a74178508f85e202dc059812aa03f108ca3c4eb785124f726abc7bf2841352e2f788049a7f0e7456a437d83ce1efc2e083df06fa087a69dc5e90f8a12a49e993d90b66130413185170d7250642744d3992b651ea698c63b0cb6006425b84c89a4b038c13c84f10237515c93b811a9a27061c3b48255118a0e0a687c17102f200aa685c03b01b52fb62888560949b17cc2b58183272a184a083c1e7086e09e4083821b0206043c44288750365041e43e887910ea213408381b29483013416048138dbe204a518c6a505e51bf610e824d0365047e3db87ea81870ce437f40c18182030c08f8d608cdb06441c8411f95e228c42f58a4d087e07dc08f8a410796062c9fd80bf17da17ac68586b1067e4ffc4168a31050e15cca2e85bf194e355c2fe866d0df9290608f8a4107723122685c4f517d929062f58a4d15e207dc9ff8a409a0b0c941749272823f2bc42f58a4d067e07dc9ff882d023e29065208b7a823f17ac518817703164fec0ec81d5017e159c2c3806d1aba0a1c27a811e948329045f64cf5869e4d6a520c27f105a13d42b985bf1aae4fdc3e885b91482352c24c861301c61b1c66bc4db17ef24444a74a4d8bd62bc45268bed8c3a35725f1c1f302e608f2526c4f50faa10a419f9196948328c42b3856b14823542524c347242916d60c385b4947f05141ab48d58c1e1ce69d287e881874e8406145b58bee10dc3b483470706047646389848187030c5878b1324d64b2c4eb85eb087a2b8c39c86b111aa16fc58481f927fe047455793b709de2bec25493b1098616d440c80d10a32525c273411d8bd607e49ff85fd13ae0474336935b17c609cc0c58a4d079923563588ae3105e235455786c904a70b8c12948d5905e2b8c3dc86b10fd6267c4ba8997119e04740f686ff048e1b1c1ef8afb05c2237a39ccae30f724b2c4eb85eb087a01f43588333155e2a641df83b314d62b541418347023a07b42df8b09158607e42f593ff149a05cc28c823d0b6a12f48f541ed905e504208ec4ef17ba2bea061c11d03da4b2c061926b0e711d9e9ad832a8e734b2c4168d3f0f721ac4631833f1a7e0e6c2f5843d00fa0efc1d98b9f1a520d1c0c087391b262b0c8be88d503f21d9a46acd3f198a0b8c1aa91288ecf17ac9ff833f14921d9c3368a4c8e730cfc69f81f1242a1ce446988d5198a23044ba876728ee0e0a061c4f50b7e0cfc061841f232d030e358833f09ea0a1c41685eb087a030c2fe81f927fe19b43578a3f077e4fec05f80d103165174015827301ee309251fc1f90bd64b0427a833f0d6219b41ae93ff087a01f451f83cd17da30949db8c4297db1abc5f14a3f8d5e0cfc27a8287105a10f41d98a4d147e) (q (ReplayFast.packedGroup 6 0x361c2798aff2aff024c09355719f3e17ec2ff860100e235a46c384f315fe55a6049946c80e33e7c2ff86012ad23f2425f84bb1fa23d847c886552ae213bc27a8af5012601c424855718bfe18046b584f1099e2c047bd809300e34d746f08e7f009a01c2ab4c6050b163eea6c0c5fb0bfe17f43008d7f1b0213bc6b34b7f904a1c2430085ff16fe17ec5c68b8f09de3e7a9e2c289107a1edc2df840f292e4f143f44e11aae2384432c94649c23384470c8e211c5a1e24ab4557d8bfe17f438687131c2655b60a3851caad31944ab4896511e655b423755719c423844ab8557b8dc61b02ab8cdeb0072194423788ed250255a46f580390ca211bc476928111ea2164475927b1c321e44ab854918ade49762b68cfa9c233884328825f2922380c7088deb007211bc47588f511da49ec43792812ad21e04abd957f1c5a14ac70d821702d605941b2836b033a37ec6ff8455079e0f2c92e957caaff55ec3c08e0304be0dc43c58dff08aa05a40ce83cf07960b5cabec2dd06f237bca9f8db4aaf717fc2fe8131027204dc7098dfb0e5e1472708ce111c4155e60a2930eaa671c5409b846f11d623d447888af10de54caabbc46525d155d632d93daaae70de41a55491aada194423788eb11ea23b493d88af10de216494095691c2237aca4895719bfe196c15582dd05ae37e46da8def0cce013470ec6811c3a01caa48c7810f1638b4980870d0e461c947098dfb02720d841a583a702d13846ab6865108de23b494095690bfe14bc71687870c021aa4ab895731b6a5244706935d1bde384433386810df237e2a48c8ed250223d442c88eb11ee1994a929545009e1a0403986c7067e09fca4855718ca211bc476928111ea2164ab88db52ae7122c7068e112a0237e2ab8c5ff0c0253eca3b956f9c1a4d746f7556d807237acab5c65b28c955a632885ff0c0252d4706935d24f237baab3c6c10d36130aab2c82f0fd9558e3e8820307e14f8e41887b727c5558638d87b90699557e14a83c3259555769a58796a75b2c8c9d68b24aab70ee41cb555981a61a02aabc6512a3d501e12b9406aaab015c15f55538c621432aa8c3690699553e285800d08f955363c48570aa970dc410992a8aa931f142d941d185e21904168409f813e20fa0e1c1d1038609caaa3c667009a0afaaa1c0a32a855516332804f08f5550e34684a2aa830e1c169553f8cce2902a9ec893108554ee1c3835a924f249ca9cc86f02d115963be8564aa6b122402f84969deb10fc21e82371de954ce4bf94c3869a254c2048746a983516442688dca8e309eca384e61827e398277ac7fb0855398638e850c9c5353844af4e23835a01d270ec339057d38064738990916b546c990488f869a22d44474dfd8542029402880149be311bc6f4d2e700e9213e42788f49b67530c44a43c98696530c45942f5887e1104a9683590c7a0bd49818e2885eb10fc220835706b218f43228443004a0bd438681312a563bd46f683c91b664c0c7028df11bea0c3c01c836f0882110c21e8c6d1cc231c26d9d3031bd10f2621f844106ae0d6431e86450886009417a870d0792380477a8db3260638126d9d30308b237b41508dfd1be20b743478db31c3a26ac333939e9c0354b4a9995351c02388c21f844106b218f49814e0188b254ac6f68355299237c47008dfd07920b746d98e1d1bea01344d58667061e23ac93d82be9c0310fc21e8e01298210a2700cde906de0d546f88ded088610f47008df5061e111c6385537835611b277acef50cae194ca9ace0529923d8a77ac43f08823bd432a94cd2a6738a4a648fd6aa634eac285552f809a542aa96c43f0882533277ac3451de954ae21f8441147d54a63c58744aa4f028c2cb84a4aa4b1994027868100e613cc23d55238cca1bbc34055018cca5402a90c073251a1a02a8fc7910d05540637c8680a9bb06bc0b44deda9ba54046f6551d8d02546e4b2951991e6119aa8bc33106763292a8ac6650d0153766f694dd0921544e19c8341168d544603a885510d605a2a87c2330309543629781dcaa1700cca84c46f25ce01caa83c03311ea23b442c928100ea0e9c9905505a9862592a81c0170559536621f844108860bbca6c82ecaa030b6416754ff91822212a7ec183272e26a694f81b4913f0ce4061889f135153ee0278074a9f31e2c03e54f78c8a1d62a5cc19d2971073e220843d039d3da602781ab00e93bd621f84411ed2533477a538d867e4e32a7ac6a7017a0bd2a79c92d12bd53c63478956a9df1a5425154ed85ae0abaa31d463118953ae2b78d7ea9d304e4389850aa97b193c1b494bc91fb249447e54e78ad6364aa72c56d0ade2bfaa71cb0314d615ac58754e18bf203a412a54df94b60e9452f54bd8e2a52f2a6ec4410886536e33c806905a95366320801f05a9535e0d88074a9ab199423c54d3815a1a5425254bd8f121d12742c8c510ee06d20a8c43f08820544397835e9d0335841d38d18914f229c4c24e6d887e110ca5e4355887e110c1aa4e61874a0e8c72ec16926c21d12717c233084d37b672e8e2f1d0237b473683031cc137b672e8e2f1d0a37b440e843f087a4c0c213865d04721ffa6f6ce611c5e3a041828deca9a333a419a8c7aa99f02445b254cb8afa075a742c43f087a10a2732c5eb047938be21f843d1d0a10a474294c91bda38bc21f825d04ca) (ReplayFast.packedGroup 6 0x15a459489e508ce07a413e88f112fe15d43a2841b126e3eac29b85430a82055410e8879127221344ad84d70b5924de2ff85fd25d2149c78183691ca515d62ff85fd0a061c547d592e91e050af60288fd51042159c3d381610faa17ec62940519ec20d4c2b381610b7a01c46d885fb0bfe17c42fe86010e6614c42928e531f5600e409c853f0a8615047bd935d1cfe27a447488eb11ea23c493d886f126e05a420d805117062e542ba87b7105649544ce89971316256c3ca86cb0cd60e8415e405186a617fc2fe860100a23e4425c84bb2a6a3f447108641096e02f4595c2ff1d45014613e8161105e18042ff935d1cfe0a8409c8f61007211641a985bd1b6217c424c8b2b1c42028c103883f00a221344cb84c50d521fb2595c6010bfe4d7473f82a11ec211641a98071104a17f425f8f9f0e0654d47e8865f0caa1a344ab8503170213bc5cb49e98072279e0b2892790d623c4474488b8a5a147c2958e531ec23eac7ea8039255604e4ac4480d8bf618045c64161aae2394c4938fd106a616f40388db10bf617c42fe86010bd217ac5cd89e713d22e245d08b2b03d209f40b085250a563d847d58fbb00724bac09c853f0a8623ac073884d111625244888b5909ba20343084b598bf62e843008b89104a13bc3818ba481cf0394073883e82c317ec1a985e9174217ac595827d0bfa2e6cab88e53124e3f4403888211faa194c9c887810f4e147c5ac8f611f560584975850324ed4e462fd8ba106a616f403885ff174e4e443b088351f76183c5ac894d06de262c3cd557186a617ec2ff88210bd214b42988ba11f761e9c9c84b8d970615a45c34b598a3e3d847d580390cae04e43898b58964717ec2fe8b9500e220847dd87a71645249e1a985e906a63e7c25f82710bf6097c3008b89174213c40958a6c86a7249c7e485fb0bfa0d4c5c68b92a96355aca64823ca7bb19749814c03a4be0bca5bec7df2ad63f42493cb7d124e394cab58fd11f9217ec2fe8353172608cc6018e2096fb3f241a985fb0bfa2e4c12f82671e860904a648fd106063b7a493cfc906a605547ea892706d23c0c9b08538924f17ec2fe94b086a70d4c7e4881b04e2097c1338b7d1ca6249c3ff940d29920b74710823d1dbe04946f08215021e294a493c9270ff24eb632e930309954d862ff85fd2aed4c5e0128021028a4b3c78186411cc212dc2cb8f909b0b0f842134d6b87320f2a5bec81b2ad62d9ea3487fe93b718f4a3249279f9201c440d85fb04be099c2fe8803100a249c4ed8241097a3e442948fab0ea614bc2cb8fbb172a2c8e2b48b9893b7249c40d880306a601c413685ff04be2084300852f1f761d4c2948fab1ec214fc7bd935d13b605141cc84550795276e30085ff26ba39fc0be803d28ee3782493c81b1006249c4028f431f9217fc12f82670bfa1804729823f042e0d9459189db1e064ba47d586b90b2e41847c88b61803212da5acc1690f0b4d843a3435386a6206c5be88030ffe20843d48fd51e4a3f246d885fb16c22d9c3c28b63106a2d625b0c36f2ae2394a5acc6a90be217f43008b6116ba170458e84230d7a2d645b287bf0d8e13bc9ee4b7d90420d4c3d48fd51f9217ec2fe8c53261a2df42df873d16c12df6792825f16d20eac9658b7c98a72e845b1873d173d0d4e1a9892697274eb45c98b950b8a2e6a5c9c5c10b862e82493cfc900e2206c2fd825f04ce17f45b18b610b7e17045b48b1d27b21d4c5b385691f7614bc6b543539f92249c1a98b8d8cba51a46c243539e4a17ec12f88210bfa4eb432e93031c420854729852f261e01143d6802500520084983835317174b2c5b549279f92249c792825f0cba4c0c71094691ca608543a98b2907564b2c58f4b21aaf23c0a493c81b04be099c4938241299220124d8c53f1ef5249e21284231e4a09b441087530eae1d3c5ab8d85072a05cc1ae40718bf617fc12f85fd00e23c944938b8b171a26c47e485c10b7e2c845c98c530ea62e445af83ab16ea10942284d8584be099c6b5d3030479314e40d85ff10421ea44018b91084a2d7c1d58b74936301c47928f61136214b428f852b1ca63eac7ea8139175b195c1b7846c93633d842f485ff124e01c479288211f761eb45c8878d1faa14c42928e531f5604e447488eb1242142c3869306924f01c4792826d04be26c47b08bad02ee394c0ec80390a3e14ac7d58fd50e2604e41b789270a152eb64d880711e4a09b42ff825f10422eb4710957f0b163eec0ec87ad0a624c5c3c68fd498070c1476f4bad9362209425f8d6a936301c45d6826d04be26c25d6cfc904da17fc12f85fd02ee361460195711faa14bc0ee8bad0b82025c6294bad812e2eb2ab8c81b0e6655c2601d58b0bfe17f46014d8582ee3f24792881b0bf617fc2fe8d7f17fa33ec2e18d8b1b0a14bcab8d56b0ffd36162fd85ff04be20843d68d8907564b2c6a64d6b8e063e7cab885ff0c025604ac18d6b2afe13c45804c039b0a1704601558b8bfe17f42df85c517f5562697e8164ab0b24cc4764071ab0a01c2ac3d1e7061e3a8aac2c8250e1155fe138825f2afd2dfe3df9401149101c65bf85fb0bfe3b7c0388d87067a31541df8d4c80e32dfcac28f9f0c0217fc6b5827104be13c4038812b160156165bf8f9f00e2560e13885ff04be180427784f52afe2bd2ac0c2710bf617fc12f86011ad2))) (q (ReplayFast.packedGroup 6 0x1d1a483c5fb0bfe17c42fe86011afe35b40c3941101ce2036495888482c3001c2fd85ff104217f47dd87a702c2539c6c141618bf617fc2fe8160877b3f542ff85fd08ca4ba4781871511e225fc32b80070bf6147c49b8fbb0e8a05862b694ea80273f5432b846f11e225fc4758921000e1c4c283850d0272394c0098fc9077a05843a0856d10190ef67ea800710420e6c3d483bd0ad620362968fba877b17ec2fe8d930a5a1e347dd41619f92394c7ea80070bf620842fe80711a0214b439e87a71b2501c60c182830ad620bc028d37f0c1d004e0038fd50cae11bc478897f0e2623ac49085070a1a04e40098fd10cae11bc47589210e26143409c956b1ca5004e2de8657103617ec2fe86a90fbe1ffc6ca87470e820a0c2b583ad106a004681c806d28a5001e0b08f91077a1a347b080071f92004c7d5859702e201447ea87130a1a004400284a512064baa028c0131f56001c7e481611f22165c7b083bd02e2398478180711ca6014493041718d1a248c492890711e2129400192ea80a301c4729938700a209b412f88210772556c16c950c80e33d840038fc900263eac0b08f910b2e0ef4346803902724bac475928b1242549c2868e210e2601c2009c0071f920ef47b085ff0bfa11949748f030026394c01c813725d623d4437816502d208541b48e2100e34f747ea40138bfe17f4028817113b5001e0038fab0a4e2034729400782c23e4400380132a7223ac1de8f610caa1a3422e8071171a394c29685311faa1c4c4ab865f13612e360b08f91000e02b475180a31c42026c00880032a7223d4437816502d208145c6852b1faa0da41b88f031e860f8498192778c760bca5c6c15502c23e440568ea301463884028826d04be075c01d80932529001ea9c88eb25160ef40b08f910d1a12940038e53101a2e347d5480d9ec200e4a9c88f510de17fc2fe846525d21494781880d1fa92e3693b8f9e800f05847c883bd0d1a3d84a9c88eb2516129432a845d00a201c40bc85270a5a3eac7dd85050a0614fc5c68f7b000e00cc4ab8de10cbe55c602f92ceaa730ef47b093558caa119a93bc3bd1ec2195403885050a0649dc6f09355272323ac2335355877a3d8432a81611f221a3422e85ff0c024a2c25184cf1ef64d7402f8e7f259e0a8432f8956a4ef0ef47b0865502c23e44346845d0bfe1804019899911d64a2c25184cf1ef64d7473f82a1009a20fa604c2331e852e6e42488f0877b0ef4710888ba9923f42406c13706d205a21e1c65708d90ef67e8888b1ec200dc1e18fc90bfe17f41de8fab08ca4ba42948f031ca604dc40643bd80a20f0c05f826727f63d8401b81611f223f24038826d0bfe20843008597181214bc7dd853f1ef64d7423488eb1242398478192610e4a0e5c1de9301173608647a14c098a0201442c5853487873d842988e53006a1fdc32c805100e209b412f85250a563eac7dd81d903ae04e429f8f7b00be11a496788f50c8621bc3ac81650786081410984311e852e5609c85758aea05a2445cfd1172a3f244458fd502c23e44051805100e217ec41085fd0c0205e4293852d1ec23eac7dd87a7006e195c23788eb171a141460492771b26125c04993191f3d49de2fd85fd0e7a15a42f48d94981317ec2fe807d0ad234025c6c6010bfe01c429f8f7b26ba39fc15081611f221174028883f008e01349678de10c72025c156488b9faa17fc2fe8e53006a222c23292e9126e3c0c7b08137171a4aaa445cfd51ca600d40288f610a6e4aac44588f5040a084c4378f430bd2302499d8431077e5032604c0510a3e074c7d58f2502720dbc0b44b95972a00dc7b04b959faa17fc2fe8b9518123eac629c14713b7276c28e4c098b7a0144280858b0a652e96321835a973717ec2fe8c050ad230225cace531ec208544ca92ab1e0623d49b0886f1f562e2609c816482c317fc2fe860102c23eac5c48e53028e148c28e86430c8a12dc00f92cf09192e265b68e210bfe17f423181611f564ba4781860117123f4434d84b9096e3d847e48025132a14743918fd4971b54e447a4b8996b23a8c5b68b8185fe38825b6c5fd0c0202d4a4684b682c301c430085fd02c2388405a84b70c8226c42c58050936317fc3008fbb2a6a26c2595c01f24fd05860b08e532ad63f445958b598bfa1804591c0bd0d4e12da4f4c72506b9279e0898ede82c304e401a81611fa212e47b08fc9101b08544f3457590d60d4e478846882c3058401a813908be059443588f108d63d820b0c15500a201c413685ff04be180410a8fc902c23f542958fbb03ae14fc7bd9535012e02349aa41618a021ccc0aa80510b1614da028c0710bf60d4c2de81610faa01447dd852d0a3e14ac4458e531ec23eac7ea813900721c4c95588eb11ea2484437850d02d21edc1b783691e4a15d47c88993097212ec49e894112723f4471088c111ce25243ed820f186a525c3078b6d16ee0edc62945759f3e0d4c0288fbb0a5a394c2958fd50a3e3eac09c8f6100724aac47a886f02d20dbc79281610e7a23ac2f58601057a3dec2678589170d0af613885ff04be18049ae8e7f057a38849818043260a18e416e92cf025a150600f80da857b0a8424c8f6108b202fc05184c5107e503402682dd1bc101461a985eb0ace05842de80711b6217c44108f6100a23f5459187a70cae1edc40682bd105e) (q (ReplayFast.packedGroup 6 0x2ae30085ff1ef64d7473f82a111e225144758921251623d4003805503063d8400880131f7614bc72980390a563f242908fab027211646d885f10a1a18c438c87170a9e24bc49682bd1f22127c25280e709a202ac4af88890c1209dc2e442bd8c0217fc9ae8e7f0542001c02a81831ec200440098fbb0a5e394c01c85211f5604e422c8db10be22d64751848b1bfa37840d3804d111202a400a42b580aa00440098fbb0a563f242908fab1ec211642cb85031f222d6425e8ea31fa21a3c32a895680ab3d8400880131f7614bc72980390a563f242908fab0272116439980071b6220942ff85f10bfa180415a8f9116b212f405a8ea31fa212dc7cf870325d6190431d86451b0223ac47a859b0b3223dc490850b0c561c5c38e8f0300aa3dec9ae92cf1cfe008402f85891bfa37840d581a7033e22244c8875906ba1e6480f807d02ba300202ac5fb0bfe17c423e847900aa014c2698589057a36246c386f30f26262c4ae42bd8506222406242b59ec200440098fbb0a5e394c01c852b1f9214847d581390b2e142409dc92506a5004e15a8fc90bd60ad47e485e90022001c15a8fc90a62394c7b082bd11d612fc7e886550a4a3eac2b38459104a17ec2ff85fd0c0212ec7c88f9f0e061a34009856b0a7e26c47bd865f26ba39fc15089570a0630140ae8d00802717ec7b082bd11d6248400885311ca614947d581390072001c6d885ff0a1204ec161801317fa057467d42c38bfe18045f8815d19dd004e09c89210a1618d428485ff0be2004c2778d8e857b3d84008853111d2394a15ac011000e06742fe8601057a23ac49082b505860ef429480411f5614fc7bd931702f90ef61618007056a15ac2b68e530022001c2fd85fd077a057403e87531a02170c68643bd802217ec606875526050b0e00382b50ad60af44788945002208142e485cd0586394c0d68de100764182161c0110a5208cc7d58f430b2e1f947c884bd1fa10ad615e88eb056a51a400842bd9ec2119c32a888a856b17f42de85670a6a17fc00887230a3a0094729846525d23c0c09b82a51ec200e422c882504e209b42fd88210c023e7c3028d691afe12349ae95351cfe0e643208d1f096e3e4424d883f056a0cac65a41a396b23e42062c4d30c122612053c0570cde11ea009c7b7105e15ac141892108be04e40d1850b01ce1c5c4448955130a1344a2840119ec2004405380131e49029e7ea80110072394c0538fbb0a463eac38980371c42001432b80070a5a3f2423388eb11e224844bf850d0b2e3e4425e8fd10fbe1d1c1d68740814f004401c8e53006e38847ea88210ace1e9c0098f250f1a01f41b68c0911b1004e0198de1006e388416e930480233f5432b800708de23d447888ad12fe004c1de85010e2600440aa8139018a1d043a2836f02ba3c9429c82bd014e159c29b42bd904a09c4418882d0fb63f44a64865b281a388415882dd05ae00646f08e7f1dbe0cac08795870685029e23788eb1242142c47a85bd1e4a1edc2f5813b05863e440538e21260a0af416e8490814f3eec003818310b636c42fd85f1014e1624606413b8b46135a053c2830c1e25344a48875127221340dc85ad014e040406540c5800e3f541de87130cae11bc4758921002204e4285818302aa140400984591b6215b429c80c50e7a05741618f910b4616f42fd85f10c0217a42f58c0f17f227c414188350c1e039c9ca40c58b7a001c389865708de23ac49081390a1615b47dd8761030623c44bf88f510de4a2c22c8db10be24aa43a3827703d21edc41580c50f3606ac6f0848b1f3e3dec09d84d79f220b0e5ac84b909763a8c5c08fd0827717ec30084cf02764994678413b814e014c2518633002903160f4898f130e236c12a895b1326029c26b8691094500467ea83bd0e26195c23788f112fe001c2fd85ff1ca60314008874716fa3f2429694911f7500460628e531faa0ef438985010026195c23788f1128a23ac490927b11ee1164003819d1b62206c2fd85ff0be217f430083ad0e7a182c7e485970b363e445ac8ea30022173410282770a66159c09d850b1b1604c43ff86b916c205f209dc2a303061d8428281b510e224a4426854f014a014c41f4011800e0a0c41a856f002217fc003856f106a0a0c6d885f10c02142c006813b036a21c443b884d131e1e6c3af876308fa3dec9ae8e7f06260b0a305cfd50e7a001c2fd85ff0a5a3eec2b6856f0bd2362a062ce531faa0ef438980130cae11bc478897f11ea216c475892108b2001c6d885fb0be2208430087410e8a2df47e4860b1fa21f847a182370a5a3eec3d38923026205142858f03030615ac1528d75181a039c13b81e90189248e003819d261d2366003819d06c62c82305ce531f921edc00388250bf6208435488d91f3e09dc0f4841b0a5a08747dd87a7110226843f5882d0c161c246ce48d9897e12e47108f9f1f22028c4f380ca877b004c7ea865708de23c44bf88eb115e23d40038db10bfe17c42fe8fab08ca4ba4781816118a6394a0b0c71510de195c22c836912a604dc3a3874504ee07a4ab0834d0696170c2d58409030224f44a088c111b222249e88dfd2895004e7ea865708de23c44bf88f510de23ac4578459000e36c42ff85fd00263eac23292e91e060a9438a83bd1f9205842918e5306d2254c09b874504ee082c1a589070b8a) (ReplayFast.packedGroup 6 0x8cc218495986b60fca1dec941027600441de46ada77211221dec8250e0a011400385fb04be20842fe860120c20ef43d492cb0d5a25646fc8eed1d661e2c6d08d9b1b4635946be85c109de30540bb80d7174e0ea4a24495984be4b2c4ac86f11fb23cac3c5833d1ac92566356825f2596209413885fb0bfa36646d18d630eca182419785231996264c5ac83288d5b3f2c76b8fcd1e461bc43c58da2877b0114830882504e24a44a3282a90656192c31d863d05ba0ef43568fcb1dae39f47ae8ddd0de2013466583312a151ab61388825065617ec2fe86ad1fb23bb4378895913621d92356c271104a0cac2fd85fd13b61ab44ac87650de21be47d047658eca304a356cee51d7e398c767845908ce0a84333871311d623b44ab92810d5a1a024edc271104a0cac4d88df91dca08cc0688eb905e20bf474549b18bfa18044ac899316b212dc05a8e2705f637ca4c9c25f0992264c11980d70de2115458a833b1ac5264e7c985971f5d25666cc833319812506728813b1cae250472d87df10361ffc0088deb12b2264c2e089b101ae395c003882504e2097c71c87050de22c5419d83311ac6332c63492cb05ae0caa4d8ce57000e209471c87050de2304a4c9ce57000e20942fe8e390e0a1bc46cc49599cae001c41285fb1c721c143788d9e8fbb1f74609494180224f746f5493d9c22382233fc9590cfd04ee008813a8e331c24360413b82765324704413ba9923842008c01116b21c64ab5813a920706c4a3b47198e32240c008493781a64c82491ce9b26ba397a481cb5905fe0c147454719800e1c643c9c6511ecd1c6638c80371ecd1c6600387191cae51a47ec8f6711da4a0405f87931f82236629684ca911717fc30086670cca1c5a3eecd990ecb17046cf475f8b16123238cc46f1ecd18d60a2817c802318d4008956b006e3d9c01b83051d7d00460088635000e1c643af87650c9e3d9c23788ed25021e4c2968fc08f2717fc3008789264252d433387168ecb55ac31a475f802218d438c956b0a623f6238cc63500221c6429883051dd91c66003864d002218d4293852d060a3afc7698ecf08de1e2438988f111da25fc94087410d621a1a38bcf7f26ba3a0a348c69d05e519a6144883d089a4afc9ac46359c8600dc003865108de23b494086331c921a0437c8e388c6717fc30086670cca38c4305d35d1c891826304878b0f123c7a304cfc50f223cb2302c5ff0c02199c3328e7526ba3dc22d6c90308dd166631886292a9d14162828475107d151e43889290a9d14262ff86010cce1994281ce7126ba3d2a26bd35d0925134e01e82dd055113462ff86011cf64d747bb447988e2123223bc5ff0c023a1c9ae8f82877b17fc2fe956c86a717fc30086670cca0b0e73e935d1ef1068e34e86c0827738cc17c8e388157165c7304055828a0d72009c7812641004605f84c2800f004400394691ca5001e16180ab1ec2004c71080370022001c2fd85ff04be099c2fe815506a63f2411e8bfb180a15ac7dd85211f5604e409d846f11d623d4945892110b6143402a86311d46549c0d1413b802202ac2ff82c30bfa004c12f815504ce0d4c11e8bfb000e17ec602856b1f7614847d581391ec2388401b8623027614321a9c2c30022001c29583bd1f76192c0d781ad06a50ef60558f610026388401b8011000e17ec2fe85250a563eac7dd813908de23ac49085090ad617ac60243539e4a0af46f042c381563d840098e21006e0044003819d040a0b0c7298529261e3eac0a28f0308d24eac73042c38156004c7108011000e17ec2ff85fd042a05747e4852b1f7633e42b58d00857b0b749ed40ab802202ac7e4852b1f76001c2988e53035a378415ac65d002902ae05580110bfe17f42cb8fab0e461474062c01b20c102ae0098e21002217fc2fe86011f222d6475180c51f561c8c28e8025096e1a6c05540c5802638847c88b591d4603147e484b9015503160098e2116b23a8c7b0803708d223ac47a885b00aa394cab580ab85fe3f4202ac0131c4202841518f61006e11640088007042a04e4065883f05fe01bc7e88de10cb2005601f82b080273e7c7b0801100263eec2978e53007214ac7e4846911d6248494585211f5604e405580151f22165c267850d0c62127a00acf610022004c7dd852f1ca600e42958fc908d202ac476891911d6248447a800700aa060c2908fab027211646d885f116b23a8c15180c5056a18ac23b84730a1a00542cd80a511120a0c13f84f8856b03147b085fd097a3f4432a8b591d461a3c15188250e0600440098fbb0a423eac02a852f1ca600e42958fc908d202ac2a388f1128a23ac0038183027211643998db10bf617c430082b512ae1c6415e82c30b9235b413b820b01ce2222161c5f10bfa1804304895b130e1e4c16184ef0b1235c2161c5891b2d0af62fe860109a60d4a062cf610bfa12f47e8865516b23a8c34782a3104a1c0c00880131f7614847d580550a5e394c01c852b1f9211a4055854711da2464478894511d6248409c84591b6217c430082bd056a255c38c82c30c1203144c283538dce35ba161c5fb0be217f42e38d910fba1b9c4c242bd8a8e18ac33484730a1a16644c286090de613da055c8f511d6001c02a81830022004c7dd852b1f9214847d585ff0c023dec9ae8e7f054202ac2cb82b51f221d9415e892f0a9d))))) (q (q (q (ReplayFast.packedGroup 6 0x4d840ac85670276055429b81590ace01b412f826d027605540eb86670cca4d840d48139035a197c392835327ba0fd4018815504be099c4f3823b04262c640b282d710d239cc4298a4a86a7199c332813b0cbe0d4c284c82504e239cc799838706b60d6401083e106520b521a9c159035a00c4316865f1496216447a89da82b304ec33286670c6611dc284803301ca28dc33186210c5617c41b4846f11d623d4490886f10b2248c9b081a902b204e428581650a1a07a439141598cce1994319847701ca0da4491936103521424019862108de23ac490862b02b214340d386650cce1424319847701ca05643178a37033e17c4331862b0066188423788eb12420da449193610352142c2a7892f111224ac47692810cc2166c2d185a506a618144ae84b90f0e222c3768686924717fc3008b608c5f00cc310846f11d618b43178049107e037ca8546338cca199c2688509006628dc33186210c5618b431785ff0be2180429786330a5614842378353035223ac09c89210a1614342cb859b0c0a2d644cd81a7033e153c4978889009220fc05289229337199c33284d10a4206a429583530c5614bc31981390a1200cc310846f11d62484286859b0a1623d442c886f146e198c2f881650e4701e403a827900960124406854e8d8b03941b7813a81cb039428441a18272142c0b4850d0e8a1d1c0c187870f6e1b12072c13b00721994333872309a206841cd8a370cc61884315862d0c5e197c2ff85f10c02266c23b846f11d623d4490886f17f64d74967848b008e28f45fc8e6726c206a409c850d0a1611b40b5883f03d2060c2a781a7170203944064bfb827600e431081a10cca199c391899b08ee11bc47588af0736198c315865f1ce62df44d88a3d17f23be4392835b00420b5c1694bf9807211bc4758921115e134409b846d0696067c1c288c50a4224b40d4854f0a152df61bc83871df204dc1a5499b827600e433286670e4613440d086630cc21884315865f26d21e1c5be8e73259e122c4cd8047147a542c08b8e6296fb00e423788f112fe1d1c9b4839b146e17fc2f8860126ba0b5c5be895d11822fc477c8381070e30a25f8c03908de23ac457813706964f442364b7d85ae17f43db8c2e946f17fc3008dab26ba369a391c6650cce1c8c23b8567146d2d9e73982db00ba5502391c1a10cca199c310862b0cbe17fc2fe8b670352119497485290e4618cc284851d007204c4010846f08da4b3c47581ad1ce6374477c88af2ae626c25b3c6650cce1884315850916ce14c43198139007211b423781ad11d628f4490850b0ad62df25c6cf3326ba39ba5bec1a10bf60b746184b678a02159c1578534964323bc4b486b4834304ec333866513e20684268879110421eb413685ff04be17f43008155035e07644f28b21027204dc0d492e916c33be49ae8e6696430684332866709a227c40d7862116410686333866513e22d9c9b081a1147a04ec0d4813916c106a62ff86011cf24d747ba41a18cce19944f886210c560abc3198b7d034211dc3c593690a1106865b38665055e18cc33389f10a124d84332848b1eea2df409c8dab0ace198c310862b0c5a18bc2f8846f08da23ac47a81a903422484437850d0a1605ac2a781e9125e22240738b818bf61804678852b0b820d4a5bec0390a112d9e333866513e20abc3198b671ce609b441083950cbe2df416c933296fb0abc31986650cce27c45b38ef9026e28f45b0c62116c12d9e33386210bfe18049ae848b1cce36e409b8b6183562c86236850894974b3c0238074947b17fc3008dd126ba36e2157c155055d28de39986650cce20843d394bf09a127c62ff86011e2a4d7473449e78bfe1804ab741cb839651b24edc9ab0a1126c616d9332928349ec42847198faa1c62480c0b305e11e4e42c89008e0717ec2ff867f8cfe49745b1467f8ad215bc5af460b870e0d622ccc5fd0c0202d425b413b8b32010c83082af1cb60abc33f80070c9e18cc2cc813b104a12ec25f8e471c86395c3818e4908ba1a3437787930bfe18041508a371c62133c3054793aa32223233fc5ff0bfa1c4c38a8e4b2aee38ea157c599027612fc003813b0b321e4c157867f0a6225044d88f2b1fb21e2c45a4941800e166409d8793055e19fc4a089b18bfe180432f852d2a6a12324a0c94113271bc43778ecc9283119c47692810cfa14b4304467f904a1c0c25d80070f26149c4108f670a123c4c7aa8f4f1ea21bbc22f868d0a621ea47b6878b0e26292c33f47938c9a1e4a157c13b0a5a25042ff8601092e54d416e8639055d2506296848c8b3304ec0088007104237ac49e8e270c9a250470685311c5a55f429687a71c321e242cc86f11bf1250649e8e27000e17fc300935d1bde19342938e1308be14c47048e2d2afa4e4433382a10c9a255c1de868d1be62d6470745998cca149c709845f0bfe14b470c853f0cfa28f44b088f7124216644ab43bd85461934a78413b903604ec4a08b67128204ec00883bd1362279c4f8804504be41844ed8455132527c6412881b04e2099c1199303260a4a441958431085e18ec31e944707664c3c9338025282926c64d889e79c36389c3ef94691c5926c6022825f20c2279c12f89b093cf11444c989db9fb23f343f28f46936308cc9658430932726c43ef87e31c4e264c7a249b19c363f2c3f08f3f1327) (ReplayFast.packedGroup 6 0x1a0c340883306a6375c02794fb08fa50449cb86c59252261a33ec011006a004c328846f11ea216400780351ed20d4c6eb462d8c5a004c328800f027600e423788f510b2010c31783532992378c7b48f2a8c5f197416b82ac8c5b04ec01c865108de23b494080e513261a020b0c83527a9003e09d800f1d06004c738820b0ca211bc475867d1cfa058473c862d1cf614ac74387130e2e39d447a886f251622bc4128271097e37bc73b954b0146133c73784a30d121a5472f862f06560bba317c62f07a20f84aa88e66801f058473c80131ce2082c328846f11d618b473d867d1cfa14ac74387130e2e39d447b845b01ca1a344ab800f0d8a260a391c3e1085d1c5e009845b01ca2d6425c8e5f077a3a0a33ec16102aa16f429c80131ce2082c328846f11d6248494581611cf218bc33e8e750b2e1434318849f0d8b133c73b467d82c239e4738820b0ca211bc475928b12421b14477896911da4a0407284bd0b3239dc74186890c76191437786b50cfa1f543c087588d8b16f431785fd0c0237bc36286590dd239d434d925f096d1ba62cb95532a4d1b166f78e8309922d6417f8e5e82c339c43168e7b0026116c328820b08de23c44bf88f510de23ac45785ff0bfa11949748e67054a14043178da70be2147c2908e7d1d0e0da438a81608c5f17fc2fe8139026e39e4abb8e668c5b004c302c56708f111de10280da8423009400d80da841700e409d41a19e4637740acc0311ed1004e00986510a05004e0ac8a3d027600c42ff86010a0611644d588f510de222c9ae80130352068432e85210a4a134473e81ad16c1068600981a90c0217fc445935d0a0611640ac8a3d135623c44bf88f511d604ec01884770416084473e40138a0611640ac8a3d135623c44bf813b0c5a0684491801308ee52f448340139116140c22c8159147a26ac47a885910de04ec31680310c0a14ac26881ad02ca004c3218a4a8c0b1974281845902b228f44d588eb01ca068449182a50e3a255c34485010c0217fc445935d11ea216c4378921115e04ec316803102aa17f429a8e7d0ace2d8405581ab033e39d431784b70b32057404d89e71cee135e08880ca834318042ff888b26ba140c22c8159147a26ac476928111e2251447a886f027618b401881a10cba1c940098165035a134429587231cfa1d643ea85cb0b2e39d45ac8e5f09ae4c0c3fc89e705fe1c5a26bcb591036099c2fe8601100a0fc434d835d004a12da009c159147a04ec2818459135623d443786010bfe222c9ae84d70cba23b4940803101ca05745b08e7d0026181410989e7097e1c5c4b186c4802703943fd8013260d135e32e862d006211b40b581ad09a214ac4ed8e7c8343140430085ff11164d74230850308b2056451e89ab11da2464478897f11ea21bc4758921027618b40188155146e17c423b820b0a7214dc26b85670a1614344d881a7033e266c9b492a90f0e1e0c0f481a10a9e24bc4948e771112252437481090c1e13fa4cdc159147a04ec4d8888b0c0217fc9ae850308b226ac47a885b006205745b3899b0e2d2d9ea6484b913ce39d436280a3021e032a4d8c88b0a0611640ac8a3d135623d442c886f027618b4018846d02ca0dbc1b8820513e218144cd87170cb650343fe843105620ecc00d8ba51495266e30085ff11164d74281845902b228f44d588ed250203944b18e629117140c22c8159147a26ac476928111e225fc47a88eb027618b4018815501ca39cc4cd847704163de410881a90a6e159c4838923136211b41b789f105ae222a4d8ce7308b2056451e89ab11da4a0409d80e5033a06ac4f882d7070e004c1e6490788b226ac4758921115e0da4a9b846d033e18ba108c13b0bfe17f423292e90a3e248ca5e84d0841711dc43788af0a0611643168155146e17fc2f885fd0b7a14e4232850125d2135c49182a506d205864a9936908da1d1c1a5820b042205842e28906933739cc281845902b228f44d588ed250223d443788eb027600c4072865d133606a44d8852b0e463de45b081ab13e20b5c156801916ce06741e6838712452d9e49085fd0c020a9438e80ab12ae3dc434484b696c318b40b289db842a4c0c4f349b182b2124a4cdc5210925222ea06871712c63b0a391c0e500251c5e2ff86010e2d1b162ff86011d864d7473146338846200a281c5ff0c02140a317c71d0696142ca18876926dd18b609c81370c5a06a439789228c0b17fc3008b8c82b318140ac462d8bfe17f409881390a3a06a2302c5ff0c024d7473b86050df2398a302c6010bfe4d74738813b0ca200e423788ed2502039434044d78bfe17f4389871503524ba449141599ce6056431c82d927b5056641095711ce6056449184d713e204ec1a984770f5216961b794f88a1304e4a6e4159aae239cc02e826d10420d140ac839505b20b4a0acd5711ce626c409d835308ee0da4739835308ee193c739871516fa22cc47993771e95039632f86670cca056451e957101ca04ea26bd57116cd0396333866502b228f4072865f1ce60b649ed83530c7a11dc1b7837106d227c4284892286a70b64a54415981ca1994333865f06a6248c0ac8e73259e005c09d836920c211da0acc1590c0217fc9ae8567281d0d4e0ac856700da1994333865f0bfe18041a989f10d8a11dc39284d704da20847398397259e168e010835a86a7)) (q (ReplayFast.packedGroup 6 0x1549158301260a42a237dc94f032b25d437d40558cba015473488191002207c3d482fb06060c1437884530c96399c1538f7b032a0cec1978edf1efe3e4616f8f9107560ea4589809117453e4603e8ac1075e533a7bfc2d9063e3dfa76fccc919963b7c63d4f7f9ffa45648a7878b0d0e25944798cf8832b18fc31d8d6119d23c941d683a1212a45645bc8d19016626c4a1b819529053dee17d8303060a1bc431d864b23e241ec89f80b305e20c3418f8f3f220d3c966b18d610e7a33a2733c81f0f520bec18186f108a63c946238c67074a0ebc3c58c3b167645640c68e67072d3c9617d8303060a1bc431d864b23e241ec89f80b31cce0bc4883830d1e7d3b7e39e83ab23f9015632e8e69103e1ea440c880108a6015417b8edf1d460cf419f83331e4a3ddc18f82df1ef6106404a8af29ef7025455b4f7798e210646544f25a29645a41b694f89dbf015440c880108a63c9440c880108a60cf476f4055903e1ea4229863f0c7a206491791fb0f163ddc153807d06c60dbc8f290df028a01541ad8195005607fc1f882e91ef235841978cc89ef30cf41998ca69eef319c19e8c489eeb03bc7b8c28d02593c0e0198ef9809a551c4a080729dbf312c20c8c2a9d3700e438a938a9cd339a47818e9b0c76192c32e82d705ba0a9c182830305f63be47b886671eea406c8a789630166258476f82f09eeb1be431d864b1cee3cfc7fe830d12013dc637c863f0c76192c31c881f221e446c7fb90ef022e33e401980b3136223ac47a88ed05e223dc42c88ad25020c3436f952500e601e41a186872222011c0ce84450f021e24244802b079644542ac834f07313da62c484969d371be474d4f3f8cce3d8274dc39b0c96206432e82dd10023a8c74d4f039cd23cfc7814f618d0225844b2927b11e63d0e944846e9e7f0c0c1828f3f060a192c98292ff1df13cfe733930520b53c0e37c88190cba20047518f029e4b31a42098c469e471c5409b834c9e0739e432e86f90c9618e490f922f21be4aac47692812a021a0434392210cce1e2488c922900d215e416886df26b93be6845904b1cee3f9276fc30d24f6551a751cea30832104c20e8bd326c633a2751cd11082e102c60993631ac53a6e90f92931cee408a741c0371cff55642374e778cce39da73ec6670d01399e31d86391ccd39e602282a89ce70a340924e6f826e18b22d1c3870b465502734c63b1cde39cc1818e571cd239e418f89009cf7261c3cb4e798c96448433382dd2466409c73bc0331ceb33e470ec04d11d623d4476927b10b24a0470e4e738c96489416b82dd2436444c80e86671ce3266406989629cdf4c14734ce6906060c048514e69a11a0c149124e67863e0b4400f82f09cc702ec1784e5f863e0bba1afc63d0c720e1caa0802106bd395e72b830305ee459272bd22505f64542729c33f1519394632881ea9c8f1944a9b4e398ada53f2689c5f71a2538ce141937c9c4320643844a4d8506293270dc33928b9386619f94729c23193ca9449638c9a258a707c5bf2751335e2788cd6913f1b2444f4e0d905a4ef26f7c27d2825062e12c818a9bd7101c9db42cf859e4cda5bec27d16f9241e2e0890688fb15a423e4de18ca24dda6e8c6672aad36e601b846e9b631934a914dab887653826d3c5eb27fd36862f493d8974b0a1ca1c4195832a2e924f3c41113cd366e0c6955a895f17642574d9584f651626c9c27d28ad363e2eb93d29b0717649d8446b88b211aa49fc83d127d36060078e7e9afb458c187911e9aeb095c131812a9ae310a46b2c43103ee0fca68fc01d269d33e6328899898a7195c2374c018baa3002617c7630705305605980af065130263088bf709b930062888bfd83f216da5fcc7c917f12fee130825904792fe60fc851b0bb216da34fc69f096d018e0318272974b0b2c1cb44df81d21b2c26f4b8d8cce0afa0e7d387039d2e0630080f104e528f61308a3c96fb170430749e193c21922445c56911152d9e1448281173d2d8613f8283161d1b5e36b864895eb173c9f84a4b84fa20f4a524a3d851a08f493a80cd24e128de358882d0dfd279e19e93e893b70a7430c49b181660bca4d5c8190ffd266e0f38401106a09f42e0860f129a25244a5898b119e4b643ce921506d208724c9d27103a9241e0f4890692472bd42778b00920f09f410f488b906a4e5a38bc95511ce4aea33ec2d7281918b638a834a88fb20d41419485282111e61da81d88023004423c801283431c943ac4011827619740088521001e004c7aa813906a6373c018888b1e2606ac7b4885510d605949818e09042a14ac7ae401180220e6c33e862d0026194400780e502760d4c01c813908de23d4476886f10b24a047b486831b6a14ac0d0821502ca0eb40b540118c5a004c328800f002237fc09d835305ae00e46da846f11d623d447688f710b24a0438b40118cfa004c007890700220d4c6e3401181ca1944008803508de23b494086830d0220cc47a885911d6248494588f70272159c399806d009e5514a92847d2a161b1c9cb80e30a56263c0d089130dd2136a483c00f1117197416b82aa8e2f03943418681106605542b387330bf6097c133804f29f6549423e81a7272e263c2958951047a184c5d7815d186119f631680130ca214842b38733001e03947098011006a11bc47588f511da23dc42c92810cfa) (q (ReplayFast.packedGroup 6 0x160c9ae86df09ca4dac7d0cfa1067a0cfc1998aa2918f125c2b382df0922207c32e87a9017e0fd431d8639103250dca2486e124c63e84272925d025a4dbc14688c70861512636f8f7ea8772bbc88a8b0ca4c7498ca1d9168a4c70cf41999262a87750e419783ab199150e65bc83ad1ac150de19e833324162d5c16292639ef22d1c1d68c70a417498c90686f124155096665833116294aee05892baa82b342c11c84c0a82726c420f9294a81f2c4c19d8d60a76307d40ff842e9ca74ec419f8333150d177e2ef833d1ca5014602893ff85ba4bfa9f8c5d70ffd4f4e9e9833d066630629f4c7d50e8d4f6610183f2a7a7311c1978c22a77b01a41685369a5ce01e2949c06525254a262b78a68a50f162c1e5527590321cf46d08b14a43722e445f50e581e6486a7e2c4911eff15e49ae4d858cce551c94386809a9320dc1409274947b0cec2a3cd4909e2356a028c4970a8e01547e280550a8e04a49828043017e01442c4856724ba19741cd83f50c7e18ec31c8819104a3614370936f01e204b451e828d118f4da43ff471b8e7a5574309469387361b0c50e8ce900fa286c6848cf3288e0ecc2f98287106a038c5b28cd519ae184c5fb843903021d8c4a68949118221344ad93d1185e04f4349871a8a8f014402a84970b0a151a448c2a92762005c36f84888a8f224422784970ace1244238839b0c724a2416b944707660f0487286df08fe34149d48547161a2c4c5808ad303061d84a29854f02ba24bc54088c7083e30bc1a38ae08a8f0cc47bf8cc91986322c65b811703021d8c2a393a6a1cb18ec31c90e50dc12fde03e8d0919e620d414384f117ed4a2615493b1002e1b7c2bc8488a1d743ac18290429123125c248865d0c72177c7d0939505ae4ef444882910c2a4a229decfa10dbe159c238839b07ea1b0c2c493b9161a2bbc589893f107a445447085bd131626ac58a873d272e15e458053b98676356c6a48d61050e038c278883517ef13745fb8612a497098c9258324818303046d153b7840607e421753b1952e0cc461153a994d24e661988b509a0b2b041988c7a99eb33d41348d0499eb209c412881f04e633d41cc539599d24dfe19d8ac09f8b113c7e2536f9ab60cbc66153698b7a44546b08beb02c2174c6aa516999d20cbc63d4e69850639a27bfc3311992322c63d8b511efe330a7d0d51715de0cbc5564f7f850e39a62b78763030220d49b745df9efe2a5a028c05507363e8416b8e690bbe113ca2383b31f8a01442c284969123124424b857f11210146199833f0cba20649b48aaf14ae2a7454f8aab106645a40c0856f05062ac421287ff14e216f40ae8050a6fb17442888532a6df184c4a68fc990ea23044c58fc89df32acc52c8abf00fa06043b19393107215bc1418613129a21d4460898b036a4f443cd80311df14da631c8491092e43962bc88918dbe209c412848925c6007c4484fc9985e06d41b487969f771bc491945df80aa39a47d082d70cba3eec92e8333067e0cf440c8ab715e245a42ef8af29f7701547348fa105ae0ccc19f833d0cba18ec31c8fc921ca36141498fba9f9301547348fa105ae0ccc19f833d0cba0e6c31d863921ca36143708f7918e22d1c65180f10ade04a40968491045e11fc5dd8fc9193d439640c8ab715e245a46d08af2a1c7439487153598ade058291ec347185d45a6358873d26b240b48938f03247543a691e86f1247d361616b881f1b09439637c86f521d1438e87286f121c53e86199833f067a4c147349169089e3e8454386df28da2a3c54c8a89073629549b484968c37186c54d5369a6d2161454a53698ace20cc14184ef0c2625344c585791522514c9cb873d02ba2a6c2128a6ea2d32a348b483cea6b31ac439e924ea69720ac39e8796a66f20ac999c76303024e3a2a0c0170a814c5e0c8835ca5d3213c6f052bb8452036a7d5c0411f552246033945511220c9247fc89511fe435a949c38d05a54a264d58430a4eb4f44a458448a4bb0a6c31d863921323eea1e4c715026e0f22925c3e701765152916c3e705e548a62b3861e8e371c6c33783d7111d4886078936aa43702cc192511b84b608bc94a83249b0b446c6c2521582ba48269bf8612a3fb10841ae51e5836a093410d516985263e8288dc63b103e446a8acc14302f9447e087950a9f230d641ad841f1f213e867d082690249446e0778ea3025a26c41f08259052635aa88ad359257e24fa888d28d00e5177e2ef87fe9fab0a649654fd1806e3f363338e509f971e2c92547bf8f7e4e627e4c15d28a53f1631d863925a23eeea1286e09f5708cc0be8f91804a036a6c2cea301de50ec09283cb04b20a346c283989ef717a43ff4a3d885210c40668233047208bc9af9273147a0f2a734c65d1ccf207c904405580aa399c73482fb06060c14229863b1032207c32e88010f5248b48fc909122aa02cc178831f1ef63c9419d8f9126093e8631d8639104e501c0928b8101de1b827cfc7630f353e4e3b1811c9eff0cec6234e699cd20b5c16e8303243a445c810804d00660c0c3259223022e54227bdc3030dea488a76fd34b0c2539a61828303260a4242733c65d00aa48ac7348e669d4703bc1924e6990322004153830105ee3a8c8549167067a0cfc734845526c60a6494a4e699cd233b4579841701ae2fba734c41d08322f3406b8ab69ccf) (ReplayFast.packedGroup 6 0x55bc543832f151955be19d8331183155b628f84c880a30144ab6870a9657106c595556d8d760142ab2ca890662305aab0cc2706622a6a2d4c5a92ac948860499220aabb0ccc596555b867e2952aacc1870a99555e20b873d19e904763b184390d8649ac97a8d3d1b3e0d1c3dc882b023a30ba719c4f1189d2dfe9b192f5051e0fd40604ac78ade20d47348bdb0f27105c3c949978d8649ac97a8adf16221ee4a47873d132d1e563b1883307ea07a43568adf08422c442e187950439094614188390d8615bc73482510c2649ac97a894b158e2b5c4b6873d0f721f9a3c9c2830c26252c96c815d241238cc126810f04351ab621c8b7e84a320e4734856f14ea2b2c30986ad02ba105c4a4894b241238cc48592d904a209340c184dd043600bc3c9555586660cfc54e53d589ca20643618a9718c2319c6278bb1082e032441a856f09e205749ea861319ae316c4a584990b72088696c85bd0441554e40f9551876e1ea2547c33f151d553e19f8a94aa9720d463355458666305aa5bc56b18b11e4e02794b70f2601ca91ed5390662322c91e8c96aa732b4c570923d830248f2a9bc7e7101e1e5a349c693158154d65838331197954a658683311985549e540833117895496199833f155d548e199833f153d515e19f8333155523fe47f9456aa3306044199393274e1be4a8bc877131e3e7aa86ca6906762de2a84c489091953f62e78616a9f70ebc1d18d2aa80350041ed4841908206e2a7cc5c5082a4452356c2830d5953c62ee8616a9d7055429c54e7830230ba9e3c27d080a4f1aa70c57f26b95376569833b1a314f2e41e93cb127d533e6b08b791ab652fe41a94a4948b057452254bd8ec2153aa52c28328c5524641c8612948b09dc52281b4a7074e0c3a34fc59f8a125aa31d3d10ade518a028c65b00a1522e20b8beaa90b5214199833d168d52165bc832f16a1520e06a92728df71d8c1d3879a8d5b20e437d8612836f0a040ae840d0d5a06da892c14d04e535f66be86f5224a0c3c8b3547389de4e4aa2ec40d2229264e31f8992a53f15bc41a81b9253e1e5aa2cc199072d515e3379554a8ab09642b149419282551aa25c5eb27f5088e2e884b6819b0a6422a80cd0452088a949c1e90a96047a43ec567092d091e9db85b884470a647ea80ef25265072110c221048e088a3cac73d105a21f4440898b134249543f6880f0f2906ee3db895c836f06ec12481b68dfb09e42e28d93165625344a5810f10ea4b6437e53a5849a087298bc237099113962728c32a5272064412881f25264a6a4cbc9970fcd33d62e28d93274a38325fbc8c1185d2cae2e28d9325b6088a3cac6f10f29139619f8a8887270cfc5374055a6ba4b8c192405180aa01442728b2b07264b2c12c94471faa4e8c40f865d007e0b643d4839717ee3e4467a52759b3a2e8c80cc56b1b1933d680c863b2416515467a90db103e1ea4325830d0dbe4b0c8a292750226421483e8f3f209145166798ac109e234227c8ce5f067e3fca5fbc81f259609641cb828f04ae3f5431e863b1032504c7c883f31b4210ba1c9cbf700aa01442728b2b012a0e4a67ac2f1112302f42624393903e19743d482d9007e3e849258393228a22421c9c63f0c7a207c4c6839719ea4c5c1c95145a89645149ca48919f421b7c40f87a921b6482c9ca9455281e22440e292750b0a28f2a2ad081060a4832a25c33d067e5054a24cac907422ada5fbc05500a213945fb8b2aa86f503ca0ac33d067e2bc25fbc09517ed446e11c843097ef197416c8fa124961b7c31d8819103e2fdc134832101e60e5c6859415047212dc4d58bfd286a10a25fbc827104a492c01d911b00b21b7c31f863b10320c940599295282a00ac11c84b7029e16da595d2ff09c9224686d93cd0f120c1484244e580a201542728bf725963f5412c829511220b7c40f865d0f522cac80c94371fe60b149d48d05075a50ee6648331162550de19f83331cbe0b145578a9d075a295a72fce5f286e29641d08a5aa86f0e9c1d68ab29cbf2b5403e839f14d52cae31d8639104e207c18f8b2b1cbd22464488bf6a4ff2a6419f8c66912318e432e881f1faa4b2c14a87a924fe482c248889126df15e424b527fa4fe2cec9b5cc67075a30ca93fc33f153229541d68a8896570f8459582f0a28b451419d839d15a545166b083a11a31406680c908705f2452a86dd089060a48625fbc3f517ed406618282fb20b12fde361881f0252177c7d082df0dbe0b1432e87a90922125c238935d0ace160c2bf8b57286e4ee4a1d85bd09951396028805509ca4c14965828f1faa010c06d8025003e0a547d5881f0cba1ea416f82590c7a18e44138bf724fe0d742109019275234148a28331162a2c4c86d8a80a28b33246658bc521b70eb439e815d21b5406619f833321c6404e5388a5702ba2a725fbd2cb051e3f5402180db016a130414a8fab0c76504c40f865d0f520b7c12b93a3017e0fd431e88190d861b7c1628f9107e610bc2eb8491092e11c42b3936b1fe645145fb92c315022c340b08b069fe73fcc03e8cd5074e2d927f9cff3075a0e845b74ff39a560e7c5d14bf7a28a042c08b8bf72032404c1b48ff2a28b483417d9144a6d70cfc90590e326d60dbc1b091ef23d94dae03e8abf157a0584539525d952e2a3c463c4ef152913960288055260a0b7c2488497118e)))) (q (q (ReplayFast.packedGroup 6 0x1cc42b0819306ad09264c789510c26092c12495ca84a320e419f86d50dbe15bc4f182510df213bc4918acb1572060c7cf9517130e29ec45e926b185e0d1c56d42518ade0a0c41c833f0c061b7c1868ef92afa39a44a68acd10ea262c3b08183272e06d43cd83710de209424f1c56f10720cfc2f986df0d86207c28985790ac2278c37c84ef15962ae421c87631f3e545c4c38a7b12b64bd49358bf91a6a2bf24f1c25908aa0fd40bf856f050620e430186df061a3be490482511cd2057435486b114ea508c56b49cf8e7e1b549c994370e7e15949c982c507361b5436f86c308e65434397c6d5272a20d4141856f0e5e2bbc205893f222a23842de88751256262cad48b01030650449cb94eb03691cbe2b78283106a180c36a86df0d86207c19d93b9147a11c4abe8793129a2fac4c5872f1a9e060c23e9397241214043998f2502aa56da239c8350e1a0cf419f8a5f13922b9c55b89cb050615bc277957d129a2524495898b121656a42398ae88e7f1cfc1e649b98ade20d436a86df061a1b0cb1589b92b9e30ea4dcc56f106a38ccb1580e318762524a5289b79216573239fc6d5073611d459d86df0daa0e6c23a8c4f09ca49fc2b295a9152e15bc41a85df1c6658ac3c98c57129a2ec43b0898b25ea1e5c39e8a9a88eb1b54272927f106a159438686df0d860cfc547955b136e26e427782830ade55f44a689491256262c48595a9152211ce3b0818308fa4c2c2a7939726f2482409c885108e611d439f80311242039c4ab883f0a1a127426d45658aca273c4eac0512b85273e36a805113f64c744ea89cf14020cfc51483a713c528064e283a71365273e36a86df139d2756527833f13ad273e4e78a2913aa278c51c95ff143d273e19f89c5139e26cc4e184ef1cd127ee36a9393263a202e4058a2f06762752405c33d067e27322b2c6d500a258cc98e89fb1faa0e6c50183cd0aca202a4fdca01067a27da405c6d513ba202c50049f98b7a14e2405c56f106a0a0c36e86df13ea27e44fd84ef030648249bc815d00da202c4f5563380a258cab1ac3cd259558ce36a931d13760cfc500563187262ec22b2d6310aca118498e563188ca4c7254dcc69067e2a6ab17c12d025209a406a85610a2a516ab16c0cf025558ae14384f10c2551761d5945cab2307a442641e38f2e193c3b18181087620ac13b88bd109a256c9e88c2f03c6564210ec21d1107220c92a562983021d8c4d45627875201f2b12d2df055a00fc0945623ac3a4d3ab10c5bd2b8d587e1a8934e9cc70d441f68e6307dd58763a7960d90325832b0dc82f02ba17149d2561997ee2212b0bc269025958560cc851307324ef42b25613812a5632b08c0d70bd604a40958d7517c608f401e945aac1f09a4095560d8d7a3deaaf9c819103e0d44af98398ac1706641cc95b30af21582b04c871017e213406e812aa59b206428885650b6619c425492ccac0f1aa438555bf8a0256fab02c18711fd580e2008106818f20d4063560184ae1152affc4f11cd157ee41595faabfb025424b55fb84fa576aafcd5db2a89352e40c8d4aabef078493255f58b1214eaaf9c26107e5508e40c85ed284557c607895ef81ae04aaaf6c517095216caaf5c27702ba26a2a8bc56f050606044198e6902ba1be4a8b81b4916715bc14185f30ec6060421c88332bb61714307894d129221d4460948f12b606d461793d10f66055c018834d009a01cc42b88b2abd31ee42df88d4abcf21e44678a48abcb01040be55e38d2e1b02a75c5010e6653aaaf0c09505bd577e40c95dd8bd2200aaedc41b2bb540e60c19453241201b437c9038a74b09dc307894d129621d496c93a50369576e2e2873d101f203c30755d987663f52aebc47f2b5557561d38e692aa91b5e36d86d6aba70d441ca55d18b7a200aae7c1871299573647f84dcab97263c4c38913117a137447f83848e5f06643978564ab9317949df55c78a2e2ff284cc095213115de2bb92a6830f262c0c38733272d57162c294f0a54f0b140cc92a70e5f1cbc1cc521583020a0c1cf9214ab870254ada4ea3858a0e647518351136157062898560ab7f1ccc39855bd858a0eec16f479d8b061e72addc46508c21572adcc74d0c9156de2f68538ab6b4c0c09455b388ca1cbc32455b1903e56be2c487aca7270ecc18587ed858a26323b4c5bd0fd9031ea5280c72725153623895aa830f1da40c38819103e24ac460854c90930dc442455ad863e0e62ad4c5792b514c2e141957d129a24ac43a856f0ec2060c2a79379036a11d401880728a9b153461a8501068a1cc2405c0cd04891e76289930a8f331e744058798ab5715e4289855cab53144c95340fd81fa09caad1c73d106a568aad3c5d70b7150061a39400ab4b30941988a9897db063c2be8becab471834407c94d1296262c4b68797101e4952400c4231001568605b82f09897309c1978c4aab3f331c6668c7f1cd2323aacad5951841567603e8c71134b104c1d789a4ab3717ac2655599a58e1242a9bc73d2a6d565e596832f166556561978c44ab2730941978c48ab231ed4ac7c2b7111d4e06a0b9380ab1b1244ac5c4970af24b1aac3ca57065e297a2edc5db281526a64d48796ab070f84177558187360ecc3cb876314b555fe644834719292cae0ae8b2a8f270eb441a856f0f2555f62b788350c2555ce35d870aaadf) (q (ReplayFast.packedGroup 6 0xc7c174925300a24c0ca329041207e3f6c097902f0d6639da28dc0510a351a4e06680c70daa1c0463043938a2e519a066c3931faa1a4c23a86dd2bb20332349c3931faa11d41c980c727da576414c845507ea3f541cd805113fe30c45d7931d0d26108461f81e72b52315439fc1830ada291439cc0bf25ed1a4e5d78277186205744198c650e7a38e4ad48c5487270e4c34946fd8ace178c4ed439387264e4c19f80c70dbe1bf49d0936307ea4bd44198af715a22afc58885f90ec61ac44cb46fd8daa0e4c9c98f91018e1b7c3808833067e1b0c40f8af715a22afc53f85f904ee057437e856729ca144c2b0826104b211543ca8b050e5f174496046fd83021d8c0da962910e21ccc39e88bd16220e0caef8421068e2b7a349c051263a007430dc05105610e4e06386d52a9e4e849d184e507360a74419833f072609dc0ae8693152238e439e861a8d2715fc30f460d8ba6145c56187308c0f010c94a459d8b3a0c0c17b914a8b3b44fc17d91fa8a9f455c82d40c7818e01442a7809527b5159618f898c8a9f031c02895b48a9b17442db41958d6220e420e8d9319ea253c3c581948a37519429b44dd8baa571a085c94b12da25344c58419021511d6a2083cc88e703bc096812904b23a8a128c28d2c21033606692f684930144aec82aa82171ac4a9b40c78c061b5436f810b0492031ca078c6725864b2c2299393051e304458980c9174634ac0c083f5050e503c2f98f9100fa057459581071b4610846a140c78492042c2b286d50dbe2064361881f106a09440638a6916de2e1419d876316f24b2c229825704b20a3c1fa8b27019211ccb158cd702c2253424c8b97125616ec280851b2ab22e3a239c5670ad257045c740c784a209242b286d5018e53741d384dd15de4e541d3856f050620d41eb840b11c224fa063c56f0506094441a82490216159436a92cb051e031c5408ac104eb2b4c1d3815d0a9a58a2063c45307ea4b2c14782570ade0a0c41a86030daa1b7c40c86c3103e3e4413a8475018e4514278811317ea0584aed8d6f08e635ea23acd1d09e2167213ac6d50dbe26e462742518492042c2b286d504a229a419d8b3b27262de2128c6030daa0a0c12885df058a4e541d6872e84a31b5436f92cb2726095c14793d48493042c2b286030daa1b7c40c881f067e0924a0a927f25864b2c9c9825914d62b54301807d04ea159cae094e284930cfc19e810b0aca1b7c40c86c30492094452f8a5b14c24b2c22984ef04ae0a3c5298a5907ea1d8c41c85f32aae29b42108a5d0d5a2994239c5170ba616da128c249067e0cf408586d50dbe09442ef8ae7159213bc063425184921b547c8824904a21592124c33f067a0924aad939314bd092619f833d0aca1b7c361824908e60eb455b42498daa4e4c27283ad08e9042e2b286030be61b5436f839b139e0924085940f25862c4c6958ba3030201f42a78c11082e057408386fd1a86368c2cfc42108aa095c99687252bbd153e2228b7e8217273c08583ca89bb20d430186d50dbe0c34361833b050e28f45bc94cf2afa15bc4a696052771042e41a8249139e0e6c2b286d5061a11140858a6915a62b041a182830ade1d8c0c088ab10ae0f5c4a6860f0b7a1374580854d2c52222c94f815f131e01cc496804f0a9d153656981810e661cf458a92f52bbe1084540953902ba3a1226ec5790a2614cc29a873302aa58a21ebc1810ec63f22085c73f106a09244e7839b0aca17cc36a86df0d86207c143810b16de2e1421c876309e2038c1eb85670ad22e3cad5851308e2158426e8c0902fe098448a89110b7a222440a92c10b3e2e5a1ebc0e309e220d4361881f2c5625344a4818712162e3c2a684dc82170a1c41a839b0c0617cc36a86df0d8615bc303914509e2045c0858d1d08721d8c0c0929f274e1ccc39e88711af622f44ad884d2bbe10841c183d71a6d181e2b78287088a20d41cd86030daa1b7c361881f2afa25344c5859d0ec639a47cf87970c9e1a4a2cec2872afa2524485894d1316347466a80e3158e137497a84711a5a1cf444595ab1a4109264e7839b0aca180c36a86df061a2064361881f067e20e41249415258629ac57d8ad51df20a0c13a856729c6144cad5856108e2098412c84550b3a18442de92c1161251442e08b1725ea2a0a2cec3f51292252c467890b12da136424c85bb1612292496e8ae308422c5a13ac283107248543098a8312964bd4935936312da2c5c57183f50d624b74a3f96211611092641c833f067a273c1cd85650dbe0c34361824914be2b244e48ae713960a0c2b7818128e613bcabe9463241201344a68949006223040c3890b00e630bc47f84dd10a204dc073424990720cfc4e7873f0736159436f86c3103e094452c8a5b14c213bc12485670ad2298c28995ab0ac211c40bf826104b211541fa82750b3a092c13e860709ba294c48692f512da29b439e8e0c8b3b18442de92c114ca51442e08a6d25ea294a13ac8190d86207c4a689491182242c61784d9068a0d1c24c873114ba16ec399874f24d62994536873914a5092652d876308721b7c530839b0be62064361824914c6061c487894d12ba184c306824b04ea09f42de84db08aa294c24c859d25ea091c532424994b61d8c36f8a6114b20e6c18688190d86207c29e82492b021ccc39e8a6d0a2615e4aef84211247) (ReplayFast.packedGroup 6 0x330c665856f2bf63412097cbc50217394c147830a818f0304063810b2776030409786e324c603040978333067a11d45dd80c7051a0cf41998a0b2c21146e17d905e88eb03040978333067a328c65384751906545c6384475867a0ccc060812f194e328c638833d066620cc2b782830dc6105c0ae93a50b7a170465092cd2072327a097c10b0182031c199881f05323f5497692f507360fd42108475184a01f45e38c992bb232341a3812f0ace146ca278cc48a37159c509851a88eb042c06080c72776030406389d501820ccc063810b25ea4bb41fa88331faa0e6c3718c212a8a0f345d482830ade05749d285bd0b82307c96690391839042e06080c706662064361881f021630947bc84750e02331223acfd500fa5764646829908aa0fd41cd8ccd142611d45e3961b0ace146e2b58247197111d6416926b19321ee42da8cb9180232fc96e92691491042e06080c727da042a14dc29b012a4ed430e44738d420bba085c0510dc6578c06080c706660cf40858ca319521b8c9e9809506660cf4358856f050620cc09480bf01ae2eec20e85c502c2268c6508c910ba24fdc92084ef1939042e0638333103e0a6408585670ade15b46108a0f070732d4123c0952c5d042e0638fd5073620cc199810b1842331caec8c8918f21d8c0c0873d0f2e261c45e83832afe49acaf58bc28217031c7ea82472bb20e6c14c833f06661b0c0858c6d18fe281ca8c88b306e758445da410b818e3f5412395d907360a64199810b191e2854a8b96111791042e141829908aa0fd47ea839b10660ccc358961b0e7a042cabe860f0df213bc2de85bf0f3226244b687e70f720dcc93595f119250dce5de842f27ee2f02123c2991faa0ccc4f98c27048e58445d4424785060e6c41995f8832b01b496440c7867e0ccc3718e531f425494063945725f64e8c1fa839b0766555454f819525ea1084538847515410656199833f0dc63e8472980c728ae4e8c1d98a9f03021d8caaa839b25f620cc558873d032a48a43cb419595621ac41fa8819130e262445e896d070638343f38345068e16f43db8aa11552080c1f982470d424ca2063c473067e0ccc3718fa1018e4bd4538856f137a01440ca86f909de2a9436b874f2bbe10845509555133634ec5544195867e0ccc3718fa1018e4bd4538856f0506394c40f95d52922548c4a683b311764b2c229825907ea0e54aaa834502ba0dca063c56f05060cfc1998ab1018e0654239c3ad2aa90656419833f066620640ca8a711b062aa4aaa85bf0216183a0cac8332bb65552063c333067e2ac43718fa10d862a9406384ef07360654965828f14e1031e199833f156215bc1418833154a13bca48810b2aa9030636a80c7018211cc28d8b79173a0cec53490991675146e23980c1018e0cf419f8b3316ee426452f447388e61bf49dd86fd08e6146c06080c70daa36746ad8c610daa290ca3e95df07ea20dc14083af0892239444086d5148651f404a80ef103217a44d5812d025212f412b828d017e16e46058d9103d2086c0ae8d088dfb146c06080c70daa571434946b3925a2392349cd5b06762c32239d5c50a36030406386d500a236745218d9f1ab620ac98e8413086a0cec1d78281161a318422488dd01de1b5436f8d730bf220ac36c86c3103e0254096847304ae349c3b1895b0f6e1cbc6c8451b8a361a4c9dd80510d260cf406080c7145a4c746ae8c450a3651f4aef83f50bd228b4a3e80ef0db2207c04a8473025204b468b80bf01ae095c5f486b30ace15b429985131a991ace9608d5303d206041d38a4519cd1a4e19f833d0182031c2cfd5c515d9146e19e80c1018e146c2cf95c9188a0a3407791e88b3f030419e833f0a36031c9d08aec8aef106455b451b867a030406380510a364fb436a95e3103e35745f48a2d188a357c419841d263a1ac45f482771abe35746738431075a057439e90df1c7247ec9178d4d079614bc953451b80a21b54af1833f067a0304063881f282a177c4058aed15e629e4419931d0d62107453c827715e62adc21883ad02ba1cf48fd8e39079615dc57440c18a36030406393ed28822ce228dc6d50a36030406387011739146e06080c7067e03363808a668183111406386d5019a146c6ce92fb053a0fd42cf92f52b9203022cfc6d5018e033428d8d9d27464bec14e86df1af217e4608859f0daa031c9f68d9c8b3f0e6c1fa8445162649fc9c98d2b00fa03040c0815d0842580c6a1451b8a364fb406380cd18c6510428dc33f019a031c3808b0e88eb0d1c37e812f82ba060413b81b510e6041e45c8372819b031c066810727421b5436f8d730bf20474693939318c10476684828f25960e6c0c0811c820f041c9f681070532115406680c70daa014440c881f1486302c684931d025e108469e81e708ea361ca3e95a90af2144c4914475853211541fa8fd507361cfa097c0c7020e1b540668d091816057413b805114864c747ea839b1b3e20ac39e8e391b0e56a423a4107820e033406387010daa3422083c0cd018e1a4c9c9812f10ba0eb436a86df00a2290c6058d73161a349c98e815d082e17e40c081070b3e34f2097c693019a031c38080510daa578c9c983ad0dbe207c5218c0b1ae6367c5868d27263a09dc0ae84170bf220ac39e80c9030258a471c81070ace361c69e85130ac209840c9851b2612))) (q (ReplayFast.packedGroup 6 0xf340138647072633dc66c80e903021d94683872f84061cba3b2c5c103d249921c9c8350ade081421783f505061714307894d129621d446092d912da00a41c981e1276207ec6f78087017e501a1c9c56f050620643b2839307e51d96413882505e202cc0758273024a05fc03681b887270d148ff94e719a205862e894668053171441a8161060a047a013c8190da61b3c9a7843b004e00a45138a1714320bc41ad85c5030203a4afb83f283c71b441cd856f106a0a0c40c881f076627d461b85c5269e183c1a8894d2c2a24ac4c58c2d111656fca0841878da2081414c8455085e0fd47ea839b0ade20d4141815d2bb64e942de85c12c26281462f8393269d055e102829908aa10bc1e883f51faa0e6c2b78835050617cc21d86c3030e287450d8d1118661714aec860f274a33544a6894902ae1d8c0c088c11316256c3cb93d1185e1ecc3da873b2b1d061e102829908aa10bc1fa8fd5073615bc41a828310320574aed93a518d216f43b295d91b322f541019467285a50d20afc2050662031c060805102be061c1cd83ad1cbe114cab289c3085e1e4c9a741878da615bc41a82830be60cc402886c3030e2b14ab289c3157226fc4e085c5269e03a4307870d129a25244c588cf28322ad43c98ab30ec6078c7cf4793903e0ecc1a892cb04b20e520c3c56f106a0a0c20b815d2bb64e944ec85bd0b824d3c58592c104ae4edc22a415f8ade20d41418b151a0a0eb4aed412f8182057c0638cc3025e0144507962282bf04bc97a80c102be031c5e2805113da588a0afc12f018e03040af8187075a0e9c63641878f2a1b4436780c1018e04bc0af8051030e4bb41fa8793140e0dceb0e8648830f1b4436986cf0ade20d402886c306e62a745038c7318da13c4b15864901c652944a68949030e26da1b9c56f106a206420b83728f2b0304063812f02be15bc41a828318f63fcc645815d030258a40da873310e2577c45e8421185e0d1c64b415f80a2057c7ea92ed2bb20e6c1fa8c230f26281cb1147938ade20d440c837382ba4e942de85c12c3a4d3c185c46508c616cc506415f8ade20d402888190d86207c0af86cf0da61b44185839b075a4b2c2298a9d18e6095c12c83f50192335c1ca8161093256cc2dd8c7686171b4436986cf106a014440f81bf07664b2c229825704b20fd421083952b660c2c54e8a0718e631bc9a784f101c610dc0f395a9149a31d2185c56f106a05749d285bd0b824a5c5548cab09e21e4a0dfc0510555057e2b78e53155a31ec1d980c9082e1e4c965816109e2095ca9a8d8f195d04be060812f037e057c5078bc3053258420afc0c1018e04bc0df8fd501fe111418583cd068622ac42b837302be1bf63b58bc886e70a641b9415f9faa0e6c07f873d0ed615bc41a8283176e1d8c0c096290f2e4a7c0af898700e622f402693d086170304063812f037e0c2c02886fc86e7281c1b946fdabb20a6422a86fd0e7f584423185eb01ae130a37ec6d10d9e27b421783838c92423c9c095f286170a6422a83f500a2330c5e28ccb050615bc9358c9718f61ee439e88d50b7e32f4130c1f91b4e0ac20dfc12f053211541fa8fd5088a031c06081bf04c209dc10283f5073603fc06380c100a2207c21783cd068622a4457830b141e331c6448c791056057439e96291c72159c1c1430b87a209dc41a856f061631fc5038c6d0b8a4d3c0c0860f274a1c344a68157069a2fda185c56f106a09dc0ae95db274a28542de85c106164d3a130c6d104ee081414c84551faa0e6c028881f2bb210bc1308a0f198e31e49a7882b02ba1cf41a88e39196a11d60cc938107310986102842f07ea014441a856f04c2285463f934f02ba4e942de85c106170e4c66042618ade57ec60b41bf8736330c665856f2c3631ea097c0c7018204bc1cd83ad074e114c965828f04b201446828c6d103e0e54503961f085d04be06380c100a22064361812f037e0984369830b141e331c5e18cad19124d3c415926b26c617e43b184dd192a31e41fa86ad19750c2e369830b0dfa2ac2185c56f106a0a0c40c830b137a2a745388a9f269e10641eb926b09ba234c5508a4915510c2e2b788350be61b4c361830b24d64d8c1fa84750ec61cfc6398c6f2c56523c4a4473f83021d8c141873d1cd2045c94f44758da620645048c8518da4d3c27884dd2b4616fc643430b976e2ef4aff8bb484c3330c5e28ccb191617cc14188350ade49ac21c8763192e1ee4682822187ae25720dfc12f00a20c2c13b8205104e209440f84751556283c6638c8918f203249a7882b083a1cf43b1818102ba30844d48e390ace32d42898561092e098412c8269032601b404792cb037e06cc29a822110e511d62b78475156257ec54e44758da611d437eccb309e2567a23ac56f106a1b4c13b86c32bf617146368a0718e6183c9a784f101c625340c394a511fe3022097c475025e1bf414792cb07663084141856f00a21bf4147926b26c64b2c1fa83b32aca309c40c873d0e7e26f4550934f0f72137446a85bf15511cfe369881913e6306c9a784f109ba568c2df8c1e8dfb014440f89ed17524d3c1d992cb08a60964ae9842e88eb014413b830b08ea283c6638c79269e20ac39e815d1c7256a465a447584ee15bc1028051103e11d41d992cb08a60964217839506a2347c1584475906a5594aed8c268617) (q (ReplayFast.packedGroup 6 0x924130c0511426588a124c051048e0cc406080c72876275cb11424790ba057a110d5c502bd06560ae827710561cf4b14415f82be3f5402882490441057e08e86d30d9e009c09783310182057c57b85f901d22afc97a833114fe09dc54a843b075a057420b8195084211cc56f82e303ce091c1d98ad103020d1c12a88d707b1091e02894652169065697a8a7f082e057421d881908a611541d9825715a206542398adf05c60d1c85b8a3f227906565688181075a09dc1f8932d05e202f41a291ff0b76539c58288c503d209520afc11d0da6009c97a87d5025e0cc406086c30be60a0c41a856f048e057c130842114e6397c0ca4261a5ea0cc453984530736057c2b78835050617cc36987d506621b0c1308195937e270455c8ab515660b8c0f381810329098622a82570da61b3c21d881907e24cb455c8ab305e202f48ff80e9030216ec3b28abc82bf1b4c97a833100a21b0c40f815f04c24b2c229825907ea0e541cb8ab914e62ad41a282b301d20b8c0f3831b05ca0f62130c3b32ac9091e08e802725ea04bc1988051048e09841fa8275136a588a13ac3ad0662078c4e2962284c303040978027023a091c36792f50662014440c845504ae0984239827514ea26d453b8347269e0b8c1ff913d0e4a577213ac3ad0ade20d4198881902ba105c9d281e30b7a2714a44880284c30fc492f82f0848f1b4436792f5066201444138819104a207c12383f504c20ecc965825704b20e541cb95b304ea26d490887252c1909d61d6856f106a209c40c8825103e05749d285bd0b8216dc4e8961d2421098636886cf13760dca123c3ad0ade20d497a8453076629bc4dd815d082e19249d2874f2ba1057e36788190842114c73183b313764d3a08ec02725ea04bc19880c70182014408e8fd525da0e6c1fa842102be31846058d091a7a576417181e71a4e0d1ca73940307b1057e97684211faa0e6c97a87d508762064361881f0be60a0c41a856f02be2f4c50e8c33143e286c66e95d905c6079c66a87630302065467986d70e9e091c3068d02848f17cc3df8b7c832b1d8c21d80e91b5622944c7895f06363e7c3cb87bb0f7a0adc327938282bf15bc41a82830be64bb421083f51faa0e6c14c92f508761b0c0af83cd032a1d8c1eb88d3129a183c2de81e317c20b8c1a386ad29ce0f6460388c503c224b494b85010a2250445ff41e3850620d42b783d7129a183c2de889b03021d8c2f9843b02ba078c0da873310e226ac45e86a927a20c3c1888885041a0c220cac81f17b60574514856f012a06cca298d2082bf15bc41a82830be63f541cd82992bb22ec4620815d03ce4e942de85c118b64b3462b8183036a5824522411daa5215bc41a92f5150209dc729881f1a0a0eb40ae8417274a16f42e08275160e0ecc965845304ae0964210929725620e52013c11d018204bc013815f1faa01440ca8221ab860f3210ec7b70b8607a410e41e382ba1e5c4c488b906ed06ce04a85792c5d06567ea839b25da0a643688051103e57644ff934f2c2231944158c310e7a10bc5d7835104ee057471c847518a9057e1988a950da62bdc2fc805113a64d3c588882b0d86207c55f83ad08321cf40ab8ad10ec6057c9358adf068e523c0c3c8b706e9057e0c08abf0e7a10641d6882b14fe09dc0ae8e3915fe58a42b385130ac2064c38584970d5201b404781b302fa21cc29a896d0ed1055e1d987930329047601380c7018254a463082991faa57641cd8d271a12055c08e85f92be235ca0abc0c71b3e1cf44158a43018254a440f8c0b04ee0574b148e390ace091c6c34027804e04bc06380c102ae1b3c36986d102be3f549768187085e078c3b583cc83c70304063812f004e055c36786d30da2057c9768187085e0a64aec81e3140a58420f1d5d90532078c4fa961083c73f541cd92ed07ea576414c856f050620640df85bd0b7e58442328bfd13f9061e06080c702ae1b3c36986d102be3f5402881872c260f320dfc73d106a203a0c3d26b05321b4436795d913d60e0a0afc8350be60cc402888190d86057c0ca839b030e0ecc0df8a8513b22b145728ad70c920ffc3b186ad09ba2c2a0dfc835050617cc198843b037e29cc55a8ab31572270c3dc8763030203a4324895f04aa13740f88abc837f15bc41a82830be60cc421d84190e7a06fc407856f106a0a0c2f985bd0b7e08843b183d712ba1ee44e381e315b908864e28acf03c7571c32441bf94ee29d43dc87630441061e2b7828306625584ab284190e7a061a0cad2cb08a60a3c217418794de26ec54586490f72137446a85bf1525057e2b78835050617cc198843b0d8649ac5428a7314de26d453d8649075a03a43c98a750ec606041eb894d12ba221430787b703c216f49608a7c82af20d42f986c302ae0a647ea845507360fd40af926b037e57640c38a512c21061e0c38a1f2c21061e2b782830e7a065468a95e9030d065639e82830ec606040ca929e830f01441308d2282bf0a6422a83f51faa0e6c2b78835050617cc21d8c1317a62ec439e95d917b61d8c0c083d70f2e4a7c44d894d12ba261c036860f0fb222f409493d1017e0c3c1844157866210ec3618d0515022c5472983ad051e49ac9658ae107661ee491e8f9315a5009e102856f106a04bc21d80c7018201440af82991faa11541cd842f02ae1b3c369818703c6) (ReplayFast.packedGroup 6 0xa0c41787b903020d1c17185b507b6363446988d7180223046cb837f03e20c4412a424785360332038c0cd053211541fa8fd50736008c063881f0442368c6088a4f00fa4fb46ce961b0ace15ac04a962f1b19008e066802300e20a341238a032c21091e038876b0199078614686472c2101c601180cd01820144014959314063f54976934f07360f34b0e8bb300fa0574501934f0da2207c63593ed085e318c1a885c500e2585462c402993aa0332011c0cd004600a408f832f00a2570c4fb962283670eb4615412fa17642f43c590b4810f4eec0664029848e008e08f832f019a00a41108023146609445f74023819a014408f832f00520884043812f00460a3419789f72c21008e066828d01ae008c6ba812b01d64bbc23184c2825f0334028811f065e00a411085eb010f20645d589ef269e4fb45f48bcd0ade0a0c4f78419075a06fc2de85bf010e2f9a014c0cd27da0144060811f065e009c0978277019a20640148d5f145a56549a78ce702ba08746a985d1010d00a606680510182047c197812f103220d42b781e1005228cc625934f19da05749d285bd0b823564043d2c117aa021a014c56f106a09dc1978051103209d42e2961b0c1e252c4b6802903664d3c672872f19b507862b78277023e0cbc1d68ced065e20d402880c1025e0814367881904ea1714307894b12da00a40d9934f08622d5c7318cda836711942318a2b0ba216ca097c417083a33b208fc0cd023e030406381b3178a3324ae4812f0ed64f4a0d9c11f018e03040d98ccb04ee284466480cd10324eec2f4812f198632949e988350ade0ebc2088449222a23842e0892b197a2f540f09297010f095c13181fd010e04b20f0c5010a22504465b41b383664fb406641b3818e030408f8cc9025e330c652856f075e53e208fc0c103c209840f080cd023e03040288ccd14260a640d99611178d06ce509934f1faa0a6440f8701198a1714509839b00fa05740388cb9036656a41e641e18442047ea2680cd0182047cac981e10ed62f1a0f0cccd194e07849f68cc483c3589ca7c85672bf9055e12c960e823f03349f680cd023e03040f081570dfa312a0f0c0cd01822f0c3b5959482af047c06680c100a22064141856f02ae0ebc20989a5222a23742de85bf06164d3c0f0872f04a22f020f0c819222a16fc2de830b04a2206488a85bf0b7a0c2c2f9882b0d86207c5d48bb91782523c960876104ae06cc5df4157941609445dd411f819a030408f93ed04ee328c66383af0822269447088bb18f2057439e8376823f03340608051103215bc08f8c4b142a32a49a783af082244542de85c1012a330438581290a2e12f42d9411f8ade20d413b820500a210742e2860f1296255496c896d11ce00a44d28ca114164d3c39785d1085a11cc6489153278e0bfca3f40cd80a2047c0f08331066626cc534934f2c3a078408f8331066629a402889b3269e295453580c1049229b40ab8a5305ca03320abca6d10561b4c53085f908761b0c935936314ba0fd452c81570f720b8c52d876328010b9608f81e1066229ac415833314d21b4c53085f900a226cc9a78a550876030412486c3103e09f413a8a5d0f26296452d8e5f2bf61d8c2b3856914c61cbc289856114ca05fc0f487b71c5109d62e294190706235c1828881278d0786060811f04922d4c0f08701169d078602889df14ae0cfc5a8934f165a0924b0e86d3169220d42fc89df269e1b0c5aa81e116360a3c935936325962d141fa8b4102ae0e6c3dc8b430b6a1d8c5a586ad17f22d320f0c6d3169213c407189df269e2064361841d0192364c4a4894b12164b6426d89071bde12645a681e10a2e16ea124d58706620cec5a3411f8182031c124827504425694a1d86d305ca10ec1988afb01d2047c18d93a115050c6e9018ad503024e8c03e839b0bf209dc0ae861f27fa159c2e781b516125644438411f80a20924060827504420b9419880c72876275c9a78b170da62becad286c316c22c3c417811f15060a3c935936325962b8c1fa807d02ae0e6c3dc82e315aa16d40c0834716060f6c5fc88d7161207c46d5411f8492030413a822105ca0cc458b80c728760cc458785c5083a01444178b6113ae4d3c3698afb01d217e421d95a506361c2c354838315c61e4c3978ad5263206040f4811f12da221a1c1c41d28320dce934947e863710740288331161e2d844eb934f1b262524467941915c61cbc03e8b0916560c1470742e58182031c1248275044250ecad28aaf0e0209fc06086d300a2284c9a78ccd19621b0c66284f1105e0b945e3828f24d64d8c9658c9907ea01f40ab839b0f7232342da8cb90e162fe43548e0f197d0b963698cb109e209fc0648b2b00f909d613a82e506620cbc2cf805106620cbc7d089cd269e2bcc141856f063629e440c80511f4227349a7857709ba2bac3db85bf11aa1cf455b431b8ade0a0c415832f066210742e2860f1292252c467896d283200a456c872f15d50b967d0827500a2206417289bd15462ac49a7841306365714555431b875e15bca7c911514e216fc26e8aa885cb0cec17295c519450b9613a833b195220ac7d086d3193a09fc2b7962b129a252c4aa898b12da239c7bb959d075a581ca9b424981820924a268fa0856f1944a85427584ea2abc19d8ca684eb0cc41978af08493031c06082472876)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c41449d389fe1c8648d88ee8e3f1c8438f882890ff09e420e887e93a31f24af649cf8f8e0fca225c413089527360b9817b26b5272e2c6946093933c7c78e8272938f1dbc3b686488f371d842b6879a8af71dc42bd87a6938b0d0441b49c3830615b4a5e449588fe12524dfc839137d270623f92a0937f0a1c27a861291571ff411e40798e961e9a03bc079000201da2e5d2ab1156172a4dec65712a61c543c241b7875206da453c8a718462a5c19a8c4693771a6c25b49b98cea20a22cfd18b231e1f7c8c845778b3e15da453c8a706820cdc54348a798320ce454641f582ea05bc221935b04e607d495946cb80564d6c02e832a8877312454c834118cd0c662fc843b0d96229c18c49b7831a07524dac9b519d20cfc55b49b5867a4dfa4d9c6390c821b024d4c279083a032494949a58d321b024cdc5ed100d265e2f488069313496c8cb416d8022001a0b3c16d000a059a10cc2150432430a4bdc03108dd257e1998dea86ef20cc1bb495d874e539a4a7c03318a5176e3e285da925b1df4a2c492b8cf24ef2257c7cd095d24a62fa94a08a0b116c282488f854a223a491c56928a51abe3579132922320d4307490f8d6a4ad4233490d90161e343c891da91ff1e2444248b998c631542b68b3891674c8c26148ab928623ba442c65700722212454c65b0559229641c93b30dfd226e44d8b3d0ad22cd244dc56f296d203e9f3897b101d222e05694ee910f04dc9e04885a78611ba439c30f1e0505c60b88e6090bb1bbc807483b8e261d1a3ddc99900664da2172c039271507c63dd82e503e120de41d844c902b41cc3c59076901f20ec37f480ba31247343c591d08fcf20e451047bf851220f430992bf1d6d1ef606794828f770b94140827b164916ae3db81e90b8616aa3dac1470e611c6e41a871a8f3b20d42b48edf11150f7604b82de849b30bc12683dc8f332064a4d47958aaa066a3c9ce0126951dae579841b156d1da602b82c08e5f0eb42b7961a8dfb486ca73437386e6288a370d0b1061e42e2200c40108062fba10ec41b04391b4639e882b050a0eaca4b8e01272d1ab62bf86168c8f0a2430943f787ee00aa306c60d0c8e2bc41d68a5e8c8f0ea41d58a6a8c1b01f455b83af14b1173e2e7944915e1173e2e783ab074a2aca2e7cd3f00f916dea2a81c68b6b16d4a6f83af074e2b222dacaf114d60e8c56a45b38b66103c20a8a728b672a142068ac48aef15dc54e459fa9a20d0419c8c708aef2b0419b8ab68a2709dc0ae91e489bb144c2bb8aa688e7137423945138b3e0ce419a8d4e89bb144c1a084dc8b3f327c1a08cb688e711cc586457795d20cdc58045139ab60cd466144498892144c6b083351991144e92b932e88931124589447588ea544c52f833714ad137619c8ca288eb2de4534833516a111ce555833715d9112692b8af0885b207caeb86d687f74b2c12c839687ef209c41281492249098616e82d9072d094637a924c83c720dc224411fa4ea047c1308b9c823f15bc2b68d86819b078c08f80cd04a209862b48b8e823f078c08f901904c1078e0f180cd04a215a45ba8337169503362b7856d0199078e08f82610ad6078a1edc67109110e4e91283838de2488a1bfc37f0df21bc4813437fa04a1bd4815415f82be33a4697840117d50dde41a88371ab50cbe32a952e86372dbc1d28b78862353ec740430ba1d21be437a924885cb0a2413e8283163d0a6e012835c84eb50e4674426184c22e8a0f0c63903c101ae00f8017059649cc035426196f60cdc5a94251973a2ddc19b8b4e848f0fdc206840f17c9088612c961683e32ddc13b8be883c732e419b8d50819b033465a41e18c761b820afc15f17a60fec66e415f881a0fdc5f04087904e20644128086823f36746ae8337198903366c383371a9900a639293068047008c01480cd023e057c36a85df052a1b542ef93ff259506d605880af04e5057e01480cd004655bc14a811f2596074c0af80511ca6207cadd879d269d057e011811f00520334729956f052a4b2c04081d30da21b4ca84411fa8da008a08ec6a105e10336ab48022818f124424b85830911030605d8272810f19cc16a40718b064b52014c023012e51b2011c0c1004601c4014955d167501c601180cd0182014436886cf0052565c14c8fd500e24e0484783cd13ba4d3caf993bb25da4e842174071804600a459c80cd00460304014959705321b3c84786d127022cf47ea839b25da014440f83cd2c16021ca268070810f0a6440f926b01ae07842f5812b17c609a41ae839880e3014421795f313c215a458c8b2f2bf62cfa013c257294d008e01180c7019a0304013807127a6319c9dd815e80e3009c011811f065e031c066807125ea28bc1284071804e008c08f832f018e030403880871ac245a49318beb1ab609dc0ae8417106a15bc0f193a51a3216f42e08d55259a353c0c18e39036a1ccc43895df1252109ca08850128cd021e03880270046047c06380cd05321154aec811d08420fd46088d2b1a8601f413b818105c6079c1a383d911ae51146d58d7880e3021c013c0270182008c9e980c70442319a013c023023e0cbc06380cd0182009c517916924c609446b18d6117d64fb46ad856f2bf5009e011811f0876031c06688190d860a647ea84552bb20e6c1fa807124d6091c0138d9d1b4634ac6a1807d0be6) (ReplayFast.packedGroup 6 0x1b5c4048462800b17d42f985f71afe12a42fa85f30bee35fc240800488c7127c32484b30b7110b60ad85f70be617d42e88d7e82b71774356861715ea284a056c4a90981002623180088007000c05694fd02b602b4001842c82b711dc0568003124a17c4232815b091e146428b86d709ce13b425a85b10b5e096c1378cdf0a75056e2328477015a2494240849f0a2e1b5c32484b3112e098c0ad44778bf217cc2fb8d69015a000c9be442d8ba214ca056c0030bf217d42fb85f3015a10b46bf8d6d143a157c2ae8269103e13b2216c003015a177429940adab8a17cc2fa85f91ada17dc6bf84650006249450e842d09da09a42b1933d103e1dd4273800989561922002c4e709d2206467f40038b0a11dc2fc85f70be6000c05680051ad235dc28885d32a91001605680030b0a17dc2f98579147634ec6c540038af2161423b8005124a000c2fc85f50bee17cc51d8d7f1ad216246c4873b0942206436b8517001216ec13184e8894317dc2f985850bf235a42fa8d7f147611dc00289250006225c2738263090200242508a110a2e16e434c864889430014001848b00123d7c5058dde893f1f243e6864888ef02b425485f70af217e450740ad8af2284a004c48b1bbe3d7c7d480330cae281a002c0ad0006001400484771c0e287c37789f488ef000c0028009143502b6001800500123d6c00189fb000900263278008800b000c056864f1eca15c47df846711d623dc49080050a0e3df47d685511426147c50840ad894211dc25384bd097e249424f8f5b1e9a17e42fa85f314523a5c0568909120a251448c85c709ee1f54abd449f897a3d342fc85f50be61a2424f8a171209129e25e84bf0006193c49285f90bea17cc2338a0511d623c447680ff11ee24844a28919000a141c27b86e3094e3e347b78f850b92171c2a882050faa26945098bd509f3010c06d44a78bf217cc001864f08ce23b448c84f70dc623c44a288eb251624942fa849f015a1a2451486c11d421f542e344a1894211dc2538e071e9a143c48288f91232289c6e6848b1405129e25084770006193c23388eb11ee001425388fb08ce23b448c88eb2516122c51544a79c1616b47b744a188ee000c32785f90be6128423388eb11da23dc48c800509ee1be476085f90be6000c327846711da246427b86f91bee17e42f9864f08ce23b448c84f70df22814088848b1b7d12860018477097217d42f98e071eb613f47a4848b1b9a289c48b891d1242251428385c9142a3d4a23bc0030c9e17e42fa85f3094e12fc25e853b008213e47ab8f891f6e119c50288eb11e203fc94589450942172404d847689f3193c2fc85f30ae228647a68f5b126224d4945891b128602b427c89fd1d2e03fc1029294894f000c32784a71eae385c50281131da1129e001864f0ae2286470384a7126928ae513850f1ba5289e2fc85f3144d28a62fc85f50bee17cc4d8890127ea13ac6b3857f1ad9289e08884f891f717e42f988ed123213dc37c8df68b5b00dc2d6850e89fb001447d84a792363af42fc85f30df2044c27e40ad8bf217d40568695094d28762fc85f50bee17cc6bf847f1ad928261b78e1093eb17e42f989f509ee246448249fd8bea17cc2e449258cb6282449285f90be63d9450e8a27122e27f427b4a27a51627d450fc4bb1e9928764928e071eca286e1828ebc943317dc2f9954c941324947af89251412000a50bc91909ee1be475e4a15842a148c7204a099eb627ec32d8f64940700147a449fb8bf217cc37784f7123a25144fd49258006192c50489250cb615c423388eb142a248428340099406002250ac8eb11da23dc48c800500123eb47be8fbf0aa2284c508c4c109522842004c5f90be60022509c5f50bee17cc2c28d7e942317e42fb8a0f8be616146b449259412000c32585f90be6249401b8571140e11bc476891909ee1bbc32d8a12924b000c3258a0f0a0e24944788466941f282450784bf0006282432585f90be615c450892ab11da246427b86ef14273eb428f8fbe8ae317dc2f9878908ce56142b84a118c9617e42f9846711da246427b86ef1f5a39542918fbe941f192c2fc85f30cb638943778a0309ed143e2fc85f50a1d283611a8184941717e42fa85af1f1e2664475928b13ea12847e780a3097e387a504c64b141217e42f9846711da246427b86f51db9282632d8fce940f11bc9d585078bea17dc3898506940b17e42f984f914071c8423349fb8bea17cc4fd4a01816a00aa4ffc0b3005527f637a8ebc93f71f7c2e349f7815e02d444b49f58bf217d4346849e800b17e42fb94d480073dac0018e59007217e42f98fd30ca211bc47689190009143e05184a08007000c7b540098dde13da002c4f70df23baa001c5f90bea17dc2f9804513ee38ac7e9865113ea379477586f909ee245c48c88f725162484476846f0006001400484a11f023e54230805f016a00ac0a381451f623c1c38e850e93ef00dc2fc85f31dd6044c27c891911da21ec7e949f58bf217cc4fa84f9123223b467c8fd293eb045c77549f38e3a0d2a4f7c7910d0d27b6333804d11d6541c93d8a4093d7171420a8ba493c720e430849e1a7b618e4a0b49df89ea13cc67849dd85124f2a4edc135026604dcb0c461988821dcc4144297852e18624ecd25905a9158e3bc856293af119428a935a8e570fa451847278e56)) (q (ReplayFast.packedGroup 6 0xae63fd84c882e3080c7e18443087e53d47c38ded054239b40b88e4d0d1a195415c87c91f4a0974132852504790ae6221843f29ea05c472681371cda38541fa82031f861aa46f684c90ff609041ec82bb05720f521ecc443087e53d47c380a3006e195422c8ded0542131a1eac5bd087e1104221843d1902323c64185e50f72322414488d4848310fc21e842a82e33e1c1018fc31dea3ed42948fa50b2e05c2101c65508b210fc220844304063a74a7a8f870d1a39b470a803708d6028c47588f511e24a2c437897f094a550c1208e4d07aa0da41b88efd1e760d64322958287ab24843468ded054236bc219824b1dfa05447d287130272142c41d85a10a0a255c3a281690ec2270c3ed866b29e5092e45782a10e2a04dc4ab883f057618b2120cded054254ac77e871512ae199c7dc42038482092c10142418d1e19546d78ded086639341ec846b07aa090477e43d99c9a1a3c32a8daf1bda10cc17a8efd25560f561b481370e2a00e422c82a111d623d447888af12ae21bc6fe897f0c5a0d34335895302d21d143a381e707aa09dc99b424b82a23bf438a868f0caa11646f682a1087e10f417f8e151f72199c1de863711d622c4237927d1c5e3cea120c2ff05e9080e7d287131f72195422c8ded0cce0ef49c8416189b22e8c25e84d917460584976824a82c30904077832905c20cac159816108860fd459e82c516e2136c97a8fd50842080c594807d07360b6c5b981e7068e09141ec8c1511a61cac4608829286217fc5c844db89b2092c5d144bd867e29aa101c3f5048203bc19482e10656058497a8fd508422ca403e8b7303ce080a1c0c5ff28dd080e1cd82b30eb60e3c5b8834707b2500c1c0416182c22dec101833b14d5080e1018b2901de0c2614695ee84070c241018ba286130584125c33d16f5080e1018ba702c22dec20a824b173e17145b3882f167a025409480bf06122e64b0392928613095c3858e21097e12f42dc420381de47a459e4161974e092c120844313ca136c53580ef05320cac19483090f721edc5b98b9905d217f4101827300ca04ac096803b0056053c0b0430980fa0a645d38b9f0a22151420c824101de0ca4170882f0b8a1fac4cf812b113a02fc1844545935a2ca2288c6a90d6221145d144db867e2e8c26cc2410e11109628881608497092c535833b0e022dea125d0991679090612095c5173d090636a8ba30dbe2e1c40c86c30c0620e42778023084a2e9c12587390b7a17149868b2903f2502ca3d849914d6038c26d8915121621944b7943f0dfe02fc3f282410fb20a3c5bd424b884a2e9c01186d517461b7c5c384ef1072180c2fc88190d860fd43ec8b7b146e1ac44bc896f12e22544489896d1b264b745948b99083e2dcca3f948f0b7a502c5fe84990a22136c26c8b91049615145104739884a2e9c01186d517461b7c5c384ef0d861e64308c6b11149109601186d517461b7c5c384ef0d86109439c86110d5222943ccc287051229ac9768b7a8c23184459484251a951ce6212881913ca16f4a3e8802884b184459480230c060fd421287d916f5184601186d517461b7c5c384ef1072206436189e504fa18442de85c117323684a3e931d0ffe145c3548a210ace14ca308c27d00461b545d186df170e13bc41c86c3114a18444a5895525b2239c4f38b7b0f320fd421093d716e629ac39c93c68f331aa43cc47d9973e1b7c5c386d5174613bc40c86c3107a17cc5b384351d6e3b2440788e511ba16f44a88913292220245d3930d0b8a1f64594895b2816300424c8b910a8a1362404c6a90b7a2794a3e89aa8f9b1c4c09c8e5c8f9311649bb871d273d1d561888ba28e77196415846ad887206044444617906207a42e194708b931f1c40245c78532108422a4573809a0ada201c4190ae5061e201818681830bb405b80c08b770edc2d8c7730f5916b641c89bf09ea38622d4c13f13e5169e854878b215915c62d380ca8ac7130c4dd84ca8abb19543288657249d153604b81da8a974d3c382450faa7a0afa283c36504262f2a27bcebb09ee3d8c2838e6d060a3812283c4f71ec63aec17d8e9489fb17b43ff44f79d7613dc1aa82f71d2905f6012801902f913de797843f04ba099421e956b0852109ca6488aa84330864819821720cd12d623393671c210d2e333837b0d06258493d88af058200341a542c385863774412827104be3b5c38484b509ee132c96f863b0b32130227bced7104a1c241618ddd007e09c412f88a9096b0b6416e832b259602547d042c3827600c416180071f3a3b5c08b807310b223d467c8f5c88d300dc23444a78546028441f42c38bfe1804026804f0585128641785a8893f1c4c286424d96762ec40ae8c32830f0e841a387b90e7a061c45e88cf0499121e4df92bf1389121612c92ca84031d54adc41fd88861b74414400383fa161400141fd8006177430b8002800b175c5ea40038bee17cc2fc80051ad215e42fa8d6d0a22129c2438a35092e000c10081fd005600f425040038bee17cc2fc80051ad217d46b68511000628d42538485093e1532259c03b1401129e2f980050bf217dc2168d688943174429a4477831e119614581d68007197400144638a961fa2228c29908a10016002847f000a10b62bc848c82b712a44504005885a056c2f985f7147617d46bf8003000a274425484c10cb2) (q (ReplayFast.packedGroup 6 0x1cbe20d872e8e031ce422a46e18bbe008c26d405faaea017a335d31d0c921a74194461f905e17141b945f38ade53e22b5c63b29ed11d6395882888c3313c2788c60886f0eac61943358cd60cd41d1839f19d10ce63a587510c910c2e12d83288447088c37c8fba844748c437a923681733f2c924405f81124ffc01f848b00be4bfc04b82d90172088c19c830b241610dc3c68b56886f482c012870b08c224b44329433028a19d48718489035e204c23a433984464bfc16c80b9004a4ffc01f870b00be118419c892d286619d424488131f410ce619c92ff012e4ffc01f870b09163fcc21b92ff012e1c2c19c822305b2122c7d0943700460cac12d81c70ad516c62f284308ad71c0419d879886734ffc01f848b0f190cd65b2839d16f1088e9ff803f09161e3419a848b007e4ffc97f809705b20ce430f870b0446047a19ac05f091600fc9ff92ff012e0b6405c8339066a10de0e282b08447122c01f92ff05b202e4012847f056218ec32e85150a6e14cc506822309890cd638585b1066a1e347f9939327310cd619a861f004a1c2c23884610ad617cc3c68ff3125a4e4c4329433004605141a786752596122412d828f112e53d421b83ad182233240ae86e0886f09fc5e9807d19ba33f463d843703ce060c4e180e1101915ae68483ad073e3674693877328650cd630f870b101215ac6848335073e16ec693456b8e1615bc2b58771066a01f23b8c5bb0f5a1dc467e839f1a4120263858b650f1a0cd219cc3390f1b41843d74339a4160c2c30f870b056219743c6833927263e4219cc89b125a202419c94e2913701f472f833916a60e7c646478d8616482c3c893cd0f1a1bd49224393a4b60e4a448c89b11712196012801b287919ae66a8b6f0752346205cc66b1142118402f803f0056219405c848b1122194423386f111da4a0417d86810cce43c2335c8a110ca02e437886510cd622c2422c6750ee21222335c8a110ca02e4378803f0f221e2497f82dd20c21944245910d0cd63cfc4b2830f11e645346dc88452111224642288909143118402f803f005602e4432865109162284890923f0cce22ac46a868312c2259493d88f3119e02cc8b2830f1e8523563c88789241612c492348ab817222848908667091648fc230805f007e00ac43286510e161a044b288f3119e02cc87288ab22ca1e44187920d05ba308a467c6511b72428a455c8a12242118402f803f00561c2c24580b321ca45941878c2319924f7416e87ae914302e4432865109161be44509123115622c6a8d868691571e443c4910b0962449a450c0b90df2219444ec6510cce5472432c05f08c22274450886522b9228644e911d061e02e491986f911420be484e48a188c2017c01f802b091648d438590e51846025c16e8b51240206bc3c890e109be332244ec0b90e16122c02f84610de20c1417d889d20ba00fc9ee93ff00561ebc8af90e518ce0254a1d489d80be1184432c845007e2244015484580be118401d89fe89630b74a5444a58466579205cc05f08c200fc05c935b06564a3c36c867107b6129401140b988c2017c01f802b0962122c05c8d7d01120c2c385833f1ca63e8404b82dd0c3e295c9058aab035e15bc8718aaf09bf51a43d744b1817a02cc26240b988c2017c01f802b0916211444e84df091612c4230805f007e00ac05c811321520bec448905e8173118402f803f00561c2c2458a97012e0b74534886501721d9c586861f1f41137e9218305214102e623880b90ad62be423f8b008963492418290a68173131426580b9096217a424c80bd0b7a17ac5838b15064a549c556931f1276137a44ec70b017e02cc87280b5015e394c7d0809705ba187c44e88a114d22c3414180d1098217442f495270b7a2c1c58a81e90f6e1074417846326b21ccc3d78b1291430cc466184f110ca225c657489da4860bec8b14865ab62008a19acff3125a047c30f9439066a0ea41d5816116a516c65348ac1073e0eb456985b116252116230803f28b6025402f802b0e160ab4028832b27a60a64b1648418912190425b480f8df21bc48904809997233142b58b528fb30cac94c87c980a2578a2d0c69d0b411e665bc856f1ab51d6e134832a8e73096c1954701a5122c32335c6810cce44243c4910c8c6f194479f462d806e17e632886671cfd0826104813502d516e640f87088b431a4417780b70655161e01c89270a1115ee47a88e88a8b00e49ba452989e22e12288c0230e11141e2b681831082270a282c6d307b5136e077832a89b3162403e44c78b121eba25ec69d13611296100857a852f161c14b44338e2a0d8c1a5442ba6e6059a200c93719f10ff68ee907705fe44ea1ecc295136d0f56333951e86ab0134a6b42bb8b2615320bcc26904b602340bc81d684cb0604a7f895c848f170c94942418482025c0498a888483296404a8b2e82a3054427b417187fa091c2008bde82a30aec0b88efd2a5a054429b417182e23ef412080bf0576099479d83551d3a0f4c1ea4265887e0974132843d084e22ac21443d58576393412080bf087e09741328f3b0476141a15dc1712ad63ef2120c1711f7a532470a4203887e10f47174171887e11041018fc302e2533477e417182e2080c9ee8fc282e305c474e82ff1c2905c60b88f3b1cda0c1c70a4171888610fca7a82031f861aa473681710482) (ReplayFast.packedGroup 6 0x27e478d89ed1ea907560aa80210a0227e40b681d528ee3c4a0eac00702aa01b428089f902da0134018807510a249ecaa381d50b2e2a4c5ac89ed1d320c3c75f4a9380423c5c4f68f4e83ab0084136816d0566097c0aa81d50bfa0b7c59b4a919e5a2a7c72d4a33946617142df8bce8aeb4aac47588af026e2a42215d36108560dbc1b08f0888574d842fd85ff0bfa15d409881370a3a3714784870d0356195c955842b11e208144bf93e9172515d6549857510ce23ac0b492ab153f06ac6f34a939b8a3c240d583c28aeb22bc2ba8a918e2a2a4473745759bce06ac2ba4a918cae4aac1e188f1074e52b2528ca51007200cc6db4a519c8600c46e74a398b7a206c2fd85fd040a08545c9874f14722014a648e0294734f7498084ca8b530dec2d448fd86f619ba16dc53f147223f4a59409981ae3e8201dc27104da097c1338a50804300842ff860126ba00ec246405d842a151201dc021007617fc300935d092100ee010805d05b6162c2de882504e217f43008a9100760264067938909822d6425b83290c82505a548c5bd04e2097c2fe86010ac600640958098951f258c7764a8d9b6e2e246eb48b58ca222d252dcf670de23afa51cc53f21ad24f634e87f90d811c6668285fb0c02277c1998a9c804309c412f8a5b05ba001c6c082a10e761c640268021024a24f47b68eed1c5a194488f493d800e04ec15785bd0a724d84133825f047a28e4546893d042a2a3c75f8ef7021e0da45394a8f8c9e542c4ca810f1d592a367b38e27132a3c1251cc0e50b7a206c35487ff151a3784476928112c63bb475689951bf1008652d82dd0e7600824dec3691379166677682fb1d51008615785bd0a7253242de85ff0bfa18042608599016a191428e80211082124238cc2af0b7a14e49b0800701ca04ec4128de71b9e37143278459007237841b4871511d623c451c895712fe378c34487470cb61c6239dd3dd0b7a17f430085630996006439d4a8d8bf617f475f8e09042a043c5428a7d0b7e29fa545cdcb035a3cf2543c35b14ef006c1584a6f9b8a33e477b4a5d814620fa52dc5bd0bfa180415582a9260a34c2528c9c91bb206ac7274a4f835a06bc6e349ed800e05b4363c9ed19f1038e07186c70d624e32526c2890ad21d843354a49809a004a522cf0506d23f6235dc04d009e004a35bc6b70d761922521c6b90d7e271a51ec22f25291f361b781ab0f9928ee09c850a9473195c3ef8b9b25d528de3c48467146b23c4476897f25024942519cbd10b86340208dc0c9023528c6940953f06f228be34194b900e921fe96c887e80cf281c0eb406380ce018a4d4c5c3135128b641c93ea8a671f143a98a03128e14cc6d086b90a2e1922353ca27047902f605e86a705e128ae1459341047528a607c802a918f13cc46349b9800200340b4450d827214324a4c7b70b7e256c4a4890a8d0f207c3d4435f85ae0d7c1564127819e049a342c6870c421a123c7c0311c451bde37b878f0d0d19c633889b88f2717ac0fc86af09520364261466b87561e4ca4b401d803a19aa3b8c01d0ee10ce600e83388a9700742a54767803a1d9a100c01d040112ce00e84b28d97007436549cd803a2732513c01d2901271e00e89c683eb00740fa43f7803a0fda3dec01d0f7901ae00e806a8daf007436b4a21803a516a50fc01d25f1287600e92b2943700746874a19803a4bba50bc01d2571285600e931c831700740c54a11803a34ea507c01d19bd283600e91f48f8700743e14a0b803a49ca503c01d24e1065e00e8196805700740154649803a1922502d5252875223e09b8715111d185e20a861694071f149f844878512121a49dc1fb127528063e295a682f3162c0bc49ff8cae36e21ecc3b507b1278616c89e080f31db403c49d18ba227424fec0b30e5527ee0018eca93eb00749ad49f388724cca1ebc3a107ad1abe2e886ae921b0e6c4864195874206524f2c41b2c35271621c8d1287470e8c6a4405591be01524dfc3ad1cd126ee4ab88eb1b7126de0788896922b20e448a497592ea030a4d6c0031e6d267e4e78426890b13c47644391890a0e424b8c58d0f5d25beb0083ea8bc30a442f0823c928715bc0df493b869e0fca49ac5890ea624c640b87a68f370fbc1f586a512011b163cd86c5138524a65b286b116d1249e3cf8828924b18a459049178072245a48ec81f0f4d246e01c8139122f56242374219843241c248ac28709ea386a323c83d0c8d244e40c8802886b10d40f494c0921720bc3074909806637c2482c817100523ee19d943e8e2f193c6c246478e2e191a47cc28324111fae3288de10cca4e7a2d6c2870b591bfe2e29344812302449a8410383d21edc2fa82470fd626844cf825512ea040c37f440988124d4a15dc3c50575237621a892911ca365246ac7730f55233e0d7846c91730e6c3d7807c8ed307dc1f54765905e1d92337c66f0ed1094e2038252914b0a1c27a88a4852f177414b48b18bde1322455c28f2841228614a863f876a4b2a00ec63f003a0ac230fc4090c3d226e36387e690cb1084b00932c901b17a42604809876e114a12cc3b70ee60e5412c84568a9718e4321854a8f330a2c9af478d8bd214e23b8c6590cd50dce20483728e431c8427d41ed8b8a09f40f647518cb21b023a5c6970d3220a2370c6e127a51ce62b78181074e4e9a07ec1b501f9)))) (q (q (ReplayFast.packedGroup 6 0xde41ac415f8276001c081800f0586209413885fb0bfe2084392865d02da27a4305835900360cb415683b31b360eec983852b0bda1fdc2158705019a057c3788fc0870f0d2c023810305b6001c09d80e5070e12c40b683971bf236d40188e090ca239d21cbc10309620e5c1808dc0872f05b400380e502762d6435d83011d8a028c22e803505421c9476781391086224c520837901890e1e16d8e2d06023bb21a5c2af1e7238fc22f813906960b6c7018b591e6a028c08182af1c7e011c7a384b11b9600c4008809106ea22dc45e8725104a09c42ff825f000e05b407286bb0542143c425830d112a29041bc8c3506b600948f387051d72115409284dc8697011c7a3865d0e4a040c00782c3104a206c13885fb0bfe099c41083f113d2182c1ac801b065a0ab41d98d9b07763ae4983852b0fee3cf438280cc808f04ec1b8834b1c060b6c74982a3008d0b6e0218103104a09c415893050c760b5c1958900808f17f42ff82af05b655dc09d83710696380ca648f451e721c4c22f800701ca0e1c1de88eb072e011c6e543978bfa17fc08182af05b655dc09d83711e721c4c22f800705ba4f6c79886390fd655c4799434b8bfa17fc08182af05b655dc09d83711e7204e4389845f000e193c072803506963a4c15180a1070e255c44688eb10961aec6e582dd2aea3cc42358f44870f003c161868f0d2a3d1425c8f34869704ec1b88f31020604ec1b88b591e6a028c01a80070c9e4ddc1a593ff1b950d2e00386bb11da4a0447a885911d617f42ff8103055e0b6cabb813b06e23ce409c845f000e193c072825f107e0a846c0838708aa28ba16dc0111de60dc471d41038122040c79682db1e220dc409d42db812217f42ff80111de255dc78d81031e5a1c4c22f800f0586001c072864f05b60d2c9818dff072e3a3c15185431e5612e478b869513763c4a2a1c09102063cb407285fd0bfe004477895771e361c4c22f83bd11d611ac789439784be0f8496584288697003c2f482c285b7040c0488f2d00223bc416d800f05861ff4795863b000e03942fe85ff2aee3c6c389845f02763c4c95588eb077a3a3c1f092ad004a0bca16dc0070122003c161813b0cb63cac78985eb01ca02442fe85ff00223bc4abb8f1b02063cb4389845f255623ac1de87231d1d040e04880111de21c94410826d02da0acc1cb80c5818a0d6a008c01106ca04ea008c09102760da40088f111e8e12c46e58031000e05b40268165151601d442c88f5008f33e479840118276040c0038091001e0b0c1b48f2d0a4a3c6c138826d04be099c00880471e2a059416d89c8808f02449ee8dff006a197400782c30a56024400782c30ff609c413685ff04be099c410860113921eb43ac86431e2655c4244865108de371c52780471bd1040e9ff813b001e0b0c1a5852b04be09c49ee812504da04ec0aa81d702da003c16187fb0a4a001c0728137054a17ec528842b0b2e37646e78da51bae36d4328871d08de23ac4768921250228ec28686830dee1a042a1856d0ad21be437886eb12362e84533820f0205165e00782c3009a15cc31286510c9a38247ac8f670f1e12e44288a5d1e9d15ce02680e50bf617fc2b98e091eb2043c0d6878f14ce298c42c856912ce1a0a2b9c0e51ce910ae0038dc11d7e3b4c026865112f64b9c3c7434b800e0da41a28de706960b5c7438eed08564c0c7168f6d021e15ca215c0e50c96196c5228e711ed90d2e00380e506d20d14a068f6d148a33e44769281151d098600b8a46841714b40ee4091800e0abc09d836f012205b46c0826d10423db46f088f510b2082c9ab826125fd082e1cd8a9113da379a048c13b06de082c410839b0f5209b41598397055e2094138825f25963bb41958b6b1a364cec048803f1f420ac432d870484170e6c410826d05660e5c157825f02ca07643d68b8a82cb003c29582c2807b00f404b8634801f0abc0074021800e182403e400f8b7a1cec29d873b004204ec0b28f6d06de003a0b2c1650e7627e49b0813b004206ac00386511bc200e4215859709162152007c1650e7627e49b0813b004206ac0038f6d1b9e3bdc327878b001e1c541a541d5926e3782010c73b0276001c0108f131bc223c44bf88f510de19442fd85fd13f23cb49b08ef112a60da438a820514661d1a0b2c1d502ca373c15a813b02ca001c01088210f523c4c2d28f6c82cb082c0b24535a7ba37ea0b2c0070ca211bc476928111ea21bc0ea80e5055e04ec21588fd0cba05945378dd10d061e0429a85211472005454645358b7a14d49b08efe947304ec10b858b147129be32e813b055e001c32881d5004216f42ff85fd1b8e3bc401f9577055a3c6c29a80971236162410b8a3882cb04ec003865108de23d44378021026e11b40b28361042a4f746ff48fd800e19440ea80210b7a14e429d93610b2e122c42a8f2d1de221ae1b4936490ab23b494088eb24f60394341878b1e1223f47c14597800e00846e38de71b8a1e2c219442b82760abc01085bd02da14e429d858b001e10ac6e3400f84da008441082af0b7a05b429c9361072a001c9ab800e83ab04ec0aa81d50b2e4d84003802110aa3c4c7788651026e245c236821506d237fc9ee8f2c90ab05540ea859726c200c4036800713da215442c886b11ea29bc524c13706c205a24f6c03100ea056452445978042) (q (ReplayFast.packedGroup 6 0xe40ac852b0a3e11bc7d18f9711d623d44788713027223dc490886f12fe142c24f816b141220ec2a481e904ee06e44388939109a501402984d5130505963028f73000e00ec32880210276056476681af00be0b7478c415f882a2772050c4f5189900ee0508f51004200ec7ac848b1e96003c16184cf1e9e2d6425c8b6d1d323d9c17f8e088143001c01d8f5901423db4010806d0022003c2fd85ff0c0233c4677815f0f163c4c0e98b5d0506060ca17891082bf004401d84d91eb100ee050856710421e9c050803b1ed9028600782c304da097c0af81650142159c29881d882cb12c4010415f804212c405085670022208438187ad00f90566008800f05864dc47cb852526c23e8c0098efa81234a04a8a40578e3a0d3201dc01102be01f2010c09100ae00ec0108f2d001e0b0c138826d04be099c29393610a3e38f477889c91e26293c00940918122208402b803b00423c6c0b281588123015c0108f1b02ca17fc2fd809104ce09c4136825f1392004433f41658076015c0108f2d0e26371c008800f058617c42968f131c7a294432b938b18a604e447588f511e211b493d892110de25fc0d3850d147605ac3a381e91056124423889f10d8a270c02695472a7e24bca8580e10d5905663d5801100f9040e38a837b1cde25f450440218076015c008882102061eac01041038b12003c161851f0076004403e800702761e2c6f38f6d1f6604e4723409180ae003c161826d04be082c99d403b801e0b0c2928057002214ac298803b1b8e36dc6e78dd70b0e376201dc00f058614ac2988a510a4a015c008827104da097c133803b1e363c4c4e48e3d149e2e5201dc00f058614ac2988a510a4a00ec7258f551f4e02441aa81590351024642c857a8077003c161852b0a62294402b825f04da07640088091020601344818e4f007604e4a88410380ae097c136800f058614c429581d914a20244081845f0022003c1618e4f0076134409c846d009e05a431386230c4219544338fc111ee248441f84b908f6143424d8f8a8207097c136800f058614c429581d9012200442ff86010362040c718935d1c8a14fc5af41038022161a048c00f058614c40088e43014206ac284886910a624cc1aa85030e064c6a02bc011001e0b0c13685fb0bfe097c157809105ae001c09d8d8101ca040c01c865102ca015c2958e7503ae376433f81ea80af024409d82d71b02040c0b280070ca200e407282af002239d46f380570a6e376428087891d360d2a02bc1030122001c32882d71b0204ec0b2803901ca39d41cd800f0586147c6eb87130272194401c80e51cea0044237805708da0b9447588f5124221bc51d92a904ee141a0b2c0070ca200e422c82a101ca0e6c008800f058617c46e08da908561aec0b28eed18a6542c47588f511e223b493d892110de21644bf9281171a54fc03a86830d021b240708763034e067c3c389db107e05ac28f81e51d9e4e3c41d87b7093d040e0488ebf04e2209416b832b1b02001c008810329921c1452d8c7b061e3a6416dd48d1201040e0488ebf04e2209416b832b0022097c0928f510e121c62048d305012250346e78e09000e0044412827104be049475f870514b6043c5604091a60a001c22c940d092e039400782c30a56147c0488db51c5a389c7098cf90e2623ac1de8df316b21312048c00f0586125c28f852b027600e422c940d000e0b6c475810316b20e1c35d80911d4a3ebc09c84a68123001ca068459092e003c161852b0a3e0b6c47583870d7623b4940813b007203944b180910272129c745438781ca379c6eb8de31b760d7e38983bc85b733e42358de2820750342624091801e0b0c24b851f281a001c0728dd71f5e33e4476928112c63b3a023c00701ca4c82009c65710d5004600880470206003c16188250ffa196c9ff82b10e12005c4d992cf092100461af8103055e04ec0488011104a09c42ff85fd27fe001c52880e500260acc150832b05b63bb47568ee51b823afc32795770d7633e422c8ecf11d604e43898957077a20fc3448e8b01360bc216dc3871ece0b6c1828e0885b70b6c17d8e98870f040c00380e5055e4ffc52880910aba39d46f1838705b60bec6dd438782064ffc1828db486bf11c408193ff09210d2e2ff85fd1b8a55dc6eb405780ae0a8409c80e508b617f43008de10fd623ac70e8689124220fc286809b093a12dc6ea41ef83de27120b6d2e90cdd057e3c480068123040c023800f05861fec048800701ca05b409d85310a561494136825f09624f740148a5103ae1e040af8e511b9d057e12f8271024a0a84003842b0b2e15cc09c86511ea9024639980110122011c1fa83751176267409d800f05861fec29881030a5609c413685fb04be17f477f853509624f740eb8dc51d5a04940d6810f14da299453387b7105e1fa2050c00f058614ac7ac40478022003c1618047014214949b08f088143011c081801101423c242588dc5000e05b477b80e5055e004471d80310ca233e470e8eac8143206c133838707e20d2c023835f027600d41cb800702be3ecc7548de71eda117c09c82a301421aec9e08cf8872f4ffc081435f870e011c081835f05ba12c4aba85991fb10d7e40d8267070e0fc41a58047000e0394081815f1f6638b47548de71eda117c02194c919f20d7c7ec88eb1d0e49ec1de8a410e1a) (ReplayFast.packedGroup 6 0x92224fc53105f24244008908b206e18c424f444785ee0c04223850f206118c60088605822e423200ed385061a0b6416b81b1003a181416b82c52ad60b64091936d0669181683d901523f23c3c78591f1019647ca00ec2c5059255ac16c82d70362048c00e831b866a111c15d85cf03c70cfca45831a803b0c042ff865b072e42147f1907d206a0c740d18651133200740f187d511e21c3442490888b6b16cc19d8331195210745dd45b38b6618122d3c3030602169a292c52506060c0484345358a6a424227dc491092e160402a439789f60bdc180905883634c1416b81b12606048cab984531f410e0e3858fa0866b0cd4140833d067e2b241cf8ab6850316d419e950c83630b5c02181230ce2305406d9093058e0b14164830d29920b641598ded0e164c0c9ee864b092e159c31881b10cbe13ac46f80fb0976019499c833507060e5a0d8c70b23e640548fc91f123f6045c30087bb050206c2318d4c90e160b5c02181230ce2305406d9093058e0b1416482d9056637b431884470cbe13ac46f80fb0976019499c83350ce616d232fc4970922031c9ae858116ad18c6181870b2416483490b9017022e18042058ac08b6b297c19f8b788b3b0c4419f85b48a6345448a78ffd22aa42dc08b849f8ca2127a292d07b060a47ea27dd07b05f244fa106cffd035642da091c631041a02540918128841b58944958639282e1242091d4c90246010c3188095092201a42928e5724b60b5c2ce870b08a203fc8b48531099a488410684fb290a0bec48f83ad22aa25943424531892201a433c8497018e4d74a428581075a0ea42984631824618c4168930508a20b44a6480ef28360c3407f82b3012a42641628f7503e20e5c1c1870b26064f7432584970ace0cd40d8901487071bd41c141b18e16482c8fc91f10cbe2664019857311ea23b447786290cc622b49408969068606c434286b50cd633521cbc70b244a408c91591fb24b60c443c0868512ca23cc1cb42d185ae4c12106d225204648ac90f925b0419074616b82d103a218e492f467180a24c0a091c12313c219c2339c37f0356438a338c1290086009c09186270e160c0c17b8491125601a416b852508a2395c8b3859d0df2111c338809917d519c620e84051ac64c9c6974123824618c609482d925fd048e07782b31bda010c31882d926ae048cb12863b00a2305436593df141626c40fd80468c634b44077941b0c4e03fc31893048cbf15743dd4631858a0b5c24b83030b12125c2488b57241a482c90b9017240208342668f7e8c4f196cb128625812a5324094462185a6289c50580468c33195439089988c17205c3d44609835a25ec48b88f5001a21643c74065816601940c246058ed629e2300c6f9022e2bba2ffc81f00a2008c34b95e306721ea227fc0390ae50e8e2088bb083c7110c0f1420d8e4233e20f1c25f0ee106c61a183a30d09032e328802f021e1be46dc87bb2a1623d4476800b0096012442d88ad2502246406583430d0a13fc13d83af0ade078c88a88e5041a09520b2c543067e3c0a032c0b302ca08ac03281b08bfb066c02345fb87462b4a24ec94f0f12127447645f18df218da2f6d26f092104ee4e3813a8b53281c13845998f1228d44a74597809a00cc039885110b249ec47a82bf0c4226622c3c25f0c9115ee7d0809527a515ce3288e7e8a87013433380330ca2150a2b6c6512a3915263288e828a8736143408331222114fe02686672a4104ae149812a8a6b1e2c84a4525920202cc320852505d914c665383331ac1149601582d503f60d3c3cd450f86d62adc1988c708a1b114cab7450b944e011a284c1450055141eab9962488c707a43db84628a070e8468b44d9874a01f218dc33b067e33a2188c31106361d5226ac0250ecd13460f2835a896f1a8c25b44cf83fe00aa24fc1ab0f751276940868489370fe43df447b84b6510a23acd6507d911c63b989ca88db0a4c077804688b701940308046885713bc533439799f2487a1c6c64f24f10e1e1b48e6e86ab254c97e8c52869b10f41c7838d04da02ec023434b8ee65542157c28f03ee107c11d4063808e289c1574007800e018a167c0070ce10b0e0038926855f001c8ac40fd800e03f2139c0070e9509c6003879884db001c23a41c3800e070a060c007018107f600381fc83eb001c0fa41b5800e06d2133c0070e4d097e003871e8417001c4ec41eb800e18620dec0070379079600387288373001c8fb41b1800e285a0a7c007029d06a60038a0e80b3001c02c4169800e4a6a0b2c0072509056600386728287001c167413b800e1f0a072c0070285014e0038828808f001c139403b851a1cfa010c0070fde1ae433986488023412c16c8fe4800f001c09d400f8c621d1a003c00711d200ea003c04702b223b494088eb115e00ec00380e50ca21a0402980070dde1be43c080210022003c161816505ba0b647728eed1d6636043fb852500523b3c2d48eac82cb008401f80530dde55d4156865d1fb1011e4769281008e00ea0acc8ed250205940ac803b0cae014c00380e52a024c846d8878b1dca008401f8eb305ba22a20b2c03b0cae014c010848b2ae2197c00386810d061be43c48ed282b300ec32b88ed2502014c00380e50d021be4761405382ca3e6401d8021000e19442458f731b5a05940368011001e0b0c2f8852d1c92))) (q (ReplayFast.packedGroup 6 0x96c32f823d0ffa1b0421489a50c8a0d6c23a465f884e10c426889ce8c6f0744008956b0cb614c449e87fd0c630e0c29c4543a9920044ab5865b05ae0ac400b86310a861ff43fc95f48c63196c00882b10886008c2a7832b064e0bac1f480530c4a05e41e546258ef61ddc324460588860ba41f38a07008d1806333904c8aaf155c9ae4091809e33e4a8588ed067e02422ffc6dd0db2080448e45fd8f4207f419c42b9a6460ae22fdc7570c9117c6579833f1ac516d69e888bd130e0ddc2928f9f0c0252fa292c693067a14922d3c6450efd168631d89b08b2f1e840294559863a0ba42d4454f8b420c9a2a1c01124961f64218825b01e6286229acac9067e3462292c33f15d901e62c48078829f053c29c406784b60f2c0bc858b1436019a286c01107ea0cec19e85fa83cb014c1f981e50efd13ee58b8b0f13ca2a0a26fc9cd047908b60dc822d044e17f224fc443092213ec9ae831f17ba0fa4029446d87ce02ec348444787ce011a1c1c4430d721afc13386488607237c7e241c383860f2c180c7a300a50bde028832a841b110c503846c82d7155c3bf412384ba09bc096411d8f0a05aa04ac9c70f5100760e081c9008d0046008930505564bfc32d82f68023025400e81232126004416f803f0af655cc158409586020074091909300220b7c08e803f012a025c2a78525056218ec02885a704190c0600e812321260044a6482df012a0e0c008812326060b7c04b809500a218ec32594c900860074849830d064e169cab9833506020c0c8fc910723e210ce33386f11ec1047608e832b2532074218dd0d9202e06b49094301a42e442c900920b0c6d06c63c5864f0865048e00e801105ba06c417b865b2ad60ac412180190602479c0914301823a17bc3ec41b185ba00740089303299218ec02881b1136224040fb832b04b60c042f5823e84470cfc2cb822286034c0c02182dd299206c400880510c7624043b3817300390abe2488559092d078e0a985530efd007600e81e308a600441e082dd00460bdc223812386020abc091831b05f245540b2914e888f196c15880190e02479a17bc0110a86111c24f831b060a48ac0b2921e83c70074021850d252a53240d882dd08a506c600882f709be078c0d8816522aa0bec915450d803a004404a942b00464c0ca6493dd09b6143217bc2f7060643cc8b38fff02ca45720f1d02305f63ff20d8d14f05f6487a00ec0110a6a007401f82dd012e0ac431d865b00a206c42a78525041a078c2d3c32b0ece09a405b941f05e506c60d881e3aae615ea00ec53500220b7c00e81e30705111e81183051fc9078e00e801103c6153c40984c50996174459141e380864b1200ec65b299255ac1588019005a00748f381e2863742440b2908a86030bdc180904520be3f7c0b2905c83c73e8437180110d7a16d415781e3061e111a00ec65b0022007450683270c8613ec011401d8cb60ac4186802d2992004400e81e383c6169c18d85f0847708ec84645f1809a165c03989412439169e810901b0be240720f1c9ad1cd63fdc8259113222e032c887401d8cb60ac401694c900220c040f186bd0b66169c00e81172142059484b45a7a09e045c7ee41e38602196c15880190d2200b4ab594c9002214c43e381e308860c3424884970b4e1e943fb802309860b3c12f93428b4f169c2ff801c83c70cec0f1401d9fd63f9c7f48667003917fe2cb909f212e426c32786f91b09169e8278fdd205e4154828811706e252ea29ac0950c4a14d42d394288a870c0c1808fed2152414c84e816582ca0ccc2a145a7a6064f74286c64b0c76240407f80110b4e137c1c9850d1ffa54bc8a745a785ee0c0c8798fff2a5e457229ac01113aa136a286c2fb061e48ac8118717245d137e87782fb2231127e82583052231111e85b9155229e0e5e33384fe816302c406d431b84761812157d0ef05f2412a124c0db004a06d42ac819a83a31b742ff41b1a1ca342a091cffd05f23f9200ec6f90ae50046008801d0362048c0e8854f05520aac00c80450c760bcc15795730bbd0746a068011803a048c16b909300220e0c0d882d7002214942a7801d21260b6409182c5063e0744515820d8e0a0cd20e8c1b100220b1416b801d21260b64091946928ca55cc2928447066a25c424f401183a2196c00e82d721260b640d88123002255ac15882f9060200648f38397041a28ac12441d18362007416b82c9270a074211dc113021e40720e8c11d0bfe0ca429885ef2ad6090a08ec26304b655ac11d401d8362048c00e831b1ca61434a06854f0e0a074400f811c863700740d8812306364e14b1884df08a514c632d81a289bf50342a784df15360aa41558017003218e431d954110ca0bca287c63905a5137e26f82a90556139400b86390cba0b4c404927f0e7a4254182922e89bf105c272431b803a048c2ef870b281a00760d8801d0a9e0c6c05e81b109890c6e16b8453036200742a7831f058a0b5c29282d902460c6c38584478a4a0cd422383052046043c2e782bb0b26137a223c50f0a6a111a18dc7050635143ea34936c893f0c0418185a7215a0db403e431b866a0c6ca3485a7088f25c4a1b401d85ae114c32d82b1003255ac16c82d70362048c159801d23ce0e5c223849e8023048c0d8956b0cb60ac400c91e705ae0e5c22382d90566004481b81ab26da) (q (ReplayFast.packedGroup 6 0x1f1c033830b05ae0c9c01186dd0db20ce47bd40678022019c0a3841f02c200fc16c81b882c3019c0a388ab0022107c97a81890b424c8c9c9830b048a05940b082de831319742b58c0282c308140c4936d1f2205842f8857905720c1401a90172402485c903810f19f2028c2b84189a62e00420b2c0670022051c20f85a1051e0b5c92581b9008a39920a7c5b5029e0c140c4924e829f427c85581651fdd051e033939306160c340a7814705be00fc17b82b104b603bc32594210c0e0b7c04b8f9104da0c148859201242e199c01b846f11da4a04905868084db412483e90850866421a118d2052402405c0489216828f0c7c16c8067029e4e4c185830d088600449688607028e51a432e82b100321cac11882c3092d08c69b680cb888a00441fa8f9104620c140654231a0fa42147f1908719f21bc447a88ad06864c44840414780ce0b64968814f0462051c263814f00ce4e4c185936d060a0c3400883f51f22032e90090171e52485c79380cb2419051e118830500ce0b6418f92d10592053c9c9830b0886511c26394650c7a181c0088f91261e55e413690db2402405c90b8131028e47843bf8cf9241e1c5429e95308463053c263806705b24b44303814f27260c2c153823126da0ae67c8907d210a3f8c84386150de24d74266908126221862153c06705b20c7c96886070592053c9c9830b08860044a32863d04621dfca23826da61e009413642318af24b5c7c890db20fa42147f1908721061bc424e414f80ce0c2c221801105ae0f0401184db0c0e053c12f930708420ae20f1d3230991075e22182cf25c50626893923b02ca40b20a7c067272600449ff82d70782008c221832b01e609b40a7872b031214dc2498267059e156a0c4c06705ae0f04011801127fe4e4c221832b01e609b40a781890af20a9c0eb82f30c82169a0ebc2eb03ae19d424841d780460cac324877525c612420c4c023065609a4008924b056206e43b386390c7a0f840f1414fa8ca18e431e936f0efd04ee923878b248502e69e680b880cf0c2c00880670276108c99185a1116104ee09d814f002210a41ee82e900220f8409d8067029e14944da830b05b20b14163831d0ab22874138804303b62fec15d94370a5608dc2ce413b829e019c145830b00224ffc16b83b9078a492c1188023065609a407b81f503ae399414581f508520fa417483e10886010c981802b0c72054c02985530311019e0a78525136a0c2c00884270862181c1f082e907ce019c09d82df269a00fc03f82b1140e00ac32e84d5102607340a9956d14062c8a09dc30b0a4a053c0338011084e0bac1f08607086226d422182c9058a0c7c19d8045054e04ec3249437046e097c2ce433b863a0b141858525029e019c008842707c2181c4da82b10c0a197419d84d58f5e50dc11b8542867707242ce82370b1a50da11bc3a1075614d2033c2d700224ffc21382e9078a008c19580f70772019a0a7c30b0022161c0a78423264608dc98188b0846f004421193230c7626c445842318022108c99181b9008622c20dcc2b10c76014426a82f2829f161c292830b0886004421483e105d60fa40a781b9002e006c01f8043054e0b7c34a83cb04621e942ff859684630f2c409801108520f9c1748231123a0cac12d8a188463004421482eb0796271c1f483e705d20f8422183010642285439882310992145c34f41b9829e204c008842907d20f9c1f085250b0e0c2c15880510ece0cac12d8269046e06e411e84c502a616bc5914237802208e47d581530a322c8c26041b9802208dc0a384c917fa2c8a0a7c01108520fa41f382eb07c2149419d8587136a0c2c15982d705920b14163831d066a053c0228043054e17c432485e10636271c3a687310a1a436c28f836923be1f7c8f0414f85d200441f089b508860ac4015865d0372053c2cec59d21b5053e00881b9147a08e40a745878a4a0c2c008842708620f8417583e707d21a4c00b801b007e0a9c2c382df10261a541e585fd0ce61a0a34ad5bd0c4a008c3ad83988ce7110c1e58301138e0c8450a89ab0e6208c61188795008d161e34982a70a4a181c008842707d20bac1f0844305920c7c2c386728d2714943038011084e0fa41f0843106160ac432e86731026131459185d709951a0e3d38845092519ce0088431136a0c2c16b82c5066a14343ff90db0a5a16762f8836923c20c1483c4525802203bc17b85250b3a108c73985a18b424c0a2cec59d008650a22cec5250562004421383e91b411496077852505ef00fc16c82f70561149607780111ee210c2286c7af286e16742a1431b850250dc2ce850d0a4a14d20b0c54302c219cc182831a8ce740f47f14543a1b619cc18285428ce7420c3c490848c2b41f48428fe320fe1574048455b8ab61dfa2f8d035060a43622dad127060a4152118c2310c2a0a7a19ec23925290cee2f8833b067a2c520c4c02503121cac0a9805304ce1dfa2a1d3cd242514969e888c510ee14942b785b50e710c2e2a1865b00220ac400c86730cfe074418592ca8cff0b5c1e08023064d19ce29884210d2104be09786728cbf18dc32f8ccf035a0be47f14673a1760be481f412f825e1e2c17c90428cd7422417c914c8cbf451c17c90828c6f40d417c90b48a875254a6480112ad6196c221854303a20b7c16482c50562006c31b832904c6) (ReplayFast.packedGroup 6 0x4dbc24440c78022026402f80791ca6010c95d93dd087a124424b94db05be113c1df94c9000e3eac12480d1047200ac26080c7029614e2063c007008e138c07e409980f2124498186392b1501e602f8fa127a601e4a1440938ffa095a03cc05f27a6031c16f8093008601e47d080110132033c21384910f8e536c03480ed927600aa063c05f018e1104008930300a2024c03c8fa10132009c21387c7139e0e2c02940c780224c0c02886390126017c7d08099004e109c09184970f8e0c040e183cb01da03c4063409380be004404c8430810b1624943407980be3e849e9942905b6017e042938500bd019e23e8abe80bf01e4049812b00be008c1db816080bf024c03c812b03a2004402f88df00ce0c9c194826304b609a407992cb071e05a43fa87c5096e4c1426441d180be110c00887f30ff20d2c01183270652014c12d838f259504ae03c8093114201e4049812b02af16242dd412b80ce017c01193df02560ca412d826301260c9c93f807908860044965838f00a64c1415582a9008a075c20f823d0bb21f4a0a1c58b256d04ae3e4805f06060c9a03cd38500f103de31280528197205c1f2839480f3024c02f80670022177c9ef881900a2008c50a807908520d4423a409380ce017c04985890bfe4dec193409380ce017c01185ed064d021603392fe80bf019c97f809301960a5431f80930196557c033808500461c1402f824524fe00440e88a9b09ca0aa4155873d002e18e432e82d3029d017e00880b30256543c4fe80930196557c011844300be107c4d886410c8a03dc3bf805281ef160c23b405f8022019c04980cb016604aca87955f010a008c382927f13fa02fc14a8443252a005c3d8805f0842014c15389b106561904322826929961dfa02fd63109ca004454d842f0e7a20ac00883f504da0a0402f85c50d62118c61d8c5b074257ec2b4842518ad032e04980850022050c07b80230e0a00440498143019603de12c834b08ae03dc1f0828f0fe210ba065c093019609140428067002249fc0e8815703af58c454d82b91cf21394155873d02ba19748754157883e055a0e8c42102af0aa4155801924ed050e04980670022124424b926f1026050c2c08157065603cc39581d682af0144a818124828749bc01181e3065503de22b83b70aca07aa065c0f7002227f404984970196115c1db87730b0207f424f898c8197124407b801113fa008c065844300a61df40eb40cb810a1c2c033812b24fe008c00880f713fa024c221832b0286074454d82b90502055c147841f0452032c157804683a3110c21080530efa032a0a1c29d069a4e8a07bc1d10022050c19080f7102627f42218491041a2114029420d80ce024c0a181e384b658d20abd6310e5e13920a1c1d10256204c05980930656507494a801700460496092849082574b44049c093010a1c2a092c4970b020f6a049c0670bbe0494077812b016603541068093004d049609280670bbe021400881430846035c2f781e282870044213801107c20bac1f4814305d2019c2ef812502ae0b0c3b995ad03d50ba60a18011024a0fa417583e100ce177c3de82e9103e56b2174c06703d60b0e1e783951b42189215dd2ff02510a4e15482ab002e143a0a1c0670bbe004409280ef078e058419583e9028607420b0c6dd02c1074603385ec824b019c2ef80ef061210c4008408580220aec3fc87f308da1a7403384430d7a1afc04284210d22007c01280f3024a207c01181d1142a2474aa9844f06ae011c39885552abe066a092c44300a60cac312867705a5021615d86bd00ce177c077830900ce0aec35e85df01de0044236842705d20b0c149820d01aa021409242c38022109c1f082bb0d7a019c2ef86bf0ff21fcc34e84430586271c02987a9063e0f1c1cc87bd02ad0b0e35e86bf00221fe43fe87f30886008c370805302b218941c182a704c214e215dd3850a61017e39e801107ea0a0413685c50942159c246805f28d90ae652a833f16750a9e0ac82d285032a5419f8c6084db09f413c8a9484af096c13194b0846f0e043bc86488463140c6ae41b98ec60e8438d41478c8a0bca033d38500cd032e2488bdd26b90316157819a8123099c29c406780220c2c03380cb018a06e40a393930cfe22ac147841f05be008c164832904c60244732802303bb2734194409180460ca4079826904c600440219303046627d4325863d13260d647c8815313ae015411882fb22863fec8a08091229106268a682fb2431051e03380cb018a06e41858011031231f416f82b30592051c0ee8329103201443438a1502c21c946b841dd828e07744e6847b05020cd42c4865e83bb051c9ee84c682cb0bec85a4147936a008ca1b8329046e098c12d80f3028e0594a34847b047a0a04295865e828f004402193030466264c0a341b9819603bc9ef86711ce5062603380cb018a0b5c19380510ce25194008924b064a096c7324147a73a0c6a065c03f05b2186c19340c580ce0c2c00880c5272619fc16f82c90196508412b825b065201443438a1502c24c2421740cb9faa0c34011832901e613e4134825b0196162c0ee40c580ce0c2c008842708621f1c0a38c7d05be0acc164816127be0ca44da826301e60fcc27c80c5098e0592062d30901890596a1b82370a86162c2c2831a82c3008c36c83390d0d051e0088431084e))))) (q (q (q (ReplayFast.packedGroup 6 0x88a0d9c70b0366125c1a8879f2b5d0d4620787a884b3004425641b384b20d4416f81b286a30b7c12c85b906a1136e8198111219512b686890b305fe40ca12cc70b05be4e2437184ad00220962256d0851fc641f401984ad2091135612d84de895b199c842857320f912862ca85ca875312b41d484a116ed0ea61d683a91ab913463e38426896b18f415844ad80fa339c1d78b6289430eac5cf449f82e60894003802a893711bc492857288f70a1c13e8a5288ef195459092ea873f1d3c2fd435187f60d441cf44758192419a0f5c01103d511b61b1807c88c31bbc342432d8dbe03ec19644578cb6017a029c053059e1dfa226c0112362464c183906888971d243118742888f1ac441689a8886b004422544338cce10021a8c351167a0e845984351875a0d42207c76f081d10ae0648906882300448c4440f8eda1ada0a4c14906b90ff636b84e687db303454184f518210fa663184f515310dde41b844d06ee3672198c64506610e461c883e9162213cc6bb43e989de13d457e43e789de226a1f1c38907c6011a004c48100110f6e275935c87070e0c8c643c9867213d429443c78dde47521e2c6ef21a10f0641187a6873f01f461483a7165d0e4658a8d9f09e235ea1c7d0c323460da48b6414da1960dc48e44149829205321c1c6ef231d0e06861919323460be48b6437f902e30021aad0cf23b60da48bd4351873e30f21a6d0c123220da48b54319863200e401b9032868f14bc8e44201a28a277c55c84ef157d06ce10081b306870ebcb1341b38366312219fc41d082233b219dc15d04bd0ce6534842b14c103de22080f686172cec1858c46866b466c183906e866752bc3a2871322e90cc631e86c0863f2434405918d0f12464218dcbf5150213c460540a1a4ba118492e88c701410c66834803521890c2e1d78c668613469c8b991c905f2432a047c603011d0196a6c806480431afc010410386de040a182c3690ae90b3613d82cc83eb0a2c0fa43038022292a180c01125c90bee008849a85f300e41aa412781d6049a04ac83301290bde13e92f285df13cc9e4429b87c218f431d829b05e50566159815885db0da41e442eb8bee26ba174c5c311b90b4e32b84b4859b17d421a42658872099215cc43913b50abe15782b9081e10545e842c394160e5215ccce708362fa2157cc0f1abe103468642a786721eaa0a6c14d008d07fe01281ff12b1065e0cb8560853b525416f4237846e014a140c7c500a509b64cf843082b337b40ac41e383c6141a12fc0370ae211a20fdc189179a104c5eb419387e207ec26883ec81d303a418c40998326026212cd18d230618b487b4257a0da469c8e490cb22e626548e1424993a636e2111c0310f99083632a87df121d074635282ee82e307440b84201965e2ccc1d58b3c83fb0044895918f05fa46020f5d065231e0c1c8c041e3a852075ea64870a83a3104420e84051a65070e0089073060e47620c4c40b082e10645f74169869e10a20b2d12f20d20bfc8d841578ca219348d8414f80224bc2095c01107f90496008939a824718941ca41078ffa16c205dc0bb245901460288d08818f057403e409184be024204cc5150abd025641a882b1b3d023e3ee85c50b7e301a03cc4470181017e13986c080a32e740ae8c0a807b1f449ec401180be055c0b48011007a394c382854b029d00f60b4870b0022014402f857b07820054011c65d098d00460b4815700be008c00887051ca5004601181690e0e01e4028808f012e05a40ab805f002215ec04c8a0525ea108404a8123075a031c1d981070be200f416c8390820f00447d5810702ca436203cc1690e160144047809702d2055c02f857b00f202645028125012a1cf41d6812b056a436a095c011020e4f740c44107a52a02cc20f82ec818f017c00883f50132281404a8123018e04ac1a3895d020e22fa0b5c66509fd05a6a4a805082c319642b586c082af02240284125a7fe0142076c6bf0d721892067c0cf01d9014602881250e15053e36782011ccd049632d82b1002e014428887090da604920a5c4ad112d050e1418942825704ac5708331192d04ae19f83331541042e17682ef003218ec15840c7aa46052a03cd425067e0ccc558405180be01e40638051021604aa09dc5790a7504ae03c805125ea04aa04cd3a9067e0ccc52b4095aaaa3412028c09900a2025409741238276048a097c5e90995025603c80990022031c02f8e530ff21afc35c812f07820252097c079013200443f9843d00461ae435f87f90ffa55ac24882cf01221922091cd0527520574a93409980f204ac0a18157018e017c095812f00f2394c1d980c700be28140288497098a132c05e852b0132048ca128d0527521cf41d690da825f01e402f8e53076601443e4865b2ad614c436089a507b207ac02f8a050ad604bc09d94251a0a1cf49d483ad0cd504be097863682972b4c1988c8a82770cfc19990128257124402f80c71ca6014403c843d29b60b7c1e08497140a04ac26284cb017a14ac04c814f0276509439e8d0482770ccc1bf8223101d04ae32d89b30d8219140b582728247482c37c86f10275031e02881288133026428d90a881330be4182916680a301e4063805f0132394c1d9805b00a103f6958853880a3026402f8079018e394c27c80af016a4c0c028889707660b7c16582cd0922) (q (ReplayFast.packedGroup 6 0x84c1108027085e147c0a983e526de0792244c1290bd2009c110848901ae109c3e387fe89130a640da8b81091213021f7c3ef102e24c46b544a18ca619348ed42c18cce0b02244ca03096e1ffa1c9c39313110a061408bb289070d5c1ac801b096903060e080e5003a133c060447d8ffe1344403447b8aba11ec91c8653246d11ee326864f247511d680290f9009a464c80282b7233d115e1ce83ab1a550e7e26c8cd4871715f40c781d88607170418142cf8cae2e6a139cfd5084d068e63f8d11066e33b20c4d1b123ba45f417c90d081db1c2c00cd40d05ba0062029c0d100cd00667b484970b16062400c816100a61fbc32c83cb08821d3c24880ed04e5014e3f7843d0d720e7c16784908033125c2c5857900a60e2c24883cb03461fcc22082cf0ffa196c98182b1002e00642448a110d72143407b438b8312162c00140538af2068c0c4940d077e000c1d9843d0ffa1fcc24882cf0cb655ac98182b10a72130c00b851700a5068e24b8189281a15e42c5838b0cb6068a1c5c9b3066210f41d9877f08ad068e0c4816103461b044d2838a88c71ae411b438b8312000c1e5838b1ae106ee0dd854709ea14f20c4c491092e55cc15880170af2102a048c189012109ce1398502832b06548eb405384ce014a188d029214a043c8e442858df20c4208cc28527c2046221ac56500f9102e282870887ff160403e43ed821e40ea071c82d01c50bb62c482ec8237004408d4143875a050a1d4c0f9293d0e0620f946a86ef20c421a43218d420c820f2c43f03c9092e1b4824a867f17d44a4431b8b86118a071c4f301c50bb62eb853285d70da444742e988720baa157c27b05d1094e008825281730e6c05c428198ba170463141938326052a10cc97f0895084e16e84968007000c0fdd495092d06568d690cd05f245e20c9c48309c905c618d850709ea0c6c28c8506800750342c2956b0005024619f81fa811f102c1ff84191a65019e0bd81730055000e04786bf0006019c2bc853914ee0242047c0030cb64c0cab34003897e12e403381930766159c2bc85d10bd217ac509800300fa023c100857109d615ec0088171083a11d2047c3310d52023c32d82d70a622832001c067032612e42f483310766084c00184eb072214d400884192345000e0c98067076617ac2f483310426159c2de84bf0ba20e6c0018195292a105c08942138ab6196c54341f18d36521a048c43d12260a04048419388a6019a047c011219641b48cb8213011d05c663f8d11158a05362d68d0c811f2f445e9847b1769019e0b8808f0736159c2bc85390a02053400880672992090c292406780fa0ddc033847d04fe2d8a0a6c1710a7215e4008814d2992090c10c83ed055e46741c091932346430cabb873d094105c625f808f07960de42f485eb00220c6432d85310d82578c0c9838b02e20bb2047c567011e08ec1d48011299207c4292c2190ae108eea648242811f1aa425c85e9097e17ac29883a90022149410084eb0476023c8c0452580fa461c836860d019216021d4c0110ac90abe157840b291613d453c42af882e102c5f4423b8aee01f41d4860d047615d414386c909ea1f9a047c1710b660abcab1808f0a4907c60f88565043201f42c083768b3b193c51b447b8d921f9c141847a86430c84ad0458d8a7214ec2bc851c86ef01f429c853b0a02159c2bc847d19ce2d8c67d83770d66504223ec64716b611f467145878f160e3211dc23b00f9160e07082648acb15942c190d306d6468a2c1c36d06de430a11dc23b075e2d022c0cbcd075e2c722bacce9075e2d922b2d18123220dc4860448189021b6c27341938d3210fc3e78193071711041c582728a87006ca9d86432a810246048851c89f714d410044e58a3613b20a5c02b0a36052a0ddc1bb15dd071e12d81c687e325bc1f887cb06b5127e115849e8227044c27241bb8a862bb20cac4fb012a065413e95fb0c1e2b5c2b28a6c8007000c1f680950aea16045928bd9181e302c5e18c0504fe10e43b183d70d9206ea2c0c4f5050e183c593856517b515d604a819514ea2a145298a8114fa29c414184390ec615d22bdc09515762b045598a59157e2b1454e8abd0ec210e413b85758d9225222b8cbd114e613d45e940679576019c52c432593ea0c9227dc4fb14d506560ca8a668ab7156c86e922706d2478a2b5c579144915961eb894c8ac731ac63185c5176506565888a7f032a2b42140c43d0502174c48243db87b612422a8c55126b9157e16b92e08ab7156c86a837123d9156e1b2836721cd10ce8d391c5201210cc87e42eda346430c8cf919322da193c1764559a33e40148c9843321f105360a691968aab213ca9f45539fe2401c80082f92021152e1938a0d064a207c40c89f5028a1ed22a1c4ef09ea2b9a29ec4f31a8d0ce619c8b8309e62e72047c4f5011d14d61c8873d258514a627084908a4b13d43348ce88a3703d4514406180c213b228cc4ef14f5145e27084888a2325d4461450f947e499c396932a8a1b130c27085628a0f0c6c53f84f317e5140e1678648874b2874998423b98e2329c1d68b4682370a1c08d41b3a8da06ca118c23100fa339c1d28cd2846308c41ce83ab1a51044e11d8113022e3f92272d067232e044480244df940e4cc203cd5a100f112b606c80d1140d103e0e08351836a0612111c78b0c9e) (ReplayFast.packedGroup 6 0xd443288ded2a0a161a1acd3ff002237b41a8866709ee1944220843d1b7a013420094b912110d460088eda867f0d8ca57432583562eb2152d0750222471a133c04d0f1e1e24946838c849700448d8410f821e045c85142358cae54ca103c1e32ad22cea052c4590e2a00c409b82a505f2004c95582e504a6069c0d688eb105622bc052838708c6079c13340e78ca61c54018825325560b943ed87d711d623d4476886f01cd027601c84590e2a04dc11a846b078615143ed87d711d623c413b8207115e25fc1c38463295e0604511876311a6235c46888c104aa25ac1c2809d0d16092a18ac03904a50c463f088fe81cf0be40098277115e118c0f383870e2a04dc152803908b230e407383df0d1e255c05282670cc227ca052c049014a20fa073c7630872060409b82a50072116446988d711a223044c5825512d62fc437d80e70cc21b9434583150d990c3e0f3947f13460dcc4d084a70092095208ec03102390b3e1888111022e41da142c011200901ce67c88f510b223ac93d8667009a551ca9f88b528ee160c039400f801e11da137c011233d09ae01a803100723f9a133c6ad13221bea12ec657026e1c54a614253859e314a11ac6530e8e4d9c235422ba1860bf4859421384264c12112c1ab00ed019607880648407022424a41c988421722093c089024d0716326849a837720bc19f41a9895226da0c2c7530ffd05163859447281903fe25e88b281f30b8c202837c81db4a2c4758c52818320b412940b785161a9a047c09708c901ae00890d280cf0444a974065819a096c13480af01f2019c1a840538376104c1c84007a8d20334020930528ca18ec047860701662404112822b00ca014c16e80c1016e03b44fa802b283a001c2c4806a81db023c0b98606818308ac1198225136202cc0668041018205140a084cf24d60fba060c9f5018200ac3b3941d000e2474035408f830a08cc047822b08a9023e0c28173035201040298523260a0b5ca3494c9030a08d4119880704560894a32864b019a0c940e2804701da3e8407f808f0ed20e241f541c5819a01040c280af093e07142484053830a071498282df019a0894115845b00a507160c280d1019a0614112822b00b2019a0d4c185045608cc112820328ca4c14a3480cd0082072416e82d900b2424c3d781c501a20d640d485090cda2d5a0e4c18501a20334020849f0925061602080cd04224c3c0e48185016202bc0de8496840703340208203016208440c2930f015e06f443e420381a208ac1198225046a159c066804128ea127c0d48492839f23ac47a88ed24f6216451841a3846a201a038c8df012e01c49ae82de81ff467c8d091a3225a464c8cc90f908ce199c18e88ea819b13940d180cd040639b4221843d097e03fa0d1c26f04ba022409640cd84ba187406640ff9f423ad474482fd1dc5033610180ff09ca51a41358823088610f40d185270a5a05442b083c1019a55a423984dd0ad211220d1c0ff1cda3ad474482fd097e3b8a07fc0bf05ea1394a348443087a39b410180ff1f422074401843f08863ba47558ed51d123ad43f183d305fa35045728d45122a326a07fc2031cda02fc17a84e528d237b415980ff2ad20a140d1839b2956578413341a3903a200c21f81a31dd23aac7448eb506ce1f8ca6241a389ee37b40d18f011dde3a3443981cf05ba370a0d1c4f7103a200c18781a30fc61f94ab58fd6861f37b47488f411e1a21cc0e782dd1b91068e221843d061e3a9c1b381a2861f37b421f8443061e0f4c64d428589ee1394a348ded1daa39b474f830f2ad203fc220843d1f8e3c0c6ed92ff05ba3e6c79094ab05091396413870887f31f842ce427181de09c2047c08f09ca33b41fc8ce089cb101c2098cda89b345bc862836923650fae0fb850f07d50c86273832109d11346ab48027079d094e36486b104a50ede1db88d484334aac1b7821911e1103e32c89a52bc6165c0b041c98392103a267d56902de0842207d569081d01e60888078897300448bf44b785ba009a25ac68f0d1a45820cbc579032d12264d8848880d70f2c03583ce891302ec11e44818c161ffa216c47f0859117e24086b70981087e1278105043d0d7e044849686b301fc50e43578c7a18e42d1431d88be0d7a178c8070e561ffa0e3c2f1038d026604c81790a35047638a81370239071e2bf847f038e13b2178c47f05e10bce0448f6885e3207c2bf85b680f701ec97f42a7a8520aea122d2ff048909c697f812c828f051c41c954a828f31844198c62804b0d5c1ac8025028d099e21e8441134d07d652186b9054d070650093f5085d019618e80648183281c13340b7838205d40b7828b04ce007c05b81f50181099e17982f113ea09c211bc267046e1472231c3691e450186a6d806105a90886623866918c1009e7b49429004e010411082b10c725632110c0d7004e0104ab480ff044218d41e582d705620e6440b8da108620244008847487cb282c1e543c78a3a1e32128c0b325a5079637c83c683c31fcc23140798dde14fa013c1292992009c976807882a71be41284079804e04a416b807901fe004423a80d7012101e64cb80278252010c98186390912009c29c8079053204b451085152b3101e601d8430804f122409493030c7618e402181e30472446c14c94210766009c11092d1025a01e45c08a2103c2))) (q (ReplayFast.packedGroup 6 0x41b401a839b234e265432b89ff11d649ec26586a9281a19f416e90fd086640248e285f928ee54bca9f95470f0e067c2888c2e832f12c4094852b0032132a0b6d1c522e60dec1b0816d238206bc3c883b11192232c93d886d13720b020b6c39b05660b7c8b9837b234e05b424591b480530b748c38029012e085a014c2d921fa471416e918702aa07540cb80290fee14ac12a41d58f020b6487e91c50cce07548d34255a38e19348e091a70072034a10bc2dd007e470c10b878120c247241b78243110a469a10bc155032e00a400e807f08a6465c1b5821707fd090e3ef9493238d08ee044933e81a70f54069887a804f006404481e304760d44013423b8112078c248835f136655a42c48579258e0f3a119c49107b6536a116c30d05b501e6017864d00f1048e091883e810b1d743d987351056021473d42298e220ef2113c3c90671082e865836f06c24724014917283cb063c2be945e83c307948e94149871205220eec26309a9074600890c081170a3c04541cf8e2a0da417241bd8cf201a41be41a3a3ba1e2c8ec41918b16063614a818d08f1043e08782a4822f136c08b83ec82f702cc685407fa7ba1fec3fc84ca803b007403f87f70ff251a411d407387be01ca073c3df01cd05d61ef830e813b0f7c04e416f87be34e20acc3df04c9048e1ef82b881ff0f7c12a40f387be222205dc3df130902161ef895a80ff01fc9ee801c80ff17bc26540719bc200c408e401d8bde01c400e808507de00ec97a87d5040a02ec079880713561204211870709063e8407f8b5700fe2d5c981822f045218e410583dc81ff460c8c890c1137a45aa079c01d017602141f780f30fe6524ca4a801702b20b5416f40f380e208ea05dc071003a02ec079901f084647ac12140f380e202ec32d80852992524c5fd801b2b6e4ac4957839502461ddc34d80f2817701c404288072692108c05d93030c7a010c20792af072a0b0c0c880b50a7203ce2ed851c81772fec07e839480e355ac0d1401d80e203fc2f7808507de00744d580bb01e60c9a05dc3ef010a17bc038801d100e03fc991835904661322038c5ef03b9007605d817b017603fc14585ef010a0fbc48981cf044e05bc0ba89f5037a0074038848e839f17bc07f808507de532403fc28b047a2fec131807f268105ee07f808507de153c079c329058e09a40798097074902ee07f828b0bde1a7425e932501764fea07fc5ef010a0fbc0e789ab0db2244c0ee80ff18fa1fb4ab5848881ff17bc0e781dd010a004436f86d5135600ec97a85e703a21a1c5ab918704021afc1a680ff02f6152a0e8c085039e1a1c042801125ea1f545ab919103a246248c1859d2319074604281cf00224bd45ab83ef058e0c8c2f781dd0dbe244c36a803b0bce461c100834d0af208b20e7c5ef03a2073c0f094a30ffd07860e886bd039d07763e3863283a317bc04283ef19d60b149a489050846153a0e7c5ef010a074424081d1039e108c0f082330bde132499181dc83c34bd45ab81cf084602143ea8205002246448609183137a120c8b541d1839e108c2f783ef0a9e0b2431883ef039e108c2a782c70d7e07844e6822c839f02142f7803b100e24143d48002814b1bbc01981c4810b0fac4cd84230bde4d241f782d705ba029421a92f5010a2fec50f83cb081e0e62042c3eb1336108c2f7934907de029421a92f50086021406884ad07c9021616b853925620e64042411d809a199c0e740a587d610e41f783bb0f0210d43ea820505ba0b5c2f784830ffe0bc400881d107be11ec2a9811d06560d54052411da18a46cc8b784d902390cae45a80330c56199c94e910485e326ac193832b01e60bc221cc7c7100110d61f585ef0347068c26543ef87de503421a87f5260a132a21ad40d09f9103e95895b6869b03f41a643efa81a266a1f5c03b0031068e11981a287c7195c629938b11da18ac94143df802227ea13cc19d040a55e2045c1f7083e08fa03fc08b00fe0dca096c279063503ae075812c87a74f7409443c3802218421e0c06b0f16433a0adc6d302b5033606684d08723033425b41e1819a0782013c0cd004d08de0668236871303341f14149819a052202fc0cd00bd08b6066822c803b033400e4385819a116a1bec0cd0c41018e0668062836b03340da420b819a082a0dec0cd03790166066805881cb03340724047819a011a181c1e90605091606b824480430334010408f86ca0d9c0354085879602140474373819a0a2c28543598b1615320afc5c502bd05660ac82de86a303342074321863e1ebc21a42f586f247fa139c2d706ae0ab205ed2a1017a0c8212dc011218504860648bb081df033409093dd01de009c98240ef819a4f740218a2101de096c131930305ea18e41058121092203c49ae92af069e035c1394197a38a461c8e485a5219502968ed90cf226e45ec05291ae81d70d44021812101e203ac24b84910aa2155c0cb935c86a3010c83082f582424c1406684b705bd05463c5806a819b37b41a8801106b23ac40a882f51bea3aac0668e3702064f74774415186a237b400883591d6213dc0a886c71b79054600883731dd205449c384f7006e0d446f683591d62199c220843d012e2d5c3c08e5082a300441ac8eb106e63ba4a968eab06a213dc3288e3706c204dc467805d02a214ac76a437389ee00dc00883591d62) (q (ReplayFast.packedGroup 6 0xa049fa842527ee126462884ef01b22a64ab4889107ce184c35489550392239c4f38c4881b3004406482ef275e50fa05bc08118ce011c5d980d9153202dc9eb40d9818e180c040814718ce011c5d9827d2ad203644aa8a2d03c2183a06cc8e713ce171c62440c7808e2ecc62184050022020463385e901b2312475b80c711ca2a6446d808901c6284462884ef10fa0bea071c0471766180c62e82810606355c05f849909850366621808118ce011c5d9860300520fa4277829918a209c40448a11184a077c62e80bf01f1031e0408c6709ea0d04000408183c62a640238bb3019200449e78c51287e217c96c808118ba10ac05bc41700f902060f18a99008e2ecc0648011279e3144a1f886111c6217c96c86bd04fa1f142eb880507ea3adc62481c91886079c10d8145018d011e05b80d918ce078c54c80e309e231440238c490512180c1bb88e5010210b43c98951112231742df890a81c7036463381e31532011c62482890022007463583770826239476487bf10c616fc2b38c5d092e1e4c0e340d98022180c01d83e90001011e3018047039e2a641f484f102f2319a023c0470232319a023c0b7051e1ac40ec8c25048a2a6414380e5008e512c0fb817e808f0a1c35880bf01b2034425680e318a203ec2d4804702ff310c0fc84071c1e3172072c1d9184a091454c8287051e05fc05f80d901a2038c62886df01f6064c95084eb01ca07cc0de84ab097608fca09832c82ff2cf40ec8c25048a2a6441c828f0c0607b42de85bf18ba07740fc8047047a05fc0aa805b07360f3447c8199112107b6201807c83b31ac4008895f108e310c4bc81f7083e25440ec8a992ad251ec59e85bd0506278a0ecc6c9122a229405f85bd0701073e0f18c6709de4f9462841c780da4c54628411983c62a6400881c700010376ae28c62816f007463540818022062c14581770bd6162c50f81d900da0234040814507360dcc05b8c4901ba02fc41e8118838f13c40bcd31318a104160f18a990c2e1054764934509e2041462882af085a31620adcc6303c62a640ad8c6b082a3b249a284f118a21b4c254926d09ce098c23f889102f21aba0adc1e315321af42eb87c5100a056c1fa848518a1060e0e78c6b1766071c14b8182838f4fb40e7418398ce10ec0008c491b2a23944408b3d082a09ec9f68a9909e631440e38af518b231740c185c3043e0b320e7cc6718d631245d9841518c6158c4f58a992ad2073c6128337268a3b240f0c567112213bc1018c50839f319c5d98c4918d6318c4f58a992ad2158c20a8011268a3b2444884ef13823142063cb3d018e2eca0e5c41d04fa171435883c3102207b2075c0eb025106162bf94f082fb10a400e842681a719440694153846213d40a9417584ea0d0c5b283ab1745054e0a98d1919d20e846b0415388ae0e7a03dc9350bd2061202cc15303c1007e00f801712ee01ec95d805882e74614445912a810b02144ab416d806619546d940e786d2039a0a0c715006e11641b48995026e0c5495582f9039e004c475820f1056067c457817508c503361bf8bec81570a442f2823e80c74c149ee8390806b1ee444184088053004400040278cca1bbc2b94001804e000486591a70072018c01491c923824714328865d057a461c069835321f900a600090cb00c647048d38027238a1e240e7802922e500060138063238247142699187006a4e1c16c90fd234e37444b0927b01560004160837906f649848b940ab80c647042699187006a4e1c16c90fd238a469c6e8896511e655ac97591c6806b134c8c380ab238a47241b180348157018c8e091c523921e2445c406380c6009e01391c480c74ffc8c380632196469c8e280ab22e603348e4878b039d03368c38063219602ac32e803f055a0d4c0b640ab80c600a48654063868e07348e292ff04760b7487e9187036200d610b9172804f469c804803308b23b1c24b849119f2082c47588f511e222bc437897f004e432c01a8733015616f40319173061204dc38a8369039e004c231825d062a039c3c3819f04ee05d2031ccf911ea2164475892124f60e6c0198459068a157c03190fd237e0a840cb804d2a8e04e495194e9056e20fc03a80e104fe07ba055c4970922082c8d3900919f223ac4908027219600d447a885924f60e6c01991c301560d142af806321fa46fc0cb804d2a8e4a8ca7482b700ea03842cd827f138902ae8e187332196469c8b982570e2a0da402182430629018e8ff855f06f254fc87e4035a39214ac9ee8034804f125c1a3820b092e011429191bf0396469c8048cf911e225fc47589210922194439987130b0a15e42c4852d2386090c3a380270c6a05f4987826122e6050473080ab06ce16548dd91971082138c031844f019a0a7a013d1a7201200cc1058497008a148c8df87130ca233e4478897f128a072c29691c304864a743a38205003a009c2e6817322e609cc87e8197137e51da0b9c17306ce465c252959a8417469c8048033230e33e447a886f10b2095486581ab00ea00344dc832506d647248cb807f1ed2082a12ad1872012469c67c88ed250223c44bf8497068e01143c59251048614b48e14217a30e469c328802921960224003906d006e11bc47692810b0e43f40eac2d91cf100a601492fe82db05b487e41af8f160f8a0cbc55519f100d60cb91c32392) (ReplayFast.packedGroup 6 0xb7c95d817d01b20b14505834f05b6032c1f940d9898e2d5a06bc0cf003a024ca64880c819f55a404480290c4e035c3ea80cf02524f740318fd501b24c1416f80a516ae120425d8232814b00440a1918d231e029480140cf819e576407740cf811204a4031804301ae4c0c98282df02fa18ec16282cb0f8e240406741438022460a077d3050575035e04481290112035c07792bd086102163558084827f1bbc2fc4133922e0034484412785360ac2090c12b0b4a096208fc01102c9012e0258133107d046e2cc86b10939046607d870a802f0b5c00b410581f61b02065c0cb0851040e0b4866c81f752542488019036601a49b7840a81f3182c0ff40dd86ca08d2066c74f0661015e09f8056813b0da404e40c1a3b60dbc86740b586de0d8c85f40ad803a3f5410891fc800b1f1400240a182a6173a04cd2c3040205c4113815d075a0742049c0b509f1022e0d5890880f753c42c8858f0005019625984c0808321bc0b3403580f631a40458041013200d2020d5c518c2010401e80650ade2cec2b48c57012601ec634808b040a20bc07d8a97050e0ed461d8c33030e106c39e8c41084a316c090831a806b024cae28c61008200f4032856f16760a542b48c5700f631a404585c501f62a5c143838b02aa30cc01a821d1882109462d4065812601ec63495c518c2022c2e28041007a03ec54b82f7129625b4619841b24aa1edc62d80ad00c9024e0458041007a01ec63495c518c2311c0498b3b061617ca049c08b00f631a462384152b8a31842e28041007a03ec06085670ad2315c0c780cd1d92024c05040cd808200f4ae28c610ad2315c623808b00f631a407d88a7019a10dc0af40cd93820282060c08b00f631a462395c518c21714020803d28ba30ca045cbb1008200f461980c101160eb41d08b3b187605dc0c8408b818201ec6348c330832010401e873d2b8a318407d8a97050e022c59d856f028616fc62d80ad03721e7461d856b18ad02b6ae28c6101f602b2045c0c100f631a461984191762010401e80fb152e5714630828702ee033462d85bf037e159c2f5818d011630ec0c38c40819b0304020803d00f631a4619873d176203ec54b95c518c20a1c0fc85d503ca315c3ce80ad8142037405640c180f631a46198041007a1cf45d895c518c2311c06083ab149a2cec9e28c57019a316a060c041007a311c1d795c518c215bc0ce807b18d203ec54b8c33079e1b44208857918ad026620d8c328083010401440658b8a0302020c09900225714630807b18d220bc07d8a97050e02842c480ad18b61edc07c8bb10242107430b81e9120e0c6c62388790e6624e41db85ab280a30ec28084990a6e13141d484eb00ca0104108814b18464fcc36180e105d2315a07cc099260a566a04cc01100f631a407d8a972b8a318414386a9013203e462d85bf02064f8c623828f00324b2a081cc69083230ca07cc6a9013201ec25786c10032008a04cc0112b8a318403d8c69105e03ec54b8287176204842e289a91a4a268c62d8c4f034a310203dc0990ea6162403d8947003207d204cc0fb02062cec00e95c518c230cc07c82950132310496580fb152e04845d88c33082e0ed400c8c3b020a316caf38906820b5264501409988420264a3c40f9988e040c59d801d17621034ae28c6101f224fc4728863110203ec00e8bb12b8a318454b8121085623ec62d8a11189d040e9b580fb033a007454b812117625714630803d0ade30cc1268417020610440e893350209040eae28c6101f6067400e8bb1007a4d6462d824d0ade051c54b8287079e02646208a1103ce313c10d92db2c5503ee07d8103188d04162c48579007a4dac4918c5682070a6497f80ea81f7004408193bf00762ec463080fb020a31a420a86fe820b318407d803b17621114ab483a31d6e4d1447088e50b8221d44408c5b05da0c2c01d8bb10b82316c07d883d020611141039569186609341e781b70a260744208806d017e148ca03929682071114ab485bd0022177463080fb04420bcc18540fb840e15bc179803c81f30e6c1d5839d007a11c461d40f190ba4032072c63b0c8a1a6c1fe40198c4e0062071c0e527fe4e8c078801123a20c7c04487af01c600a496193ff27461ebc01f848d08fe047c04b82a881c7038c07ac6ef000103c600891da81cb0224245802901c600448ed91b323721bbc33280e50a9241da072c00709fe01aa071c01123b902e605c87af0079005e13980170a8502662f480190391024e23f809927dd017e0f884e7103e017c27380e309d203d43fe809309f2130a071c0190d0e1d7c001405f8cb6017a06ec0190d52174450893f9095227449fb845f18d2308c620805b05c6187c5d840ad8ba202b206cc08926dd0356231916e81930dc485f408f811e0e3a05cd3cd01721042063d1af218a46cc87d810322dd02de0a4835a810300cc2fc407f80fe0682023c81520c900f606e80470102004401e8c49016e060a060c11b1b26093c43f894a807b020463580471766004401e8c6703c62a640648d2502f100f60408c6b008e2ecc20e882f0c06158c13e81cb0d620fa4277829918a2049c138808901e2077c1288c25017e03540608247188631740d484a9007a0ea41fb40b7808e180c040856318d62ecc082815b18b9020606386030102051c6338047176609f400880b70b7a)))) (q (q (ReplayFast.packedGroup 6 0x49eca9f82bf0302030c4b98979118203fc4ae813d013d01ee03d8094804b0f84012810b05360aac9c9817c805304646748085005213d467393a1023233a4042802909ea339c57a8ce5179a509c2238cec81a3039c066c03901b9028e0c28002801f195c0074073806601ca04ec6530139024e01784d680f705dc26f405f81f601ec001401b81f6006a01dc1fb00471614001402180c60eb4049401ba84e14c200ac8b50cca1802001c011000255aca64940d0046017c01080fb00320d6400187fd0a721fcc261805f0d720064a0683590cb6007401180fb0076284400a82b10922006c2708236804303ec00c80cd00420a7202fc01101f653242988001004603ec0b083310032036c06884cd00be196cab586c100120c6434480a3230603b40b940a38632038c051928b11d6314c8d785a52189028e44584a30146415a071d1bd0b4a432206dc019232246cc83b846911ea216432d956b002a01ac80882cf0449008e00c8023002a3da202fc05f01ca1d4206cc9f7016d021e36f80868133438c04c90ce81af05440e84099878a000201dc03b013101ee01d807a81a300ec27d405f8076017a029c03b00a5033e01d817a800f00ec00340038076000a065c03b0421031601d8540818300ec10040b7807613e2058c03b0c0d02be01d80b0815b00ec7d540a180764a5204ac03b01b5024e01d8a68811300ec562408580762ada03ec03b1511018e560803b8076018c153403b819e00ec03e8627132e02241e9407d810a01f4179802908a255a40f181750c4e496a042c451012101f631380cf00fa078c22880290022022405280eb23021074209828d17d501f60148011070501c6830939b02420c0202dc11900690146a4c91dc8097033c9ee8043000e4c0c31e800527fe4c14a6492bb01b6181c025805108fa10c2028c0db042215041df844f076606d409d819a809702bc1088541009606d405b826d077e0ecc062404b889e10c413685e306b60ee414f4049819e4c0c00293ff0022014498283b30c7a532400393dd07ea01248ec91db201a46bc867805b01ce08e48bd821106b50126002930500a20ecc02487d500220b449ff93030c7a53249ee847b019e001c021804b040a036c1088093085e026c1ad83d100e201f412590c521f646948ad916f0cce1174175407d88b2119c47588af251601f4042871508c642bc8598667077902168009171225243d4a978081088e534a03ed0d108c645f2038c06b2366404489d9105097200e46f08459009a0a8c443404b800a4c1402883b3089e0efc00882d127fe0e6ca6493dd08f6033c0038043010a01c403e82a10cce01ac8d990110802378444e804b11d5021611c80db0a82084406281b480fb0b44981863d2992001c03882a10cce01f422c8467113a22d4479873d0e6a223435590d103121514098835a80fb01f412540518faa004400282d127fe53249ee847b019e001c218911b040a016c0388051049646cc03ec7df235901c688191050fbe43fa02dd1d923b61f7c8e940518542119c47988eb08b20e6c333889d116a012c39a888d0d56434480780390239012e22c806b23ba404477386090dca0212024c011000a0b449ff93030c7653249ee847b019e001c02194130c0e049c19e82050312154c0ca87df00d6476c8d980712209001600880cf000e00140e89305260618f431d94c903ae010c9ee918f230600e402493a32826014406d809325d623ac9458173099a016c3ea842f009600041ac809880b7460c8c680f5038901468c1919103a2081411c841f0b3e26f407e916a809300148c18459019e001c9ee91912992463c8c681d108f6010c1fa80492006266407388eb11e223b48b5897f128a4a04093912b0d1e0144102801d047218242cf918b24a208342e6867b0dde191c1de873719d90146a648005231e010c067800727ba05f41e8804923060fd40e891912006039c8b5812722561a3c23d899911da4a04478897f11d64a2c44c930505be0acc01c8459231a10c406d80930faa026c0b981c524a20b9c37687830cf608a40744049819e001c00281d1230600e4a64918f231a4c1416c90f7003f04fc0004005a60618f498280cf00864aec00393dd00920b6400f801d01b60844303800500a209b41ad892d078d014600880cf003e1f54982804905b24c0c31e94c9000e075c9ee80e3015a00ac028916f22f61e2c10c4051860a46bc0d890fa805742bc86781b1217d007e00893dd098e0004024801f260a0b640678043000e075c028805b01a200ac0818b570142062c9a3405b8092016c028d30505b24c0c31e94c903ae010c9ee80cf0862036c303842f01c64e8c27d89f7103e20641fd81fe80934c0c31e93052992033c02192bb000e075c9ee80bf07ea035c00880cb0862036c10880930c0e10bc04d80d90002012c2e8804880970d2c07c4049a746012406091d9201a433c0d583591251012623d80ef0dde012c2d28049158215c4688807d1a060254096404b80d643147f883c11c6a15b424e8b131b3a365c6d186610cc604540dd40498dde16941b091b320223b9c89d84b5097211646f0803303560a8c23b835b11d623b4484804b07b24a040248051164e2e5c4f7876481df43442d291dc81b307042c640cb81a2033c0218007260a0b7c95d822f070a137c015805b019e4f74021930501ae) (q (ReplayFast.packedGroup 6 0x34a02fc01100260c1c0e183f920ed01667f0830705090156008806b1fe2433c08d90c4807b159c15a8496803707ec00940098bd200ec9d685e90012159c01d88070a7602b426540098036002401d8011003a17a406580c500ca003200dc01b0bd20074008906f019657949ee853a803702fc004c03b025d000e00b865b05be003400184910146538433c84c300361a6c294800900aa041403087c101ed00be00193a3020e017a006d4c90026001c0178017000212440348059007a460c80390c5006206ac9ee91b30f16088c1b78461235225944b3855110da215c4668075076200341bc8163010e081406c403d802e004c01e80590086000403380a500f241848c840798fc201248c040678c9a001c9ee805b19f223d4476886f25021a143c580d7003e06ac4dc890880b73fc480880390f160dbc1f14059800e40348d7918d219e19540d58909001a2eb49ee91da807b004c0218007002e00041c180f101321bbc0d591af0caa24240068bad20c2476a017c01700020b7c02d802f2712001c009838301e2026437781ab235e51dc880402f802e0b7c02d8001005e004c37791af0caa019a017c01705be503200bc017200e00f400b80190026193400086ef00b60b5c02c800721f64f7498190c51cfa36148d9863b12c20c344578901225e0b8c01780d480b3006400980010dde016c16b90fb00f241a201ed1af002f0064009856700021954005900d133223ac457800f00ce0b5c00b805a801f000400c80130caa2664478894512fe23d443780331db24f7400382d123b6433c88080d12a5e51dc8bd81150212067c00786e70de613d401e826f0096012410282390b9a016201ec37104121f8412980f30e221c3c05d400f800e433c8ed8019002601f4137803d06e2003a03ec0430092049c23b868f226d002e000801900260e6c377805b05ae002c9ee800700a23fd41cb8ff080a300cc04081c5220a01243f090f880170004377865500fa33e4019808111ea23b40e2904710b64a0408886852a160924028800b2bf6024a03ecff50c5a3f82033d00d20e6019c8804017802e006400091ef00261bbc9488293293202641bc838723b5008608c802080a70464029407782320302031c1191251014608c8062808b0464688403da3b61f841374035860e40ca017c66724f60c74a9f82f52351007e8d991db00d600e401a8565005e006400b8013003e441201ac03d008a0d1401a83f52366476c035803900a24c1400293ff05ae0e6c808910506ea3f340cb86fd28ed0146354812a808b00d403584b906c2464400c812b00d60d848c893ff202200640098035227646cc8ed865108b20b44882866726ee065c4758349077900d6035802509720d8409b919105c246cc8ed865100d600e422c801927fe004c8088035220a0a8402693770bf23f34a97890911d61b94376827f035a49ec41f81972a8e037c1eb88a3062d00d608c80190026476c16b80f5006900f601d8012805f0e3c04780c90971008e003802311b1004e009802f201e0754017900f0026001c83a91b1006e134c8c79103007a473c8ec8fcd0a5e068a01ed103005e403c009800720ea46c401b84d3014e463a017c013005e197402294ed007a463a017c02f0026068c8c79291008b440c009800720ea47648d88157010a54ba01ec02f23b2004c3c881a30a5e473a017c013000e41d4017804523b23b848d8815719f223ac47888ed113225fc940803d231e1b1c72894b50d0a440c314862b0cc619848db806900a2477403e917d0a1201dc04d91390e8220b40468111113e05bc3dc82e6811b1eec13c825e80fb01448ee91d9236233e401e918f11e225fc0ab833e80ef01448ee8013000e41d401791b123b200f48c78e510c56011409391a106da0b4a028d469002500f68d88013000e41d4017804523b200f48ee862f1f9a440a01ed1d9236233e4476928100260e3494891028027476403e8157002646c422c803d21a2403c018937711d649ec028917d002e440c150804d1f9a54fcaa3808528ee0de418680e120ea069c03b82db02b220fc054913880a3055c00991b121a24ddc807805123ba23c44bf8ee1012a03341b494c720ea01248d040518e66055c00991b121a24ddc47a885911d649ec03e8459007a0e6c80780311dc2014488182a1009a3f34040953f2a8e02143c7807510660de43b1830d01c241d40cf81a700ee1e5c16d883f131e44e405480fe80a300f439982d700a101f601e808d05ae01f4982907480fb00f4009900f011a0b5c0ab91b100fa434204ac0cd028101f6a8587bb00fa002c19d408d82ae004c8d8900f2a5e440a03bc139026e472c8ff917c807b4344009900f231e06ac01891b1012a23d442c807500ee003419291dd27ba043a009d0d10026027c8e791b1007a4ffc8c7403d80724764069823b2205004e04b8013239e074c2c9918f007a030c0d14013811a025c8d8819d21a2527401c91d910f623b4940856723ba02e43c48013057a0e348be83572205030e04b94a8814f034c8ec409fa5fe46c486891d902ae0b7416c918f2206122c00091b7013e22544798094813f199c01c866f08de23ac47688f72502029c73e932109e60e841d38240812b46c4868803923b2055c23740858cce04040868111005e01341508ee102ae46c422c8e51133217e4484883311d6) (ReplayFast.packedGroup 5 0xae008822b225e3fe48988655009e022a013c01100260084006801500860e6c97f809701060024008800105fa009c06780bd2126289c0558052804f0044115912f226e44c401c802680430034008825b232a09bc8c9839302d5003600a848b0022003200ac0110026006c00a802b005a00842458059035600c401a907320ce19341b58001089a1bbc4cc81c511ea107402040358022004c00d848b060e09bc32680110026016408987bb089900b60088013002a00b40e18319089a009c000402d8022419c1378665089a0e4c2a4402b802200d412d4021802241ac1839194802b008400a802d007d00860158015804201b400a402184b2009400880130736433c01680d700ae01ac05a8036802b006c008801300ba005486281cd00bd0056008801b056a162c00a80110036004c2c580650041017600880131fe2053c8069469004a015c80890010f160d8c01b403f80ae004401f814f004a017201fc155007e0044135805700261284030806708d623d44378a4900d20c04012917a80d305542d28909003e26e2033d0730b4a41da02ed001060a404202bc01100c246bc08f91b3004a1e2c236916e805b018400d80110cba4184295807f005a0174803811f20d243148d6916f03560d8409b8a4910ce22bc94589210a4246a43748057234a0f44991405d8022004c32a805d206600847f8819d022e1eea02ec01100c2006c295801320c200b497588f510de195432e807f00ba00fe0d5803e80bb2924831900122f20854099403f8022006c01592a5200e3f840a7802520020d8409b8305202214ac02e900a8057004418c839b00c2004c01f82b525fe0b640388001004a031c01580b5060a06bc8bd402ba3b604fc88240218022096401280211fe20ad4015806a8043004400990c508d623b494090cf0002026408b802108c1019600d852d281101862c4801a806f194c00d8011006e2604479846b08de00cc7f040378ca60044a57844b06661f7c28f91788037125c00d8037008f025c97f401b802241bc00d81fb00260bfc89a8497007e4ffc15a812708221ebc18f91d108da45da00dc01100c2006a00ad07304764ffc245804700290186008833480bf1aa401b801111b246aa015cff104764ffc01581d080b3004402c403d8356018a01bc03d0ace00440fd887d007e08ec9ff831f006e41948c1918d1fa243da01bc01100be00dc8d9811f235e43ec09381b122dd00de0088013006e41cc83b90470b3a1ac444e40378022004c250803708d601848ed8fcd22090186476928111e225fc0088013067e0184180812722f5018634286b10b39017e008844d00be419c13790f9006e))) (q (ReplayFast.packedGroup 4 0x6982800505ae4ffc981863b00225324009801d004200047f890cf215e08ac026816d045a2e32010c0112022476c88291a3009a05b45c682fd061a240489d400180721164982800505ae4ffc981863d002253240098043002a002400692ab11d623b493d92810002032c05b80b1015e026c0108063004e09bc14290f908ea44b42ac81a700de0a840cb8b8d0626048a013c011019a0bf4048912907660fc41ae4001a55623b494088eb08b24c1400282d727fe4c0c32580112992004c00a8009040a0be4000802100c6151409a802905fa44dc7fc802721d900a6137828521f2009e0d3807280430dc413790f9225a199c1c687370779000695588eb24f64c1400282d727fe4c0c31d801105b626c418681f7015600041b8826f050a551c87c4001902601dc0004005802253240098043003a0054004800d03a246448c18005231a46042b281fd06221f8405093a1008a02246869093090e00a200ec03b27ba006c29584ca802b011c2c5801b0426076a006c03b0736005400280110736003419093dd0029003601380110026008417e800d002a010c01580a10166081400e802d1fe2431c86290cf006619947289061078100b600a8043073601ec008801306d600b401e9006805b00540218011002619549bb88f5008206ac806906100b5) (q (ReplayFast.packedGroup 3 0xa002c0110002006c0028009a7fe005a002c0110026000400e800d1d5e07448c8906503d6049417f8025013a45aa000c01d002253249828013000a4ffc16b800100960124102823900424d5447588f124f625140048ff1219e42bc02a90cd00a20cbcaa385ad0b99002600880052606007400094c9002600849aa88eb24f6012402593a1040a4c1416b93ff0c960054004800b2022007c8ed910500a21824197814d2a8d002e01080010092001400893ff0016003c806400ba7fe00442ce800a80430044002801d260a0b5c9ff802080034c1400282d727fe004400e8001004343148d99007235e43ec13380172355) (ReplayFast.packedGroup 1 0x1000e008c00d4001801a0044000801b000600248c140038002006c00e8011000a0064a4a940d005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39690 : (runProg 6 (evenMask 217) (s39690,get4 s39690 0) p39690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h82 h86 h88 h90 h100 h102 h104 h106 h116 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s39690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3225 u128 128),(R Z6793 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z659 79),(R Z4244 u20 20),(R Z7650 u98 98),(R u79 Z659 79)⟩,⟨Z1506,Z5181,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6058,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u100 Z176 100),Z3456,(R Z6975 u104 104),(R u100 Z176 100)⟩,⟨(R u15 Z764 15),Z4765,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1797 100),Z5431,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6286,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨Z354,Z3651,(R (R Z7317 u88 88) u116 116),Z354⟩,⟨(R u22 Z1090 22),Z4891,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2083,(R Z5577 u90 90),Z2083,Z2083⟩,⟨Z2885,(R Z6438 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u15 Z518 15),Z3848,(R Z7501 u88 88),(R u15 Z518 15)⟩,⟨Z1363,Z5031,Z1363,Z1363⟩,⟨(R u100 Z2276 100),Z5854,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3071,Z6599,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u127 Z3258 127),(R Z6836 u116 116),(R u65 Z25 65)⟩,⟨Z696,(R Z4413 u90 90),Z7703,Z696⟩,⟨Z1530,(R Z5218 u20 20),Z1530,Z1530⟩,⟨(R u49 Z2509 49),(R Z6092 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3538,(R (R Z7019 u104 104) u116 116),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4801,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),Z5459,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),Z6335,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z380,Z3697,(R Z7381 u104 104),Z380⟩,⟨Z1171,Z4915,Z1171,Z1171⟩,⟨(R u106 Z2165 106),Z5640,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2943 113),Z6478,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z568,Z3878,(R Z7520 u88 88),Z568⟩,⟨Z1398,Z5053,Z1398,Z1398⟩,⟨Z2312,Z5871,Z2312,Z2312⟩,⟨Z3101,(R Z6648 u104 104),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,Z6899,(R u65 Z66 65)⟩,⟨Z721,Z4703,(R Z7828 u104 104),Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5255 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6131 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z249,Z3575,(R Z7083 u88 88),Z249⟩,⟨(R Z941 u20 20),(R Z4823 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5502,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R Z2801 u86 86),(R Z6367 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z434 65),Z3741,(R Z7424 u98 98),(R u65 Z434 65)⟩,⟨Z1202,(R Z4952 u90 90),Z1202,Z1202⟩,⟨Z2192,Z5704,Z2192,Z2192⟩,⟨(R Z2986 u42 42),(R Z6522 u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z595,(R Z3995 u90 90),(R (R Z7547 u88 88) u104 104),Z595⟩,⟨Z1438,Z5097,Z1438,Z1438⟩,⟨Z2352,(R Z5976 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6684,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3395,Z6944,(R u65 Z126 65)⟩,⟨(R u79 Z747 79),Z4743,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5307 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6238 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3616,(R Z7135 u98 98),(R u15 Z308 15)⟩,⟨Z1023,Z4846,Z1023,Z1023⟩,⟨Z2015,(R Z5531 u90 90),Z2015,Z2015⟩,⟨Z2855,(R Z6393 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z476,Z3793,Z7467,Z476⟩,⟨Z1291,(R Z4974 u90 90),Z1291,Z1291⟩,⟨Z2238,Z5750,Z2238,Z2238⟩,⟨(R u63 Z3024 63),(R (R Z6560 u98 98) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,Z4100,Z7576,Z618⟩,⟨Z1478,Z5135,Z1478,Z1478⟩,⟨(R u106 Z2387 106),(R Z6020 u116 116),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3195,(R Z6717 u88 88),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3232 63),(R (R Z6799 u88 88) u104 104),(R u1 Z7 1)⟩,⟨Z677,Z4320,(R Z7668 u104 104),Z677⟩,⟨Z1510,Z5185,Z1510,Z1510⟩,⟨Z2468,(R Z6064 u98 98),Z2468,Z2468⟩⟩,⟨⟨(R u100 Z180 100),Z3463,Z6981,(R u100 Z180 100)⟩,⟨(R u15 Z768 15),(R (R Z4770 u20 20) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1817,Z5439,Z1817,Z1817⟩,⟨Z2700,(R Z6294 u88 88),Z2700,Z2700⟩⟩,⟨⟨Z360,Z3666,Z7338,Z360⟩,⟨(R u22 (R Z1101 u18 18) 22),Z4896,(R u22 (R Z1101 u18 18) 22),(R u22 (R Z1101 u18 18) 22)⟩,⟨(R Z2105 u42 42),(R Z5581 u90 90),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),Z6448,(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z539 79),Z3859,(R Z7507 u88 88),(R u79 Z539 79)⟩,⟨Z1370,Z5035,Z1370,Z1370⟩,⟨(R u106 (R u100 Z2282 100) 106),Z5858,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3085,Z6611,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u127 Z3263 127) u128 128),(R Z6868 u104 104),(R u65 Z32 65)⟩,⟨Z705,Z4460,Z7725,Z705⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5222 u20 20) u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),Z6098,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3545,(R Z7034 u116 116),(R u1 Z211 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),Z4808,(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1899 102),Z5463,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2753,Z6348,Z2753,Z2753⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3716,(R Z7398 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1179 u88 88),Z4919,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2172 106),Z5648,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2953 113),Z6487,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z577,Z3882,(R (R Z7525 u88 88) u98 98),Z577⟩,⟨Z1406,(R Z5058 u20 20),Z1406,Z1406⟩,⟨Z2317,(R Z5898 u88 88),Z2317,Z2317⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6663 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3324,Z6920,(R u1 Z89 1)⟩,⟨(R u15 Z727 15),Z4716,(R Z7846 u116 116),(R u15 Z727 15)⟩,⟨Z1629,(R Z5266 u20 20),Z1629,Z1629⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6144 u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3581,(R Z7087 u88 88),(R u22 Z261 22)⟩,⟨Z950,Z4827,Z950,Z950⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5506,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u63 Z2815 63),(R (R Z6374 u88 88) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3758,(R Z7431 u116 116),(R u65 Z446 65)⟩,⟨Z1239,Z4958,Z1239,Z1239⟩,⟨Z2204,Z5729,Z2204,Z2204⟩,⟨(R Z2991 u42 42),(R Z6535 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z604,Z4005,(R (R Z7551 u88 88) u104 104),Z604⟩,⟨(R Z1442 u90 90),Z5101,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5986,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),(R Z6692 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3413,(R (R Z6949 u88 88) u98 98),(R u65 Z130 65)⟩,⟨(R u79 Z751 79),Z4748,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5311 u20 20),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2606 49),Z6248,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3620,(R Z7170 u116 116),(R u15 Z320 15)⟩,⟨Z1063,Z4853,Z1063,Z1063⟩,⟨(R Z2025 u104 104),(R Z5539 u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2865,(R Z6398 u88 88),Z2865,Z2865⟩⟩,⟨⟨(R Z483 u42 42),Z3813,Z7488,(R Z483 u42 42)⟩,⟨Z1298,(R Z4978 u90 90),Z1298,Z1298⟩,⟨Z2248,Z5824,Z2248,Z2248⟩,⟨(R u63 Z3037 63),(R Z6566 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4119,(R (R Z7615 u104 104) u116 116),(R u15 Z622 15)⟩,⟨Z1482,Z5144,Z1482,Z1482⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6030,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3200,(R Z6724 u104 104),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3238 63),(R Z6805 u88 88),(R u1 Z12 1)⟩,⟨Z684,Z4360,(R Z7679 u116 116),Z684⟩,⟨(R u22 Z1514 22),Z5190,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2478,(R Z6076 u104 104),Z2478,Z2478⟩⟩,⟨⟨Z184,Z3498,(R Z6989 u116 116),Z184⟩,⟨(R u79 Z788 79),(R Z4778 u20 20),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),Z5443,(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116)⟩,⟨(R u49 Z2712 49),Z6306,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z366,Z3684,Z7344,Z366⟩,⟨Z1135,Z4900,Z1135,Z1135⟩,⟨(R u106 Z2110 106),(R Z5585 u90 90),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2917 49),Z6452,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3864,(R Z7511 u88 88),(R u79 Z550 79)⟩,⟨Z1388,Z5045,Z1388,Z1388⟩,⟨(R u100 Z2286 100),Z5863,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3091,(R Z6620 u116 116),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3268 63),Z6886,(R u1 Z37 1)⟩,⟨Z713,Z4548,(R (R (R Z7751 u98 98) u104 104) u116 116),Z713⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5231 u20 20) u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2518 49),Z6108,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3559,Z7063,(R u65 Z225 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z4812,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1906 102),Z5486,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u22 Z2768 22),(R Z6354 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z406,Z3725,(R Z7402 u88 88),Z406⟩,⟨(R u22 Z1185 22),(R Z4924 u20 20),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u106 Z2181 106),Z5661,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2961,(R Z6496 u98 98),Z2961,Z2961⟩⟩,⟨⟨Z585,Z3886,(R (R Z7529 u88 88) u98 98),Z585⟩,⟨(R Z1418 u20 20),(R Z5070 u20 20),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2339,(R Z5942 u116 116),Z2339,Z2339⟩,⟨Z3124,Z6671,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,(R Z6929 u116 116),(R u1 Z100 1)⟩,⟨(R u15 Z735 15),Z4728,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1653 u88 88),(R Z5290 u20 20),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2544 49),Z6156,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3591,(R Z7093 u88 88),(R u102 Z282 102)⟩,⟨(R Z966 u81 81),Z4834,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1980,(R Z5516 u90 90),Z1980,Z1980⟩,⟨(R u127 Z2837 127),(R Z6383 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3762,(R Z7437 u104 104),(R u65 Z452 65)⟩,⟨Z1274,Z4963,Z1274,Z1274⟩,⟨Z2217,Z5741,Z2217,Z2217⟩,⟨Z3002,(R (R Z6544 u98 98) u104 104),Z3002,Z3002⟩⟩,⟨⟨Z610,Z4032,(R Z7560 u88 88),Z610⟩,⟨Z1447,(R Z5111 u90 90),Z1447,Z1447⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5996,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3166 127),(R Z6704 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3432,(R Z6955 u88 88),(R Z163 u36 36)⟩,⟨(R u79 Z755 79),Z4753,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,(R Z5420 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R Z6256 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3637,Z7302,(R u79 Z335 79)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4857,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2039,(R Z5562 u90 90),Z2039,Z2039⟩,⟨Z2872,Z6404,Z2872,Z2872⟩⟩,⟨⟨(R u106 Z489 106),Z3827,(R Z7493 u88 88),(R u106 Z489 106)⟩,⟨Z1307,Z4989,Z1307,Z1307⟩,⟨(R (R Z2263 u36 36) u42 42),Z5830,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3050 127),Z6572,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4185,(R Z7633 u98 98),(R u15 Z634 15)⟩,⟨Z1497,Z5166,Z1497,Z1497⟩,⟨Z2401,Z6042,Z2401,Z2401⟩,⟨Z3210,(R Z6734 u88 88),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3254 127),Z6828,(R u65 Z20 65)⟩,⟨Z691,(R Z4392 u90 90),Z7687,Z691⟩,⟨(R u22 Z1518 22),(R Z5211 u20 20),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R Z2502 u104 104),Z6084,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨Z188,Z3517,(R Z6996 u98 98),Z188⟩,⟨(R u79 Z792 79),(R Z4782 u20 20),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,Z5452,Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R Z6312 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z374,Z3690,Z7351,Z374⟩,⟨Z1154,(R Z4904 u20 20),Z1154,Z1154⟩,⟨(R u106 Z2116 106),Z5605,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2929 49),(R Z6468 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3874,(R Z7516 u88 88),(R u79 Z557 79)⟩,⟨Z1393,Z5049,Z1393,Z1393⟩,⟨Z2301,Z5867,Z2301,Z2301⟩,⟨Z3095,(R Z6636 u104 104),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z3272 63),(R Z6891 u98 98),(R u1 Z44 1)⟩,⟨Z717,Z4640,(R (R Z7767 u98 98) u116 116),Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5236 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6116 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3564,Z7077,(R u65 Z233 65)⟩,⟨Z936,(R Z4818 u90 90),Z936,Z936⟩,⟨(R u102 Z1958 102),Z5497,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2787 102),(R Z6360 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3733,(R Z7409 u88 88),(R u1 Z415 1)⟩,⟨Z1192,(R Z4933 u20 20),Z1192,Z1192⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5696,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z2972,Z6512,Z2972,Z2972⟩⟩,⟨⟨Z590,(R Z3983 u20 20),(R Z7538 u88 88),Z590⟩,⟨Z1428,Z5090,Z1428,Z1428⟩,⟨Z2345,Z5968,Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R Z6678 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3359,Z6934,(R u65 Z115 65)⟩,⟨(R u79 Z743 79),(R Z4737 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5301 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),Z6167,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3596,Z7116,(R u102 Z291 102)⟩,⟨(R u82 Z999 82),Z4838,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1998,(R Z5520 u90 90),Z1998,Z1998⟩,⟨(R u127 Z2847 127),(R (R Z6389 u88 88) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z462,Z3767,Z7443,Z462⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z4967 u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2224,Z5746,Z2224,Z2224⟩,⟨(R Z3013 u90 90),(R Z6552 u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z614,Z4048,(R (R Z7564 u88 88) u116 116),Z614⟩,⟨Z1468,Z5123,Z1468,Z1468⟩,⟨(R u102 Z2383 102),Z6012,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3185,Z6712,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3451,Z6959,(R (R Z167 u20 20) u36 36)⟩,⟨(R u15 Z760 15),Z4757,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),(R Z5427 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2636 113),Z6272,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3644,(R Z7309 u88 88),(R u79 Z344 79)⟩,⟨(R u22 Z1079 22),Z4880,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5572 u90 90),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2878,Z6416,Z2878,Z2878⟩⟩,⟨⟨(R u106 Z500 106),Z3831,(R Z7497 u88 88),(R u106 Z500 106)⟩,⟨Z1341,Z5009,Z1341,Z1341⟩,⟨(R u106 (R u100 Z2270 100) 106),Z5835,(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨(R u127 Z3061 127),Z6588,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4224 u20 20),(R Z7640 u116 116),(R u79 Z648 79)⟩,⟨(R u22 Z1502 22),Z5171,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6048 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3221,(R Z6779 u88 88),Z3221,Z3221⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3226 u128 128),(R Z6794 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z660 79),(R Z4248 u20 20),Z7655,(R u79 Z660 79)⟩,⟨Z1507,Z5182,Z1507,Z1507⟩,⟨Z2454,Z6060,Z2454,Z2454⟩⟩,⟨⟨(R u100 Z177 100),Z3458,Z6977,(R u100 Z177 100)⟩,⟨(R u15 Z765 15),Z4766,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1798 100),Z5432,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6288,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨Z356,Z3661,(R Z7318 u88 88),Z356⟩,⟨(R u22 Z1091 22),Z4892,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2095,(R Z5578 u90 90),Z2095,Z2095⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z6440 u116 116),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z519 15),Z3854,(R (R Z7502 u88 88) u98 98),(R u15 Z519 15)⟩,⟨Z1364,Z5032,Z1364,Z1364⟩,⟨(R u100 Z2277 100),Z5855,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3073,Z6600,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3259 127),Z6837,(R u65 Z27 65)⟩,⟨Z697,(R Z4415 u90 90),(R (R Z7715 u104 104) u116 116),Z697⟩,⟨Z1536,(R Z5219 u20 20),Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z6094,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3539,(R Z7020 u104 104),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4802,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),Z5460,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6340 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z390,Z3701,Z7390,Z390⟩,⟨Z1174,Z4916,Z1174,Z1174⟩,⟨(R u106 Z2166 106),Z5644,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2946 113),Z6480,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z569,Z3879,(R Z7521 u88 88),Z569⟩,⟨Z1400,Z5054,Z1400,Z1400⟩,⟨Z2313,Z5872,Z2313,Z2313⟩,⟨Z3107,(R Z6652 u104 104),Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3319,Z6900,(R u82 (R u65 Z67 65) 82)⟩,⟨Z722,Z4712,(R (R Z7830 u104 104) u116 116),Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5256 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6132 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3577,(R Z7084 u88 88),(R u22 Z250 22)⟩,⟨Z943,(R Z4824 u90 90),Z943,Z943⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5503,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨Z2806,(R Z6368 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z3745,Z7425,(R u65 Z437 65)⟩,⟨(R Z1207 u20 20),Z4953,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2193,Z5705,Z2193,Z2193⟩,⟨(R Z2988 u42 42),(R Z6524 u116 116),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z601,(R Z3996 u90 90),(R (R Z7548 u88 88) u104 104),Z601⟩,⟨Z1439,Z5098,Z1439,Z1439⟩,⟨Z2358,Z5978,Z2358,Z2358⟩,⟨(R u127 Z3152 127),Z6686,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3397,(R Z6946 u88 88),(R u65 Z127 65)⟩,⟨(R u79 Z748 79),Z4745,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5308 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6240 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3617,(R (R Z7155 u104 104) u116 116),(R u15 Z309 15)⟩,⟨(R u22 Z1025 22),Z4847,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2016,(R Z5536 u90 90),Z2016,Z2016⟩,⟨Z2859,(R Z6394 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z480,Z3794,(R (R Z7471 u104 104) u116 116),Z480⟩,⟨Z1292,(R Z4975 u90 90),Z1292,Z1292⟩,⟨Z2240,Z5751,Z2240,Z2240⟩,⟨(R u63 Z3025 63),(R Z6562 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4112,(R Z7581 u104 104),(R u15 Z619 15)⟩,⟨Z1479,Z5136,Z1479,Z1479⟩,⟨(R u102 Z2388 102),Z6024,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3196,Z6719,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3233 63),(R Z6802 u88 88),(R u1 Z8 1)⟩,⟨Z678,Z4328,(R (R Z7670 u104 104) u116 116),Z678⟩,⟨(R u22 Z1511 22),Z5187,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2471,Z6067,Z2471,Z2471⟩⟩,⟨⟨Z181,Z3464,(R Z6982 u98 98),Z181⟩,⟨(R u79 Z785 79),(R Z4772 u20 20),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1853 100),Z5440,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2701 49),(R Z6296 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z363,Z3680,Z7341,Z363⟩,⟨(R u22 (R Z1102 u18 18) 22),Z4897,(R u22 (R Z1102 u18 18) 22),(R u22 (R Z1102 u18 18) 22)⟩,⟨(R Z2107 u42 42),(R Z5582 u90 90),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),Z6449,(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z543 79),Z3860,(R Z7508 u88 88),(R u79 Z543 79)⟩,⟨Z1371,Z5042,Z1371,Z1371⟩,⟨(R u106 (R u100 Z2283 100) 106),Z5859,(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,⟨Z3086,Z6612,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u63 Z3265 63),(R Z6881 u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨Z708,Z4536,(R Z7730 u116 116),Z708⟩,⟨(R Z1549 u90 90),(R (R Z5224 u20 20) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2515 49),Z6099,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3550,(R Z7035 u116 116),(R u1 Z212 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),Z4809,(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1900 102),Z5483,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2755,(R Z6350 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3719,(R Z7399 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1180 u88 88),Z4920,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2174 106),Z5650,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u113 Z2955 113),Z6488,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z579,Z3883,(R (R Z7526 u88 88) u98 98),Z579⟩,⟨Z1407,(R Z5062 u20 20),Z1407,Z1407⟩,⟨Z2318,Z5918,Z2318,Z2318⟩,⟨(R Z3120 u128 128),(R Z6664 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3325,Z6921,(R u1 Z90 1)⟩,⟨(R u15 Z728 15),Z4721,Z7848,(R u15 Z728 15)⟩,⟨Z1630,(R Z5267 u20 20),Z1630,Z1630⟩,⟨Z2541,Z6148,Z2541,Z2541⟩⟩,⟨⟨(R Z269 u38 38),Z3586,(R (R Z7088 u88 88) u104 104),(R Z269 u38 38)⟩,⟨Z951,Z4830,Z951,Z951⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5507,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z6375 u88 88) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,Z7432,(R u65 Z447 65)⟩,⟨Z1259,Z4960,Z1259,Z1259⟩,⟨Z2205,Z5730,Z2205,Z2205⟩,⟨Z2992,(R Z6536 u98 98),Z2992,Z2992⟩⟩,⟨⟨Z605,Z4007,(R Z7555 u88 88),Z605⟩,⟨(R Z1443 u90 90),(R Z5103 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2373 u38 38) u42 42),Z5988,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),Z6696,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z139,Z3417,(R Z6950 u88 88),Z139⟩,⟨(R u79 Z752 79),Z4749,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5312 u20 20),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2607 49),Z6249,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3632,Z7172,(R u79 Z328 79)⟩,⟨Z1064,Z4854,Z1064,Z1064⟩,⟨(R Z2027 u104 104),(R Z5540 u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2866,(R Z6399 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R Z484 u42 42),Z3820,(R Z7489 u88 88),(R Z484 u42 42)⟩,⟨Z1300,Z4980,Z1300,Z1300⟩,⟨Z2249,Z5825,Z2249,Z2249⟩,⟨Z3042,(R Z6567 u98 98),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z630 15),(R Z4124 u20 20),(R Z7616 u104 104),(R u15 Z630 15)⟩,⟨Z1494,Z5145,Z1494,Z1494⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6032,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3201,(R Z6728 u116 116),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u63 Z3241 63),Z6806,(R u1 Z13 1)⟩,⟨Z688,Z4364,Z7680,Z688⟩,⟨(R u22 Z1515 22),Z5191,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2479,Z6080,Z2479,Z2479⟩⟩,⟨⟨(R u100 Z185 100),Z3500,Z6990,(R u100 Z185 100)⟩,⟨(R u79 Z789 79),(R Z4779 u20 20),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),Z5446,(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩,⟨(R u49 Z2717 49),Z6308,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z369,Z3686,(R Z7346 u104 104),Z369⟩,⟨Z1141,Z4901,Z1141,Z1141⟩,⟨(R u106 Z2112 106),(R Z5586 u90 90),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2920 49),(R Z6456 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3866,(R (R Z7512 u88 88) u98 98),(R u79 Z551 79)⟩,⟨Z1389,Z5046,Z1389,Z1389⟩,⟨(R u100 Z2288 100),Z5864,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3092,Z6624,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3269 63),(R Z6887 u88 88),(R u1 Z39 1)⟩,⟨Z714,Z4552,(R (R Z7752 u98 98) u104 104),Z714⟩,⟨Z1553,(R (R Z5232 u20 20) u90 90),Z1553,Z1553⟩,⟨(R u49 Z2520 49),Z6112,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3560,(R Z7068 u88 88),(R u65 Z226 65)⟩,⟨Z917,(R Z4813 u90 90),Z917,Z917⟩,⟨Z1911,Z5487,Z1911,Z1911⟩,⟨(R u22 Z2771 22),(R Z6356 u88 88),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u1 Z408 1),Z3726,(R (R Z7404 u88 88) u104 104),(R u1 Z408 1)⟩,⟨(R u22 Z1186 22),(R Z4926 u20 20),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5662,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z2965,Z6500,Z2965,Z2965⟩⟩,⟨⟨Z586,Z3976,(R (R Z7530 u88 88) u98 98),Z586⟩,⟨Z1425,(R Z5071 u20 20),Z1425,Z1425⟩,⟨Z2342,Z5954,Z2342,Z2342⟩,⟨(R u63 Z3125 63),Z6672,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3352,Z6930,(R u1 Z101 1)⟩,⟨(R u15 Z738 15),Z4733,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5298 u20 20),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2546 49),(R Z6160 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z284,Z3593,(R Z7094 u88 88),Z284⟩,⟨(R Z967 u81 81),Z4835,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1983,(R Z5517 u90 90),Z1983,Z1983⟩,⟨(R u127 Z2840 127),(R Z6384 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z455,Z3763,Z7440,Z455⟩,⟨Z1277,Z4964,Z1277,Z1277⟩,⟨Z2218,Z5743,Z2218,Z2218⟩,⟨(R u106 Z3003 106),(R Z6547 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z611,Z4036,(R (R Z7561 u88 88) u116 116),Z611⟩,⟨Z1452,(R Z5112 u90 90),Z1452,Z1452⟩,⟨(R u106 Z2380 106),Z5999,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3175,(R Z6707 u116 116),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3433,(R (R Z6956 u88 88) u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨(R u79 Z757 79),(R Z4754 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1782,(R Z5423 u90 90),Z1782,Z1782⟩,⟨(R u113 Z2633 113),Z6260,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3639,Z7305,(R u79 Z340 79)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4858,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2040,(R Z5563 u90 90),Z2040,Z2040⟩,⟨Z2873,Z6408,Z2873,Z2873⟩⟩,⟨⟨(R u106 Z492 106),Z3828,(R (R Z7494 u88 88) u104 104),(R u106 Z492 106)⟩,⟨(R Z1309 u18 18),Z5000,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R (R Z2266 u36 36) u42 42),Z5832,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3051 127),(R Z6576 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4196 u20 20),(R Z7636 u104 104),(R u79 Z645 79)⟩,⟨Z1499,Z5168,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6044,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3212,Z6736,Z3212,Z3212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3255 127),(R Z6829 u98 98),(R u65 Z21 65)⟩,⟨Z692,(R Z4409 u90 90),(R (R Z7690 u98 98) u104 104),Z692⟩,⟨Z1519,(R Z5214 u20 20),Z1519,Z1519⟩,⟨(R Z2503 u128 128),Z6088,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z194,Z3530,(R (R Z6998 u98 98) u116 116),Z194⟩,⟨(R u79 Z793 79),(R Z4783 u20 20),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1886,Z5453,Z1886,Z1886⟩,⟨(R u113 Z2732 113),Z6316,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z377,Z3691,Z7352,Z377⟩,⟨Z1155,Z4906,Z1155,Z1155⟩,⟨Z2121,Z5606,Z2121,Z2121⟩,⟨(R u49 Z2930 49),Z6472,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z562,Z3875,(R Z7517 u88 88),Z562⟩,⟨Z1394,Z5050,Z1394,Z1394⟩,⟨Z2302,Z5868,Z2302,Z2302⟩,⟨Z3096,(R Z6638 u104 104),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z3273 63),(R Z6894 u104 104),(R u65 Z62 65)⟩,⟨Z718,Z4680,(R Z7768 u98 98),Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5244 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6120,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3566,(R Z7079 u116 116),(R u65 Z237 65)⟩,⟨Z937,(R Z4820 u90 90),Z937,Z937⟩,⟨(R u102 Z1959 102),Z5499,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2791 102),(R (R Z6362 u88 88) u98 98),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z421 1),Z3735,(R Z7410 u88 88),(R u1 Z421 1)⟩,⟨(R u22 Z1196 22),(R Z4934 u20 20),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5700,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z2976,Z6514,Z2976,Z2976⟩⟩,⟨⟨Z591,(R Z3984 u20 20),(R (R Z7539 u88 88) u104 104),Z591⟩,⟨Z1429,Z5091,Z1429,Z1429⟩,⟨Z2347,Z5972,Z2347,Z2347⟩,⟨(R u63 Z3137 63),(R Z6680 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3380,Z6935,(R u65 Z116 65)⟩,⟨(R u79 Z744 79),Z4738,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5304 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6168,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3613,Z7117,(R Z294 u86 86)⟩,⟨Z1004,Z4841,Z1004,Z1004⟩,⟨Z2001,(R Z5521 u90 90),Z2001,Z2001⟩,⟨(R u127 Z2849 127),(R (R Z6390 u88 88) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z465,Z3771,(R Z7445 u98 98),Z465⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z4968 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2229,Z5747,Z2229,Z2229⟩,⟨Z3018,(R Z6555 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z615,Z4052,(R (R Z7565 u88 88) u116 116),Z615⟩,⟨Z1469,Z5124,Z1469,Z1469⟩,⟨Z2384,Z6014,Z2384,Z2384⟩,⟨Z3188,Z6713,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z173,Z3452,Z6971,Z173⟩,⟨(R u15 Z761 15),Z4760,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),(R Z5428 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,Z6276,Z2652,Z2652⟩⟩,⟨⟨(R u79 Z346 79),Z3645,(R (R Z7310 u88 88) u98 98),(R u79 Z346 79)⟩,⟨(R u22 Z1080 22),Z4881,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5573 u90 90),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2880,(R Z6424 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u106 Z503 106),Z3832,(R (R Z7498 u88 88) u116 116),(R u106 Z503 106)⟩,⟨Z1343,Z5010,Z1343,Z1343⟩,⟨(R u106 Z2271 106),Z5836,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3062 127),(R Z6592 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4232 u20 20),Z7641,(R u79 Z656 79)⟩,⟨Z1503,Z5178,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6052,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3222,Z6781,Z3222,Z3222⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3227 u128 128),(R Z6795 u88 88),(R u1 Z5 1)⟩,⟨Z671,(R Z4252 u20 20),Z7658,Z671⟩,⟨(R u22 Z1508 22),Z5183,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2465,(R Z6062 u98 98),Z2465,Z2465⟩⟩,⟨⟨Z178,Z3460,(R Z6979 u116 116),Z178⟩,⟨(R u15 Z766 15),Z4767,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1799 100),Z5435,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6290,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨Z357,Z3663,(R Z7319 u88 88),Z357⟩,⟨(R u22 Z1092 22),Z4894,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2096,(R Z5579 u90 90),Z2096,Z2096⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z6444,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z529 15),Z3855,(R Z7504 u88 88),(R u15 Z529 15)⟩,⟨Z1366,Z5033,Z1366,Z1366⟩,⟨(R u106 (R u100 Z2279 100) 106),Z5856,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨Z3075,Z6607,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3260 127),(R (R Z6866 u104 104) u116 116),(R u65 Z28 65)⟩,⟨Z702,(R Z4416 u90 90),(R Z7716 u104 104),Z702⟩,⟨Z1542,(R Z5220 u20 20),Z1542,Z1542⟩,⟨(R u49 Z2512 49),Z6095,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3542,(R Z7021 u104 104),(R u1 Z206 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4805,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),Z5461,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z6344,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3703,(R Z7395 u116 116),(R Z400 u88 88)⟩,⟨(R Z1176 u88 88),Z4917,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2168 106),Z5645,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2947 113),(R Z6484 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z574,Z3880,(R (R Z7523 u88 88) u98 98),Z574⟩,⟨Z1401,Z5055,Z1401,Z1401⟩,⟨Z2314,Z5874,Z2314,Z2314⟩,⟨Z3113,Z6654,Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3320,Z6917,(R u82 (R u65 Z69 65) 82)⟩,⟨Z723,Z4713,(R (R Z7831 u104 104) u116 116),Z723⟩,⟨Z1606,(R Z5264 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2534 113),Z6136,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z258,Z3578,(R (R Z7085 u88 88) u98 98),Z258⟩,⟨Z948,(R Z4825 u90 90),Z948,Z948⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5504,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u63 Z2811 63),(R Z6372 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3746,(R Z7427 u104 104),(R u65 Z440 65)⟩,⟨Z1235,Z4954,Z1235,Z1235⟩,⟨Z2197,Z5706,Z2197,Z2197⟩,⟨(R Z2989 u42 42),Z6528,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z602,Z4000,(R (R (R Z7549 u88 88) u104 104) u116 116),Z602⟩,⟨Z1440,Z5099,Z1440,Z1440⟩,⟨Z2364,Z5980,Z2364,Z2364⟩,⟨(R u127 Z3153 127),Z6688,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3399,(R Z6947 u88 88),(R u65 Z128 65)⟩,⟨(R u79 Z749 79),Z4746,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5309 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6242,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3618,(R Z7156 u104 104),(R u15 Z315 15)⟩,⟨Z1038,Z4848,Z1038,Z1038⟩,⟨Z2022,(R Z5537 u90 90),Z2022,Z2022⟩,⟨Z2860,(R Z6396 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R Z481 u42 42),Z3799,(R Z7472 u104 104),(R Z481 u42 42)⟩,⟨Z1294,(R Z4976 u90 90),Z1294,Z1294⟩,⟨Z2241,Z5752,Z2241,Z2241⟩,⟨(R u63 Z3035 63),(R Z6563 u98 98),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4116,Z7586,(R u15 Z620 15)⟩,⟨Z1480,Z5137,Z1480,Z1480⟩,⟨(R u102 Z2389 102),Z6027,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3197,Z6720,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3234 63),(R (R Z6803 u88 88) u116 116),(R u1 Z9 1)⟩,⟨Z680,Z4352,(R Z7671 u104 104),Z680⟩,⟨Z1512,Z5188,Z1512,Z1512⟩,⟨Z2475,Z6068,Z2475,Z2475⟩⟩,⟨⟨(R u100 Z182 100),Z3465,(R Z6985 u104 104),(R u100 Z182 100)⟩,⟨(R u79 Z786 79),(R Z4773 u20 20),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),Z5441,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116)⟩,⟨(R u49 Z2706 49),Z6298,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z364,Z3682,Z7342,Z364⟩,⟨Z1129,Z4898,Z1129,Z1129⟩,⟨(R Z2108 u42 42),(R Z5583 u90 90),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2912,Z6450,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z544 79),Z3861,(R (R Z7509 u88 88) u116 116),(R u79 Z544 79)⟩,⟨Z1375,Z5043,Z1375,Z1375⟩,⟨(R u106 Z2284 106),Z5860,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3087,Z6615,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3266 63),Z6883,Z35⟩,⟨Z709,Z4540,(R Z7731 u116 116),Z709⟩,⟨(R Z1550 u86 86),(R (R Z5229 u20 20) u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2516 49),Z6100,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3551,Z7036,(R u1 Z213 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z4810,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1901 102),Z5484,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u22 Z2757 22),(R Z6352 u88 88),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3722,(R Z7400 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1181,(R Z4922 u20 20),Z1181,Z1181⟩,⟨(R u106 Z2175 106),Z5651,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u113 Z2956 113),Z6492,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z580,Z3884,(R (R Z7527 u88 88) u98 98),Z580⟩,⟨Z1410,(R Z5067 u20 20),Z1410,Z1410⟩,⟨Z2319,(R Z5926 u104 104),Z2319,Z2319⟩,⟨(R (R Z3122 u116 116) u128 128),Z6667,(R (R Z3122 u116 116) u128 128),(R (R Z3122 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3327,Z6923,(R u1 Z91 1)⟩,⟨(R u15 Z731 15),Z4723,(R Z7849 u116 116),(R u15 Z731 15)⟩,⟨Z1631,(R Z5288 u20 20),Z1631,Z1631⟩,⟨(R u49 Z2542 49),Z6150,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z275,Z3587,(R Z7091 u88 88),Z275⟩,⟨Z952,Z4832,Z952,Z952⟩,⟨Z1977,Z5508,Z1977,Z1977⟩,⟨Z2829,(R (R Z6376 u88 88) u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z449 65),Z3760,Z7433,(R u65 Z449 65)⟩,⟨Z1260,Z4961,Z1260,Z1260⟩,⟨Z2212,Z5739,Z2212,Z2212⟩,⟨(R u106 Z2994 106),(R Z6539 u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z606,Z4008,(R (R Z7558 u88 88) u116 116),Z606⟩,⟨(R Z1444 u90 90),(R Z5104 u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5991 u98 98),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3164 127),Z6700,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z141,Z3418,(R (R Z6952 u88 88) u104 104),Z141⟩,⟨(R u79 Z753 79),Z4750,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5418 u90 90),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2609 49),Z6250,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3633,(R Z7293 u88 88),(R u79 Z331 79)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4855,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2028 u104 104),(R Z5541 u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2870,(R Z6400 u88 88),Z2870,Z2870⟩⟩,⟨⟨(R Z485 u42 42),Z3823,(R Z7490 u88 88),(R Z485 u42 42)⟩,⟨Z1301,Z4987,Z1301,Z1301⟩,⟨Z2252,Z5828,Z2252,Z2252⟩,⟨(R u127 Z3045 127),(R Z6568 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4132,(R Z7617 u104 104),(R u15 Z632 15)⟩,⟨Z1495,Z5146,Z1495,Z1495⟩,⟨(R u106 Z2393 106),Z6038,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3203,Z6729,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3247 63),Z6818,(R u1 Z18 1)⟩,⟨Z689,Z4368,Z7681,Z689⟩,⟨Z1516,Z5192,Z1516,Z1516⟩,⟨Z2493,Z6082,Z2493,Z2493⟩⟩,⟨⟨(R u100 Z186 100),Z3505,Z6991,(R u100 Z186 100)⟩,⟨(R u79 Z790 79),(R Z4780 u20 20),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5450,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u49 Z2719 49),(R Z6310 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z371,Z3688,Z7348,Z371⟩,⟨Z1148,Z4902,Z1148,Z1148⟩,⟨(R u106 Z2113 106),Z5595,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2921 49),Z6460,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3868,(R Z7513 u88 88),(R u79 Z555 79)⟩,⟨Z1390,Z5047,Z1390,Z1390⟩,⟨Z2295,Z5865,Z2295,Z2295⟩,⟨Z3093,Z6627,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3270 63),Z6889,(R u1 Z40 1)⟩,⟨Z715,Z4636,(R Z7761 u98 98),Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5233 u20 20) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2522 49),(R Z6113 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3561,Z7070,(R u65 Z227 65)⟩,⟨Z934,(R Z4814 u90 90),Z934,Z934⟩,⟨Z1912,Z5495,Z1912,Z1912⟩,⟨(R Z2774 u38 38),(R Z6358 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z411 1),Z3727,(R Z7406 u88 88),(R u1 Z411 1)⟩,⟨Z1190,(R Z4931 u20 20),Z1190,Z1190⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5682,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z2966,Z6504,Z2966,Z2966⟩⟩,⟨⟨Z588,Z3980,(R (R Z7532 u88 88) u104 104),Z588⟩,⟨Z1426,(R Z5088 u90 90),Z1426,Z1426⟩,⟨Z2343,Z5956,Z2343,Z2343⟩,⟨(R u63 Z3126 63),Z6674,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3355,Z6931,(R u1 Z103 1)⟩,⟨(R u15 Z741 15),(R Z4734 u20 20),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5299 u20 20),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2547 49),Z6163,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3594,(R Z7100 u104 104),(R u102 Z286 102)⟩,⟨(R Z969 u81 81),Z4836,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1990,(R Z5518 u90 90),Z1990,Z1990⟩,⟨(R u127 Z2841 127),(R Z6386 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z459,Z3764,(R Z7441 u116 116),Z459⟩,⟨Z1280,Z4965,Z1280,Z1280⟩,⟨Z2219,Z5744,Z2219,Z2219⟩,⟨(R u106 Z3005 106),(R Z6548 u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z612,Z4040,(R Z7562 u88 88),Z612⟩,⟨Z1465,(R Z5113 u90 90),Z1465,Z1465⟩,⟨(R u106 Z2381 106),Z6000,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3177,(R Z6708 u116 116),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3434,(R Z6957 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z758,Z4755,Z758,Z758⟩,⟨Z1783,(R Z5425 u90 90),Z1783,Z1783⟩,⟨(R u113 Z2634 113),Z6264,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3641,(R Z7307 u88 88),(R u79 Z341 79)⟩,⟨(R Z1075 u81 81),Z4877,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2050,(R Z5564 u90 90),Z2050,Z2050⟩,⟨Z2875,(R Z6410 u98 98),Z2875,Z2875⟩⟩,⟨⟨Z496,Z3829,(R Z7495 u88 88),Z496⟩,⟨(R Z1310 u18 18),Z5006,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R Z2268 u36 36) u42 42),Z5833,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3056 127),Z6580,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4200 u20 20) u90 90),Z7638,(R u79 Z646 79)⟩,⟨Z1500,Z5169,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6046 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3213,(R Z6765 u88 88),Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3256 127),(R Z6832 u104 104),(R u65 Z23 65)⟩,⟨Z694,(R Z4411 u90 90),(R (R Z7694 u98 98) u116 116),Z694⟩,⟨(R u22 Z1520 22),(R Z5216 u20 20),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6090 u116 116),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3531,(R Z6999 u98 98),(R u1 Z195 1)⟩,⟨(R u79 Z794 79),(R Z4799 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1891,Z5456,Z1891,Z1891⟩,⟨(R u113 Z2733 113),Z6330,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z378,Z3692,(R Z7360 u98 98),Z378⟩,⟨Z1167,(R Z4907 u90 90),Z1167,Z1167⟩,⟨Z2135,Z5629,Z2135,Z2135⟩,⟨(R u49 Z2932 49),Z6474,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z565,Z3876,(R Z7518 u88 88),Z565⟩,⟨Z1395,Z5051,Z1395,Z1395⟩,⟨Z2303,Z5869,Z2303,Z2303⟩,⟨Z3097,(R Z6640 u104 104),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z3274 63),Z6896,(R u65 Z63 65)⟩,⟨Z719,Z4685,(R (R Z7824 u104 104) u116 116),Z719⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5245 u20 20),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),Z6124,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3572,Z7081,(R u65 Z239 65)⟩,⟨(R Z939 u20 20),(R Z4821 u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 Z1960 102),Z5500,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2793 102),(R (R Z6363 u88 88) u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z423 1),Z3737,Z7412,(R u1 Z423 1)⟩,⟨(R u22 Z1197 22),(R Z4935 u20 20),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2189,Z5702,Z2189,Z2189⟩,⟨Z2978,Z6516,Z2978,Z2978⟩⟩,⟨⟨Z593,Z3992,(R (R Z7543 u88 88) u116 116),Z593⟩,⟨Z1430,Z5094,Z1430,Z1430⟩,⟨Z2348,(R Z5974 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3139 63),Z6682,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3392,(R Z6936 u98 98),(R u65 Z117 65)⟩,⟨(R u79 Z745 79),Z4739,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5305 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6234,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨Z300,Z3614,(R Z7121 u104 104),Z300⟩,⟨(R u82 Z1010 82),Z4844,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2002,(R Z5529 u90 90),Z2002,Z2002⟩,⟨(R u127 Z2850 127),(R (R Z6391 u88 88) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z471,Z3773,(R Z7451 u98 98),Z471⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z4971 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2236,Z5748,Z2236,Z2236⟩,⟨(R u63 Z3019 63),(R Z6556 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z616,(R Z4056 u20 20),(R Z7566 u88 88),Z616⟩,⟨Z1470,Z5125,Z1470,Z1470⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6016,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3191,Z6715,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3454,(R Z6972 u98 98),(R u100 Z174 100)⟩,⟨(R u15 Z762 15),Z4763,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),(R Z5429 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2668 u36 36),Z6280,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z349,Z3647,(R (R Z7313 u88 88) u104 104),Z349⟩,⟨(R u22 Z1085 22),Z4882,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2055 u36 36),(R Z5574 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2882,Z6430,Z2882,Z2882⟩⟩,⟨⟨(R Z506 u90 90),Z3842,(R Z7499 u88 88),(R Z506 u90 90)⟩,⟨Z1355,Z5011,Z1355,Z1355⟩,⟨(R u106 Z2272 106),Z5837,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u127 Z3063 127),Z6595,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4236 u20 20),Z7642,(R u79 Z657 79)⟩,⟨Z1504,Z5179,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6054,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3223,Z6782,Z3223,Z3223⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3229 u128 128),(R (R Z6796 u88 88) u98 98),(R u1 Z6 1)⟩,⟨Z676,(R Z4316 u90 90),Z7665,Z676⟩,⟨(R u22 Z1509 22),Z5184,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2467,(R Z6063 u98 98),Z2467,Z2467⟩⟩,⟨⟨Z179,Z3462,Z6980,Z179⟩,⟨(R u15 Z767 15),(R Z4769 u20 20),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1800 100),Z5438,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6292,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨Z359,Z3665,Z7332,Z359⟩,⟨(R u22 Z1096 22),Z4895,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2104 u42 42),(R Z5580 u90 90),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z6447,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),Z3858,(R (R Z7505 u88 88) u104 104),(R u15 Z531 15)⟩,⟨Z1369,Z5034,Z1369,Z1369⟩,⟨(R u106 Z2281 106),Z5857,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3082,Z6610,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3261 127),(R Z6867 u104 104),(R u65 Z30 65)⟩,⟨Z703,(R Z4420 u90 90),(R Z7717 u104 104),Z703⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5221 u20 20),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2513 49),Z6096,(R u49 Z2513 49),(R u49 Z2513 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3543,(R Z7028 u116 116),(R u1 Z207 1)⟩,⟨(R u82 Z906 82),Z4807,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1897,Z5462,Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6346,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3706,Z7397,(R Z401 u104 104)⟩,⟨(R Z1177 u88 88),Z4918,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2169 106),Z5647,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2952 113),Z6485,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z576,Z3881,(R (R (R Z7524 u88 88) u98 98) u104 104),Z576⟩,⟨Z1404,Z5056,Z1404,Z1404⟩,⟨Z2316,Z5890,Z2316,Z2316⟩,⟨(R (R Z3118 u116 116) u128 128),Z6656,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3323,(R Z6918 u88 88),Z88⟩,⟨(R u15 Z726 15),Z4715,(R Z7832 u104 104),(R u15 Z726 15)⟩,⟨Z1617,(R Z5265 u20 20),Z1617,Z1617⟩,⟨(R u113 Z2537 113),Z6140,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3579,(R Z7086 u88 88),(R u22 Z259 22)⟩,⟨Z949,Z4826,Z949,Z949⟩,⟨(R (R u102 Z1974 102) u104 104),Z5505,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6373 u88 88) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3756,Z7429,(R u65 Z441 65)⟩,⟨Z1236,Z4955,Z1236,Z1236⟩,⟨Z2203,Z5728,Z2203,Z2203⟩,⟨(R Z2990 u42 42),Z6532,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z603,Z4004,(R (R Z7550 u88 88) u104 104),Z603⟩,⟨(R Z1441 u90 90),Z5100,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R (R Z2369 u38 38) u42 42),Z5984,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),(R Z6690 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3412,(R Z6948 u88 88),(R u65 Z129 65)⟩,⟨(R u79 Z750 79),Z4747,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5310 u20 20),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2598 49),Z6244,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3619,(R Z7157 u104 104),(R u15 Z318 15)⟩,⟨Z1049,Z4851,Z1049,Z1049⟩,⟨(R Z2024 u104 104),(R Z5538 u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2862,(R Z6397 u88 88),Z2862,Z2862⟩⟩,⟨⟨(R Z482 u42 42),Z3800,(R Z7486 u116 116),(R Z482 u42 42)⟩,⟨Z1295,(R Z4977 u90 90),Z1295,Z1295⟩,⟨Z2242,Z5823,Z2242,Z2242⟩,⟨(R u63 Z3036 63),(R Z6564 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4117,(R Z7614 u104 104),(R u15 Z621 15)⟩,⟨Z1481,Z5143,Z1481,Z1481⟩,⟨Z2390,Z6028,Z2390,Z2390⟩,⟨Z3199,(R Z6721 u98 98),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u63 Z3237 63),(R Z6804 u88 88),(R u1 Z10 1)⟩,⟨Z682,Z4356,Z7676,Z682⟩,⟨Z1513,Z5189,Z1513,Z1513⟩,⟨Z2477,Z6072,Z2477,Z2477⟩⟩,⟨⟨(R u100 Z183 100),Z3467,Z6988,(R u100 Z183 100)⟩,⟨(R u79 Z787 79),(R Z4776 u20 20),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),Z5442,(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨(R u49 Z2707 49),Z6304,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z365,Z3683,(R Z7343 u98 98),Z365⟩,⟨Z1130,Z4899,Z1130,Z1130⟩,⟨Z2109,(R Z5584 u90 90),Z2109,Z2109⟩,⟨(R u49 Z2914 49),Z6451,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3863,(R Z7510 u88 88),(R u79 Z545 79)⟩,⟨Z1376,Z5044,Z1376,Z1376⟩,⟨(R u100 Z2285 100),Z5861,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3088,(R Z6619 u116 116),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3267 63),Z6885,(R u1 Z36 1)⟩,⟨Z711,Z4544,Z7732,Z711⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5230 u20 20) u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2517 49),Z6106,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3553,(R Z7054 u88 88),(R u65 Z221 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4811,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1905 102),Z5485,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u22 Z2762 22),(R Z6353 u88 88),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3724,(R (R Z7401 u88 88) u98 98),(R (R Z405 u88 88) u104 104)⟩,⟨(R u22 Z1184 22),(R (R Z4923 u20 20) u90 90),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u106 Z2178 106),Z5660,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2958 113),(R Z6494 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z581,Z3885,(R (R (R Z7528 u88 88) u98 98) u116 116),Z581⟩,⟨Z1413,(R Z5069 u20 20),Z1413,Z1413⟩,⟨Z2326,Z5935,Z2326,Z2326⟩,⟨(R (R Z3123 u116 116) u128 128),Z6668,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3328,(R Z6925 u104 104),(R u1 Z92 1)⟩,⟨(R u15 Z732 15),Z4724,(R Z7852 u116 116),(R u15 Z732 15)⟩,⟨Z1644,(R Z5289 u20 20),Z1644,Z1644⟩,⟨(R u49 Z2543 49),Z6152,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3589,(R (R Z7092 u88 88) u116 116),(R u102 Z277 102)⟩,⟨(R Z964 u81 81),Z4833,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1978,(R Z5510 u90 90),Z1978,Z1978⟩,⟨(R u127 Z2834 127),(R Z6380 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3761,(R Z7434 u98 98),(R u65 Z450 65)⟩,⟨Z1273,Z4962,Z1273,Z1273⟩,⟨Z2214,Z5740,Z2214,Z2214⟩,⟨(R u106 Z2997 106),(R Z6540 u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z607,Z4020,(R Z7559 u88 88),Z607⟩,⟨(R Z1446 u90 90),(R Z5110 u90 90),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u102 Z2376 102),(R Z5992 u98 98),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3165 127),(R Z6703 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z146,Z3420,(R Z6954 u88 88),Z146⟩,⟨(R u79 Z754 79),(R Z4751 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5419 u90 90),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2610 49),Z6252,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3635,Z7296,(R u79 Z334 79)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4856,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2038,(R Z5560 u90 90),Z2038,Z2038⟩,⟨Z2871,Z6402,Z2871,Z2871⟩⟩,⟨⟨Z486,Z3826,(R (R Z7491 u88 88) u98 98),Z486⟩,⟨Z1304,Z4988,Z1304,Z1304⟩,⟨Z2261,Z5829,Z2261,Z2261⟩,⟨(R u127 Z3049 127),Z6571,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4148,(R Z7630 u116 116),(R u15 Z633 15)⟩,⟨Z1496,Z5147,Z1496,Z1496⟩,⟨(R u102 Z2394 102),Z6040,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3208,Z6730,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3253 127),Z6827,(R u65 Z19 65)⟩,⟨Z690,(R Z4372 u90 90),(R Z7685 u116 116),Z690⟩,⟨(R u22 Z1517 22),(R (R Z5208 u20 20) u90 90),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6083,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩⟩,⟨⟨(R u100 Z187 100),Z3506,(R (R Z6994 u98 98) u104 104),(R u100 Z187 100)⟩,⟨(R u79 Z791 79),(R Z4781 u20 20),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),Z5451,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116)⟩,⟨(R u113 Z2727 113),(R Z6311 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z372,Z3689,(R Z7350 u116 116),Z372⟩,⟨Z1153,Z4903,Z1153,Z1153⟩,⟨(R u106 Z2115 106),Z5604,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2926 49),Z6464,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3873,(R (R Z7515 u88 88) u104 104),(R u79 Z556 79)⟩,⟨Z1392,Z5048,Z1392,Z1392⟩,⟨Z2300,Z5866,Z2300,Z2300⟩,⟨Z3094,(R Z6632 u104 104),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 Z3271 63),Z6890,(R u1 Z42 1)⟩,⟨Z716,Z4637,(R (R Z7766 u98 98) u116 116),Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5234 u20 20) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6114 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3563,Z7071,(R u65 Z232 65)⟩,⟨Z935,(R Z4815 u90 90),Z935,Z935⟩,⟨Z1923,Z5496,Z1923,Z1923⟩,⟨(R u102 Z2782 102),(R Z6359 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3729,(R (R Z7408 u88 88) u116 116),(R u1 Z414 1)⟩,⟨Z1191,(R Z4932 u20 20),Z1191,Z1191⟩,⟨(R u106 (R Z2186 u98 98) 106),Z5684,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z2969,(R Z6507 u104 104),Z2969,Z2969⟩⟩,⟨⟨Z589,(R Z3981 u20 20),(R Z7537 u88 88),Z589⟩,⟨Z1427,Z5089,Z1427,Z1427⟩,⟨Z2344,Z5960,Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z6675,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3357,(R Z6932 u88 88),(R u1 Z104 1)⟩,⟨(R u79 Z742 79),Z4736,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5300 u20 20),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 Z2549 49),Z6164,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3595,Z7113,(R u102 Z288 102)⟩,⟨(R u82 Z998 82),Z4837,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1993,(R Z5519 u90 90),Z1993,Z1993⟩,⟨(R u127 Z2846 127),(R Z6388 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z460,Z3765,Z7442,Z460⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z4966 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2223,Z5745,Z2223,Z2223⟩,⟨(R u106 Z3008 106),(R Z6551 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z613,Z4044,(R Z7563 u88 88),Z613⟩,⟨Z1466,(R Z5114 u90 90),Z1466,Z1466⟩,⟨(R u102 Z2382 102),Z6008,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3182,Z6710,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3437,(R Z6958 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨(R u15 Z759 15),Z4756,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1785,(R Z5426 u90 90),Z1785,Z1785⟩,⟨(R u113 Z2635 113),(R Z6268 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3642,(R Z7308 u88 88),(R u79 Z343 79)⟩,⟨(R u22 Z1078 22),Z4879,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5565 u90 90),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2877,(R Z6412 u98 98),Z2877,Z2877⟩⟩,⟨⟨(R u106 Z498 106),Z3830,(R Z7496 u88 88),(R u106 Z498 106)⟩,⟨(R Z1314 u18 18),Z5008,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u106 Z2269 106),Z5834,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3057 127),Z6584,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4212 u20 20),Z7639,(R u79 Z647 79)⟩,⟨Z1501,Z5170,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6047 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3220,Z6768,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3257 127),Z6835,(R u65 Z24 65)⟩,⟨Z695,(R Z4412 u90 90),(R Z7695 u98 98),Z695⟩,⟨Z1529,(R Z5217 u20 20),Z1529,Z1529⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6091 u116 116),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z199 1),Z3536,(R Z7000 u98 98),(R u1 Z199 1)⟩,⟨Z810,Z4800,Z810,Z810⟩,⟨(R Z1892 u38 38),Z5458,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z6334,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z379,Z3694,(R (R Z7380 u104 104) u116 116),Z379⟩,⟨Z1168,Z4910,Z1168,Z1168⟩,⟨(R u106 Z2163 106),Z5639,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u113 Z2940 113),Z6476,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z567,Z3877,(R (R Z7519 u88 88) u116 116),Z567⟩,⟨Z1397,Z5052,Z1397,Z1397⟩,⟨Z2305,Z5870,Z2305,Z2305⟩,⟨Z3100,(R (R Z6644 u104 104) u116 116),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3317,(R Z6898 u116 116),(R u82 (R u65 Z64 65) 82)⟩,⟨Z720,Z4701,(R Z7825 u104 104),Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5254 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z6128,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z247,Z3574,(R Z7082 u88 88),Z247⟩,⟨(R Z940 u20 20),(R Z4822 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1970 102),Z5501,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2796 102),(R (R Z6364 u88 88) u98 98),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3739,Z7423,(R u1 Z426 1)⟩,⟨(R u22 Z1198 22),(R Z4936 u20 20),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2191,Z5703,Z2191,Z2191⟩,⟨Z2980,Z6520,Z2980,Z2980⟩⟩,⟨⟨Z594,(R Z3993 u90 90),(R (R Z7546 u88 88) u104 104),Z594⟩,⟨Z1437,Z5096,Z1437,Z1437⟩,⟨Z2351,(R Z5975 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6683,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3393,(R Z6943 u116 116),(R u65 Z118 65)⟩,⟨(R u79 Z746 79),Z4740,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5306 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z6236,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z302 15),Z3615,Z7126,(R u15 Z302 15)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4845,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2003,(R Z5530 u90 90),Z2003,Z2003⟩,⟨(R u127 Z2852 127),(R (R Z6392 u88 88) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z473,Z3774,(R Z7452 u98 98),Z473⟩,⟨(R Z1287 u81 81),(R Z4973 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2237,Z5749,Z2237,Z2237⟩,⟨(R u63 Z3023 63),(R (R Z6559 u98 98) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z617,Z4064,Z7574,Z617⟩,⟨Z1471,Z5127,Z1471,Z1471⟩,⟨(R u106 Z2386 106),(R Z6019 u116 116),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3194,Z6716,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z175,Z3455,Z6973,Z175⟩,⟨(R u15 Z763 15),Z4764,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1796 100),(R Z5430 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2669 u20 20),(R Z6284 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z353,Z3649,(R Z7316 u88 88),Z353⟩,⟨(R u22 Z1086 22),Z4890,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5575 u90 90),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2883,Z6432,Z2883,Z2883⟩⟩,⟨⟨Z512,Z3847,(R Z7500 u88 88),Z512⟩,⟨Z1362,Z5030,Z1362,Z1362⟩,⟨(R u100 Z2273 100),Z5853,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3068,Z6596,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z658 79),(R Z4240 u20 20),(R Z7647 u98 98),(R u79 Z658 79)⟩,⟨(R u22 Z1505 22),Z5180,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6056,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3224 u128 128),Z6791,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39690 ok39690)
