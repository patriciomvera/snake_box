import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s34936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 8117513229723985657876) (lf 57349)) (node (lf 86441664369572614215221262) (lf 13086916686) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1135012671898615964) (lf 981879284283686956) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16040911015) (lf 1004411579695415334) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268778631) (lf 3260743) (lf 7969822200036403380274) (lf 10268778631)) (node (lf 12416508041) (lf 1116987273641295888) (lf 12416508041) (lf 12416508041)) (node (lf 58829174300683) (lf 117660629778496) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584211053) (lf 1004413780866187334) (lf 7584211053) (lf 7584211053))) (node (node (lf 5570453523) (lf 3424633) (lf 1099008064604766316) (lf 5570453523)) (node (lf 1062944631225090188) (lf 8043555118842196099096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254355) (lf 119853210615886) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643491687329514818043960) (lf 6789203534629336137736) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101715094446217) (lf 878301994438541356) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 864776895999770652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 1099000913752653832) (lf 778331) (lf 778331)) (node (lf 9445872513900345131228) (lf 9002776796880513089548) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335431) (lf 3473695) (lf 6936804524210208047140) (lf 1335431)) (node (lf 2214830105) (lf 981902379597906006) (lf 2214830105) (lf 2214830105)) (node (lf 141300197728441) (lf 11677859886) (lf 141300197728441) (lf 141300197728441)) (node (lf 16712016101) (lf 1044940128319766570) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476770955) (lf 3391829) (lf 9002902921859335503928) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 786448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1941701) (lf 16912449620) (lf 1941701) (lf 1941701)) (node (lf 16577880275) (lf 1099000918181838922) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981046450943836164) (lf 3473791) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362461229) (lf 10201186328) (lf 4362461229) (lf 4362461229)) (node (lf 9076798001593970114710) (lf 981902372954128470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136904835801273) (lf 8560136001704948105224) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537361555) (lf 107214061338670) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184537) (lf 1116978477548830748) (lf 136902151184537) (lf 136902151184537)) (node (lf 942187) (lf 1004411577950584844) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 1044942875085570060) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 8117540260117842952228) (lf 11074084997)) (node (lf 352291) (lf 138551552344176) (lf 352291) (lf 352291)) (node (lf 1613957) (lf 95665028497454) (lf 1613957) (lf 1613957)) (node (lf 16846250187) (lf 1004413779926663224) (lf 16846250187) (lf 16846250187))) (node (node (lf 95118293049483) (lf 3490145) (lf 1062957276816310332) (lf 95118293049483)) (node (lf 8633913991695749628042) (lf 117653516222480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63227757764691) (lf 7896071254737473241142) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135043461982863588) (lf 1062972122370768988) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 119859854393360) (lf 5838921751) (lf 5838921751)) (node (lf 11289920813158002606098) (lf 83570400542744) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136354006220952) (lf 122604942254092) (lf 136354006220952) (lf 136354006220952)) (node (lf 16980598971) (lf 9003001974662858768392) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 1335392) (lf 51129237020685) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 11543642156) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 107764958527508) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 882795696850501652) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3178809) (lf 7969885243834116915238) (lf 10134560903)) (node (lf 1368103) (lf 10469212176) (lf 1368103) (lf 1368103)) (node (lf 14564253833) (lf 117659958689846) (lf 14564253833) (lf 14564253833)) (node (lf 16980484325) (lf 122608835657798) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745222795) (lf 3244397) (lf 1044946177378549834) (lf 11745222795)) (node (lf 33538124849165) (lf 138546787516432) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056095482002) (lf 105560633147456) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 6936642379230459625480) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846101) (lf 107212585041944) (lf 48932092846101) (lf 48932092846101)) (node (lf 65424767508503) (lf 1134990677303492632) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725987057755) (lf 107764958429192) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 6789140486433576091660) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914654638221) (lf 963877534855512118) (lf 103914654638221) (lf 103914654638221)) (node (lf 11658900736126696767532) (lf 8043645201829859950636) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16443547845) (lf 1004411579561197604) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 8560117993903508357140) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 90119) (lf 3293461) (lf 8560280123490093989908) (lf 90119)) (node (lf 1564833) (lf 13087146062) (lf 1564833) (lf 1564833)) (node (lf 516151) (lf 1116987273641721900) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 1004423674323501094) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268778629) (lf 3244363) (lf 882808893406150712) (lf 10268778629)) (node (lf 15637880997) (lf 95663149137936) (lf 15637880997) (lf 15637880997)) (node (lf 14698504331) (lf 136352327729216) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242088) (lf 1044943978019749958) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161191059) (lf 3539321) (lf 9002956974950468698186) (lf 14161191059)) (node (lf 3154468903) (lf 9297933715856727310360) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 1117010363385823316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554777) (lf 7305739390291907379208) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 119309428007049) (lf 107213927219244) (lf 119309428007049) (lf 119309428007049)) (node (lf 66524816023607) (lf 9150449837458353291292) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 1004392886252634124) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 8117396131735627300876) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3195173) (lf 8707691955289546227748) (lf 1335443)) (node (lf 2214797329) (lf 1117010366271782998) (lf 2214797329) (lf 2214797329)) (node (lf 9445602264933595545760) (lf 7084369475098456277038) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8255283307) (lf 122608701292594) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476885643) (lf 3424599) (lf 8117540271112959230008) (lf 11476885643)) (node (lf 129204361732267) (lf 864791188308672528) (lf 129204361732267) (lf 129204361732267)) (node (lf 1941645) (lf 138552827412566) (lf 1941645) (lf 1941645)) (node (lf 16309182643) (lf 1062972121699680338) (lf 16309182643) (lf 16309182643))) (node (node (lf 702645114753925252) (lf 107212584452112) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7583834159) (lf 10201333784) (lf 7583834159) (lf 7583834159)) (node (lf 48934106603545) (lf 1117010363385905238) (lf 48934106603545) (lf 48934106603545)) (node (lf 9187586568371679461560) (lf 972885280779075592) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550627475) (lf 107214061568046) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 8043564137036567134252) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 1004421473555382284) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 8707754992490189996044) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 9003001990056021557284) (lf 11074183301)) (node (lf 1400995) (lf 10200743952) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 9150548926545760272430) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 1044957721445335096) (lf 1941613) (lf 1941613))) (node (node (lf 10537246853) (lf 3195235) (lf 8560235109484052758588) (lf 10537246853)) (node (lf 3020251149) (lf 136347495596048) (lf 3020251149) (lf 3020251149)) (node (lf 50033618214931) (lf 963870381587464246) (lf 50033618214931) (lf 50033618214931)) (node (lf 138555110105316) (lf 1099005865245966440) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14429659287) (lf 138551552344080) (lf 14429659287) (lf 14429659287)) (node (lf 133602945163411) (lf 1116976278525345816) (lf 133602945163411) (lf 133602945163411)) (node (lf 50033349713947) (lf 122610042732607) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250171) (lf 6051198665889813790732) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 917571) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 819749695416352812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 1004418175557320724) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 8707601874500905631764) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 882806693443338282) (lf 11208417415)) (node (lf 10847144912193109418018) (lf 85769423388688) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1613961) (lf 136351656640566) (lf 1613961) (lf 1613961)) (node (lf 1957999) (lf 122609640964178) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 3285391) (lf 1044950575425060946) (lf 1140973581)) (node (lf 103915460059301) (lf 7084252369413516525592) (lf 103915460059301) (lf 103915460059301)) (node (lf 64327672045651) (lf 963875880890449984) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 8707529810309797806088) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84628054252200188107210772) (lf 13087506460) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93696104730989123407855638) (lf 100066027552796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 909832137216704520) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 7969732107153134878732) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121508719730837) (lf 1116992774085738550) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472891) (lf 9298023798844391161900) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 972882533879054372) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 8560136008302017871892) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 7969741127546529169444) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 119859854393428) (lf 1564827) (lf 1564827)) (node (lf 1564855) (lf 9298276000423524368428) (lf 1564855) (lf 1564855)) (node (lf 1621357445551800420) (lf 1062972118746890278) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 2885787659) (lf 3359055) (lf 909834889216999480) (lf 2885787659)) (node (lf 127555698213028) (lf 1116988373152940048) (lf 127555698213028) (lf 127555698213028)) (node (lf 1810635) (lf 917582) (lf 1810635) (lf 1810635)) (node (lf 7986896947) (lf 1099000917913403462) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 3391869) (lf 9003002015344788996178) (lf 14161240211)) (node (lf 96218744414351) (lf 783709903683698712) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415255) (lf 1117012562409111636) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956283625) (lf 8117396129536604045320) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7969822186296669536392) (lf 11677319203) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526455) (lf 85769423847452) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450695200) (lf 860285394758287372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 882808890453360652) (lf 1007735) (lf 1007735)))) (node (node (node (lf 872488965) (lf 3326245) (lf 8707709969688055742500) (lf 872488965)) (node (lf 6509830161) (lf 119859854573658) (lf 6509830161) (lf 6509830161)) (node (lf 581699) (lf 837765194645454894) (lf 581699) (lf 581699)) (node (lf 8255266891) (lf 1044940128856637490) (lf 8255266891) (lf 8255266891))) (node (node (lf 1155085) (lf 3359067) (lf 8707908139066776682552) (lf 1155085)) (node (lf 102816082649227) (lf 1116992771199516688) (lf 102816082649227) (lf 102816082649227)) (node (lf 15906611341) (lf 138553095848026) (lf 15906611341) (lf 15906611341)) (node (lf 68727597867109) (lf 1004423677678944344) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 85772108734596) (lf 1335312) (lf 85772108734596) (lf 85772108734596)) (node (lf 7583670289) (lf 819738702581776408) (lf 7583670289) (lf 7583670289)) (node (lf 66526963769429) (lf 119854284406874) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615731) (lf 1098986070345678856) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698373275) (lf 12885426211) (lf 14698373275) (lf 14698373275)) (node (lf 94902964506261946789871642) (lf 100067101294636) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925351) (lf 1062954524816015372) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 8560280119092047478796) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1105927) (lf 3195187) (lf 882806693174902822) (lf 1105927)) (node (lf 1315106069726666786) (lf 83568521052176) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1035945575395639430) (lf 1116988373153349678) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 1099000916973879352) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1171471) (lf 3178857) (lf 9003056046445689634876) (lf 1171471)) (node (lf 59927477723179) (lf 1117010363385823248) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361377491) (lf 9150449853951027707962) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896951) (lf 6051162634893771505672) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642887) (lf 878301993096364056) (lf 14429642887) (lf 14429642887)) (node (lf 1089971177395601554) (lf 9150548914451132366872) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439179) (lf 860268901815189512) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 882786900220477452) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736230924) (lf 16912449571) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311931) (lf 819749696624312364) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 1044957719029415956) (lf 7852564517) (lf 7852564517)) (node (lf 17249018049) (lf 6789167512429386874900) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122313) (lf 3350935) (lf 882808892466626602) (lf 1122313)) (node (lf 11745419399) (lf 11543085072) (lf 11745419399) (lf 11745419399)) (node (lf 1908953) (lf 117660227125306) (lf 1908953) (lf 1908953)) (node (lf 7584210991) (lf 122610312052828) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731785) (lf 3195253) (lf 1044953873959944280) (lf 2214731785)) (node (lf 130304812884139) (lf 702645112269930520) (lf 130304812884139) (lf 130304812884139)) (node (lf 51133264076821) (lf 9298140903429819285568) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306077785) (lf 882795696045195272) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84122774184073) (lf 107212853477404) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669491) (lf 117658213859356) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556701) (lf 972882532000006152) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 6936723446222775697420) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414157133615939732) (lf 963877535123947578) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557073053) (lf 94564443127852) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047274535) (lf 1062954526426628132) (lf 7047274535) (lf 7047274535)) (node (lf 3260681) (lf 990899680093896724) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 7969759141945038684196) (lf 1335429)) (node (lf 1826967) (lf 136347495596067) (lf 1826967) (lf 1826967)) (node (lf 4362575905) (lf 11677630510) (lf 4362575905) (lf 4362575905)) (node (lf 16712016103) (lf 107764958707754) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033385995) (lf 3162451) (lf 1044942878038360120) (lf 5033385995)) (node (lf 127555698196616) (lf 12885426192) (lf 127555698196616) (lf 127555698196616)) (node (lf 15906463941) (lf 14630469716) (lf 15906463941) (lf 15906463941)) (node (lf 16577896691) (lf 1044946177043005514) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496403) (lf 3539325) (lf 9003074085033454960744) (lf 15944596496403)) (node (lf 1071961176664260774) (lf 9150368770466037219352) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 138546787385428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238713) (lf 882808890184925192) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946378251) (lf 878301994572759086) (lf 1946378251) (lf 1946378251)) (node (lf 16711622839) (lf 981870488190664732) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 1004406080392364044) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 9002857861673805905932) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 1044942876696182820) (lf 2483134469)) (node (lf 12953329817) (lf 136350381572192) (lf 12953329817) (lf 12953329817)) (node (lf 1630403) (lf 864786792409727022) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 107764958822456) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 945863686504464444) (lf 9887652990688889487364)) (node (lf 6862972516324592599178) (lf 105559559241744) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12322920488879339945998) (lf 16643981424) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936101522781798484) (lf 1098997069152944216) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691192343) (lf 107215269134352) (lf 3691192343) (lf 3691192343)) (node (lf 1466419) (lf 864774697781821464) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 136347495825504) (lf 16711885015) (lf 16711885015)) (node (lf 8255135803) (lf 8560262102494514708488) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537051025429) (lf 688195) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399648939) (lf 11543412780) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 1004392886789505044) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 9003056020057410568204) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 972885282792341542) (lf 4764852231)) (node (lf 11611185285) (lf 83570400100368) (lf 11611185285) (lf 11611185285)) (node (lf 13356277897) (lf 102266795671606) (lf 13356277897) (lf 13356277897)) (node (lf 13429788191944845590572) (lf 1004423675799896124) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3154239499) (lf 3309929) (lf 1044943978355294278) (lf 3154239499)) (node (lf 7315234853) (lf 7516979216) (lf 7315234853) (lf 7315234853)) (node (lf 1089990970954113218) (lf 105560633098304) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 7969624018563054534664) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759301653) (lf 107212584943640) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772796967) (lf 83570400690200) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 1004393985495842824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 8707529812508821061644) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386186381) (lf 864791194952532022) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221912093) (lf 837764096207568940) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638241445) (lf 860280998322323492) (lf 15638241445) (lf 15638241445)) (node (lf 3195139) (lf 882806691966943252) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188959098322862084) (lf 3522881) (lf 1044942877098836010) (lf 1188959098322862084)) (node (lf 8486322024707295297670) (lf 963864884028997648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874094915720) (lf 136351925076026) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040943791) (lf 129757338959980) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 3342709) (lf 1062970471492714588) (lf 3422724115)) (node (lf 130303739076749) (lf 7084324427007554584600) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200349672429731860) (lf 1116998268758130752) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 66527500640313) (lf 6789167505832317108232) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 119307280507017) (lf 11543085091) (lf 119307280507017) (lf 119307280507017)) (node (lf 135801968320663) (lf 136349911810076) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353181) (lf 1044957718224109576) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527069) (lf 6789167508031340363788) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270363) (lf 963875884313002048) (lf 270363) (lf 270363)) (node (lf 864795044787617948) (lf 963864884700430380) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16040927463) (lf 1004403883113906214) (lf 16040927463) (lf 16040927463)) (node (lf 3195149) (lf 8117459186528457113620) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 8117540251321749930004) (lf 90117)) (node (lf 1319067) (lf 117660831105102) (lf 1319067) (lf 1319067)) (node (lf 1564735) (lf 9150566939844758159404) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 1004413778718703654) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268778631) (lf 3293511) (lf 990899682107162674) (lf 10268778631)) (node (lf 15637880999) (lf 1135001672419213328) (lf 15637880999) (lf 15637880999)) (node (lf 58829979607051) (lf 119859653066816) (lf 58829979607051) (lf 58829979607051)) (node (lf 70926084186217) (lf 1004418178912763974) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10134659219) (lf 3449251) (lf 9002956972751445442630) (lf 10134659219)) (node (lf 1062952877763674252) (lf 774702705234247704) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48934106587159) (lf 981902372551442516) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445145505848) (lf 8117369107938839773192) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 119307280490633) (lf 107213927120940) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 8043645193033766928412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 860268902083624972) (lf 778327) (lf 778327)) (node (lf 9445872513900345131196) (lf 6936804511016068513804) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597575) (lf 3490079) (lf 882806693040685092) (lf 1597575)) (node (lf 2214830097) (lf 117660831187030) (lf 2214830097) (lf 2214830097)) (node (lf 141300197728417) (lf 136351119769646) (lf 141300197728417) (lf 141300197728417)) (node (lf 1908965) (lf 1062954526829281322) (lf 1908965) (lf 1908965))) (node (node (lf 13624254603) (lf 3424597) (lf 7969903268128231079992) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 917520) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1613965) (lf 119861129461846) (lf 1613965) (lf 1613965)) (node (lf 16577880243) (lf 1004421478253002834) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657363) (lf 3506559) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154485265) (lf 10201235480) (lf 3154485265) (lf 3154485265)) (node (lf 1777753) (lf 9150566962934502342742) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 8707709954294892953608) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537361547) (lf 963877534318641198) (lf 10537361547) (lf 10537361547)) (node (lf 16711622809) (lf 1134992876326748188) (lf 16711622809) (lf 16711622809)) (node (lf 942147) (lf 909832137485139980) (lf 942147) (lf 942147)) (node (lf 2056431) (lf 1062957273595084812) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 8560262117887677497380) (lf 10000375941)) (node (lf 417827) (lf 702645106632753168) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 1116988373153251374) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 972882535221231672) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537246859) (lf 3514795) (lf 1098986073835339836) (lf 10537246859)) (node (lf 1417261) (lf 119852807913488) (lf 1417261) (lf 1417261)) (node (lf 63228026200147) (lf 8043645207327418089526) (lf 63228026200147) (lf 63228026200147)) (node (lf 138555110105330) (lf 1099000919389798492) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10268893331) (lf 13087014928) (lf 10268893331) (lf 10268893331)) (node (lf 11289920815357025861650) (lf 963853888913047576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 14966882367) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 8707908112678497615880) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 1597536) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 136350985551916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 122608701046804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 7969732111551181389844) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208302727) (lf 3211577) (lf 9002983976757023670310) (lf 11208302727)) (node (lf 30239724199943) (lf 864776894657298448) (lf 30239724199943) (lf 30239724199943)) (node (lf 15637995657) (lf 119858981978166) (lf 15637995657) (lf 15637995657)) (node (lf 15906676909) (lf 111063829307466) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745222791) (lf 3260781) (lf 1062960575888064586) (lf 11745222791)) (node (lf 59927477723173) (lf 1135043453861691408) (lf 59927477723173) (lf 59927477723173)) (node (lf 51133264076883) (lf 1116998268757901376) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781975) (lf 882786899952041992) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846089) (lf 107212585173016) (lf 48932092846089) (lf 48932092846089)) (node (lf 30239992635415) (lf 94568469331996) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 122608700948488) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 6936714439023520940044) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719763613) (lf 981891933365026870) (lf 121508719763613) (lf 121508719763613)) (node (lf 11658900734477227884572) (lf 864785692898099244) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16443547813) (lf 909832139095752740) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 8707691946493453205524) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155655) (lf 3375385) (lf 8707908119275567382548) (lf 155655)) (node (lf 1826977) (lf 138551552344142) (lf 1826977) (lf 1826977)) (node (lf 516143) (lf 1135001672419639340) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 1044940128051331110) (lf 1908841) (lf 1908841))) (node (node (lf 1122437) (lf 3260747) (lf 8560136028093227171896) (lf 1122437)) (node (lf 15637717129) (lf 963865983540641808) (lf 15637717129) (lf 15637717129)) (node (lf 15772246155) (lf 138551351017536) (lf 15772246155) (lf 15772246155)) (node (lf 1990771) (lf 1044957722384859206) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 3187075) (lf 8707854105766852788298) (lf 12013723795)) (node (lf 25841409253391) (lf 95667712540696) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151126) (lf 1135024762163740756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554745) (lf 7453313342881852227592) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6789122479188201341064) (lf 94565516541987) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279136281) (lf 963856087936303132) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695256) (lf 1004393985764278284) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9445872510601273245884) (lf 8560117989505461846028) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1597587) (lf 3227941) (lf 9002839860469435924516) (lf 1597587)) (node (lf 4362346521) (lf 1135024762163740707) (lf 4362346521) (lf 4362346521)) (node (lf 1153027620231151776) (lf 819750797209681966) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742795) (lf 1004411580500721714) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624369291) (lf 3473751) (lf 8560262128882793775160) (lf 13624369291)) (node (lf 102815948431499) (lf 100061195714576) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906611397) (lf 14630518874) (lf 15906611397) (lf 15906611397)) (node (lf 9224480056519836713138) (lf 1098993765584617535) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85772108734610) (lf 107212852920336) (lf 85772108734610) (lf 85772108734610)) (node (lf 7583686673) (lf 10201464856) (lf 7583686673) (lf 7583686673)) (node (lf 66526963769431) (lf 1135024762163822678) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302006923448) (lf 990899679288590344) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698111123) (lf 13087719478) (lf 14698111123) (lf 14698111123)) (node (lf 33539064487963) (lf 783720899605282860) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990885) (lf 1004423672578670604) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 8117540246923703418892) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221666949) (lf 3211569) (lf 8707908128071660404772) (lf 13221666949)) (node (lf 1466531) (lf 819738698689216528) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 981880383795314734) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930667) (lf 1062954527768805432) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11610988677) (lf 3228003) (lf 8560262131081817030716) (lf 11610988677)) (node (lf 7315234859) (lf 138546787287056) (lf 7315234859) (lf 7315234859)) (node (lf 102158438020456222141603906) (lf 963870383332311094) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 1099005867393450088) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 878296495538143256) (lf 12282159251) (lf 12282159251)) (node (lf 133603213598867) (lf 8043744270026546003992) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072629275) (lf 122610311200831) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846119099) (lf 6124985642184786214924) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 1597552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 819749695819005996) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 972882532805312532) (lf 7047258149) (lf 7047258149)) (node (lf 8657838145) (lf 9002749779680795328532) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 8560118005998136262698) (lf 13355901063)) (node (lf 10847144907794593103878) (lf 1116978477548142608) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638143173) (lf 138550679928886) (lf 15638143173) (lf 15638143173)) (node (lf 7584211051) (lf 118760410701912) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973577) (lf 3457393) (lf 1062964973934575698) (lf 1140973577)) (node (lf 95119232770189) (lf 702645110390882328) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995624981) (lf 9150548936441364922432) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 9002677715489687502856) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252196339615170568) (lf 878301993364799516) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93696104730989123407757334) (lf 102265050841116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057749) (lf 1004413776705437704) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245789) (lf 8560027917512914272268) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730829) (lf 1135014320695902262) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399599773) (lf 1116987273641574444) (lf 103916399599773) (lf 103916399599773)) (node (lf 7449944167) (lf 1004423674189283364) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 8707709960891962720276) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 8707610890496253411364) (lf 1106053)) (node (lf 1826971) (lf 13087014996) (lf 1826971) (lf 1826971)) (node (lf 1564847) (lf 100067235512366) (lf 1564847) (lf 1564847)) (node (lf 1621361843598311524) (lf 1099000915765919782) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 5033271307) (lf 3457359) (lf 945863686236028984) (lf 5033271307)) (node (lf 127554490237064) (lf 1135002771930857488) (lf 127554490237064) (lf 127554490237064)) (node (lf 1941707) (lf 16643981390) (lf 1941707) (lf 1941707)) (node (lf 8255332435) (lf 1004418179181199434) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161436819) (lf 3416479) (lf 9003002018643323879512) (lf 14161436819)) (node (lf 131403384971431) (lf 7895990173451506008088) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 1135026961187029076) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 8560117987306438590472) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 7969822190145161576584) (lf 11678277678) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115288719513) (lf 1116978477548601372) (lf 106115288719513) (lf 106115288719513)) (node (lf 12987084341976450662432) (lf 1004400582834143244) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007727) (lf 8117414146134136815628) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 945863684893851684) (lf 1409359877)) (node (lf 6510092321) (lf 1135026961187029027) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 837765195719196718) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 1044957721042681906) (lf 7181262891) (lf 7181262891))) (node (node (lf 24740957921293) (lf 3391835) (lf 9003056044246666379320) (lf 24740957921293)) (node (lf 129205167055019) (lf 102261024309264) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970471896088716) (lf 917600) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727597867093) (lf 1044957723592818776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 1597456) (lf 1237015) (lf 1237015)) (node (lf 7583834129) (lf 837753101091291160) (lf 7583834129) (lf 7583834129)) (node (lf 53332287332377) (lf 1117012562409160794) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389615723) (lf 8117477194329896861704) (lf 8389615723) (lf 8389615723))) (node (node (lf 8043618171440365453450) (lf 12885450816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550665770) (lf 102266124582956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990887) (lf 1062972117002059788) (lf 1990887) (lf 1990887)) (node (lf 1827007) (lf 8707854071681992327180) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1006706695) (lf 3227955) (lf 882808892198191142) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 963853888912556048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630405) (lf 1116988373153480750) (lf 1630405) (lf 1630405)) (node (lf 110016824881924623630630956) (lf 107764958855228) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140973575) (lf 3211625) (lf 9003074060844199149628) (lf 1140973575)) (node (lf 59926403964941) (lf 119853210615824) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410953375891) (lf 102261024473146) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798647) (lf 6789032397843495747592) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429905047) (lf 878304192119652376) (lf 14429905047) (lf 14429905047)) (node (lf 1089973376418857106) (lf 981868288093667352) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675210) (lf 1004384089891045384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084829) (lf 7969660049559096819724) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 86322065875085) (lf 16912449603) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064438813) (lf 819749697698054188) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906709733) (lf 1062972117538930708) (lf 15906709733) (lf 15906709733)) (node (lf 141304157634752) (lf 6936741465019331723284) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 13745036271623) (lf 3375425) (lf 8707709972986590625834) (lf 13745036271623)) (node (lf 15503581351) (lf 819749693805658128) (lf 15503581351) (lf 15503581351)) (node (lf 1777801) (lf 119859250413626) (lf 1777801) (lf 1777801)) (node (lf 7449927759) (lf 127556503724136) (lf 7449927759) (lf 7449927759))) (node (node (lf 10035172900632860393480) (lf 3228021) (lf 1062968272469459032) (lf 10035172900632860393480)) (node (lf 130303739125901) (lf 9297861658262689251352) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327403610133) (lf 105560633245760) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077753) (lf 7969732104954111623176) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094462613) (lf 107212853608476) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 119857237147676) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 1004421473286946824) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719069) (lf 8117315066942334484492) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615939724) (lf 981891933633462330) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472877) (lf 94565516869676) (lf 139101174472877) (lf 139101174472877)) (node (lf 7449927719) (lf 1062972118612672548) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 1044942875622440980) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 8560054952304818077732) (lf 1597573)) (node (lf 1826959) (lf 136352529055828) (lf 1826959) (lf 1826959)) (node (lf 8657575997) (lf 117659421818926) (lf 8657575997) (lf 8657575997)) (node (lf 16712016103) (lf 122608701227050) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033517067) (lf 3227987) (lf 1062957276547874872) (lf 5033517067)) (node (lf 1400875) (lf 688144) (lf 1400875) (lf 1400875)) (node (lf 15906611403) (lf 786516) (lf 15906611403) (lf 15906611403)) (node (lf 16846332147) (lf 1044957722653294666) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 3359103) (lf 46731190542357) (lf 46731190542357)) (node (lf 1071961176664260750) (lf 100065759117336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191327264458147414166) (lf 136347495825492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641107641) (lf 7453331357280361742344) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3959660571) (lf 878304193596047406) (lf 3959660571) (lf 3959660571)) (node (lf 136901614297241) (lf 9298140883638609985564) (lf 136901614297241) (lf 136901614297241)) (node (lf 827459) (lf 107764958461964) (lf 827459) (lf 827459)) (node (lf 2105583) (lf 945863683283238924) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 1062957275205697572) (lf 2483200005)) (node (lf 105563922071704) (lf 136352529055840) (lf 105563922071704) (lf 105563922071704)) (node (lf 1663171) (lf 864786793483468846) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 122608701341752) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887652997286160605194) (lf 3408225) (lf 972885284268736572) (lf 9887652997286160605194)) (node (lf 8633913991695816810658) (lf 105560632983568) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12322920488879339913230) (lf 16912449648) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028083) (lf 1099000919121363032) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838675991) (lf 13086867472) (lf 5838675991) (lf 5838675991)) (node (lf 32439284424723) (lf 864774698855563288) (lf 32439284424723) (lf 32439284424723)) (node (lf 14564384921) (lf 138546787516512) (lf 14564384921) (lf 14564384921)) (node (lf 16980599027) (lf 8707836055084459556872) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537319477269) (lf 1597524) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648923) (lf 117659287601196) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 1004396185324437524) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 9003074034455920082956) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 1044942876830400550) (lf 4764917767)) (node (lf 15369347237) (lf 1116976278524854288) (lf 15369347237) (lf 15369347237)) (node (lf 1777863) (lf 105565330604086) (lf 1777863) (lf 1777863)) (node (lf 13429788193594314358828) (lf 1062972120223285308) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5301723147) (lf 3342697) (lf 1062958376864809030) (lf 5301723147)) (node (lf 4094009357) (lf 136347495694352) (lf 4094009357) (lf 4094009357)) (node (lf 981902380672499858) (lf 963875879145603136) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 8117197971152999383048) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619751945) (lf 963859940656201752) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772796951) (lf 1116976278525444120) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956382669815962) (lf 860285394489851912) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 9002677717688710758412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730843) (lf 107214598160438) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311917) (lf 864785691690139692) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443613413) (lf 107764958658596) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 7453313349478921994260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188963496369373188) (lf 3547567) (lf 1062957275608350762) (lf 1188963496369373188)) (node (lf 12416508069) (lf 981879282806915088) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 138550948364346) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 134153573490804) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 3252619) (lf 1098999268511744092) (lf 5570207763)) (node (lf 130304812884109) (lf 774702704026288152) (lf 130304812884109) (lf 130304812884109)) (node (lf 12544308438262711230484) (lf 1135012667536048192) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 113643749955258445950943320) (lf 6936741458422261956616) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88520954912905) (lf 11544059948) (lf 88520954912905) (lf 88520954912905)) (node (lf 7010591510958326464662) (lf 138548935098396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297944732) (lf 1062954524547579912) (lf 138553297944732) (lf 138553297944732)) (node (lf 139104664527037) (lf 6936741460621285212172) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270359) (lf 105564055797824) (lf 270359) (lf 270359)) (node (lf 1135012671898730668) (lf 963864885774172204) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16577798375) (lf 1004406082137194534) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 9002902902068126203924) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 8560262109091584475156) (lf 286725)) (node (lf 1319063) (lf 119859854393422) (lf 1319063) (lf 1319063)) (node (lf 532543) (lf 9298140892434703007788) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 1004418176765280294) (lf 16577781927) (lf 16577781927))) (node (node (lf 1122439) (lf 3342663) (lf 1062957276145221682) (lf 1122439)) (node (lf 15637733513) (lf 11677319184) (lf 15637733513) (lf 15637733513)) (node (lf 12175328519691862294538) (lf 12885688384) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584194665) (lf 1004421477447696454) (lf 7584194665) (lf 7584194665))) (node (node (lf 10403094675) (lf 3473785) (lf 9002983994349209714758) (lf 10403094675)) (node (lf 1062952877763625100) (lf 774702706307989528) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426781003847) (lf 117654187327572) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955257345633878072) (lf 6936804508817045258248) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 119309428007061) (lf 981891932693938220) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515577) (lf 864776896805077020) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 1004384090159480844) (lf 778319) (lf 778319)) (node (lf 9445872513900345000124) (lf 882806691430072332) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1204363) (lf 3522847) (lf 7969822192339821985828) (lf 1204363)) (node (lf 4362346525) (lf 117655261069347) (lf 4362346525) (lf 4362346525)) (node (lf 869299194305118368) (lf 138550143057966) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2040041) (lf 1062972119015325738) (lf 2040041) (lf 2040041))) (node (node (lf 11476787339) (lf 3359063) (lf 8560199078488010473528) (lf 11476787339)) (node (lf 102816082665643) (lf 16643981328) (lf 102816082665643) (lf 102816082665643)) (node (lf 1941725) (lf 14362083414) (lf 1941725) (lf 1941725)) (node (lf 16846315731) (lf 1004423677276291154) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321931657349) (lf 3539327) (lf 86321931657349) (lf 86321931657349)) (node (lf 7583686701) (lf 117657945423896) (lf 7583686701) (lf 7583686701)) (node (lf 53332287348821) (lf 9298140915524447191126) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360888) (lf 9002857859474782650376) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550643867) (lf 981891932828155950) (lf 12550643867) (lf 12550643867)) (node (lf 1116998273120780440) (lf 95669054717996) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 106994141370981130044981282) (lf 1004413776973873164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 1098986070614114316) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 8707836070477622345764) (lf 11074117765)) (node (lf 1351843) (lf 774702701744422928) (lf 1351843) (lf 1351843)) (node (lf 56630687948871) (lf 963865984212058158) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772246187) (lf 1004421476508172344) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988683) (lf 3539297) (lf 8117459208518689669180) (lf 11610988683)) (node (lf 3020251173) (lf 6443139088) (lf 3020251173) (lf 3020251173)) (node (lf 50033483997203) (lf 864791191529979958) (lf 50033483997203) (lf 50033483997203)) (node (lf 136355885498596) (lf 1062977068226936936) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10268893319) (lf 13087146000) (lf 10268893319) (lf 10268893319)) (node (lf 102816619585683) (lf 981868287690965016) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 13154902111) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 9003056017858387312648) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 917539) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 138550008840236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 891817739512496148) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 8117306064141126238228) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 9003074048749571244070) (lf 11208351879)) (node (lf 56628540203047) (lf 85767544340496) (lf 56628540203047) (lf 56628540203047)) (node (lf 1777861) (lf 12214599734) (lf 1777861) (lf 1777861)) (node (lf 16980484269) (lf 122609104093258) (lf 16980484269) (lf 16980484269))) (node (node (lf 95667109314694) (lf 3309933) (lf 972892981387001938) (lf 95667109314694)) (node (lf 59926403915789) (lf 6346382606463792283672) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610195) (lf 1135012667535818816) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577781943) (lf 8117233999950018412552) (lf 16577781943) (lf 16577781943))) (node (node (lf 84626873552489231146975240) (lf 1116999920173121560) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 65424633258023) (lf 8043555121041219354652) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 891817738707189768) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 882795696313630732) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914386137229) (lf 107214598307894) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187757) (lf 864785693971841068) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369543845) (lf 1004413778584485924) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 882808890990231572) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 9003056024455457079316) (lf 155659)) (node (lf 1269911) (lf 117660831105108) (lf 1269911) (lf 1269911)) (node (lf 1581247) (lf 1116987273641852972) (lf 1581247) (lf 1581247)) (node (lf 66528037642343) (lf 1044957720237375526) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1253513) (lf 3293515) (lf 8707709980683172020280) (lf 1253513)) (node (lf 15637880969) (lf 95663954444304) (lf 15637880969) (lf 15637880969)) (node (lf 1053962173196812426) (lf 688206) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 1062958376529264710) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 3219847) (lf 8117540285406610391122) (lf 14161207443)) (node (lf 61026049810471) (lf 6715398552731947221016) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215052822) (lf 119853210615892) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775456441) (lf 7748461248061741924360) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7969714099905612644488) (lf 107213927350316) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524816023577) (lf 981870486714220572) (lf 66524816023577) (lf 66524816023577)) (node (lf 12986944728738600517664) (lf 860280996711710732) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056891) (lf 8707691942095406694412) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 882808892063973412) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 1135024766928781398) (lf 6509830169) (lf 6509830169)) (node (lf 1153027620231119008) (lf 9150404811357684154414) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742763) (lf 909832140035276850) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3490135) (lf 8707836081472738623544) (lf 13624500363)) (node (lf 129205167038635) (lf 963870381587218448) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832672909) (lf 14630649946) (lf 14832672909) (lf 14832672909)) (node (lf 2007157) (lf 1098993770618060882) (lf 2007157) (lf 2007157))) (node (node (lf 83572884127876) (lf 107213926793232) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362444817) (lf 136349643374616) (lf 4362444817) (lf 4362444817)) (node (lf 53332287348761) (lf 1117010363386036310) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445854496202495295672) (lf 1044942874817134600) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550627467) (lf 12483584058) (lf 12550627467) (lf 12550627467)) (node (lf 67623924949035) (lf 783720900679024684) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 1044940126306500620) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 8707836057283482812428) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221798021) (lf 3244337) (lf 9003056033251550101540) (lf 13221798021)) (node (lf 1351717) (lf 837753097467133968) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 9298140893534214635566) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930661) (lf 1062972119954849848) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11611119757) (lf 3309923) (lf 8560280145480326545468) (lf 11611119757)) (node (lf 24741897609229) (lf 117654187327504) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438002440724053245970) (lf 864793388674187322) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 1099008066416705644) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 10939990040) (lf 14429642899) (lf 14429642899)) (node (lf 837769598262853778) (lf 963853889584152600) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961242) (lf 860264503768612872) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 6789068428839538032652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 16643981347) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026797) (lf 7896026213243641315372) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 1004421474092253204) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 882796796362145812) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 8707691958588081111082) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 1134992876326060048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14564237449) (lf 105565599039546) (lf 14564237449) (lf 14564237449)) (node (lf 7584211047) (lf 122610043617368) (lf 7584211047) (lf 7584211047))) (node (node (lf 18143082815497) (lf 3482023) (lf 1098993770953605202) (lf 18143082815497)) (node (lf 130303739125925) (lf 8043483061248158040088) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135158293) (lf 981890278326222912) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 6272631650169745866760) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84628054252200188107210760) (lf 107212853379100) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101717107957927) (lf 105563585773596) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555767837) (lf 945860934235734024) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245757) (lf 8707601870102859120652) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6936696433977169445004) (lf 107214866595898) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021037) (lf 963864884029325356) (lf 139100906021037) (lf 139100906021037)) (node (lf 7986815079) (lf 1044940127917113380) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 945863683820109844) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 6789167521225479897124) (lf 1138821)) (node (lf 1237135) (lf 7516880931) (lf 1237135) (lf 1237135)) (node (lf 1581121) (lf 102266258800686) (lf 1581121) (lf 1581121)) (node (lf 1621361844068098150) (lf 860288695306485802) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 2885804043) (lf 3490127) (lf 972885284000301112) (lf 2885804043)) (node (lf 1044936279761125512) (lf 12214255632) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663117) (lf 16912449614) (lf 1663117) (lf 1663117)) (node (lf 8255332403) (lf 1004421477716131914) (lf 8255332403) (lf 8255332403))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 9003056064037875679324) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 783709904489005080) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 7516979284) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 8707691939896383438856) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7969822190145161560200) (lf 11677491246) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136902151184567) (lf 1134992876326518812) (lf 136902151184567) (lf 136902151184567)) (node (lf 843877) (lf 860288693293219852) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 8560136003903971360780) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 972885282658123812) (lf 2483101701)) (node (lf 10805813401) (lf 1135026965952036954) (lf 10805813401) (lf 10805813401)) (node (lf 680003) (lf 864786791604420654) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 1062954527366152242) (lf 16040960235) (lf 16040960235))) (node (node (lf 80999653353768227677749252) (lf 3490139) (lf 9003074058645175894072) (lf 80999653353768227677749252)) (node (lf 129204361715851) (lf 105558753935376) (lf 129204361715851) (lf 129204361715851)) (node (lf 61028197556295) (lf 16643981408) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676557187077582389332) (lf 1062968272133914712) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1677910035) (lf 107214597963792) (lf 1677910035) (lf 1677910035)) (node (lf 1369129474180087824) (lf 864774696976515096) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 66526426865689) (lf 1135026961187078234) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389615707) (lf 8117513223126915891208) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 105564659515436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 1099000914021089292) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 9003001976861882023948) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617319431) (lf 3277107) (lf 8707709970787567370278) (lf 2617319431)) (node (lf 1315106069256880132) (lf 981868287690473488) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14564253893) (lf 1135002771931398190) (lf 14564253893) (lf 14564253893)) (node (lf 13429734148749317144620) (lf 122608701374524) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 3154255887) (lf 3228009) (lf 972886384317235270) (lf 3154255887)) (node (lf 4094009381) (lf 119854284357648) (lf 4094009381) (lf 4094009381)) (node (lf 133605092909203) (lf 1135009369000935482) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 6936606350433440595976) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 864780748853870616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8929061901273685835922) (lf 981868289167409176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 860277697908342792) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558109) (lf 8117234002149041668108) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 103914386186389) (lf 16913031292) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860077) (lf 9150404810258172526636) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443580645) (lf 1099000914557960212) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 8707628896098669903892) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13745036271621) (lf 3408193) (lf 909834888277475370) (lf 13745036271621)) (node (lf 12282290311) (lf 864785690750451728) (lf 12282290311) (lf 12282290311)) (node (lf 1908873) (lf 12483035194) (lf 1908873) (lf 1908873)) (node (lf 7449927727) (lf 127558315704424) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 3277173) (lf 1098997069488488536) (lf 1204243)) (node (lf 103915460010125) (lf 94568200896536) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327672045589) (lf 1116998268757999680) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305946681) (lf 8707601867903835865096) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 119307280507029) (lf 1135014318951071772) (lf 119307280507029) (lf 119307280507029)) (node (lf 100617327796375) (lf 10469769244) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 1004423672310235144) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719037) (lf 8560036924712169029644) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414155484147122316) (lf 107214866743354) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 1116987273641623596) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986798631) (lf 1099000915631702052) (lf 7986798631) (lf 7986798631)) (node (lf 3326217) (lf 1062957274131955732) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 8707628904894762926116) (lf 1138823)) (node (lf 8191210140627507527822) (lf 138546787287075) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 96718788228421268288241696) (lf 119858445107246) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908967) (lf 891817740988891178) (lf 1908967) (lf 1908967))) (node (node (lf 9597722763) (lf 3277139) (lf 1098986073566904376) (lf 9597722763)) (node (lf 90067113590792198824411146) (lf 14362001424) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832722061) (lf 917588) (lf 14832722061) (lf 14832722061)) (node (lf 16443662547) (lf 1062960575552520266) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182728842672787832836) (lf 3383707) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1071961176664227982) (lf 102264782405656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571222) (lf 138546787516500) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185305) (lf 7748479262460251439112) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6107144219) (lf 878307492130979886) (lf 6107144219) (lf 6107144219)) (node (lf 12953526425) (lf 85769423945756) (lf 12953526425) (lf 12953526425)) (node (lf 876647) (lf 122608700981260) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 972885281047511052) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 1098986072224727076) (lf 9463472261)) (node (lf 303139) (lf 138551552344160) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 9150449847353957941294) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 891817741928415288) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652997285959254020) (lf 3440993) (lf 990899682778251324) (lf 9887652997285959254020)) (node (lf 8633859947400709554314) (lf 1116998268757737488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 138555109113976) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 1044956072647655516) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838659603) (lf 13086916624) (lf 5838659603) (lf 5838659603)) (node (lf 63225878470707) (lf 9150449835259330035736) (lf 63225878470707) (lf 63225878470707)) (node (lf 136903762043033) (lf 1135043453861691488) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980599019) (lf 9002983960264349253640) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129505521677) (lf 14362894422) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399583387) (lf 119858310889516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925283) (lf 860288693830090772) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 6272631656766815633428) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 1062957275339915302) (lf 4765048839)) (node (lf 15369281669) (lf 1134990677302771728) (lf 15369281669) (lf 15369281669)) (node (lf 1908935) (lf 12214452278) (lf 1908935) (lf 1908935)) (node (lf 16980484331) (lf 1099000917242314812) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301723143) (lf 3178861) (lf 972888583340490826) (lf 5301723143)) (node (lf 7315365933) (lf 138546787385360) (lf 7315365933) (lf 7315365933)) (node (lf 1089988771729391762) (lf 981890277923520576) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 6051198663690790535176) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 963877532842246168) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424767508531) (lf 1134990677303361560) (lf 65424767508531) (lf 65424767508531)) (node (lf 1810525) (lf 1004400582565707784) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 6125057699778824273932) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521223348365) (lf 107214598209590) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311901) (lf 864785692092792876) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 122608701177892) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 7748461254658811691028) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188963496839159814) (lf 3162439) (lf 9003001993354556440618) (lf 1188963496839159814)) (node (lf 11208532105) (lf 94564442800144) (lf 11208532105) (lf 11208532105)) (node (lf 58829979639883) (lf 12885540928) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407344877742) (lf 134155385471092) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3422773267) (lf 3375481) (lf 1062977068562481256) (lf 3422773267)) (node (lf 846771849111306380) (lf 774702704428941336) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 9298276011418640646208) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 8117333079141820743688) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715631349909) (lf 11543273516) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925158) (lf 7084369465202851627036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1062972116733624328) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 882798994848563212) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 221207) (lf 107215269527616) (lf 221207) (lf 221207)) (node (lf 1135012671898730652) (lf 9150548925446248644652) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638257831) (lf 107764958674982) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 9002920916466635718676) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 8707836061681529323540) (lf 548869)) (node (lf 1319055) (lf 13087014990) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 94565516967980) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 1004421475300212774) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268778629) (lf 3162443) (lf 9003001997752602951730) (lf 10268778629)) (node (lf 12416491657) (lf 864786790262095888) (lf 12416491657) (lf 12416491657)) (node (lf 15772377291) (lf 12885819456) (lf 15772377291) (lf 15772377291)) (node (lf 8657969261) (lf 1004423676470984774) (lf 8657969261) (lf 8657969261))) (node (node (lf 12013707411) (lf 3506553) (lf 9003074066341757288518) (lf 12013707411)) (node (lf 1433647) (lf 9150359763266782461976) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 117655261069396) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554793) (lf 882806691161636872) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 119307817394313) (lf 94568939520044) (lf 119307817394313) (lf 119307817394313)) (node (lf 35737953558553) (lf 864776897878818844) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 860277698176778252) (lf 1827035) (lf 1827035)) (node (lf 9445872513899808129212) (lf 7969822179145682452492) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597579) (lf 3178789) (lf 8560118002699601379364) (lf 1597579)) (node (lf 6509830173) (lf 117660831318102) (lf 6509830173) (lf 6509830173)) (node (lf 1153027620231151800) (lf 6863008546213539004462) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925227) (lf 107764958773298) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 3408215) (lf 8560235107285029503032) (lf 13624270987)) (node (lf 96218878664843) (lf 16912449552) (lf 96218878664843) (lf 96218878664843)) (node (lf 1810573) (lf 14362214486) (lf 1810573) (lf 1810573)) (node (lf 16846315699) (lf 1044957723190165586) (lf 16846315699) (lf 16846315699))) (node (node (lf 702645114753925252) (lf 107214866432035) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362461201) (lf 119856968712216) (lf 4362461201) (lf 4362461201)) (node (lf 66526426882133) (lf 117655261151318) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812229816) (lf 945863683014803464) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698127515) (lf 107214061436974) (lf 14698127515) (lf 14698127515)) (node (lf 1531963) (lf 7084333445201925619756) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 1004418175020449804) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 8560181039900245147660) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221601413) (lf 3326251) (lf 9002983975657512042532) (lf 13221601413)) (node (lf 1368227) (lf 783709901133381648) (lf 1368227) (lf 1368227)) (node (lf 47834057990151) (lf 963865985285799982) (lf 47834057990151) (lf 47834057990151)) (node (lf 9224444023324234301610) (lf 1004423675531460664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049477) (lf 3162467) (lf 8560199080687033729084) (lf 95118293049477)) (node (lf 4094009387) (lf 7516880912) (lf 4094009387) (lf 4094009387)) (node (lf 63228026216531) (lf 9298023804341949300790) (lf 63228026216531) (lf 63228026216531)) (node (lf 138554908754148) (lf 1062977070374420584) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12282175639) (lf 136352529055760) (lf 12282175639) (lf 12282175639)) (node (lf 133603213631667) (lf 83569326850072) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694859) (lf 122608834625599) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 9003074032256896827400) (lf 16846250203) (lf 16846250203))) (node (node (lf 85835946946058649289785356) (lf 1335408) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 7084369473998944649260) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 1004413777510744084) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 8560027921910960783380) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 6936804527508742930474) (lf 13355835527)) (node (lf 10846928735012479320070) (lf 85768349646864) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1908933) (lf 12214730806) (lf 1908933) (lf 1908933)) (node (lf 1135037413930598572) (lf 115461875818578) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9346855575561) (lf 3342701) (lf 990907379896516690) (lf 9346855575561)) (node (lf 59927477723149) (lf 85772107743256) (lf 59927477723149) (lf 59927477723149)) (node (lf 48933972369429) (lf 963875879816708160) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577650871) (lf 8559955857719852957704) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054144109948558278664) (lf 1135014318682636312) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 65424633258007) (lf 95667980976156) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398294557) (lf 1004411577682149384) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 7305649320498383061004) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572181645) (lf 107214598438966) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187741) (lf 9150449846254446313516) (lf 106115557187741) (lf 106115557187741)) (node (lf 9003074085041038983332) (lf 1004418176631062564) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326211) (lf 7453331363877431509012) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3490073) (lf 9003074038853966594068) (lf 286739)) (node (lf 1269903) (lf 119852807913507) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 1135001672419770412) (lf 1564859) (lf 1564859)) (node (lf 66528037642341) (lf 1062954526560845862) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1138699) (lf 3342667) (lf 891820490707484728) (lf 1138699)) (node (lf 101166211170440) (lf 95665028186128) (lf 101166211170440) (lf 101166211170440)) (node (lf 1663173) (lf 786510) (lf 1663173) (lf 1663173)) (node (lf 7852679219) (lf 1062972120894373958) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 3375485) (lf 9002984000946279481426) (lf 12013756563)) (node (lf 91277957943849737030778894) (lf 7084333434206809341976) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415315) (lf 119854284357716) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775325369) (lf 7969822176946659196936) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7969822190145161576596) (lf 1135014320024813612) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1405158271937331224) (lf 85768350105628) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 106390194929471084095537184) (lf 1004396184787566604) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056887) (lf 9002839847275296391180) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3309861) (lf 8560136017098110894116) (lf 1089541)) (node (lf 4362346513) (lf 119859854442586) (lf 4362346513) (lf 4362346513)) (node (lf 1597507) (lf 8043618181331607306286) (lf 1597507) (lf 1597507)) (node (lf 7449960523) (lf 1004423675128807474) (lf 7449960523) (lf 7449960523))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 9002983986652628320312) (lf 7453250302387237781643)) (node (lf 129204227498123) (lf 100063074762768) (lf 129204227498123) (lf 129204227498123)) (node (lf 15906414733) (lf 136354072559706) (lf 15906414733) (lf 15906414733)) (node (lf 66528306159701) (lf 1099000918718709842) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 85771907383428) (lf 107214061027344) (lf 85771907383428) (lf 85771907383428)) (node (lf 7583834157) (lf 138548666662936) (lf 7583834157) (lf 7583834157)) (node (lf 66526426882073) (lf 9298276023513268551766) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 1062957273326649352) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 13087752250) (lf 14698111115) (lf 14698111115)) (node (lf 67623924949019) (lf 9297942734051098345516) (lf 67623924949019) (lf 67623924949019)) (node (lf 1876131) (lf 1044957718492545036) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 9002983962463372509196) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7231862348606289805445) (lf 3162419) (lf 9003074047650059616292) (lf 7231862348606289805445)) (node (lf 1315075282931302404) (lf 864774695634010128) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14430036103) (lf 95665028595758) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930605) (lf 1098979471933300792) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907278172292) (lf 3342691) (lf 8707908141265799938108) (lf 774704907278172292)) (node (lf 59926403964965) (lf 117655261069328) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020455122562727954) (lf 8043645209526441345082) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 5460866824533992112136) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 13087473688) (lf 12282159239) (lf 12282159239)) (node (lf 1089973376620322978) (lf 963853890657894424) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357895706) (lf 1004379691844468744) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 6936642381429482881036) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 16643981379) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 8043600165833586163756) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 1004423673115541524) (lf 7315693605) (lf 7315693605)) (node (lf 17249050817) (lf 9002758786880050085908) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 9002839863767970807850) (lf 7305658333200028598407)) (node (lf 12282355879) (lf 783720896249823248) (lf 12282355879) (lf 12282355879)) (node (lf 15637979273) (lf 12482936890) (lf 15637979273) (lf 15637979273)) (node (lf 7584211023) (lf 120959433957468) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140957193) (lf 3178869) (lf 990910678431400024) (lf 1140957193)) (node (lf 103915460059277) (lf 702645111196188696) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327672078421) (lf 981890279399964736) (lf 64327672078421) (lf 64327672078421)) (node (lf 70926621122665) (lf 6789140484234552836104) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 84628054252200188107194376) (lf 981891931620196380) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 101717107957911) (lf 10469670940) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057693) (lf 1004418174752014344) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180221) (lf 9002749775282748817420) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117288054694580748428) (lf 107214866645050) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 981879282807242796) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274567) (lf 1044957720103157796) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 972885281584381972) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 882798996459175972) (lf 1204357)) (node (lf 1564823) (lf 13087146068) (lf 1564823) (lf 1564823)) (node (lf 4362575929) (lf 105564793733166) (lf 4362575929) (lf 4362575929)) (node (lf 1621361844068098148) (lf 1004406082405629994) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 2885902347) (lf 3539279) (lf 990899682509815864) (lf 2885902347)) (node (lf 127555698213000) (lf 12482723856) (lf 127555698213000) (lf 127555698213000)) (node (lf 14832722117) (lf 14362001492) (lf 14832722117) (lf 14832722117)) (node (lf 7718199347) (lf 1004423676739420234) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 3506557) (lf 9003074078436385194076) (lf 1220629)) (node (lf 855780147877691534) (lf 783709905562746904) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116066455) (lf 136347495694420) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238745) (lf 9002839845076273135624) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269787) (lf 13087653934) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 981870487116922908) (lf 12416639129) (lf 12416639129)) (node (lf 876645) (lf 1004403881369075724) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 8707709956493916209164) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 990899681167638564) (lf 1409392645)) (node (lf 12953329821) (lf 13087146080) (lf 12953329821) (lf 12953329821)) (node (lf 1614019) (lf 7896071250339426730030) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 1062972119552196658) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 909834889485434940) (lf 9887580933094851559428)) (node (lf 129205167022219) (lf 963875879145439248) (lf 129205167022219) (lf 129205167022219)) (node (lf 43435743043599) (lf 16912449632) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724918087124272316500) (lf 1062972122102333528) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1677910023) (lf 105564055535632) (lf 1677910023) (lf 1677910023)) (node (lf 1369155863667130412) (lf 7896071238244798824472) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 66526963769369) (lf 1135026961187209306) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389615675) (lf 8117540244724680163336) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944730714125) (lf 1597518) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 11543363628) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 860277698713649172) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 8707908114877520871436) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764803079) (lf 3326259) (lf 945863685028069414) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 83569326358544) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15637995717) (lf 9298276001523035996206) (lf 15637995717) (lf 15637995717)) (node (lf 13429788193594314407980) (lf 1004413780195098684) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5301739535) (lf 3260777) (lf 990900782826750022) (lf 5301739535)) (node (lf 3020201997) (lf 1135026961187029008) (lf 3020201997) (lf 3020201997)) (node (lf 133605361344659) (lf 981886980865081402) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130803) (lf 882782501905465352) (lf 16712130803) (lf 16712130803))) (node (node (lf 1253401) (lf 107212584894488) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 9298140881439586730008) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1004392885984198664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 8559955859918876213260) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 878304194132918326) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860061) (lf 9297978762848117375020) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 1004393987374891044) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 6936804515414115024916) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 3506497) (lf 990899681570291754) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 94563637493776) (lf 15503646887) (lf 15503646887)) (node (lf 15638143113) (lf 12483166266) (lf 15638143113) (lf 15638143113)) (node (lf 7449731119) (lf 129755526979692) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 3309941) (lf 1044956072983199836) (lf 1812111379)) (node (lf 130304812884133) (lf 6715389545532692463640) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308438262711230546) (lf 1135012667535917120) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 70926621024313) (lf 8707610875103090622472) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 101715094462601) (lf 878297596391964716) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968418983) (lf 10469900316) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 1044940126038065160) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653501) (lf 8707610877302113878028) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414157133615890572) (lf 107214866874426) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100905906333) (lf 1135001672419541036) (lf 139100905906333) (lf 139100905906333)) (node (lf 6912794663) (lf 1004400584578973734) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 1098986071150985236) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 9002776810074652622884) (lf 1204359)) (node (lf 1318945) (lf 138551552344148) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 11677728814) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712016101) (lf 1004423674591936554) (lf 16712016101) (lf 16712016101))) (node (node (lf 10403029131) (lf 3342675) (lf 7969885253729721565240) (lf 10403029131)) (node (lf 90068884532267570048622626) (lf 14630469648) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1810629) (lf 16643981396) (lf 1810629) (lf 1810629)) (node (lf 16443662515) (lf 1062972121162809418) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981044251920580612) (lf 3441023) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8781505959233624260750) (lf 105563317338136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061472918) (lf 1135043453861691476) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956054201) (lf 8117414143935113560072) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6107389979) (lf 107214061289518) (lf 6107389979) (lf 6107389979)) (node (lf 16711688377) (lf 1134992876326617116) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 891817738975625228) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 990899679557025804) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 8707755005684329529380) (lf 10000343173)) (node (lf 319523) (lf 136352529055856) (lf 319523) (lf 319523)) (node (lf 1876165) (lf 95665028448302) (lf 1876165) (lf 1876165)) (node (lf 16040943787) (lf 1004411580903374904) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997286160605188) (lf 3473761) (lf 1044942878306795580) (lf 9887652997286160605188)) (node (lf 8633913990596238000266) (lf 1135012667535654928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618231379) (lf 8043618185729653817398) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863588) (lf 1044957723861254236) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691175943) (lf 117660831105040) (lf 3691175943) (lf 3691175943)) (node (lf 11289668611578869858322) (lf 9298023787849274884120) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16711884953) (lf 1135043453861691504) (lf 16711884953) (lf 16711884953)) (node (lf 16980599003) (lf 8707854069482969071624) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 14631329882) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393259) (lf 11543511084) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990851) (lf 1004406080929234964) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 6789140490831622602772) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 1098986072358944806) (lf 9597689991)) (node (lf 1026915284114751620) (lf 783712100156669968) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630345) (lf 12214501430) (lf 1630345) (lf 1630345)) (node (lf 15906726061) (lf 108864806051910) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301985295) (lf 3195245) (lf 990902981850005578) (lf 5301985295)) (node (lf 7315234829) (lf 136347495825424) (lf 7315234829) (lf 7315234829)) (node (lf 1089990970752647314) (lf 105559559405632) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 6789068426640514777096) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945329673) (lf 981891931351760920) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772698647) (lf 1116976278525575192) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555817045) (lf 860288693024784392) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 6272631652368769122316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103914654638229) (lf 963870386754863158) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570745373) (lf 7896071249239915102252) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906676901) (lf 891817740586237988) (lf 15906676901) (lf 15906676901)) (node (lf 3252619) (lf 8117396136133673811988) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188963496839159812) (lf 3227975) (lf 8707908131370195288106) (lf 1188963496839159812)) (node (lf 15637733541) (lf 94565516541968) (lf 15637733541) (lf 15637733541)) (node (lf 50033081278475) (lf 12885590080) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129856946281) (lf 909835989198389318) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570256915) (lf 3408249) (lf 1099005865581510760) (lf 5570256915)) (node (lf 1062952877763674276) (lf 7895981166252251250712) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48934106587207) (lf 119852807913550) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 8707628889501600137224) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119307817394325) (lf 13087637548) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076653869361651925142) (lf 837755298235498524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 1098983321566609416) (lf 794719) (lf 794719)) (node (lf 139104127525053) (lf 8707628891700623392780) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 188431) (lf 1116998271643877440) (lf 188431) (lf 188431)) (node (lf 1135011022429847708) (lf 981879283209945132) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040911047) (lf 122608701194278) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 7969939277134040809492) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p34936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46560319194862b1ed418a821ca48b01b43038450a487038c070802ca483104436e814706fd48fe2bf87cb0b1d26760d6899ca47b1f2c299856d023648748d2923aa0af415c27284f31fd9415e87284ed1fdd137621e84dc9f9b415c2768fcca47708941e792398336072a91bc4ed21cd48d627690e8a4671f0c2c1922d097e22c4459891d122622e445391bf03f6142a918c7c30a6215b490e922f844e23140e5881990f62062916c19f0e7212fc2a6522b8e820f0a914d0331f8213ac81b45938afe164a913c5350a62149c5a652258822051c1bd5223834200b2910c57f0f8646fc37d921f917a24064818900a43b15fc113856d0b1d486e6708ce9097e33ba76dd21b1db6070c0e28ece9db73b940df8edaa4373b8476a81c11e3d48667fb90f509ce43b290bc7990f421e0226ec6a909b948560d180c103d9484e2c486e3089a147a26ec11309b9484621d86450b850f1620783c4a41f080c106818a908f18b404885a50542233c4388846a41b082c10c818aa41747fc11a820d03e1482608484dea40f40cc2719034a40b16242a052038b0e162426c46058c0a18043da5201854a0f0a1a0c243068147fe11a818aa3fb0cac61e51fb887a042426e51f98e820f12168c62d04820b4485451f78f9e10a28fac43d09b947ce2f780570c2601ec8f8c8d90fe722dc3f943c7881e0f1a8f7c40f0e820f1a8f6c1a503e547ae32280ad057d0c76209831c9eff103411b842484bf09142f1825e9ef73dfc7bd82cb1f2d3dfe16e82c71efd44de16d9136853b0904048829ca3d30c648f3c67b0cf2170a8f2c24101220a8a8f1c45108f13d4e7a9816302be3d327a9cf8702ba3d4a8f0c24504f60dfc13c51dfa3be478462d838d18d147861c3838b1911477e5968b1b07122c7a8eec049024d476e3d087970e5547663dd8760a3af052428e51d5881e1a6c34f83c8a3a7080c106818ca3a3103c34d869f0785473e120809b0545473612282f5238d472e101820d032547262f186c0901322dc40451c7808a097a8e2c5db0ef61b028e1c77d0d8547062d485ab0e9946fe298858ea37b1f3c3c351bb87ea1f3c21551b98f7e10728dbc57f0f8e1642469c5cd11a546d641f8826a367467c3e687b4a36310e42c48450909f026c15041959216213a0c8c191040a06528d7c11309c10da62048368a35b10e40338450a35700b48a0834906fd46a62c48151005a068410e4849923a21228d3c57f0b2207248d2c8bb1027244c40951a3847246860a48192a33f1cf439d85c2885b10343e8839508594676206842ca33721dc460c8c3118146661f98782a32f010c419802ca327051c11c83930325462639c819f076945ee2c3840f0e961ed28b9c6a902260d420fbc6990b861b6436241f583ea080c0fb50a98b4a462432c42558b960952470c5f700ba112a3f6c25300f21f7e414872d921a1fb22ebc72d2156175c84a472da30a3c3c396902522f6464c85185c5212a1774856862b05b2094c41587df11c242a43428652a15342542ee90ad22e642a4857519580da11e2396c5e521291ca639687990e5145ee01a917b2129464e2479094a32345f4415518f847a09528c6c7570cb1462e3ef88e10ca9462646e890b118d461e3428654a30b11a484a4257847a00e41728256a1531d5c24f90a8a30718ac32a5181846a063a8bfc0cf03a6077410e517d91f623820ecc1d9043945ee2f29024a2f31d6435c51778bde45d63428610a2e7178484a51718dce054c1bf516f81de3c3a8b6c4a31f0d221e443890b104d45ae0bd8171043945a6353874b06a5459e27680fb024145962e88256a2c71b9c0a9851ca2c3089c100858f1036247445c515f82424576416880791d2201a8adc7070e221ed28acc80f1186241a8abc207040a0c743d48380a2ab102409c86cf06d61c0c42c891d11f904c639f8556825704c400b812a8cb7028406746578cb6165c32b51538c561962898c59f0c2520ce082810304391e2e8a988328637104c18d47898f121e5c3c5483d849644c23f4c7e91079220e45b888290fb242c44347d78fae21f28a9c90b11a120fe485883ea0eb0014001862d0541234e3ac8658913b052410e48558c5a18ac83a47e18fc222723edc7db11a521463f08854906b20d44868850a2a31f94422514f921a20d2446c5d90bca177c87e431788260c5a3f2c7e51119453641a890d1081452e485883290a7214c421c8fb10854526122825ea28f17c43095145821204ba8a1c8bf100323b44004151829a05440165141829e052c016513f828a050c016442b881a10aa89ec73f034e155a89dc3e7046e10aa487c867123a243a364c10706a11b0e36485ab0d8544e616c82d7058a3dfa7b4d04505be3da2827d04f05be3dba89bc2df059241ca89ac5330a6214945a84ac195922b142958ac0a267425427190929f133e240778f10a263041c34f8350a25f081410681f2a25b08d40a38192a257081c10781f2a24f0db41d24253847a094a4fec2470b660d1c13c499d8f3e1e5c15583c6928b1e7c3cb81a5078924e64a289fd12720cac4ce4945a24e26a41938944a253041c01685bf06a5449e1948333125d44963cf879d22470194034821ca2430ca41998a90a23f09ec182511d808604ba768ced1223a00c401a8f48a23b3b4476e80391d9d3b46019803700763b4288dc2330839) (ReplayFast.packedGroup 6 0x15bc0cd873724d6495c058864901a60cc45e1830305360cac61182a518f2066c94fc737076d4a762bf822301a610ac21287970f9e0e741c88cb9197a2cb4634856f081204e492988b91122324c33780d70fce12e40cb819d033611ec6578c790ab645cc1e2529b8c760aea44ec589113921d63b188f510e946fe09281230059233646688a90a19034e65c80d3237e0fd464483f7065e2f0a8dfccbd197232d455291bf066632228dfc0d307960fc41f38bc318f2193c39b91bf24ad4a662c9924d02d9495e3e3925724a54a5e3ed88dea52b01c41308292a5070c5c18e8679057d327e113855d0b22327c45e853302364a0a069caa51972034c1988bc2a52708540c552918552191a945d14107010d9e06f84ba81a732e406983f306cd034e0698bc3251632e2947c74b0ab54a3611c839d23394a2e1988aa4939f046c0b440d381a632e24e6c6d50282143233ac7370336101c2b787bd044e15fc45c88bb10ce204c47a83b7076a072c0e687630ec2455c048862d0d1e03e432a88dd107e065446382a106821b4c33a88ca81a72de465e8cb501a60d9e64483331549034e1f28c790e6e066c203856f0f7a089c2bf83cb0b2222e445d88c510ce204c47a83b7076a072c0e6876323b2455c04883390d1e00dc07c8aa501a603a434087e7119604cc1b386cb06fe31a2069c2270afe273c4e6839d07222cb4634811b02721adc40f88ef01a61f52933c66f24cd4a263a281a906960f22943c2a506354a168b983c8a50720340b4481990322462940c19f0e720eda2a7c19f0a9d49fe1a2837aa4fb081c10a818ca4f7051c1c05279857a0f2293bd2570b2149d60d38558a4e71cd42a752718b9e0b94928926fa3221962935c22724d549b608d81caa4d7494c934d1a50399499e06b84b8a4cb32bc39f8558a4c7067439a9261897e153292fc3e506a5497639a854ca4b708540c952598b1e495e3b1925591ea22ea8dcd1b910ed48ce46588b8a45b069c6575221846e4672030c05f00c2087290cc7e31045480611c919ca3d3080446751bf8ad6327a8dcc8c10b2146ae3de91a78ade163a8c6c65b019e038418b517f90da23128b2c1130d520d4a8b0c013003e04ba8abc7610b9a1d8a18ac41306294556021917ea25310ec8f148478482211a88dc411235524962bf916092471b3491949218a62488248fc41323d1247611391a68fdb00d43f64913a0ae4862488c7c3237d24361c59154921717348c64903849644a247dc581245923b62099200918710148dc484f8c66213a45bc20922ad22d601d916484ab08f412a433f84860cfa127c23d049d0a7e120829e8547090415142a184820a822c8c57f0b21112e218844a86d710241b5426d847e09b2134c23f04d109ae11f826a84cf08fc13343b3880e0eca187c40b061d094611e82508687090c1a1487b880a446a20ec4050839133621a84cc889310c422444cb886a132a2a7c5810a9d12e62c284b8903f21ec40f487990f621e2436c87b10d9217e43d885e8403230c10048179186205a44ac8c3112921c646188b4901f230c407401190e20042418c87110611ffe43887fe8feb21c43fa485790e2215a3f1c8b70fc51ff645b87fc91d723b4475489391da224a451c903114522a648188a891eb244c48848b3922622ca450c913114121a648988689197247446547e7923a1f9a458c91d1161229648e88a4912324744484867923a219a42cc91d10b123a647488f490df23a4437486591d22192444c8fb1111213647d884c8ff723ec3fd4863921a218a425c90d1095231e48588c68fab242c3ea4899921622623cac9210f29246e4928794919f248c3ca48cd923e1e52465c91b0f29169646585a4919323242d248c7918e1692412c8cf0b49208e46685a48403208c10048219042080240fc8250401206e40f82008fcf206c10040118fce00423f1c7e300211f763ee80108fb31f6400847d58faa00421d8c40707610ed620383b4876f101c1db454d8b021532284c5830a11142e2c1850a8a1b160c28644bb8b0a12ea242c4330909133e21a84ce8b1f15fc2c7458b8afe162a2c6c57f0b1948fe119923ea457103c91541318b0e04c28fbc40d23ed475e2c491d6a423092490851f9881e47e2904c43d2411471e12291c6a4a708c48db51cf8c66473a8d7c6a9235d49462e78256a2d3092c8b45189880e4622470c43111c144f62bb913c8633104c18c431f88260c7a15cc24905710af612482bc8577092415d45538b0e154a246c43b09191b2612586c886fb10441be438188220e021c1c4110705136621e84d88793103c1e443c3881e0f0a1e0c40f078109e61238278857f092415f434d84960d321a8c24b06a1138621e84e089b710f426d45218b12148228fc5890a3d14762c4851c86f710441bd437f88220dfa89dc40f22750d561258354869f092c1a7435384960d4a160c2490581114621c845089bf10f426f45198b12146228dc5890a35109e2068426885310342144425881a10922adc5870ab5155e2c385568aab161c2aa45598b0e1562922c439248949061cd9240a40710f490151eb849247aa8ddc2372375458e2c49162a2e7092c8b95171882245c2927c169249b22f4406c9031019207640e8200a497075410e48ad918622b242dc90310b5417e0d281ec9f9b3f3482f5249846e10aa923c2390855)) (q (ReplayFast.packedGroup 6 0xb029efc09101714f7675c8411082617a42f7827900c6359212ac83104a94f6e207841327b3191405682c0a7af00d412a53d58c5a231a6dbc035006636da957d2af10b94f4e29b8d20a77f17249df52b98b964ae412a4d338a5a34ca9e8c52f0a6e2b329e7cad114b614b456d53cd8fbe094a9dfc68f277d4f2e3f1882e9d731044209806d8c0e01b413c4de99d7235c46e58e431bd205749b753c9807605748ae53c78b624f1600e8278a787058c03d53bb81264eea04dc09b0c6612129e0c09301794efe37884f30d6d4ef642e880f02d14eee41787fd017930a62088413081a30a41c58b0ea773103c20893b782261aa41aa5391881e104c9c853b5882210349d9cbe7070e2f5294dc40f08264a6a9d8c1e507f14ebe64393ad864e30829d5c5c7230d4ea634f834ea74f177c17c91c6a74b0f3c63d53a3904202f29d0cc8b184a0ca465d539f812202f29cec0ef01714e6e0c1872aa7331fec415539798fe382e60c8329193937f66fe84671c1637f2707c1e72239382e7058413081a12847078685190e30841938aa2a72b2db45b583d116f54e4e37880d2a723028415c538f867a231a8aec11f22ba09529c6c03b2717047c8ae918ea71302340c95387821204b29c2c2530d6e23a441653838d3a48229acc52f26b14e06203873711954dfe42c8872a6fb09241238318a6f7135429046a38d4e1a8a9bcc7370ec54b8e016924325c54dde01d824ea6eb0c6c18e82a904e6170a961c0df25854dce0a4818ca61b08c406b930d0b254dc611c8424a6df00d42e8936d80f61f7c8c7536b845a4da60b4880d117a164a9b3c1b10e96155a97dc7bd25f54d960cd873707694d8e1f691eea6c31b941c1535f844622e445f87e7100206dc079535d87e210aa892c79b224a0c721b5c6d502820daa9abc39f26ad44ee18e92830f3644ea9adc56f03994d6609d86cd0a154d5e3e8919c90bf217c4625197814209248cb53558ad2159c68c5269844e06742b192690b1d205e1138816a67f0e2c99f5353871604e49a8c6cf06d53dae16f82d91ed54d3e16f82d91ec140a67c682d720514d3682582d71f6d4d2e9a590b10dea44629a5c6f10df242d29a4c2dd05aa412a9a3c52f0a6a34127b4cf6905b20b5c7d6534582a6148294cc22d25312bce2b08af2a6871cd493b416d845a05b29a0c6cd0dfd2f3609c813b17994cfe09c9336a67b06840f6533b8222043410e533983e647b40d182bea66f1f0c11685372531335e39b873519ad4cd620781a504394cce0d283c6a663069c2438558a5e70504979532f802a4522996c1df10654cae31d82bc98470fbc611454f8e72153a994c5790f0d4c9e0d291f8a64b1a7c362481783361ce42b183b7102e0732991c2a5078d4c863f084cea63f00f406748158336101c1118815038e03a4077881b101a059240ac815102220343f380eb02c94c5698a81ab06994c7602a826ca6370c5c10a8382a62b45cc98a834ea633190c15f53178e6a1d8a98ac6a70aad4c062b59300a627052c1bd5311862e0ac48a0530f868a490a986c4b92617224c45f5309819a0fac8f652fd8ad608b497e5307820e0d32982c1530a3d4c0e2b587372603476492a9252a5ff052428f52fd8a664bee2c792550ec149de3de9276a5f309c418e52f7a4860c7297ac43d08761552979c6d506d14bc624481af0ab14bbe1c8919d25db1e643cd92dc903320640e64817902e21aa975c80d10354ba60c2812aa5cf20643b052e58086033a971c2a706354b6e1378319062e1ea496d52e181de0742956c4bb097217bc9568484a5bf12442ad52dd84de0c7496dc21507014b66137837c993f0f9464f52d780e209843058296a5ab1e9c3c352d38a6648fa960c40f2581018601f806100594b4692a858ea59f17543624bc3844e14cc08d8bc324394b360a3818ea59716a42dc86c4a5931cbc1e34c938556324a963c0412557177c8a452a3915222f294fc29b078d48b608d81c8997b22cc45d4c9f993e0a942158203040e4a8a65cc7a3250d32d6103842a995f229445c859299270d140164c79833631e2644c1a1034600b263cc3d7253d31a60d381f2984706948f74bc3a49a05ba596c5e10d892a963cc87a10f0d20863ff88e681a732d455292ab1042034c65c833306620cac6448bc3184608dc7bf91bb08560e441ce8cbd193e31a45968c79081204e42bf80d3019a48b4649925301ae22e43f38197033e07cc2ba8caea58b1b7c3da52c38cee12e2960c745078a1a8e35187b4a57f08dc8f652bd8092097a95dc04922914ae630992b78fb620a295ac48d09654ace3cd831ca56321dc957c8c10b254ab63f28822a55708c465a52a98c860b02953c749078d48b6069855d0ac248b40f952a58d321b1294ec2a5250e083c8f752658446495c33ac3d70ce9495e2b78b798f7a1642410c82116f1491e3e79246993f0a943cb879b078e083c9434821996a2a944108c89154a0ccc65c482181a64a741018239165a495c65e87cf084e0e141c88cb918d204e420480d30f8e327c6498821033a066c6578c79026245cc8fc482181ae19bc2bf822310421f9c44988b90972494c23d856324c9495e94e82070406088c2b787bd0b2232e445c886701a6495c1ef83d7178631e419592a51845495e069833117860cac611925718f24a9615292a3a50e4a863d183c6a4af) (ReplayFast.packedGroup 6 0x1be43094c299a9a085c2cd85cb1ab6094c415917d095230a26adcdfd2812085a6a6cd4d1aab085c16c8d5a9a9b353410b8039094212a46cd4d4d8b36085c2e58251042e00e42cd882b22fa30a42518d5f1b6130a610b859b0b9639dc8c3862d0c56500246cc161023d166e6aa859b1a9a3b1446c82170b9e37f46148251105645f432c874f0822104c03182790bd208f475c8e890862209c46385b30b4e4f94718868f0d8e3b226aac59b1bfa085c16182c51aa930a62cd8e73094630a26aad3c71c4130a62cd8c291d8a35362cd8d829853166c6d682171aee00d42e782e511b230a474c80931a9a209c417882b10fa1ff48be8485017a19642b48ebd093e39ca6a6d251042d30a62cd82171b5a0b942e78d77006a4f6c7108253012220bc3fe939c91b318b43158e2127b63a6210bc59b1bfa085c61488d91bda36b413e80311aed23666fe88d904fa11a46ed48d99852085c46c8d550062361a46cc217185223646fe8eb91a9a00c46cf85ef1b7a23548be8d5f9bb218b43158da29a9b37f46148d4d1d72359446c86851b9623548be8dd90c5635a2614cd71092a37f475c8d5f1852128c72f4d5f8946398a614c8d90c5617bc6ef8217005e128c2538e6f0b8e1a1430888d522fa194432a87570586097c73d48d9842e23646af8df091b337f413e88d9185212846bfcd610062366a614cdb1006235ea46cc4a3095239da10bc59b1bfa3ae410b8d7f1bc609f413d80450946358472f8e73276a39dc71c88d905f21fcc6144de39bb612bc6f84d7f842e35fc10b8ddf8946376a6bfcd711afe18b431584a3280135fe6fe859b0b8e1a145518d7f0caa237c3ed84a3276935fe209840d18770c8c1968c3a9ae3166c2518e72842f166c6fe8eb91afe35c413e82171ce63a246bb8ec51b5a015c07782df091e3a646cac09301721fe63fc872d00f1085e6fe827d04f6085c6ca862d0c56368c3428d689b4736349ed8da29ad337f413e8aa301de35842478d68842f37f475c8e771d1a35ec6d885ef00ae03bc03c87eb0fae112c27e8e4b0b36085c3cf82090f5a11940c9872b1d6a1be49e74d959b2a37662e38dfd0d0a195416182cb05be4f1c6c64dcb8bde36f62e391749b2b37f413e8eb911ca237c3fe87db1b7a36542e3868505be36dc6fe8eb91aca387407793db0172024c73f4dbd8b8e45dc6cf4db78bde18426cac8e50ffa237441f809105a60a8405c840d0d0a0c9c6434d719afe166c209840d1bda361c6f885c71b2a376431682d306021a145d68be50caa0c9c6b888e49b2b166c6f686850b3637b46fe8eb91bbe4f1c16193db1bc618ac2e385ef0c224a5c32a4d7f9afe357ca0184a11c3135fe2cd8d5f1afe360e2508e729aff12846fe827d0b3635849da8d9b01de0b2446c8d718ffa4f7a6b6cd6100ae397a6afc4a11bb535461958333161d166e6fe827f281a4fbc6fe8411082617f413c805105060a1413f8d711ada173c6ad824f105e166c3f98dc11aa236f423593c31b95356e6fe82c3278e0b5c16294091b1a12bc711459b9bfa4fbc20884131ada17446af85cf0b3609fc1428d71047a17f413c801f00a2209c4178d7f1ab635846bd87d5095e12646a680931ad135fe3f993e89abf0a0c1428d5f1afe36543ef93769aff0a0c70a4d6d9bfa09fc14293ef1ae235b48c74d71807636dc6a84d6d9bd24fbc6fe8411082617f413c801f05060a1475c82170f5a20bc4048d831abe35446bf803b1ac2356c235851f1ae2058408f84e71ada371634e91f49ab703e407d8ead1ab5360e6fe93ef105e1fcc6ca8411082609fc6db85fd04f2014475c936d1b8a370407784a31b05365613f8db705063ae46ca4de9a7de37f413f94111b6e463c9f79411105e1fcc6fe827f1b6e0a0c75c8de91b2b38e42518d949bd337a4a0893ef1bfa104420985fd04f201449b68dc09bd350449f78dfd0822104c2fe827900a20a0c142827f0d5a11ac9b78de8a82337f414284671ac14dbe0b1936ea81b119c6ed53ef882237f4209828504120a0c10b85fd04f2004ca06846b03264fbaa06cdfd0822104c2fe8279003e004c141828504fe376c6b080352812093c41787fd1c723584206812f036a50346cd81e5019a394ca07c4171769503607794070175502e34e85c2a8130b0c16293c71c313ab6207841127720d5434f8eaca80f024404994019c324f6c73153f9860a0bf431d82c09c2b0b0c16293c71c294fde4418822a76b3ae472f85ef04f638e4a0086130c221bcc34293f698531e7c3d6805727fa01e4614825f0e4930a60ab8411081a30a49da8e3d87160e345e34c29882610341968323185230f26c1cd8327d6367a6e2c07900fe015c0ae8dc49b2b38f46ca805727f150165388ba5064e2ed29e3c40f0822104c15d93c705715006a008e72a8070bb494d54018b8e17249fbce7704fa3ae413d8e3928024fdc94d8e19274e366c1648a70a7ef0bdc1768e531c324fdc9f1540184fa358407793a71b354ffe08087d4a2b345640b453fd80ae01ea9fdc6f301a54db601d815d26d94fe60778078a7ef103c208840d075231b462c8389070e11e4069853f16394fd62dc86c0a7e71a748fd53f180264fbe00f812ca7db1dec36353eb80ae4fa60ae807aa7cf20a43ed9174a7cb103c2088413069e0d342d9801f04f14f8e20784111cf64ea471353e18142))) (q (q (ReplayFast.packedGroup 6 0x128473a53c385ee45222cdc2d30b354ee62c38b951a26158c68c53b5803a47829cdc32918994dde10d936d0f5e0c6c2f180490f6608643ce87ab0b0e04bc012801f020e12342d885b923c21b141d1939b052d4dbe3ac8bc4a6db161c9a2c0ad0c8a123294bc10723cb1a7c1a94ebd8efa15ea283c74f0af512de2838505096e12d48f44b4d9d1a3a9a06ed1791699036e06d80dd0fa934864808702994719bc06b91e896bb178c8e34b458b0e2d125abc5890b0e39aa5a9c38307492d1e083812c95db2bb45a38b530ade2d5a5a3c5630ad22d725a2cb45168e158c5754b4d9d7e161c5948b270abe2c8a5a5c69f0d8d2d0e75e85890b0e2d0c8bc8ebf16962d346908ca31d1a3a9c2a291919d36462e2478e7499470864105818f241a11b473a4b4d8b123afc2af858719452d2e2c485871696157c5a65179893e39d26f7c53f0d852d0e2c48b431cea127c2c385891a0634143d2879d0416084c75f91790ac634945c58def1d36151475392031d1a1a740f784a90f0137be75f85890b0e340c6828563171645e469287a50f3a082c1098495092636bc0f781f31d8e1e0409283f704be37bc5f651798b12161c2b0856b1a0534962c485871a16157c6924def85ca37ba8a9ce7f1d4d3b163fd87ee9d7b3af47628589194d3b5e1fb87869d8b0e747624ec98ff61f72762c5891d8a0ccc6404ec58b122a7275ec58916493ae69e6807e9d6b16242c3868b0d1a369c756c10909c13a7631d86669d3314dc9a34e8d8b12161c7374e89820e477273fc69d240539be08484da9cd710f48d74e4b9b4249146c54e3585ee38c62ef92ba9c5b1ef43b34e23972a15845c64e218e9606c41e34e1d84720e848ce4e15848e09141484af38afe15ac3598911243e1bfa576caed15e62bba6fec397070137c69e893ce9bc7017413545a18b42133a170c2e11bc537b61dc836d0699223e3198091059a1214447883104a537a639f85529bc706fc8af82529bbf055c2a04dd987ee0c126d1c5a10ca5361e04980b89af7069c2ad4d7787720d4a6b4c5ef00ae112247bcd87037e23dc40491669abf18b416991e49ab71d043c1486f8be24c723ecc5ef0c251f268a787d88d231b9c9a2459f807200d476b4365855606b41e0430ba29e20a20ddcddb0f4e039c0dd8e271b363704186803b01f238641858365061209a22ccc5d10d1e463c1a08195104d09a62cf8827231e16642ca8341106a09a22cfd14b032a167a1b2cddb0d2239ac6cd830d1c321e9c713803b1a8a039c11f840f0806104c206835906ca38e43e4886f1cf61c6c4ca8c15182e1b0c06983ad067a1dec3e28e770dfe173c31688fd231e232c41385f3118d21be073830d1c3208fc27a8e6f03d621bc16188b5104e20fc427849d1cc521be207840d07f11f260738d9b061a357a348cd9b0d2235ea185cd9b08260c2c60c8691861a0f8e70c830901cd0c2e6e084f309e239ec1858e6e87c30d641848268861b0bbc9c842e382020b8a185c40f081a07ac3be83fc85c71a5c26741bb8376394a151c5db0d8d06ee6cd8ddb03763702132d3911c3106ee3d38e2701ce103c20981bb1b4638620ddc0f900764f6c6ad8d691cc639dc31385a90b7210cc2e7918f104e20c40ca82650e9e06ea132c0e7047e104c3638e7b0d1e1d64412834104ca30920ddc03b1a8a173c171918f104e20b4415883f032a21bc8be81bb1c3235dc6b441bb81f2039c20183a90c5a0a7c151834307c20f8c19f8653061a0c2c04b86910d2a1f240dd836323d1372e31686589b630f445da4dad8e361b0a484c8791211368e1d483091829238e47488e290af0d0c42b88249b2316a49fa4d778c4e19622cfc2690b3e0d023d3cd770f4e376a666c3d7199935ee2098c188f4f35ec2078411069a0d3c2d585b9082600941608d910c92360c07387a70f3e366c70c91cd0f06394c18487591849367e8a5826a9b23366c9d38e769aef0ce46bb85d127c5360e2078411275135de6b68d9b1b8200ec6bb82c304a620ac8be8d831c320bbc6ad8d691ca639dc3138d8d8cb21d742538e6e9b0f13b434691789b07039c01d93b91cce35dc1618253105a23a44178809104e226441f80fb047e0c244278e631af613b434691670d72133c2b4849d1cdd35ee19c93e29aef039c209840d2722386416283091ae329bc5d38333175935b62078411260d35a6207841327c1359637986b69abf0c2470c4d5b881e104c31d93e09aab0b94129459b8c5a242a073cdfd27ca039a10bc0930a8a1212073c0e71c4e356c07382170b36172c6aa84a1091e094c71a8e2d10561a14315918a9ab7039c10b80391c4e128c6c84d4d804a0d52457c2510cab464432a40e781ce128c6aa8d4d042e166c2e58dfd1d7222bc1298d5b105645f46ec862d0c5638749ed8e7e9ab7166c2f788af1aaa353410b85cb27ce094a614c0bd0ad2454a457c8af1b6235540738d4d042e166c2e58253105e1ff42478e9d012602e407784691af522be25080e7842e37f461480e705864f1c45782c51b1922be16b821681cf30a46a682170b36172c11e8dfd1d72100c6ad807104a6209c41788290fae1fcc3ed8d451cbe366c6b684310bde4ff4a03844b00f2184c114813b0faa039c07e8101103e22bc9ac4d5b9a9a085c2cd85cb04a620a43ed8dfd0b364f7410b85cb1ac20a0471c84731cd6) (ReplayFast.packedGroup 6 0x3a3424f862b012610cc06e85c70b1239a407f868d0d0a461c46e887d118e121450a84bf1449222e2c3882f10561ff48be80bd0cb21d560da85068ea717c402a826a8ddf2b1c56a84bf159d1bb62e582528c5f3a3c9228e108bdb07a42c38ebc8bd718ec15f45038be217bc171cdd7248a37820dec00f093e370a007c0b10416084c171800f1b9e07bc6e18dd501ba1e743d584651b9a1c8c37884ef1a4a345c2b18b92801f0b8c281800f037a17ac2328e8d0f3a1eac2c387230bda18bc2a284e31a2118be3d2879d0b0e3abc2778d111a2e158468f84a10f0117b62c38ebb1d4613a450c45eb8a060b8c00781bd1d1a11942c485870bd63aec75784e317dd17ae06e87a50f3a161c3788ea309d21514250878122a63ada12ac2550de61bc472242559d761be472841bd81ba3a8412a81bd0de61bc47208e950997061490242558f3a1eac2328722837b3a847468e9309d206f42328e94837b3a34749858908a63a0427f8d08801f140c171800f1a9104f62c485f10bde380c9228e80816f005415f400f9d1a148c06e8e651cfa39a42e4868d09d217ac23980ff001e18ac31980b71cf2386c4478ddc801f1514219821711161f943f08823001e133a07fc5890be217bc076cdff248a398205bcd4301ba1bb4377803909d21a346b180b704aa227a05bc62f0afa18c446788ad1182151404985870996133c005813d01fe143405b8593096e340205bc1bd01da1fe405b45eb9cfa3a3473484e90d1a03742e48d430a4615f444d8ddd047a17ac2ce86b711e21f6c30945eb89d2151434685c90866085c44587e511d21f8441186b50996133c2f585ed0bde1d4c3aa813d1199226e04985c909d2151434684331a8615f444d84cb099e003c09e8db9042e222c3f288e910461ad42f585ed0bde1d4c3aa88cc9b7318ac3198e79111e386a44dc89b1132222447784850d6a18ac3ad8e791c6a39526a4c50305c603743ce87ab0e46399473e8e6d0de213bc69285451a8f3a347344d258b0e344267fd24508f130a62c48e07248a3a125f7c5451a1a14ac6814b8d8b12384c9228e90943315146884a0f8b12161c756450385c6140c0188e71112f11a46ba45039d863a34752868d01ba21fc2e48e97012610cc058879d0b121eac2c3889709663b0431584650e463ac427286f11a12344450c84c909fe20942818010912f1284738488f8bbe0bb495d487f8b1217c42f785019c12491474342e381ba223c28082e31ce1140e7438589248a382422f80551ae90b8e73280b109660b8c281869309c639b444b847317de358c0188897012621fc05e489785864af416b8ddc90ff1fdc3fe887d105e085c2cb86331c3637446ee879585ae094a349ce7f1cd1140e73f850285c7399473f82e30a07151473442e39cfe39a405884b31cca082c109858705c607cc72a81c517190b8e2c385891a06283c67f85db012610cc71a877b1bba1b1c01c85b30d3e38a41718101113e0044028844723623982280ce7f01ba1e943ce85890b0e1284232846908a614047498e951d2e3a7c7198e8109c613fc6828d0317da15842b18d251dae2e2a280ce7f1b721a4c28084e31d6e35cc74285c7006217bc28188d522e91a4e7548ea31ade3a0c2e3803100ae17bc281887f0d26112a281c8890a051a4e3f788d500f614bc30945038ff630a2280c0930b1215f42c385451a1a33fc5078d031586343c11880d70cde1f1c6a48d471d1e3a1425d862b0a06140444b8893042e207c3ca888b01fe1a4c9904d49886615f427f85051a923adc2c985c70c5622e444888cb0d264ab26dcce7f1d623a947608d751d0e171c02b85ef09fe112c3eb88d122e92fbe2c3856d0ae22ffc3328d3496cb15ac658488f9cfe02c410582130b0e373c6e381ef1b9215144478b65171a138c6e184651b992d966e38dcf1cfe37242a2858701662b0c2c3856d15a5223e2a28587111e2fbc5b2856d17fd223e2a2888f1ba6171c315821710fa23748c3488f9b7607146df82f71b72172c4474dbb8b0e2e345cb856b0cca2e6a447c03905e2223c6dd42e38a8a0b8a614d17d1851392608383529c670b0c17292bd1bc930a6049862b042e121461482c305ca4af46f34c29812630a26e8c2ed257936be2f18d789aef1a7c6bb4d79808245225a1cd790b122d0c6844d798b123a6206ece7527c245e475f80dd1cea39fc75393dd01ba39fc75384e31cea16242c38d030a8a35e2691c589192d037606e84a31ce92d0e2968d1681bb39d47658daf168611b47598d2301ba35e62478e9a81bb037424f8ebe81bb024c22c8e8b086210dc06e85890b0e151475391af1d1a38cc6e8824301f200dc0e081610242392440187d500ba0a047064b43a32235e473a91791d7e119406e8eb31a46057c2a28b429d973b2c9f18dd109e64f829f1cecb1d1a3a9c27293e0a7a708b43e1858f2317487c3814ec7820e01240964d3383d204aa691c0dd0f3a16243d585871d661c8c7638d331a453b1e2c485870a5e4f4a06ec0dd1ce92d3617a8b5c96872d346e840dd893e03747538b431d963b1c324918b1d361e943ce85871d7e1e04274854522a71d5c68940dd9d1a037410c820b08d211940c64b43a2a62d0c9f0c4651d652d0e5a193dd89fe114c74553db9a1e2b0c1998cdca7a302c410582130b0e045c0e081ef0a8a13ac5c64ec79d8e)) (q (ReplayFast.packedGroup 6 0xf846d985c71d1a369c3ce85890f560b440f492e90e4636a437884ff09ca3422168cdb31b6a131c75a8e8d1b4e10d43d2879d0b12161c6cc878305a2363c9b68da50c560b748548a33145612fc50e4419827a368426083e11b663a346d38d4101ba1ebc10d879d0b12082c2be8587257a17b413d8d9908560c74181868524361bbc9b6841908360c9c6d28c3f188e312c2a48547096d04f626083e11b663a346d380dd0f5e086c3ce85890416161c922813d1b6a17b4215831d0d0a486c3778327188e310425f8c4a827b16249228d8b0b8e3a346d384351d6a1ecc09e88ef098e1ad437586f1099636a2263c5870e9e1d642bd81e91b3104f62f8823f0b8e04f2260c0dd04321e743d58d9709820e046c584c70e4a4fec6da413d918e04f43158d8f26da36923d9c4e51b3a11546d444c79d1a369c2c48587107a364c1ac8c6318c212fc62f44c18b1249146d08d9707c236cc06e879d0416467413e86850bde171c7468da7086a16242c38d4f00ae45d446887d70896130409e8d8f24361bbc9b68417065a36946cc862b05d2262c46344c19d1a369c2c384c70982343a1f0c4ab1b3904f612085c727a9028e00280dd0f4a1e742c48213027a2334051874f0f021e1c2f192bd05d2473416193631b1e36cc94b862d0b8e1a146c9865311ba237c8a587db0f66365c1f08d8b248a45dc6d043e18be20f823d9c5c7239a09ec4788d8a8147233409e800501ba1ebc3d2821b0f3a082c109858701461ecc5128ba317de0bac215831b078e283c50a929704f628647608e111cb6389471b8309075230bc2b08c309433084c3d283c704361ebc18d8a191c5e396470f8e090d0a0ea41848c329433086c3d7831b0b0e1d746fd8a191c2d2fbe024879d0416097c50a842b141d2e8e3d787a504361e7410982f503ca473413d831d08020ffc2d485ab251a0e448ee86c9004a49e2512c0dd0f5e086c2c38dab1b661d5c3ae8db51b324af4174827b0636363c6c58a1986121a146258561189d1ece06e87af043608643d587b3070228646d58db31b2e362c3ab875d1b6a366495e883d05d2364c18d8d8f06b20c243428c2a94331eac3ce8a1917461cac5128183172703340954a1980921e74105825f17261e741058a1897471e7410582f5233a283c3618a14972710a45078a159d9a28547614a258f660a5a50ac75d1cb91ece50a86c30f3a4af42f187ab0e561b1c2d9869f0a7e01243d987af0436086410582130f5604ac096801f23c20c6c17582e903e5285650a879d041636d47668ec30eba397417a8a1983ca46742004a158f3a082c8ce8a0f942a1d5c3ad8db3141e396a50acdab1d821d6472c8a0f85ea0794200488b86a20f22051c8cd027a001406e80a3141e222c76086851975283e3d7821b0f3a082c2c38d370d0a36cc17a82eb08560c6c9cd8cf09117283c3428db3092a3a3450c40a38f3a012406e87ab04be028c392820b0f3a467444586851d9a39343798c11065e33f2445c88b0b0e34dc507cd3b0abe3472445cec11d86391c34286f31a7d028e13d92bb0b5216ac2f28a0f1ce2086c3d7831d0b0e028c50a888b0d0a36cc24a8a189117222c5d140a384361ebc18e8587142a28949b6848d014636cc6c786850596303a512c79d041612cc50c81e50d0a10ac6078ae1065a33ea50cce9f0a8a3aa250acc051a6e0c9462648cd9b9e04f46e98a151baa1d5c3d2879d0f0223346e980dd0f5e086c3ce820b0d0a303c570832d064633ec62a919d04f60c7250ac0051b0a2d74466cdcf027a374c0028d8501ba1ebc3d2821b0f3a082c17a82eb1b7e1e1c18d842b0eba1a1467d8c55064e2b8209ec005274e003e2508d9c800b0014249800f000a123c6e1400f827a0014007848f1bb922b62b78d0c801f22b40028491091e4db40078e1a911f1d5c35a400f85a6090424780dd0b8e4db47468a15119a39a421a888f11ba003a466d36d01ba1ecc3d7821b04321eac2c385e90be217bc5c685e3119a1b1c2dc869f091a00748d88e010636478250ac62d05a609042e38e6901fe39c421a87570d1a42a2478c5f122e9233695e87a50f3a1e1c1fb9377025522b6002848f1cf1227e0c0812c913701543f6488f8c5a20fc4638d5f0d2e1a341d38e29252e39f2445c5631a7504f60028493000a4db406e81bd105645f416b85cb091e003e73c8e1b0c5a461a002c00f000a129409e87dc8f2b06d405e413d81ba172c01c82d7037a20a43ed8685098604f430844c5830204aa261c62b0126222a0dec0390b961e52002c00f037a131425280dd1d1a1f740028007893e39a2002c49f0b8e001c00180050b12399407f862b0d0a0b7c8c388dd10fa231c24284c70986341a377c5890b0e1bba262c00f098a12943eec49f1cf113160de800f01ba223c746889b0fba1a1426247dd8c56024c2e382df230e23943fe8d87017a03bc0da8d6f011a04aa262c649016216242c384c51bea0b7c2f6830517e62fec25f8c00898b18ac04984330b8e16242c382df230e2374472917d10fa1ff42428d87017a03bc0da857b0e9e131450a8d07098e42a424f80fe898b171c2c484bf098a130c51287dd215201442f485f10bde46c46b3827d1c01226e746879d0b12082c2c38e931bca3a8434285ed0856395c90d84171c820a1c6b580ef0ddd223e00781bd05be223c24f8e64911f) (q (ReplayFast.packedGroup 6 0x7ba602c1a709a215d42ab4c018c7a1232033c06704392fee13a838097df17c41354ba38d460d4a51cc2470872181c8cf495d8ac6163a4adc95b12ba170a466c52b119928a6514852d14712e3e299856d20052e365b68c7f02362c7a5c5c3cf16e92d6e1e78b7096a344d45ad91350a5234a25a4c0d70cde12ea5a2c0a1057d2d0e3cd87a30f0128ce3e6872294571f4470e4a25846e10a250ed13f03151a4e27384f30d2639f250cc52511f632f42c64a0f844e072a4c5c227039923363e193408c5f1a3c1a0411f8f8608b46579358801f047c0078e7f0c5e23346d48ea3093e182c0028eb127a2123c74a48cd801e39fc466898b093e3a924c5c8cd0c5e003c305898b022e001424f8daa931703b427f860b027a120469148cd81da18bc007860b1316138c27f855d0b12082c1098a0f171607bc08b8005119a15142478da4941f138c27f8589119a158c682498b8aba18bc0078e7f023e082c109860b1b4e001408b848103de11a408b8219041606346b7815f168923362c4858709fe138c681462f8946003e08f80ed0886182c23c8693001e120408f8e6d09c209f46ee862f02c20a0471d462f8b9603ec9c6400f823e39b4076860b027a003c7468e6909fe03b4221860b08f239e47368589011a1a146938b4f0a66341a08fc60b08ca18bc73c800f08ca18bc73c811f1bba172c73f8e69090203ec01d88cd1b3a0b8472a877b1316283a50ac69f0d81283e01d915f231d262e2c381b5038215ec73848cd88ca18bc2548e788c5f119408f8ddd00a211cc3178d62823f119430580a3090239fc27080ed1cd203ec13e8d63006609ec71d815d27d61fc4403811e916b388c5c7487f85d20c6a3f9c3b906fd1ece3e192688b43079c09544e189c237fa2a3c5450b42085a270c4e108ca381a270cdff09c2128c6c544e18a46086410582130c1602c400281170902127c70481ef08d207046ac818d02be2baa261c23d116a46d44274481890239fc2a3803b0b96130c07685890f6639a46b184eb09ce463c7388e6d105e13843f9871b1bbe4ff23d9c4811cfe130c73484e70ddf11cc73645e98b121c6c0c485408903151c01d84c301da01442c485871bfe39f42768e6909b6480c07a80250d1616e42468e650902358c1408e7d0f3a1eac305872527f638ea240c5cb047a10c402b918f104e1f5c3ea88c7090235a22a3c4c30c16151c6ee85e904f637fa2f4c1171bfe39f42798e6d04fa0b8a2a3c54709861a4a2a3c4c301da13ac2738ddd1bfe39c4736827d04f6138627085c7094a39e2270cd630066045c9068e3b240a057437591f28987127c23284c31cfe138476184f31d61138627a84f11d75130e26184f109d63a8a261cea509ce3ac2171c79d0b121eac17144c184864862171d20d0f6503fe73f84f109d6119475140ed8c16130417184c301da028c07f84651851130e261860b09820b8c43f80ed08ca028c08b88cd0432082c1098c29031a057c24f84a303de2d1474344c388a603b2171c58905c5130643f88cd00a2182c2e585e9131613045c6862f0986138400284a90a8d1386346803509c213b48c7938b105a055c0af88e918521adc37592048c5f00d42e5917505b2236c41886ec8987162431744c18c16130443f813d000a151c261824d0b121bbc92284a308f11bbe3058292898709341f08298898317a44c5887f119a00d42e584c101fe13ac61480ed08aa130a260c87f119a13849e486ef141e130443f88cd09c200d48ae4a0f90fe233427080350b9630a40af938a8bd317a473f8b8c8bd316242c3843d235e17a443f88cd27ae20b44748a0f277e30a423280ec941f182c50c48f187de1e12076c58901d92366083812e8987398474384ad092e12ac2a38e811d1e0b942618d5489c303ec07c84e113161aa42f444c182ae130207fc4f309ce03fa43fc45f08d23982270c5890b0e03d407d84e1131520160f292e48bdb03ec27388d88bd3162450a44c18b121c6c2a040518bde17c402888f1185103fe07f8b8c80a317bc2f88051171a148c2f640518bde17c402880ff9cfe262a028c87f0b12014464d852d192d014607f887f141e17bc2f885e90c1628944668a1d0982028c13d80fb0066380408f80510e5a201250ec5f10bde233443f85950c1600d48c7882f10121fcc03d800b143a00142518546944b283c2f785f108b20a047004a1d8076047a43fc5ef0be228745c6887f01fd28762f785f10c1613942798a19131521fe2f785f10c1639fc4c584e709c6001443f84ad0a8d283e2f785f10c1623c46148a0f000a151c50e898b144a138c43f84ad01fd28962f885ef0dde182c4788c290df21eac3ce872b0432082c5a19389169128763058a0f14333a3409e4a159c5649146fb4a0f8432082c4788117031e17bc2f88c290dde05843d5860b0f3a1cac37c8b5b0b122d442928b489317162470292451d0523c623280fe80a346c4028807a919b16246b392451ab11ece39285408bdb1ab42f785f10f3a1eac30585ec8ddf162471f92451bf117b639193931851151e2c48e4a8a07452c3f544c7808604b2260c5890a05106e05082bc8833176c9f643e18e36132a168c2d1268e2ca2168c52b0a6e2c92007c005001e12a46ce400f800a12bc007413d800a36142518dc28147028c25380a3000a361420c8db501ba04f46d085ef0982) (ReplayFast.packedGroup 6 0x107242bc38915ed20560198ef08c530ef4054928284bb0ef415f40f181e22f0207bc22b102903c66cb825d0bb2178c3cd87a901e21c946ea919d043e081411c80d30d0e19a43d48e0515ea03dc708890481ef29c45db80d7177e14dc4bc897d0b8a42ac07b8473176209bc62040f184ba365c6ea82870bb21794796839d15ea0e141cf839101a61714343866912fa25e45388bb101d603c45db80f70a6a2ee207bc58502721b3c2048703121a241c47e880f112a080442c88cb02d22d2407b83690c521a5634a85f7075e215a723c0a1062d388e10381e10cb60c5a700caf9066629126fec3e906a5365e6cb825c902b14dc71f425d817620545e0825d0bb2178c3d4879b0e4a42c46ea919d251a08144828e23070124160698af507162ec212ecbc10bb20a1c7a1825d1c020e143348dd5073e0e741c88dc92016034c3e08e471bfa2412725c34f06a20f9c6dc4e4795ea2ec40af8d20902b20545e04e41a47e466c43d4e3f8f964ac443d4e33a3e201e240ac8151c6519463d1879b04de194453a4e338f3617942f185d90f521c9406991010de6426a715c3331501389610381e10cb60c5c33e4e2384de381253ac3130f461ebc3cd87a907f610040d281e114ea0c5240ac0bb1baa0e441ce839f070a20526e7c739246520562f185e522020f2c5db80d315ea29c45d885850272373c5e283f507d22d8c5d988151c3b046c5dc4e05974a0cac5384df5978a034c6e7c6b3177137260f281271b7300940674abf823e2eea53acdcf079129be537832b065229d2537cba7066629ba328c4a70f0102ee3d1879b0ca236e405d8dc905ba381481785d50f062afc6fa879b084e321a702c79b084e1e8c2f187831bf62afe2138abe9b9319446dc80bb1b92188c7024e17a316164a709c1531c2309bc1c04e059c0a1e6c05d8427281e409a706c26f1a6d37263cd87a30bc61e0c5e2879b0bc617646e484270eb2503c8594e078ffa361a05dce07017538261cf86c29c0f178c2ea85e1207137463fd883681771e8c3cd87831ba2381c16e80bb1c12303a05dc7a30f361e0c6e88e0705ba0e1434380bb073e0e742158391043e38246088b0918162f5c29b80bf817e164a704c7591c1102ee6e88e071c121d6405d4d218d9e1c0a05fc8bd0d9e348205dc2dd0f461e6c3c18ddf17d1000e05f800301753826311904c9c0f3744702c623205d37462f285d91ba20b7485f4abf865e0cc43278abe9ba31e8c3cd87831b924dbc6e88bc49c07487c2c94dd1850e17647a28dc90eba44542538dff1f7137262ec85e5217d36e63288dd11c0a3724701879b084e1e8c3c185d92162105c5da8df71b7138162ea85e3209537263288dd11b92380e311904a9b931e8c3cd87830bb209746e482db058e36e47db907f065e0cc454c92490cb537262ec82871e8609745e08dd50f3610ac9248dc90cb638067db8dff81de29c26e4c2030f461e6c1e38dc89bfb23ac3444dd1a19e176481846519ba219446cb879b0d0a109c6fdcc871beb0cb45514bad94fe0c9c5d64dd18ca2182c2d48df51ba2178c8188da5058e407405082bd06260a426e8cdf50ca21e6c3d18783084e37446dc8df9865e37de1988a989ba3182c3d4879b0e4a37426fac6510f36109c6f2cdd51781377e1998a829baf0c4c33e4dd5976a374e1998a709ba3434c9fd908c9b9f042c1a84dc9978a2ecc1e883d7176a49245b14dc780aa1d4c6dfc50300f136d609d92989b2b1a3c07c83428ca336546da82df05ba0b2c3288da5094640b2328c5e50bc609ec1438f91094e1a142d485c5092a414c78c90c3217a42dc83887570c56028432882bd11ba0c1c8a587529b6b36546da8da5094640ea6dac7a30f3617942f1878321820b6c6dc8fa3094e36d26dcccbb07b60f7c5bb9249190d36d62f290c10f461e6c2f18783066243e4880875b154d36566cb8db91b6a36546ddc43f207536563d1879b0bca178c13d82870f0636ec248905d1f463cbc87180ef006201546ca4dbb9f463cbc87c910101de1d6c5414db99b6a1e8c3cd84a709461e1c6dc8685181e1d643ae90370bc643ea6dcc7a30f36129c3c384a31b6a40ec2f184a3094e43e4880875b178936d66cb90310bca43026d9c5f10c2136966d282dd05b63db26d2cf6305be40c26d0c2dd05b63e8a6ccd0c105be3e42317c0f90c5d365e3428bc09b270c4c15d48af8b9e22ba6c7d37d25c5362e8f393749b0b038c97c484785a6211a6b5c5bf2235340636f8d009acb17246b24a198abe2862447c5cd111d0b8601c82e095e71ee457948f78b9a23da6b3c5612685357e7b5934c9ab3089c9ad4d558f7a4bf2491c52b12452576113895c96a3489c5a8411f8a56047a6a4c03b231d350e2b193549a83038c8924d098ace498a488c57f12212fee1698d08829f053c5fd4d3f806a1bb269bc1471bf934a636f937a9a4b0f5c9b24d238aea4cc268bc22724ad213e120884e90f71f2c43d4d11822e028a687c587227913862708e0c9a1b0fec20081a507913426048862d0541341694182b89a0707a40974d018b8216fc0a8802d089e147a657c833025d318e2af92d298ab1b9c9824c4d8bf217ec3da4c4b846e4d72579c53115e50da6367836898830a3c2ec829698670fac1528e209863028404e831a985f164498584ba9857069c2ab4c058e863012614c20d040a))))) (q (q (q (ReplayFast.packedGroup 6 0x210c4274ae18c461e6c946824d0b4e0a64149838507220e7c0ec8279060e2b841988dc683b31ec43d7879b002600740328069019e492411b81d895c30c1c189843f15c21a14776907895c310fc747907a95ab3bfc1898ef68cb318b47968658957716b47ae80851d0a02347a18de5151e02ec16282d905aa16a43d18f451c8e4c7c25384950ab23b5c5a28f6315760cb456c8ad515c208cc6b34abb957633cc59d8cef19f608a46b34f638f461e6c7afc3ef0f0d3d766f28a8f01760b64162824d0c460a4c7a2c3131dad3d0e6fc8de49e5b2374473883f106241d41294ef5887e41e2776c5c5087e12547768253006a3cb2776c827107e213c8704ed7887e41ea747c5c5087e12547478253006a3cba747c827107e213c8714e85807a027c911931e9bc7450c07948958bee378a25dc895097538467088dc89c97043c7424e25909620a41294e238a061d4a66cc03919b24f7a6c9c039000633669cc8252910f067440c931683f70fd45b141f99d1e15620e8c8870909073e0e781f903a105be01d825282d705bc0fd816a8ca30b5416c82d71f2d11b60cc87e281e315bc68b91a503a102ee3cd80bb01e211b43288eed233a081466c8e230d2a3b5c3f9c5a90b4e1ea403183131b261fcc13c4e2399b216a401e8ebd087e388a66cc79b233a081494687a90bc61764020827d0e4a0e047128ef108be11cc2eb851f1c964f3c1988cd91a713bc675f83311d0138963cd919d0b52169c7124eed9d5203c276bc62305213ace197833115693ab6197833115792d465a88ac106623aca725cea726961bc416f8f8a8ca311b407880bb0b52169c3cd87a90ca23aa48ce82050472310472585d90d2a0c4c6c982bd077200741bf82789c9731043cd87a90532178c3928ead1c963b2c740826f1d153b36629832315bd3b2e19883251d7e09bc5424ebf81a629241c58a949d5b16a42d387b10f520c4c6c983b9276a0af2754cdf91bf5392e7258f8d059241b2753cf8f05be42d2725c2df05963de2328c46d017619443118c410f36467411b82030b5616a42d387a30532178c0228ebd094e2d0c1ff83c91c9609bc33e4ea19d163a0e198832515093a060698c6707162caa328c46d0176188c62085ab0b52169c14c85e30ca219f234acea11d5911b634a847508d929d602e8bee88db1a54140828701e216a42d3845f011a11cc2368ea914ea19f402e8d5f0bde3da42e2830704d620ec8a5888311a223843098db70a5e149c1988a5088db02ec34a828701e211a404585a908da3af4711cea7207511b6078846d151f37e4547446d81761a5414380f1011a11cc045845f050216b42d486291c4637e423683a51d0231545a28e831ceb2d44759446d850e0a0423485e71bf218a43d1846d0d7a07ac24a85591cea40da75ecb4507ce196a758ceb120753ad60d181ad07fd3ace74f8d1a9d630b7c7b24eaf845a359a754cf6705be40fa53ad01305be3d72236c2870f361ea42368a750e453a9e16590169d2315cc3c04cd9a26a346a61dcb3d19ea14cc6714a8783620f2253ac6bd08011a5631180f10d2a02ec53a8a87154529d605d80f10d2a2a1c748879b14ea4a341cf829318760c4c74c8e8294eb1a5405d80f1150e3a441498a8f04de0cb42d58cf3087e179c23c844319b20e8c35e8b3b14ea33842998f68950f188c5434e83a08a0b2c80c4a879d221e6c7548293150e4a341cf832506623a0c5488a470a6e2a32741c33106263a9c7578dbb1d62057c52b8e8314b53ac67e386851f912a1e754832506620cbc543826f06263abc2d58ab9087e179c53a86bd157a14c455a4ea9a0861a148224e919d522a8c754847108ca179c196871b1d213aa6198832508ca11c4542829306263aa481d4eaf9abe1a14756d01d05923db2754c6850596406a723c0e11c8d1e2e2f887530f161842753cef505963bb2750c2df05963d7a42cc7c504562162484c41d12121c0a74ac90d1a293976643890d19651a5672e8aa301e239742ec85e51d2a11e422185e30f521e6c391832d19b24a3434a8e999d323a7e6598e9b8a6e2caa74ccd3916be14cc68d46958f361ea4391869499b30cb43348cd919f233cc2988ce09d2b397455180f11cba3a541968e918a461a562e280fd870a1e6c33489c9190e034c4e28cb319224a341c8857f04621f0c06b8b2b18ce4c342c98e91081204e436788bd1172216c3f388cb26a60da407e86310d293a561cf8dfa9d271b3c5794e9181a632cc64887c304623a4266cc32d19e6336467c823101ae1f0c748c4bb2616164a314c20f0c520c5a747c1b1034e0ffa745cc3b15453a161dd83529d033a0410a93109d031ec43d787a9043a4c3c1c14e759cea0cb45638ad50aca2b8273acce119de159467d4c3b86463082547cc3b15760c845474e5d870a03c43cd8e5d1cea4a341c88e809d0714c45284e8186620c946e3ca9514922a8406981390d9e4cfc3e38537045a164c45e880d10b624040b493530e0600cc6e34e759bf203c272ec331065e0e7c54c4e5b8a6e1eca72bc537180d11b6236871b0bcd39563e1822d0a6e164a078c0f11781394631182929c9b2c0c2958afe9c7f1be46e44e118a6e14bc5fc4dc9960e30242968bfc9b77010c6e44d97a29a09aa482c83b11062382078c0f1120924361198e3e920b188c6dd8685087e40e242cd35326fe) (ReplayFast.packedGroup 6 0x25ec5fe8b0717d637245ea813b045a102436a8593117a22e445488cb0a1612f4540857f0f4619a406b930d0fce11ec2a581970ab6300a4bdc7c70e0a22dc3cd928d060e2bdc4bd8bb695ef15fc3d1866915f62bdc5228aff08120504367823101ae14ac2c9930d117a22e423d88a911961f9c285854b032e12f42ad8b0092f71f1c38288b70f364a34708822d0b2622f4480897b22722ec24bdc22d0f8e164c45e8901116e19e433d830701760e145d886cf143a1bfc482897f12f61ab486d85c2916f0e44977826f116d1c16382839f0f361ea429c89898c4a1caa382c0d30dd62efc4c487a91c260c1c3cd928d0e092ede29b8bb68e0b1f047a18bb715f62bf45228ef70e092ede3e0822d0b2622f445c890111222f245db9139871644d650e933f25ae34825dbc385176e2d246e34bc994e62d245e4498989fa0c1c48289889e87436432c8afc93131ea4709879b251a2bd43e08f42930f261c4c485c29c270e4470951258712348286dc6d502821e8c3d488a910b6436a88dc533045a046c927921c8a9b1ce40cf854ca22b387457a50e182a2147a86dc50b25e612f419c86aaa1b314d42988b028f1f1a74362470595aa29fc90e822d0ad62b948dd8b088e031c143c78700a16f15b49708166a15314fc395507f834e07ba83cc6b30ec141d60468298a0e7039410e506d844e298a82dc5730ab1262e4c5858c9d0b147c7428518a097046c5b35045845a04e47d4503f8d662c8a1d9c737076540c6968937881ef0e3407b501f8f7a4a6280ecbb5071a2bd234ad1390d2935561168af30d661e446aa501b948e0c8452741cf8236073a2bbc57724e93b2676480bc91ff23fc37f5017a2b21bfa80ac3850531404e29b900b8f86164a7e3c0d3267e2ec27dcd1a50b193ea6927858c9f4f03bc5e14f7782a60e0a716d2d11c5902ee6cf80bb0f364a3205dc0bb1eee2caa7c5c1410a153dde7bb83311b3e1e6c94680bb14913dde3cd8d9f251a02ec57a4f7596ee046c64e4e1d9c3a2d8a7b3cc0907162f4205dcf6b1ece055c6cf84150176177c2e985db0b8a3dd46598c671dda04e474080d31d3e4cdc07e807105313dd61838f671b3e02ec2ef85d30bb63bb47ba8aa106622efa7bac0d30f82055c7ba83311de2371a7bacbb11e863dbe94a933e9edb48bc2c84f679ece3dae7418e8b17813a0e7418e049ecf02ec2e98d9f0bbe0e447b1c26f05213d8680f82c91edd3d768d2858e9e8b2da408d8c5e9e872efc50e8bb0931746944c540fd81fa2a8a79ccf391ec20b147bc4f3985ae0b2480a4eff99664cfc6334ef7a6162d2277ac7c71ca13bb63cd87a9073e1c9276bc32506622a425d5ced706620cac5d54ed7951a0c9453e4905920a2252765c7bd0ad6163a75cca59065a2cea747c4bf0a153a160a684de9ca304e494c4e3f83fa2472719c13906d137962ac8553035647d26cfcf431bf637926b3c7cb237221ea6afcb5915e249a45aa4aed8f862872570c6cd0a1923fe47a88fe943b08b450e4ad58f8e164a55dc13902d129fe3e3858a94eb09bc1d24a1da6a614dc95745af951e501205dc5af0175212e7198db68fe71b3c1c587028cb314cc29b8bf48ca33ce43428f3a8c2300d475c430ba5d605a2126c751119507662d785ad143905960d881a909bd02ee05d824d0f360594311830b2272194432c81d905221fcc1898205233a2a3a0ecc2d905ae076412686231abe44e432c85c505023ddc2f8861111a2452c42583071d15212e16b82d9112a3ea422c8fa28cb316a42d3829305320c4c54782bd07224f12185c0bb02ca07645e0425782a60e020ecc1d905b244e416b83250662095c1898a8484af09343118a7f0525076631185a90b8a169c33e830703b21964342830b0626212c12b8827107e2fec77a484b88d23e82185c5c50616095c413914b08be11a482d889521b10c2e2e28f7508be11a47d3884b0616225232cc1d90b52169c33e86230f36196494687a914ea4674102845f08e611a428f872b21fa426c71f90f294eb0c1c31185c5050229fc01c8253104e452c22f846921b629d487e41d98b52169c33e83070c4609340ec4a7594ea417232cc6591baa0b6416b8a7f88d23e8a425c2571f41203e6cf88268cb3093432c9139151e0c4c7284659849a29bc183862303b30a4c18985c5087e167c1298827107e07643428ef517f63e820ecd07b1f463cbc0778cd882cb02ec2d485a7157619640b28bc105b20b1433e8f450f362bb20b2c6230f364a3420a824d0b8a169c14c8293070a0e441cf826103b209e4183831302ca0b5416c82c520e62b546dd8fd515462cac0af80fc82cb2c1453f8bd3181a0cdc11493530272212c42e8829101e094c01a803b02c9196605d8abb0b5a16a42d38ae1010a3a1432c867d05b20b1431184730f364a343d48aed05020c4c3958ecb20d92bb601e85a91c8e3b5c98f8ebd2491196657085a90b4e19f4311879b251a16a42e287a30f520c1c21f8e8f0d0a117c23984a7092a436487890f70ab243846b38281062646743959079040a08dc32c851f0e9e38445764d67860e00f4723905b263e17dc02e924904d63af441b8d6720f13a3e3cd843f0c464a342d487a908be11cc24a90e321fa436c8798e8f0502467484d872b040a1be428f8dc89d1f0c1c01e8e4720ba4c7c02e924917de3af441b907b1acf)) (q (ReplayFast.packedGroup 6 0x2fc25d839d109a2a342988a5116160cac74f44bb85120e142fc80fd121216dc3d884bb14960ccc55644bb8a5614c425d832b064e338225dc6690f522a2497f84430cfa18fc17f83cb186a0ccc43d8c3f10ee035c25d4a89986e0ccc62347b195121ec456c4a898a622a2455a8329158d296655b8329159d292e6798327189d16de2db8a4b19f20c9c6294a4ba24247f22dbc5b715bd02fe09383850c1629641c8839d109a2a343e180bf0462164c45e89011a422cc41958b0c817f1f0c5218a4b044e02fa546cb5f16320cac52d4a47a79a01ea484c9091aa2293c1948a4694b31ea452c8397070a182c22e92ff01a62a3455ed22319e62ae4556c32b18712a363e18a8d0462164c45e89010e0634843668ccb06663302546c7c3151a241c4608593046641b2546c7031a421b345564a599272188c0938289070a03f4426926315d21f0c4848593118a21e480882ff07961074527832b161d242659d8a59064e2c5a426cb1516b20cac52b47b1951a0ca455c45b7a2422af2093c12701fa031406587a908ba16dc870412782ae0a340938e75066a0cac396c72d18a214b4624472d8a6e14bc622433582ae37c2093c467024e10541448283070a1ec407e82ff0796055c161845d1e521cb40958fef1eea034c8c8832b1fde213401983348f631e6c3d887af0f46313431f867c824f0a24311815701fa24e480882ff024e0ff431184a722721b145a1412781fa188c49c828302ae40441d2823b243e032c14482ff0796182c1c282c30f52117423380d30b6e3ca48a0872d252a0d140938fef171a3dd40ad80330666242290fc7a3243e06b41b783c8a0230e943cd87b10f5e1e8c62687a9049218fc05092830b860d1c808820d2529242603c833501ee24243668acca5c3066c4c552d78f7233da969c3c706a540c62b79030a5a30a1c13e83808b7b00ec7f745b78b6e16f433e52b18f8a10726e7c4071b9d4abe6408c6d190623ec63f52ad8d3e0d42830d227190d40668d88b7a92131f144844f5d83363d72808c7a305de0f14941484d80f200d40198fc28e5b015c02a9060866b1fbc396884d10520cd4127901906124042665c6cd0d9e332a574c233044e08b4574529585062d4a941c63f058149e62b38ceca4eb00941a95263a4c62d7a010c021003a004c13a914100dd49a68f08296a4c72cf41948b189ad7053c6b550e1930e438292bcb3904422e12927c25b0bcd48ce1248245060148c68f185ff08f103c611380f0a45f3a4c5b44fcd86123f32913cb77079e31da8f9c7b10f461ebc3cd91f2a44732cc1948c1ea3931a7c8e4521f8f621ebc90dc09f013a0872906c4a108f1480e009801501c947d6054821c9bf714ec97f40fd8a9603f4196832f154503f62a5879b01fa4a346fb854b0f3603f49468dfaa3e7181413c51dd8a764682589c52b162546e613c8290a36b054c38283828253009409451b18d662dba80dc5370a6a337a61ed01b06460cb45874a91a3622a441968c3ca3630c8c1908abca35f14cc2b68fa8a33730946098b6722b230626e7c57f1b9e25727dec563033a2492745c38b18253a0e7de82cb1f9103f674180fd1d16152a7aec56f1eba35628c8cb670f8230645a08c1e9d0703f4741518b917607f440981c8a30f007407192829b8f33cc1968ad881fb371c07e8cb2a2f3319c5bb8cbb193a45663dc9158a2ef0b6416b8f58a2b3088429a811b0d66405a89bc33115414366113819b15aa45fc1d85029808a196a7bdd1371ef53f569a790289d370b641628fd4966b14c459a4b41a23607f408d923081fb034c6e380fd22b2152c3d1879b0cd21f0c8bb90d914b22cc45a0832d0d9e2cec8ce8427040608dc1e58af101663a6c89e930d0f6622f423d8b551152156c25e84d11f162d3a86cd1771b8e03f42a58ef121b2319a8bbcdc70a9622dc6fd5175a2362b228afc38b21b1371e8af854b1de2457c6e3854aa2bf152c45b8df881fb034c8af83a522ea2a8c8ba915f165614dc11884150f860e1480988bd1202319c3678d210dfe172407e51758a96457c1c28dc786620c1c6e3515f916e152c6fc8dfb0a9545662a580bb22b2479c2a5915d93960cc44995159938e0cc449851538492091c125931aa29b091c122828ea2871344355513d8462164a89cc5b30b7219f24bbc32712ed405e09c86cf202d44d60cd87e6a1b72d8c1e78bb2a1531e8c3d4834721520e0a2a5c54b178143661169013243e43621dac86b0769436629b87c322693d0e101842a8cb33d0c583865918113d0e86c8f4317e142de926858ea15308341e45005845a2bca77bc6350ccd3bb6123824b06f938f690f87009c3b452414c454b8a963a0a709c7b90d661bfa2a5c54b178137562b6811b0b1a49340b34beb82a62fac3484bfda00e1a148024beb8d520e0a5eac27100dd2f26137839904ad2bee1d1879b0f522bea5dbc26f07320a5a57dc62521512bde3c18989894a1e124c3c43d087214624bdce3d2765152e2a58dd48e0b092c21e86a90b85152e3cd86790cf602ec3d487050a964d5c1cf8203046e109c4bd89870c4a3bb439586bb07fe47542398313052d25ee3cd928d0f8e2bd41cf879b0f5225ec291898892f722dc5e6879b073e109c1e59357046e087c2c988bd117620344098a7116c62ee470e90b68a972efc38288b70f364a34334857f0f8e) (q (ReplayFast.packedGroup 6 0x495e2d586e8a46317449c2522d93aa26ec911c6b301a51a8635286a10f69487e36f87b50d4a1482712c4e920650cde7128336921f1ee439b8c79121e1d82909c69b0d321ed28fec5e30d8d391639a85650ebd390e7228e430439478e36c86d70b8546d613792db05da0a42706c39b24f52b8636e8e0c8c3f04ec2978ae08c33186430f51af8e7e1cec3d0853914661af4742844d233d44f63e3913c8c3f187c8cf51a78efe07ba8cdc6bb1465466636d851e80ff135c2ad407d80fe000403e51918c7212328c5c6030f6945fe8e981eea2f304940918413248608740d191bea2eb0ccc4e54bd581022f52759c3972259338633384b297e7051c0c54bdda1ee13ac8744adf8bb64fd43334ab58d3a136253bca7717ba0ccc1968bf294ef29dc55a4ac795be0cb46064a77958e0cbc53b4bdd97ba3acc670515997ce3ab467c51358b4e16c43334db1976636c45e2512187ee19943c4501b968a406c15f51198c6e199a888c0cd03e939d600780dc80ef03bc16b8e7500ed419664e8c7f06662a6a80dc0a903e5404e11e805520234f2c127484b80ae1a142e3884a99f71f1c3de8cfa970715b42af8b82973315b42af8b9891ef00dc47b49238abe248a6ebc63f1bad31163e18c4497931b745e45001871638ca5f5c6e717d50d9e33b83668aef1cfc2bb42578dce095a694c14d1a51348e3a38d229f530fbc99344b78b0a12da726cc3723c5384661b92309b9337247088e4c97db1f0c2c74afd95fa2fc42968bec95ff14942998afe9edf46d48b14cdd99be2e042b18cdc898713b47cd42cd859a130a7aec6910a81375e3008dd69e63089c08d91ae9dc7139c27891109d3f13cc27784e5200139d63ef824e9c2f172c88c4df18b96173c87e4de3a13a13b48494d519dc63cc42768f2699d31a3435c498b844e262a66ccfc302ba4092665d13f0325044e3548112998300ec7714aef8d2a152a574caef15d125ee4bd8af8997f089c970485792f6215c5834c3b8716405a59acc3b20362cd2574cae924ad314e7ca82e5205d314699d84da966b2cd459c4c4f833a066c65f4b8f82362e3a624c221245930e61668cd8986f10e421b847895df2ba4115822515dd307e08486aa9663345c8bf8c78962f09640438298962717fc33e48cd8f8614ac70188cc9563023414b4aad841a0854057913e817f1e6c05f928d14b12a36046828e87630ce41d84a8b8d6614c42b592fa94a3459434844bb80ba09b205fc79b01fa02fc6258a5109751ec61fb87a30f3615e460f44bb817e03f43cd8c4b097502fe07e82c30f361ea405f8a590722109c8ce83e507e6087c102837f06722ab454587b116ce0cac5bb47b181a61ec465d8cb318ee27144e4867514951ec61958c250f622a3460a4aad949229840698a97154e2a84546cd2522fe292a535c57124d9292e3dc8537234d02fe07e80bf14b20fcc52580d3151629ac633832b182529ae535838b22f129ae1c58b16949729240698ebf149502fe3cd80bf070a109c8ef40bf94d61ec453580bf151511b690985c2817f29ac06980bf151a1e6c215820301fa1e8c55682ed078e08c480988b90afe11b46338b77184231dc204813901aa44d2556c0fd0462404c45e890110b622e43cd842b040614dc3e1857f0f4611b46338b77184210243678139267e38cc06a86ff26d203bc19c87e70d5a0f140dc884d15592a365288a6b954229ac07e8ebf151a12ea535cebf14d502fe55887b1156202fc0698a8b186e0e14598846d18cd2ac655080fd017e30dc1c28ab1151a034a558c0bf074a30da05fc0bf01fa0c1431a85f90cf92a3661c8a4894d72a3456f8adb156229ac3e38b12988f113c2904c458f8a4b5a61fc29906e60a4a50ec7b1154102fe05f8a1c962f0cac8cd40bf817e1ec2586c90520c9287605f8aa09323096c14c40bf8f3602fc9468a51017e1e6c94684ba817f034c05880fd0f36296462580bf084e46741e583e507e6087c5568b0c817f29641c28391187e2a2c3cd80fd1896034c05f87a3132126561f98b16932308c480988bd10b622e42bf846d1842319c5bb840b01aa04e45988e330fce0bd4175833903360f0c63b446d8462404c45e890110b622e429b87c30afe0cac4ca899116ce304c2048139267e28747198d2126d203ac03980750ea603e43f3846d107530fe07e8a5901a629241c8838518731e6c62587c314c22a5409c911b153530de14c829100c647ca61ac8f50ebd307e332878696631f0c7b78a1c962f19948de4b15845a16348c58fa8962704e48ba4b0f9bc6164205fcb0f0f622c3c3cd80bf14b2467410f80fd084e0fcc1f283cb251a312c05880d3155b1f0c5458537155a32ec63b8f5d16ed2ab61958b67182a2ab46124b0f8f3602fc52c928d154202c43cd80fd1896109c1f283f3233a087c06983cb161b1f0c5248a61152e2a9c29b8f5c95b31f0c366852b1c2d044e08984de959f034c54c838d14912ade54c80d307122a523a8c8cb0ea21bea556c56f25c102fe23880be95172cac544c32b1615296652884bb89762a12528d3af06660cac60b4a4b952a298454d9159154d21363d1879b233102fe07e80cd0bf202fc31a867c8e5b39d4525832b0e5a21345898a8c94970cd49e7884d0a56294a3d8cc1f065632ca093c12714b22a2a25dcaa306522a62093ca8906560c9c67440bf824e) (ReplayFast.packedGroup 6 0xb0c6b08d7f273902e603b80b91b3606f40778d6104c602e46cd81bd01de35841868413081e4f64731800b1cee18ac03b82c301ce494413488270d0a452c739889509990c36209840f27b2398c0058e770172366c3158077058606f419580ef1ac209a4131c2631bb50a7601b81bf017909a62e7865524a106f605c8d9b0826103c9ec8e6300ee0b0c0058e77037a376c928803904cb381c41741bd8826103c9ec8e63001639dc05c8d9b0c5601dc16182e91ca609a471382651afe06f46c38e7b0ffe239c4694269881e10449db8d831ada399c73d88f71b81099603b826385d2394c0058e77081a0a2c1438e731c721a1420b8c86837b104c20793d91cc6002c73b80b91b36501c21980770586039c11f8d611afe01546c387f710fa1f54242810101f2150c73393831b8102e603b82eb1bb60c3472982c3001639dc2e78251105645f4209840f27b2398c3158d8c80ef002c73b807705be0b2c1328d9a80ef01dc71c80b9082610345378bac8173039c2078411082610345d38bc707c60d6415d82b91c4e16e46a6407784c602e40de8329081e104c03b82bb0b72104415c802506aa389c0058e772722366c16f91eb1cc610cc31380e7047e39cc2f893ab0b8e2f4c5ec938f11b9098e207800b1cee01dc9c88d9b017206f4194841305760b7c3138289115e376a0dec00b1cee01dc9c88d9b05be104c2068a6f081a002c73b80772722366c16f8be48173104c0058e7700ee4e446cd82df174901de0058e771c320f8c16585988017104c0de800b253638641f182c71749002e0de83cb04120844209800b05da0be470c83e31b3601dc7138d6d1b8207b40df8b6680ef366c073840f0822104c1d4829d184e21041ac914f1c72039c14382891ac21d4c739400b837a103c209800b07c618ec17982c11b3602e46ed8039004a039c161824f104e20bc3fe857d1c4e098c13481b50252055c0c08d6100aa01da134cddb0072104c20783e327b24f0473142638826103c1f193d91cc6024c21982c30796039c11f8209082210346e09215037e03e405a87d5064e098c5be40b980160f8c1798d9b0586376c01c824f105e1ff4207841307c64f647318093017206f471c8417081e104c1f1863b058200940738411081a0cac2be8e2706b23312005cddb058606f420784130a0238649ec863b05e6398c1608d9b0866024c6cd8039004a039c2be8e270676093c13488270016452c133457d881e10441a6433b9b36103c2098c1501ce00e412788272296225472f833b2026117c6b045018796103c209829b05fa02c43d38e27075230520dec0e71ca615f470c83e3037a358402a850105860bec17b8d9b1afe16746ed45019ca615f470c8597058a14046ed45979ca615f41f185988a03103c1048211081a38d41fd83f9274e469a0dece530afa0f8c70c8413081a06f4280828b1bb60b146b845018afa039c16182fb05ee366c6ed9407007214020dece531ce6165c16182fb05ee366c6ed8039037a20bc3fe86651b36501c207840d0f2a0ff22cbce530afa0f8c2cb8e530afa0f8c2098e1905922e922ccc4131749165e207840d1b36165c9d881ba8b2f1e9c7138d9b1ce6039c3cf84110f5a104c1438b5d1c721c9473d83590de630b22bec2f12535140624c805d099b118c72f44999c32039c1f185968903105442b4447906600fc657812d03ae45aa170d0f31fea139c875426d845608bc52b41b78be20d6430988d122960654136800b06810166738805908ce037202cc89700b2114c7434059894636ac02c8deb0c16028c01b84a11d82016e077884a80b301642518e7080b339c402c848f1d2d016624c8d751ce201642e5805a80b336ac04984991aea39c422c8e87086200e495b823d04a620bc2808d970fc601740db8c3900b23b0a0dbc48100b711bc06e40599c5a4adc01c8253105a23a44178809104e226441f8093086208f46a5857d1b2e1f8c170938d02421ae4918805d00b6016472c8221036e1f9c40e8201117221a442e8a4b26a616647178d2516ae473c7528e1f099a0ee42238cd2987320bc22c8e87086214046cb87e300ba11bc73a450188de001224ccdab00724adc07784991d2e024c05c85010ff112669b68e1f1872173c73884991d8114062c4805500ae140295bd2b705ae36aa95bc4a905b23b026cbc0fb01f2365a716c68f0d1a365e7178b571d4934fe3de8e2c8b3b02442cbc59d0b2e16546cb82a08b3b094c40788270b3a20fc15047d98b9634fc95b87d8901f203c12952fb8ade089c97d4c638abe318c65e88faa64f159447d5321840a4672459c6db0a31229e45988a6a61f104c33d87b4892f125c2ad52f18ae64bc20d7c1af261d4c6e0a482350319206640c8760a6331a6c34e8c2aa62306c494784dd26214c5e0d893118e960f121d0c3a1047210a2973c57125ce29aa987c1ab005921d643a841ca51f06c494753058afe161464745538ae6154a97ec7430e8e170a094c015025117ee2fd86df0b854be616192e0a5e70114067446d886e10fc23651218af24482977c7cf084d4bae176932a853b0b6c1d48309053912163158484a5c700c403c52e1809a17948a452d78516176495d828903214a5629e91988a1b2b54951850c9acf08cc6b34f8188221b743da4f619ec20b5c1628f80a247448c13c526d877e4c62931c6a3069d)))) (q (q (ReplayFast.packedGroup 6 0x16ec00d88b706a245247a182bf094a1a52185c9b50f9e0fcc215820509020e145378c9f048224cc111855d087210f42b989570b0a035c4a989f512c2284c203819b0236258c18585230a52146c5114963887210f409c813b12bf27943488a2292a7257c4a98b1513dd257e06b84070336257c50b8b231eee1f1c506892492bf101c2c282230b7e16b42dd85b5087210f458a895f12c6286439c87c70cde494c4ad88b90a421b2c4654b15870a088c08d85330b1a2c5445e880d01de05aa4abc439087a27b45038a0512ae280450c811b0a66280c822869113b541fe49a8691127d260e3e18e550b1624a42959027127d09061208932928324ac4bb8940848326d44c18240947f41fc51d87c7147d41fe3e087c3146d3386895831c931f08dc1fa91f69307338411b91bb26ae48b42df85ad237608dc9ab86bf12ee10dc4c190fb20fe263c2b28984a0ff0cc44e5498393060cc450b4ce18056006c1f88795025a4442120c9b5004e006c67080cf048225a26f4d07f1479090664f80b1138626bc12091590ac627546f489bea2b3066c2bf88b7044645641e58795234e164446289ab136e253c06b8596a34f1edc3e18427073e034a8acc19b24d6272a120c19b058610bc7da83d71a2e2cc493582410ce9453e3cb842aa0ff158c51a4de9887610f46f44ce199c2272a839c6751a2d338621b843b19c212cc82f866513a9417e198897e9e871f3c1f48f4323f133862d685bb086e10ec3a78ce1086e10ec25986491f6a327c3dd89690446270c2c888bb11ea405c4d75049a09215a42b78a2ea09325c42b0896e9f6b3ed42b8856f14253ed64b6856b12e13d067da80ef1e81411e1528302a087052428d50398db6261a813c439087a406e0a4853b0a35405e1eb93788aa710ec21e873f0aa5404e2ba8976a017083410281f09f6f10dc8774f6f819a12ca4bbc1a725e90c864bb892d064224ba4bbc32d12ed286e06b8a00941b14dc2968f6f14361b6c5064f77887210f409c813b1d853dbe291852d130e2832796c94524913b0e4ee8691141910b68f29165021e04c21cac3950dba0dfc102842c9d831a9426c4ead8d6614d480b4a4b87364b3242fc22d1496217c8004ea59172219c1d94e97846a4cd2743c3dd272939ee9d293949cef08d483f4e7387a22a2a738c73f09bd399e342904c9cc731dc6438cbb07a2359a72fc5db1bc5396635084de9caf4f642594e5387d6417a71cd16b03dd38be11385631ed938b61e893789c5715bc1139276877f190c1df82c09c4f10e4226940b14a1387e31a86370f6905b629b8139071605b270cd21b20e5100e18e8319040e100c42e48a1914210aa706c44d0dce3dba703c5db0d0d37c6331865f0b8537ae3cc919c9bc7479c2e1863b0635376e7ba8b2a9b831e5c3554dab8dba366e3e6872a8aa315442bd4d97a4da10843da4d8d840e1e6c18d4d8385520bfa6bfcc6716560e1c6434d75804a04b26b8c14d14a135b639587cd0d8d35863d4879b0e55356e6f8903b0b8e40e26a6c6bb0d7a170a6a5c3f11efd3516103831a99a7410c3799046987330c498f4c2d8fa20cea613ce5716092fee2db89090a6a4e5a5f2cca7196614b45954ac7a2b22b1c7568e2a97b342ec7f284f321852eb63e78d5a8c073fdc2778ff08543180c36d845080130b2c184862d17de00241504ba7817645225bed2bd0e5129be1f99246913f00fc44f4a518db614724bdcff309e643fa47bc31d01763bda457d28f0af5217631d885c901f16e440748a1840e0c7226ac439089a053428e84d50b85225e81386f12055221e18280a105fd21a6175841a90bb17ac15d80a50639215e0a486db0a7a1472425c63b05e62d12422c231201521069118c7e836f1a3c0db481d8dce3dda1d6d0b5075a3e3a407c2a9123d016e018805a8f9314fc04b47a78dba38323cac39d26e107360cd83d703991ac62b4888687431f441d043f994a245c2108c5a90b721b1a104c40f0412084420682f707f2469c1fd46878d3a1b1a32ac3090ea5194e1f9842a8c9b162496246278bbe0a622fac1530dce09bc1c145f3906604b4097817524951676897912b046a4cd480d450380ae17dc03c8503263916662ed93c28b2f102409c881e8afb15f427a84f1208d15f682484f320811406358864d0ebd13362c784fb114222ea24cc74b251e06c4942448187e64bba201c3e908550f8e2d385b30d8d0eb6169906e86c70ae405291f486770e5436e872a8653378c7ec430d82261a4214fc4bf26b109a67db86f31f75099e30d86210b85098e240897a837b172c84c41bb8dba0dfa05ccc8903d9025e046819080ef1f24135400b81ce103c208841300ee02e470c83e3037a366c3d38e2704d2002c17a8e530752309c1ac82891c71002e073826904c6358402a81bd0f4e389c6cd800b1cee02e470c862d07c601dc1618d45081e100c209840d1bb606ec17f85cf1e5a00d40f2849904a6203c1fe8097012a209c2fa85f30e9e20fc8a58653053e099c34383ad06c6246c5b38c17044a207a134c0b907c6002c73b84131ce61a146104263851a02e40de87a71c4e0f8c0738411082638e41ac8c12837b02e470c800b1cee0f8c5fd8841229e039c44a8e5f017238640058e7707c62fec41f88dd00ee18b416193ab1ce6118c05c8e19001639dc1f18bfb108a1ff4a0380b100ee) (ReplayFast.packedGroup 6 0x26840a083d110f60edc1c2829b25b5259e460858a896b10e421e86910b06034c34a87b90e6e16fc2d686710d7e101c21d86b312ce288c4af8a2f264e12fc43891092206233c25a8a0692cf10e421e8691121f26f40698923137d1a563388a3d0ce20cf44ba869501a627ac50f84070afe1f0c4b38a350abe248c516890f1172232c505866f1481259e338833d202625d2497c38910f5243e488822d204e259a34ac43b087a1cbc39c8d7b14690cf633889d5036a3ed44dd83d701a619c434a85bf0b5a19c435f873701a60f5c359890f12924bec0da83a7004610dc2da843d125e430c1fe83ff082a05041ce833d04f23f344d3492f836a24ba338c5530ce125ce21b843b0cca3dba4b2c0d3087210f44b2467181a6252421c843d147e19c450b8a371462248c2af8a270d22279c761858b117a24044b98141135219dc50449738d9e25241c48e410dfe0f341e786ad131a44844b94ec3887210f44918a270d22279c36787390afe157c56ac4071292232c45c858a8ce326fc33889c2930712fc7c54671947e19c449d49658d9a1b3c761493b8e72160420380d3127a248c2af8ad50d9e24ec46588b9130524ee337893a8ce3067c39c8581080e034c4a48231227a22e433886cd14322592338c67101a52596465866f140119c62c08965129244f446288b9046210e421e86711e5a232c36585210266207c06b89da9e5b19bc4ed4671929244f445c86cf119619bc3388f2d133d29ae33786771351132621c843d0d9a1b3c5354445888a132490c50398f9e4a324aec7c312b93a1e1c292ee9cf749345f6499b880e102c4cd49eb887210f436689ea926b0f9c49a433d8b7e00ac19e925f26e1340e21d843d0e6e1cd44d7928f137d251e21c843d0d9a1b3c4a3495b8b7e16b42dd85b5087210f436686cf12b61a444a84c35804e16ec61a8141057a26d41e585bf005625fc1ea83df135e25a40d2933307821e5c1a88393144930d61ed897e962b10ec21e88cb27021cd44cd928f134928863cc927a92bf10e421e86cd0d9e257a2c1c5830b022882501c3d72471276e21c843d13b61a445014ad5887210f483f49eb8d9e27aa4d1c439087a266434889a294d7288434889e2947730d445d46538f9e194a506c4e721cd26de2718fec82031a5c0804987846a07b4106818e8d63023435847c987461f224c2c30506020f94160496586660cac0a089a2929325244de89bb0a4a270a4b0c4e7217125663388a089293148c4a4903912b226144b2853112c1261629190390a6a14cc51d49598a4625244ac8a0d1425252621c843d2085251e4d586911379250e36e837c92831ca4069493f84820b0c2d6801b2291214e0a089a0820304041d4834310a6473a49ac1a5078124b62048405071d23ae3fb887d042d22be7438e7a8483090445788eb07ee25fa475c5bf0b5a1b1c4ea89bb138637a42b588eb1f6d22be2df802b0b5a006c09788af0d8e37a44dd48af8482006c015812f0d1201c44bf8969137624d43be8de8848310dc85d892d048216fc01585ad086e006c21e88af0aa626fc4dd812f1bd21b1481c89bd097e4392457c969087610f44ea83d7115e26ba120c92d0d1201c421b843b087a25fc4b4893513aa0f5c4d7928f048243ba49ac4370876154c33289bf096602c449989c3136e272c111856301ae1f1c587492f8056006c097492d886e10ec497892d21b924be21b843d21c924b62df802b0b5a006c49685750af226ec4df86c7097e37a44de9027025924b621b843b12ee3edc2a28985019a12cc3328a2f146a15ac4dd48eb8056006c68147518fa2109a344c9cb087210dc23c8625147e182c49a89390d12250c19589a68d131a2419589968d1315fc49d8947125e19bc2058325125a24fc3448a7f1caa25044948a6f12911a2645e88b9117e240447586890e061d441c28481129124fe36586cd130e24fa49ac439087a0504199832f128e250c496823315aa22f44809125126a1a44535893f162a24a2796c333028137ae3d087970e4d12ee2fb84ba9bd310dc21e905721e932f63928c378f421e0a58ac38d15b129ae2df802b072e09bc96d9225054a0d4a4f5c9eb0d2228b24a0c55d0ade15844a049f58812102c4cc49538ade089c3de85251a1232f42c74695929e1cdc3dc819b0442275491692e7137509068248de912e905064da824102821a544b48933139608dc2ae91bb26ae275406986cf20be1eec4db866f0b0a327c4d789c3270222e4929491987ce3cb234ac695136920461a9833c861708dc9ab4141936a090418581410d2b22dc4d54673816207320a0c1410d2a327c49989d50ce626ba358c625186d19ce09c84090446066c1eb89b70b0a035c3f3881114d626ea0a0c9330282035c4db41418d2a327c499855d0282253c2df802b06a626ac19ec2390726051c6f5837e82830cf464f8141033626ba19ec57f0b0a281a0a0cc9f04461ac4462894f14560cf40a089531a2e270a19ec4090fce0804408886b135e275448c8409060e10bc39b83d7039a31e4692833d136e034c3dc86cf202e455c48d8673108d1ac62048223103e04cc0a086b092c71ea418c4957a04e26f24a9c967204e28b2358c94f087210f494687990a4226f234ad15d12fd193e4ea89bf0f76193c1ef86b0861706d44da8241004e006c18580cf12fe16fc01585ad004e)) (q (ReplayFast.packedGroup 6 0x453c1e144b5845a14cc2c9443d8ece1e343b2443b844e15bc5f64439834a24d41e386a70f2e0d441c88a24886f1c2438987b4885f17c42e5861288171ea43cd872287531b64304439589ca439a120c4ef09c643b206fc5670ae215b469a402b87ae322a011cca107ba2dba00dc01b072a26d200dc9bb1292457412080df0a7e008c2df802b0b5a10dc00d843d025a25fc1cf832909021b1a1cac9cb066624ca19dc47303750c861cf8480853f0bbc93641418daa260a011c0df004614fc358402787a23a92011c94f070a037c01185b50642009c19d814104f206ee3128296804f0c8406f8949004e0b0c120829f070a0e540dd871d176e24e20ddc395136a037c4a482c3048214e406f86dd0b7e00ac21e8353138626bc4de89bb0376189491e8c63187e1c944b489bf1a1e47f21cac0df0b7e00ac1a983948643252401382c308e60902013c29f070a009c2dd82bf0642050496d833b870e26aa190c0df075218941c28321136a11cc06f87d11292008c2da893f067646e21d4c38501be16b400d86251c390d9e3d18784853f24cc8ba838501be26d43e8829f084d0cf636e8380853f10f421d928f136a0e1414f80df0fa20cf41f28366871f1ef42c7436792d208844bf8933139602cc327433d87ce289214fc42f1369037e06f896913760a7c1b38fa9071e055c4a485bf005616b400d8439087a1b1409683511eba37a214fc33d135d037e06989c30f860e3c1b3833d1292037c4f7921d0aa622f44f988a90816446c1c5829f0751102e1c7833d027204ec1d440df86ce1d0421e843b251e034c4e187c3071e055c4a4843901be0e342058b4122360f6409982410a820f2c29087990969102e069838f080a270c3e1894914223ddc7de8a1b1279037e1b38741087a10ec94780d313861f0c1c78949028226d43e783e9081612d434a8a111eee26847de80df140112d606989c30f860e3c0ab8367129210e421e921d117a240488d8bc3026601c434485410a421b2c37f86ad15ed102e1b389b507d23a1a1c7c33d135e270c1b3838f0af225cc01385bb18460af40a0840b096a24a4196894a896b016401385bb06ce308c15e81a507de1d0420789490b7e16b411a84b50b3a07c40a386c522aa3edc3c28311030a2882205c3671376154c2af89be871f0d9c2a9838f081628444b685631425102e205855f0ada25ba205c9710ace28ba1c7c3670aa6034c1c7840b138625243e18911243a08c4495440b81a62524508896d12ba284a1c7c9bb0a120e3c25f840a8a13255c4a7438f871e253a217c3e925dd0e3e1c7895688170d9c2a989be871f22f4069894911521b34284843d086e252487290e708e211cc25284a721d23c9c875805b1f350d9e4e18367028210e421e85490d22252406989bb13aa15ac33888bb11ea48b43e1833d135e340c48787610ebe0f2c1ee8c350c92207c4b443679292034c4dd89d50ad619c445c87c310a616141b38405071e340c4cb867711950d9e4a480d3137627542b58671117a24041b389471c250d9e1b3838f928e034a1b3c439087a15243488357129248b42df85ad0d7e10dc1b3838f02ae150487a436781a61f0c4a489bb13aa15ac33888bd120248b437d885312b215241ab88b91122212446085850b7e16b435f843b087a2184431914b10fa10bc947840b162a233c06f92c306ce1cd404d84bb061d102e21e840b1d56269425f89a2885f0cf4069842f124e266c4fb88cf0c1e183439987311191152619e89af1292034c4dd89d50ad619c445e890111821f0c42985850a9210243678e13071205045358d03119d152621e843b251e252406989bb13aa15ac33888bb11ea48b43e189e30e6a39143b08649079615240a083dd07b625ac4c0881f819a411a2a4d22d01a61f0c4ea89bb129215ac33887351172224445e88a3118223144298585087210f44fa89990cee037c96188cf0d961b344f090270a422544099822d103e152427b490f937616fc2d686bf129200ac00d8541025a37a2429c9bb01a6214c3598a0a90a726ec19e80d3129210ec21e8a0b13da281c3dc928f0afe15ac3388a05117a22e445d88c10e6a22a448088b111ea391442989db0d9a142e25f850b03fa4972429c7b91292102436786fb119e19fc5044695880a102c42945838d9e160a338c7c30b15132636783890dfd12d62df802b06a23ea21d4c439087a27c434889d686ab38b492a923e867b0cf44b489c3099226ec4bb80d30d2a1ee439b85bf0b5a19c435f83a7129200ac01385bb0d6615ac49784b502820d54160908720fa0ea43b08967122d160e1c590048993157406986950f721cdc20389490aea12d42c184c912ca284c4ee857f121e050450089a10cee233c460858f045a409c59144c98aba15d42c184b501a61a543dc8407129210e421e89c30afe24bc0a0895f0d961b3c26485211332067c099814912b608b42c788b90fce279c06a893a92bf15744af857f0f721cdc56a495f925e05044acca6b12b2267a497c737046639ca487c3d1071239022c1c4b50d2a034c4a48583121e288c4af8a2f13ca260c4539326921f12d448785838b06034c34a87b90e6e101c4a4896514262774500896710ee233c33b89a102820f4449744b581a61a543dc8737080e252421c843d0d22160c25a8965142628440cf8a0112ce21ac43b88cf0cee) (q (ReplayFast.packedGroup 6 0x3b4019823f00a203fc02c879d0416161c03d87eb0fe21fd48a587d5100e219446d886f0ea6036408e892d0c260d7c1c481b503321bdc2bd89250efa10a459c47af81fe016424f8d6289c326f410d87af04f60c7414484e101ba27749d389ab18420c2470d89df85d6106c2d491c693bb0a2407f8059094a358c6ce80dd135603bc55149db81fe129402c49d981fe129c02c49d781fe12ac02c49d58b661b1221dc6750875272e2c485871aba39ac6b749c783d24ba24e1c69f23f91f7e3ef803500aa01ea4e0c0ff00b2028c0028d89095a37724dfca5714a614ac52d49bd81fe127c02c49bb81fe01642f187ab04320e0412287af0f4a084c34f91fd06a20d3c3be8017078e45241568951052e11841d4425584aa034a4dacc83190a1584645454790fa22642a34983930615bc2b08b72859f0b3c6e549ad84321e7410587ab04fe18941458381032646748ef44e384360864105821309c526ae3428e7891c313fc47049a38c761dec178866693332ef45df85611789245e732936d1c35138e7218d7302ba37321f0c61d0b8503fe4cc83e108ce0f8407f84e309d6001423284a31b510f8607f84e309d6268c48b8dc31cda0f84095818308e239d40518261052903fe4d18e7f1cd2268c73f80ff08ce128c0028da681ff03fc4d1c79d0f4a15744d589a30f0126ae48b89ad13564ee24d6c58701be26b42af8565173d26b62c380df173615ac5cb49a3933226ec4d68e8d136a13d44d149bb89d226d62508e7c935b12847344999922e161c64d8c990ac62dba48bc587135a245c2b5899a922f245c4cc89b5196e0fd464249b5954226be1998cb2933326b42c3855f153e2664196855f122e161c65883f5190526b64d58999122e26b463f83f5194126b61968a9a9357326c2c389a58ac232624d1c9a5134526a601d92b8934f08641058717240a11dc0c549a5827a11ac6e149a389de37324cfc0830059266e2b28caa9333267c48b899907ee2efa4ccc99b133215944cf8cb6933326644cfc99b122e161c2b5855f19620fdc5de499b8b0e32644cd899f194126862958d1e933f245c1fb8bb89337158464d49978e321b0a48bc917132e266c2b5855f0b0e32c24cdc917132e266c2b08ca09337161c64c4997922e266c4cb89990aca326a4cdc55d0416084c0f88e8d03e6128c73449998b0e32aa4cbc5890b0e34ac69a84bf1a31264e561856b15ad245e2ae820b042607cc3d2879d09521e1a48ac13b26d503b602a805701d921c6346868f1cd22d5c714450b922e21c448a88a90a15263636a8f8a92cb259458885371885259629885331631078617781e10cb5146e2f292ba829b25940a6851a93072dd42b48caa93031cfc748497f8db61c9a40ec81d074925de3a184d7185525d62ea86c680d72bf457f8b030a522fe2033c06b00cd25ce0d8874b26ce13741e24971929207ba4b7c0ad0c8a0af24b6c235241e07b24b5c389256125a606380c102a1099616b80ef006a099492849678baa1a7438c86c492cb146462a86df06a111269fb8448899f03ec267495f8e7e1e0a4aec7350ac2232c45c838e92b71ea43cd872492b308f4808461787ee07d230ac04b270d165630b85950c29255e17492e08bff17fc8c545538aa6050200dc01b1bc5255600d8e5e92a3006c6a6494f803637c24a6c01b25ed203e00d880e84cf006c133494b80364bf22fdc01b0bf506be00d81ae8173006c05c49498036322230cc01b0c31251e00d91ae927f006c8f1493d803645e249dc01b251524e600d8cca926f006c55649358036324a010c01b004124ce00d8d8e9263006c6c5492b803646fa494c01b232d249e00d91e680c3006c030491f8036247a488c01b2365243e00d91a883ef006c0fb48e38036467a467c01b2281232600d913e82a3006c0a8402d803600b22e1c01b0b8522be76b8ecc90c3218482748a785a2034a447c31306022bba431c2d705b23e8a430c2d705b23eea2cdc59b11c6223a1aac7bf06a91a5611386948d1314cc344439589de0e5242cc7bf1c59214e20a88ae903f0fb494e4209a74e08223b3c0e317a919de2e086768ecb1cfc82d475f8b963522136c23304d901fe0d5807e8e671b5c8cd47318f9633ea14fc0a1053d1c7600d830701a2490a35fc2271ed91ac61188b0e8d2b1ef481846898442375233bc6e11ad519c61778ebc8cd313cc771464f870e21622dfc9c712620cac06845bb873e1d422dac23718d116b611c91f681a303444e0459d8f3632d22c7c14925290ebe18b879b040e4672068c0d1138e0ccc49840d1938e1f1c4c98245048e4df43d491530b5a034449b89d9046216741c283af12aa023457d829313fe182c22e8ad925fe27e21d7c99326fa1ea48a989d9070a16b41248247062e08541228157074a1894149807108be39448cc858e81a324c44c9937d0f364a344e38231129a09241238993062e081c9be879b233a0e149ab85ad04961e8c10783c90f52454c10a80d10cd21f1c12285b5052601c422f851f0b760ebc99b813b13bd16ee4f48a291ca116d63e3860b08ba147c06983af15b2277a2d6c245048e11cc2388292875f395445e885b118a22e42bf84090d9e40042cb89ad075e232a2cec247048a0a3c70a808d00e2255499f862513fd163e4fd89550a5a27e22a9c8a711f515261be837b0f324c82284c3c10406) (ReplayFast.packedGroup 6 0x3f431a8ef712a21c924aac5bf11ee0c743cd87a301fa19ec4a88988859f061c6d282cf05b6278a16ac4130bb625544f48666859f061c6d284a12059061e16c82d5030e0b5c7cb84a321810866050821903ba01a416749f182aa0372327c64f155d0d2e1a585c293df24fc09e49ed8f9e22824f5c6671472170c3e7864c93d31dc426541878952061a4f3c7cf0d85061e16b82d5030d279626585c293c712847b249e1881a1f3c49e8f42830f12847c8417982f2061c06e49dd8de63e62191c41715320c8c60b49db929203724ecc10700591a1e2f0868693af2a6c524811b14c1273e4718780939723248c049c181a63a2c58549bd97622ed44ddc38901a526b60d7855693570cb41988c8693530ab43234833954e20cc64541d18c5607424d3c025129902ae05580a7085d24f61ac8350925b19042464929890e191a492c94b0ab1248e0d6802c8aab12242aa4917835a24460d4802c91f300c49ce48718dd6488c298856b222521be103929290cb10440a380dc90670ccc65d482b87324b6a1cdc39b0dba14fc3128d9a90330ac40d692a1063503662b880d8863f1c7418f480780d2019406e47f585d62d723f8c4f115d51f8e2e491468fbf118c3eec1d301b91ed628f919925491ebe7f88fed09d23fda3d5c535139d1e9639b83d725f51e7611b81a507ce07b23afc3a303211d5636d85390e551c8622f84730a3d019e033872102c6057c7df47219dde058476e406799b23bca002c00500cd17fe00285fe886f001421b46f7800a498a377c0051c311ade0028e388d47001470f46a1800a3962349c0051d2d184e0028d968be700142f94363800a0d8a302c005261d111e00284468bdb001462845e9800a487a2c4c0051745161e002893c8a0f001490d44e1800a1a82265c005242511de002912288d700147c04463800a32ba217c00522d50d7e0028c4c86b300143514315800a4cb2168c00526690b3e002892880c30014030421d800a4b0210dc00506290866002915484170014302413d800a244208ec00522b503fe002883281db00143da40dd800a087206cc7b920f102f60cd87371031028e08d85351875016611a8c29031d014659c8525166d003e49f8726801b3dc413e8ed4800f0f746b34005937a001c37780050a46001c3ce85890f56003c39180a2800b03fc02c89bd000a129c6ce4005801a0014007c475000d00364de800f1cda1a4c2c48e7f1cd2001c0288463001a3982028c9bd1cda001c2c48051014702344534051937a037402880070f3a1eac375872b13520a1c6ee400f937a02f40078005006e028a05ec0930122245a051ce7f137a39a407d800708c239840078e7500ba17a471d80dd047e098421a87d50fc6209c41d875f097637741ac85e31c521a7c4dd86c4801f11dc003400d89fe325a003c7af0436001c01a80ff00b2161c4de8e7d0ba2463c41787fd094e12942488d9d1cf2399417282cf01261d5405e4007801a26f473680ff00b2129c00389bd022e11c40028d9c800f03fc02c849f001a086c00383851cda370c4d3815d01d90036291800702c60e1410c820b0326028a003c007001a003c6ee846b01ba11546f089d91b12355c4eb805b1be500363d78035001e0364006811d01ba04f4028818505a2481208ec72108d6132c6e1400d93b2003c06c87af13b603fc02c800d093e3672006c0ff00b21f7401a858924a20b9441788090ffa0d7c0da80bd001a04740ab85410dd61c8406e805125710d7e07f8059093e03fc02c85870a0e0b3e928882b22fa173c16792711c3618ac9b68e6485a31bac95c400f801e0b42171c8290fb636da168c9bd1cd9003e06c800f05a2360427080071aae1bac38c80dd1cea10bc2f688da85a3001c6ab82190b12082c1af8d53031a13cc01d82d105c61a3c34689ca85c7001c6ab85d105c50d7e0038d570ba23a346b7868d09ca0d7c35b88f90bdb20c46b180071aae03fc02c84ad0956353c9288d7c86bf3a346b784e506bd003e06c800f09c3034c270835e89c7067471744e18b1210a6298852719490d7e2c48255993614ac64b400f8dd6003c38c821b006a119c12a8e7d0ba221c4171c6b711f220c48c742559cfa1a4c2728d471b85086e00389bd1bb9003e375800704321e7410587ab01ba1c8c0288e7f0436379c4e0811702be0634007421b806a4ae2109c52b01a503b606e8e750fbe4f5a06cc9bd1c75001e27082190416001c68880d908e2064a06cc79d041613840038d11233a1eac10c827f07021624312854123be03b2003c21b08e2082c10c84e10316001c3d2879d0b12084c3d585870e4e034c4538ebb09c640fc5918b2716522c9406c8b2f12463a8c7368b1d16ae4b841f683c48437001c270879d0f56037439282e304a903b600384e1043608643ce85890416084c3d587270326229c721400781da001c06e84e1043608642c4820b04260d7c0c98e430c4a229a1afc00708e20372076c00701ba11c400380dd09c226b206cc5890b0e2c8c59384bf1649028e2c48b23165201ee2928b24801f139c591400789c203fc02c8007093e38ea003c20b043213843058d1103161ebc07f80591cfe001c007860b01460574076803300f61fac8a5886f06b21fc4403826101fe01642c4858701f617b408e80d9036a171c2bd87791d6e38dc4dd854081b303ec21a815d001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a44f080dd0ede144407648af860e034420982bf02a222ba4f0c41f1d6a0ac40f783fe8be7107c97485f307ce00542f549dda44626ae65d8331154d26261f4861324ae3a7218ac31503be07544f849558cba19842e148f7877a02a42f548af877a0372446c30701a2104c3bb865d0cc213842e1478b93ae0cc46ed470f8ede1ddc07646a981920ffa32dc70f0e3e03b231ac0bb06390c8e05280e485bb08d40f642c7927e1c920c3c17502fe037204fc425084e081c959400d801a027c1638f7f151d003616e809f058e3dfc0068187058618d42ec828b0c4a4aec0fa896d064626244fc463585ba027c1638f7f001a061c2df82c3052e196c020808d1ef627e48a485a9017618d450342dd813e0b1c7bf8a8f001a0b1c1618187238e310404680bb0bb216a45ae93a7008a4b8404f8f7f0b7e0c6431a8a070d520b7484446a9a16242d423985d70e521bc4563465b8b7e22bc134831c85b73f8c78a815f215906de37985c9036d0b1e04f800d030e0b0c97082c70cb6177c718914903ea005419192eb05b50c8e457857911ed0b1e161818725c2027c00691c7274e16a405d82c7168a106c0d2831d040e0c8c25381f086470b0c0c391c7008a0a249708287274e0b1c00680bb0b52106c2df894d060e027c5a285c5020e246419190531bf242fc3c58f188647171416192e105ba41746fc888d0f163cba04fc00d030e0b0c04f8795064617641448625084a109c07e8203040a081c3cc8797063a0e048e39149002a005c3548ef113c51aa668282bd078a16e41a84323813e1e54006818705860c8c3548297084a109c02082050f321f448a483810bbe3bc44fc46a98586061c970800d07220e7c07e865b0d520b6e16d8f91059241c2354c5df2292005c42e89e10649196e6d08d988647061c16180450cb64b849d382c786460b1c16e907a813f00340c382c3013e176414582890c3a189407e85af0826255418e8319041e081c10a92bb0316262435489f8931326ac56746a9a5764b8407e85bf0c760c9442e85c323f20d1c4f486a923be0ca453b4323a0e20b2c860409f801a061c2df82c306460104143808d229216a42ef80bb013e3dec4fc8a07151e18d618e894d042a029493f82be813f0b0c04f8a8e86470b0c2d786350586061c006830712aa0b0c0c392e1001a368419189dd1312282c7c849dd9e460b7c76a498993ba00c47c84955808a463231ac2c30c6a16ba16dc2c705b63df231ac1870bbe0b0c00685bf0c6a247c18c879b0f4603f477b86bb131118d616181870bbe452400a85eb005e38c49d392e10c6a1294249800d20a60c1c31d818705860c943a08955041e15644fd832d06622e1c6798cef0166158c7c949fb93ba3b6c534832f14c5277602a80791c4642fa31ac2db0586061c2ef9149060e00bc71893a725c200344d584a50c6a277476d8a6093bb015403c8e231f4118d67a58f7303862982191cf7105be4152134c67b0c69027e723931e801b061c13f8323030e0b0c13d8f7f0b5e027c0c3827b001a27e41918f7f04fa09bc134896d140d09a61618187013e0034137827b06463dfc13e92bd13f2280450389dd04d100364ff81870bbe0c8c13d8f7f04fa027c161800d1c62452416482db002a4bac4f189fb12da30f24ffc18704f60c8c04f82730b7e061c16188af0c6a0c6c19285791c6207d2457c20f040e38c40f643258bbe3a72191c09f030e0b0c13d827d25c20c8c4fc89ff14224bbc9b88425084e08143cc87d1115e0c9450b82df1e46433c07786f31d7e284c8694a17813e3e42192c32504d23a04509d1c906fd284616185af13ff027c0c3827b064627e413789ff26e2109c3e88ef093ff027c191826f030e09ec4fc827d13fe2802505c2df01de3c8a500c9f9030e0b0c5038a0105be3c8c0778ab714131f2429f8b7c94034b847c8426984d2034a4ffc2c3140e280495e8269158e277629f87288647061c13d826101ce0b0c2ef91490026005c19192ef084a109c77b8e9d0cce446489a8203040a081c3cc85b9078e0c6c1a991e086470b0c4ff85ae801b027c16181871c62177c8a4801525d609ec4f1832304c2039c0068f4f02ba30f43e480fd1522277436289e90d8527fe161818725c209ec4ff908913fe0b0c2df8273030e09ec31a826f1c62177c13e809f04c2039c503886f0f920c6c00d8ac7156e3a744f489dd065a02cc5b649ff84de0b0c0c38e3125c209ec04f89ff1403281c3e489ab156d27fe16d8f8484d30b7416d826893f3280416e82db1f1927764ee8f9493eb27bc33349e393fe0b1c16d8f78813f061c161827b13c6027c7bf85ae813f0b0c0c391c70b52106c2d585a7008a098407380cf003a009404f8a8f084e10943cc8797040a4b4c8f049e393f2061c13e827b008a16fc161826f04e227d461880cf005a3dfc25184a713c64224503892b2415281e6fc8d7e93c73dfc16382dd140e105c504920b13c5282613080e703ba03fc188907a940f0b7484d4a05940a0cbc75c416382c605748034a05949e0cc459d432586620c9452f83df152528067c182df211927fe7c182c920cd27ee77d815d1fa527e69d3818693ef1f343c149f58176471a4f9c20f040e07c2167c7a10f2e1c920c3c2cf09460b3c0c384a913e60b7481d42198142086497249f3830e40b24f1cdf71afd18d63d4879b0176) (ReplayFast.packedGroup 6 0x3aa445b890f061608dc8dd829704e2076416586c3058603f418d886f13cd0b2e16180fd0636038418380d1257a24ac2f98ef10759076616180fd063603840068045169a47340f281d91de217cc83782cb21691b96020827d174e0c6205dc0b704d2078418380d1001a0b0c75488b7121e0a5c13986e526ae080c103831b0176256c4938a1723aa0ffa372c2c3001a03f418d820f040e03848ce92f30f2e1f3c1ff83c90dca21bc02488d88dcb3a243724a17860e034407e867912a2256a4d3d2890792193e3a485c28c6b4a241e4874b09b102de16181e11d5218d4185800d07ce46ec05b89dd04d2269c32740b78bc6364405b91488c9f0b0c97085f31d4e193c06949e79de217cc75349a79d520b0c00681e10c6a0f9c4ee92e1061646ec134827b134e005415f8d910be63e9416f91008c6b3aa445b826903c20b0c9708a1713ce0a5c31a820726ae40a414b808d1de23e1416f909a93cf0c4c138827303c209f47548a1705864b8445b8269082600348148a1b257a178c8a4801524da279c3e884370eaa39324f3c6e513ce4a3250dc2c303c23aa4970826914460b7c5108a251456286a512c2df058607848148a1725c23aa445b82690dca4a343e785f32201288e16181e11d5240a49708a2314561e2c0958f509447288416181e11d5240a450b92e1116e09a4372928d0f9e17cc7d246e59de21e2c3724a2183c23aa41888413009204ac11c8462943f47ac2594a179d5207841ce8269142e0b7c16192e10256286e3c58ff4942f0784754839d058604ac81492e10f163d420b1cb771966396c656407d81de01f20b0c1631dd2058479d4a019ea63b3c0b08ed893d7252c8a1464f93d6193c7d249eb8de63e84327c2df0c9d269e18380d1229216a405d89a7057d277650091cc8c6b010413e863522910ca63d78d5102ba0ca2327d1010de643f2197ca0505862b1c327832f13d526fe4df82df05b526fe7a98ed28dcb3d3416f8fe285ab425c27a909c8593177c99786e484d33aa416181e1258e177c18380d1001a0b548a480150dca0b243bb890f04d235148ce490f84f60e7c07e831885930b0c00685df2292005437288b71c6a3bdc3338319063616e413d820710de4d5c77886c10be60b22372c32507d217aa164cf8f059241ba338c4f521dd179e27984f121f50ef637286e10b850b569d381e0853f0c1c068841305620ef446480dc83c30a7c14c8ea905aa02340f085e7061627722f3c29f05aa07847ea8299011a0b1675488b71de1078614f8299011a022c14882711d5222dc16a800d058a4d5c18581e10256179a162c2c301fa30e48dd8ef10ce20b1219ac335137d0b1636182c48ce30b0c07e8c31060e03440068c39237608dc20983110ce2243c6c88473114e17cc857429f85aa3aa445b800d08420e7c1ce82c301fa0a7c140841306320c7407086131436285c16a8ea9116e0034210839f073a0b0c07e829f0502104c18c831d01c2184c4ee8a1b858603f418e8215063200343148413060e00f46dd8c390e3a19c41f391bb0b6216e437b8d910dd211cc08a84fd0a2617cc4828e9914260b647334a13961a441a482d063120a441214fcea9073e0b5414f8a13142f46ec430c6c30be62182509c2d5053e3aa41ce89dc9423252c4f8c1af0ab127763c5812b13e10a7e1498ea9073a0e7c1c288b7053e46ec13089dd13c3278452449dd801a0f2c4ee80d313fe2bb46aa8c6a853f0b0c754839f01fa30c4006839d1b760a4c6c282d5053e179e3c585e6940f2d641988a568bcf3a6c741429f819e011c00b8273073a107c1cf8421116e104c14f83110c2627e425385e693f3132c50345e78bce485c4fc83fe8c8319040764955a00e0b647e1432f95da371c1978954941742b416c902490c7218c7584a078d861b141f48a018b522d124ffc0d313f72c8c62f8aed193527e618380d108260acc1de85c301ba19340aa49f1a2ee3d2416f8fc893c71c2c38a80ec915f13d487c46b7846a1ada42ec85d0631144631d85c285ab144418380d10586023425489e3115e0a44134827304de27c45039357040e0c6c31d82d493e30b0c18380d104d23ce431d831105ab0b54239872893c712a4288808d060e034416180fd13c60a44139826f1d523bc479c863b06220b5416bc9f10be646ec3c5812b1f7e0b5c7a649f19f1e0b5c81549eb95520cc466249e3858603f4288808d01160c1c0688413001a0a04314831d0632253442e821501c20ee475488b707ce184c1f491351d3a16ac2ed86e909fa04ac08a85130f1617cc7fd89051f9d27861988b2a93bb2a844c4c331196525561988ab891ef1b0c77882c58be640ac162906e8a23128428848af873e3aa2327c00d07960cb4197864e8bd30854107888d0882145e08a871c8a2312a4149827104e60a6418380d1082600341618ea9073e03f428884790a2e0c448d685550cc219744f5455585862b7c2f98f608a2f11e420f8413063623dc06e8e4d11ee18ec2528421060e034420989eb0a2e145430980ed0aaa198415891c08a230b0c14c8ea9073e03f41ce800d084212a4149827104de09cc2528511042a0c442a0845b058603f418380d1082600342f491c51ec225542f9c9dd15360cc464e4511873e0e7420f8413063618ec28888f701ba05540128989057d144631d841f0842104c2f9804f115e)) (q (ReplayFast.packedGroup 6 0xafa509c08b010a282e2df802c84170984105423f9c4e466203bc23f00ed281e1c58eac866f003419b443987ce10e2502ce0d18a914063e08500940308d48bf4935849624d22a5c00d0a95180e07280dc869706a41a545e79402179c3014a01a1de43d427a8fee89cf3f64273909293f331143de8cfc93c30dfc77688ce937f13ac87649a386020ee4182493b9dda24ea4c4cc8516520e1c632497787da0b021a5c5bf06960f1a4aac10f01b924f66c388212305222e01281ad1115241e6428b8b18e9089611288758f7e21d21a5c2ad06960f12015c02b18d92416036829291fb054428e4805900a475a47bc2eb23a247f2054c0a90581135601484d4918343ec91b87ae90c71b6c6cd4861a03a034a40bca1b01d91bf65e286fd17691a561eb8694893b12742ab48058f42286a3d5cbbf01a62afc57a478b89964b3a37ec3dd16c51b963d187868dc72f340b446c184421eaa354c7a1147118a69b384dd1461082e073820a84272efc1098bba8c2716fc0f981f5007e25222f9c20d015e233a2f4cb6d07b62dea1e9c3d316d9176626e89128afb0f341ec8b6a8aab0f1c0d4893d07850d6624d897723210cbe3de925886531b8c37242db89ae04c216cc40f01b90b5e2df89510f050b262af8b9a82c7298c49c41618a6e4f4a05bc06f1291003605b8475001903f61148a66801b02dc0b085d3001a0b0c07e8ea11d524a34515839d0f361f3c0b18e9d063603842aa886e81fb02dc0b085d3001a0b0c31280fd05b23a841648283063221741f48e9c85930b6475088b7016e189416482c301fa0b5c18d8207233a1f3c47b42d7858602dc0b085d3001a3a744d183e910963bc416b42d9858602dc31280fd151e0b64197831885b32a3c20982c3016e189407e81610ba616fc006863b1d3a1ddc3b780ed077a0e9405b8625151e0b24197828e859302dc161827f0592189407e83191d410b260b0800d1c6a02dc13f82c30512174c2df929b0c763a744d182c90eee1dfc3b78a8f140a0d7c2e1862501fa223418e83590bd20ca453b425d82724ef49a941e1815209720b0c0b70c4a05820b1c5d9051609fc95d886f0639058605b8467016e0584144886302c2058c1ce8ea882c70b0c0068ea101fa02dc0b08283063a0384058831924da18a41c284130c16187475488b70842184c36581e10a4627e416c8b4523d616e406986e90a1e156c16d91bb0f0226fc2ae93d302c50b6e2df8ea1016e058414182c301fa0c7410a800d1d52108420988b705b21bdc31480e1100a078418c86130c3a2d142dc86e90a1e0454354894c85b30b0c0068ea108263aa405b816101fa0a0c18c831d01c2184c0f086230b7e0acc2fd854083c33a84209800d02c20b0c07e80b705060c6418e80e11d52184c3658421116e188c30e8805016249b414d8629070a0b6c5a291eb0b721ba427e81e108ba129c2ac82d923761e04356857d02c62b6c1988d3882c7281c00683cb226e058a2bec0d3016e182c00683cb0a6e1f0c37e88fd10ce29341988af11666205c5aa42d9816e05841418289058603f47508413060e1b042f98e9914260cc416c8a9b0afa3f2a381c0d30a6e326a0f0cea11d5222dc05b861d082600340b082c301fa0a0c18c831d01c2184c402862305b62d142dc86e909fa10848f5926d053618a41c283070c160f2c3818a0708ba129c2ac878b0f021ab44c481e08f170b0c07e80b70d8217cc48247038586003475080fd016e0584141831d01c2201475484130632184c31182db23d61b2c936829b0c520e1430583cb094e156406987c30e06241c47e88c110ce39544228a4c85b73a84209800d02c20b0c07e80b705060c6418e80e10c260a242df82b307ce17ec5a8878b12a90b161de838282c3058416d8ea9058a4a343e78860858b058416d8ea1058a3f5216dc2db011a0b6c161800d01fa3a84618880513c2064216dc0b708ea02dc23882da937f00341e589bf0662280216dc1611d423aa445b8ef10586003407e8c31100a0b6c50580d3140e14c4591432f84c209bc1974161858603f475080b7001a1764145827f25760c744378a5502c2278623880b682c305844f04a87847210348c991cb147d29561478c412399293652a9281149926fe52a8a430f66295a0f0c0d30e02241c47e88c110ce39540f0416182c226fa535ca3f051d29a668084d51a51298e021819094032d646af87c316bd0b7e3e187b91a75058650082df02c1297e60c8a5ba0962c2a327c3c90e8a193a360c5d509961b02529c913164529062ec92ba947f17f423b42db80ce0b640b082da8e4f1ea43cd872684cf1d143a48266947b2d0c09e4a398c8e17ea51ac7a1146928de49f8722946b191c1de4a318e962a1a517c7d10ea928b6330865d0779106e20d85a92399289e513893c85730ae415d80150b524522163c39f058d02de05b8ea0945300940724a2786ee0dc414b4555900a1552512c3bd01d9288e050931e94431f34235414da2e6053231bc6370e8a170a50dc64d0dc6170a50bcb29071631924f3cc6b07162cba4c9ca9914920e1c54a490f846234fa028c0511646336c2968cde8dcb1134304405180a214cc2948ce6875b159467642cb917a216c0698b2f26a631aa134c55f0ad633c20f0cad325022aca0ecc9930abe158456540bb845a293a05bc2c303c209a405b86e50176) (q (ReplayFast.packedGroup 6 0x13c33285bf0cc60ff41d2912704ea09dc4a7864f2512248a53aca7505252e765ce927d187609ec18b8a5899db00ac5ec822498772e7433282fd072e0a4c6af927d04e20c6c61d931b1c2130ee3d187a923a60ff41e4917323ae38425cec665173a177c024827b07461b0c52c8c1f8632247c18b87a90f461c740838c1e973b0e5c1498d5f0526098407386650b7e0e8c0b9827304e2161c2df8663129e197c3618e4d094a28342688c3b075a43ec533d22310650eb606f82c9075a299c1998b9c98771b0c5c890fb1ad643ba5c8cacb19ba30ec6768333172135ae0698cf70de243da6b1c71d0635357e03684789a63354c09688cf020e0e0a1a4c91f062e08541a4871c90a7357c23c402b90a600ac9ca4ced8ade15a46988ced06662b4a6a7cd4f01d9357e3518b1301d90d9e3cd83669abb481c8204d5782e6037203dc53300f5354e00a8d749a9f082c33e4d4d815e05426a4c53101a5310e62190bc9a8f4c1c36486a72665351646783829a3b1cfc7604ce5837e3ec2565cce51a3a0ccc5654d039a0640da080cf351e063c7c77e81011e650e56841907721ce040486f424184820e52681ce25207930ae8b48c2a934b26946504cf799362dbc2b78665194109061208d03048243d25b2c55f16c9310e85d84ef218528360a4851d0d4b1e646214165941a3212089ce21022605921cad0ef072a43ea1e1c3c30ada15ac3328b7a87872dd42b88665196d05961e183c10d4a05925cfc56515a60ccc69843ad875a33da5cbcb9f0aca2e5a621c7a10f52205a564cc4315920cac68d4d3583e6068c4954d119a22044a695cc19193a34661958a9a887732cc5bb89c9197631dc4e2843a900b20144a74d119c424592685c6650d85341665b8b7507ae31d23d6c7a10f521eb440b4d0389d243924d0cd0b13423462503c229140d33ee5bb8cbb07ae31da186c30d22e133c649591fe99df034c5df8bb122be2bd266cd2a30281335687f92351fe533364a5855a999707a490b44c39ea2130c7d2450b8a16391205bc0b703e530166918c050b8533260698c850712319261ccf0501de3e0a37dc7c31c061f0c37d4ba781a631fc1c48c5e843b087461c8ba6998f02940c34cc59e3203bc7c84cc391c61e0a65ac00501ba02940164cb1919201ba657c3bd24f5324e46491fe974f08745d34c89802e36e2634c0c901862322631c17518a7141c9724c51a2de3e1a05bd12b016d31369ec83029477007c07288c0871f1ef451d838e960f1ff40014ae596062c1c57287b31601311679480ef1f390586367816085ab0b547ec4c3d948a2a0453e915f14e517ce10a85f2987707645624adb889a18dc40b4acd81a632141c68b2895831e843044a578446295a521c231044e290a49dc0c7018224ea214cac108522b342938ada98730ab42e14ad18196013a214c5310a4a2b4212ac0d30852095261ac0d317f314c429a8b2897db08e449c4bd5a5ca009488e470784921c1a402c4e1100919d6103925a84ab095406945458cea28e204dc54501352f367ec84f321392ede1de8380974f4a9c2e14ba383be201a1bec3bd06f92e6e32e85c2972b1bcc8784a2d945a1c3a383c7110e0e04f426589749717128478a4b879e221d5c78a4b8187860f1415889108593037c2b582c8941b31d41e88cb68047008c63f49b7941a13c44db4a0d941a3fc21ddc71509960eea587d367161d2dfe27590e496bf314c8674a938b722a4a554cb5f155233346724b7d8f5e08925afcaa907ba0f3c66a4b59827233225abc5291a592b1e29c8c548a5f2d5c56385270a5e2c8a5abcceb166e14d466d474d8a7246621ddc74d13c50dbe1b783bb01b9089663f8c6f1942326c5b788530e6e15bc11244e5a07a40d42729032950f2a1c7cf81c31ea12a1e0e281bf1fe1078e1068a8683b7078c0ed80dc835f06bc2ad4b55801a2ee251ac7290db622cc6cd8686934f06a44d349bf8f5228d24aac799084d0c3618685408b130d4c89c858888c3054428e84610a41230608589548f5f23043d784f5137d2d465df8fc715e92d062ed86a30ed2199a59ecaa1149214b454e43df86020f7c1824b3387e60c12593c68521e52c6607f812c96232c445914b158ed61cfc49684b29623326c62f8ef519390b66956869f021e042c16c834e961f30ac1fe4b0d85d2027a585c7cd0e492bfe3bd92ee95231994180830507da4f62320ca911fe518f631e864095fb0fc42da434986920e0a57bc92d180211aa578c16b045a42da1efc2a507f90f661ef83d919152bbe3e88c4a9347268c1a94ad78c8618fc4f14a2593464792208c41114492b5674288a6958f2cf42968cf4957f331c92e8cc2956717bc95c4aaf8f421e5c3914aada7b24c5c9a24aa996fe2e541e88b80952716ac3334a91a1fe13d487b4a8f877a24ea04dc84f22a2026a19bc5cb066d2a1e10281ec94c70a145434219a78e0862051c2210145245629689148a1715942854a078f72281a4eec73b1ce1006e2df801a817316fc05c4587846a161a2bec57d21b519c6279867088370bd420d47c585de2772264c7c5099125369be894c901f16a440749478c32251a52ac00d275524c62df8930923f16fc48f4a4d85d640a216fc7c105bd28e611391aa864b0bb4192481981c22062104ce3504111d9e0a2876680ff1d0c03f4a1b877216ac17485a924ea) (ReplayFast.packedGroup 6 0x10ee29b8b2f0ade2aca165c0d30876135416f8b9f080e066c4da822305962ca46328509996e323c36781390e6e161465142cb95a61a54165444f895206b43ca81ad073e113a0e2c1c1038a3fa226acb6915ce2bb45ba444f870a06b450384a50722187c33286c32222198c161864901a60f0c227852309aa0bb413d825908b62114429850902260ce43d78b2318be328464d885f16dd214e0698a290876214c5be832b14b5211648f8d29112513561e180d30d860a4c13089ff150e2072227d11107860e4432f86630cca16fc206864908f21134227894f0dbe135442282ed04f609646808893162619c44ce8ada8ce31b0c51488531e8219c45918ca119362dbc63787030d290f0e1e18cf691271c7418b484585fa0a4c0278905062624ca30fc6652222150423c8443248a0a4c17688a70a821b0c16186490c3e327c28483390bb233dc4e6461f81a6229c5ce8a290876187c45588a5112622e45a48845191d318611b80b8939b034c16f89cd117a162c50e49cd9152216c30f8c611c662c9230fc61f139a2c6a2b2c565158930162b58f4097f31c0c5914a07894a06b42068a07009204ac11b912b1631281e0d6839f072212943328385140d2f66138802c940f0a4c13081170256312c2da87b714522f642918ab313fe2d945948a07027231925eccadd01a62fe44ff4add988a28a2569c2270b25159656e856515a52a1e543901921f52e7e62c8b1d15da31d25cecca918e2329434a8b7096fb31bc6508c9b0d2a2dba55fc5bf1a6a2802482c39112092ace79580ef1f3d281e0698a291566326c6328b29140e32da559c23126d62c8c5978e93163528a60698a9b154e2a54524858315411bfe3e186fe936b2a545248aed154126be8b08463145204ba484c5b7024e149c9cb48539dca03bc7aa44c39aa203bc261483399c60ccc68d40a983e647b4054471f825a04140f9459f849209cc18989ee835b167c0d682ed1bae0a4a353c293073201b2303c9af1909167e52c860708b606b4176829304c2039c33282f305e2092432482a504e609bc33184a5129e1a9c375871b0e3e196c270894b0b3e4192353c3850fa61b0c1d284e1030a44445be4607835a0bb414986650c760bcc1788249070a11e48ca86070d4e0e8c1cc806d054a0a9c33184a508a2253c49f8a69009e04ac8978c05047e20cc8328909188643bc0b285331cc620165248333163d1a9e0d682ed052611e48ca866514b21f4c303826101ce18ec124826f074a198c4028450835b12a40d642cd85260e5c0364225922a32020d6c225035a1c6c685422594b206b4112885305ee013c14986a70b7e0c1c13982710cca198c2528493142220cc48490fb206e3fc483b8f9f059a437a353c3cb0d4d214e52c8225079606b40c292e903d207541fb82f70526214c2df826f04e6198c24983a5124a116c37585391cde167e681859f1066242487b8ab321ad24264da856b173d214e2df8649272e09cc565866309262492370d1fb1cde16cc49246a78a460e14301cc7f121a326a1b9c80706e6180a1d6c04904f6307a112c1ad075a0bf43538d110bbe192433284a50f5e08949cb46a7830a3b1a112c2fd070a096413d86e1123e0c5c0fa86a7041e0f1c11246e1830a2d1a1d6c2fd0dc2116c33284a5092607d41d6867b804600ac08987ae875b177c32483ad0a7e096413d867b103b0f0c85e467b8b7e4e5c48f83170b66038c5088aca875b16fc1c2825904f6296433d8767123e0c5c2d9820f14220f0411283ad21791b862ef8385022e0614024827b183e19ec55e89090a72049c48a86650e6119ee40e85408a3b09bc14941ad8a3a19940d682a30d861b5c34d87150016214a0d6c51d035a0bdc332867b14a24e5c5ec8913022600aa33dc51d035a2e743328385022e012413d812d021219ec6b886e08cf704b408381030b7e0e9433d8d308dc3049c55e89090e62245233dd3610dc2253a28ec1ad05ee2e74332851d0cf6294625281f48cf7147433d82a31c0e1a7c12c827b0a2f0c5c10782150a2d19ee17b851d0bbe19241c2867b155e102c18d820f078e33b251bc20f040e07b233dc3a504b209ec1a4c963069114762ef804904f60c6418b8c1f0f5219ec10a80e31c0e147472641ad835a296243ad19504f106b643a8665173a06b46b58a3707c6381c1498271094a39346148a50946f102c18d820f040e12940f74875973a35ac43a82930732357a43acb9d1ad616fc331865f10ea0c6418b840b0cf60854071823f1c9921d633285bf173a0bf40d68d6b070a0f2c1f58d3303be198c32f893f03aa045c3248a3708321c5434d9319043604cc56588750e622afc58f853326d52afe4868d670a6615ac66b4a3785fa06b40ef81d50826201c33285bf173a35ac1c283cb07d6198c32f893f022e2abc1cc8273260e253c51b86ab0f6e12f43248e4d09a22b2c55f887590ea2a841998c84957f33cc25a853311724dac48688b103fa04e41348abe99e7335c2b58d67163d335e52e8b3f06662d82565cacb27b6335c66f8d1506662b1266bceaf164521d669d8cf319ae2e7c13688749ad70e941498c3b84de29620d6c6650b7e2e7417e812b009e0ff461d841923aa4a240d6802d232a0a4a61dc2fd0cca0ff461d8b9d0256013c2df840b05260e646af827304e2253c944893298770a4c5ce82fd0256)))) (q (q (ReplayFast.packedGroup 6 0x19dc13b894e9383179c5aa426384c6314461e49b599fe0a5a390d12b163207d2326c5d307c10d263908348814726d43c284a909421294051800d0cb227041c8864d0256179c5dc464d881a08dc89581f52376193456e434986920a624e0cf7f25de0b7c87749b58f0a367a30fc61f0b5647ea3c2c4a10016129405187851a96273433847858942002c05185bf0cc2267452c4661939a42522dacbe91bbe303a26fc4271b1a1092227c00d175e2a0c1958c0e8653083410a8d4c861b44d4549801a819325240f940a3814604ac064830d064b46ec6cf40c981460324974832485bf2f145b1856f177d03262548325061a2a4c05184a508b644bc06483a50b6a150490485210f324922064c3911b3d028e18685bf089e0c941c884a5014619841b387cf0f0a238c30e85410652098413980d3001a26d44e08bc081471294227832507220c342df8a930a82034c16f80c9001a034c5e28af516c62ee45d89223014503260fa80c9201608dc26f9248864b113c206830d25de109c21287990f2e080c1028207108a2a4c89a85df22924b1c192801b0026005c1e3835308e249a226fc1f10f3206840d3894909be311a4e0c32b1749113e6cf830d89420c3400589c10ab2002c332844f21392706186800b0b7e27042ac899c93830c340058a590ab33dfc095450393823a041958ebe861b002c3328523094a11cc22d84930952444442282ed150e109c21287970f36080c1038559078e0c6c2a0830d0a052a1e00584a52222211417684a908e619942df867b14b226747eb8c3913ad296e2f9837e94a7152c521c3190b5d28de53e8c0706662f8a514c22d1485043e1a8834f021e47ba2becb2317e22f2c5768bf487a715f463683d31769281e72486c9028e1a4a502c26f04ad273661a8bf8933f02244cf499d9136477a3d6c7990f5924ce1188a98920708c4836489b91364b6c8da92ed0f421ea431d8623082122ae1538bd8914b313c0ce819b0712333a44fc04908c520164028b2a91374b6c13782a705da0a3c1c0808b119d214e643838d16552116239874388e20a62255c4ab00151c7e1cc8293062647ca382cc7116b632022a9cc6d1906316c2a98c808c6f400c88984ed2219187e73781a70dc117e69cb85b70bf24e82037cabf225601ba309c4a1001517e64388abc8acb09c449941d983b215922fbc93304f1002e0b0847500150ea61528a5880ef13d47f2400b8cca002c7048076801705842fb83a9001517de00581610c3e0a0403b808b073e1c0c23980250f36312c3d485bf21c2129420f40778bee002c03b866522720a8a2fbc161001601dc1d4c473081602fa03bc161011a198c00581610b7e249c183861f0cca0a1c14085f90e0603d41d4869d0d861c6c254849300ee2f940288333167901de81a90e521aa3e7482c90dd086a17dc02e8039012601da1d4c4a50016058433185bf124e11cc1d485fb8bce41921d4c7a30f52184a005c16108e6187c1d48d0b0e161c540b085bf050218244a7800b0995107e1e1825521dd0ea60b0808d075205842528071070a107c1cf83910bce18da20fc16105020ea414384a9094a199420f82f10632296220fc1f50bf50ea630f81610b7e0a0420f839f0752253c38287150996104c52c470582c216fc30f8281083e0ea44a786630cbe24fc5578613830200fc44f9387020e1aaa20fc61302c20a041788319007e16fc382840d083e0fc44d7461382c2129425480850b7e05840c08705025608dc309470582c20604140803f0cbe198c1d283bd1a611c0e0458a130d2b0a9c4494671878643ba326c0ff113d18de59187031621187e22f81608bf70bf452c82a50056310c8324447888e07b22fcc08b108a34a41538a128b3b2cac5448a488b0b1c7c0fa4535923e4a24449450382560b0c32483c310a513962fd92fe893714d45ab434b862e167418c4161895205820d6caa1154e298434a8a9682c306b423881608693117428f41618b7e06b430e866506920e441cf839d0512253c3618283070a0d2c17883e508420fc40958503009e1034305855d093615ec3a1807f112602fc32684e1114e294c489816086971b0c30582c30696312c11b879b0b0a327c48c92bf22e615742728b230e0605866228ac91556058456244e5986a311427245858b0a28dc90a831d27f116166a993f9063a1294895434b85fa16fc4a785d30256013c2c2863705560d2c68088a7188a275c7f74585894a140e32483c3025619c21a4c1ad08e20d22227ca6720c90d2633281ad132e06b431281ad0cca0a0c144844f05e2197c52c85bf0ba6192418c83170bf2083c10a80e3069249f42c383fd0c9e1c14252824120c90d2618b821506321e8c3d4891f07960e941a490a90706013c1fe870503d22c3c1208aca889f06b431286650d86296428181ad089e08d4252845d0ece2afa227c1ad05060a2428183a50ba60bf431d8a050b7e0ef41ab82a7054a129422e9111225644bc0378383120600bc4538c45089d140e2818a588a1314ac6534503835a199414482fd054a00ac2528c43198a2a6a272d05909ca43d479485d11135113e82c90d50a063ca221dccb100590b2e55e85b70a624e5a0d6c1ad073a113c17b8293035a0e7c1c883f107ca0fcc17d82610586192425282cb01a6135416f8b9f136a088c203819b08762ca463285091965) (ReplayFast.packedGroup 6 0xe5485e45e984f60bac18b450fa1ee142634290f88963199454884b288c329ac14c442181a62efc5de87b316c50d8e24685b91c9106de842910121fa41740db909a81ff05d412480ff030e248c1b1441f8f8e1afa20cc5a713a90f663a592df26cd0dce93c8b8486b32c9c87843498f3e4b52194c0d307122da2189c50901a50bee4dd8c6681cf039c37e42f780160c02178c7a10f2e2d02136c5c90de21ad2126c67f049902ee13680ba854709b4151822915710bb61108a56854709b405d8b3884d31ef42c9421d8f062b046614091a0f602447d14085810a0234038821c847f301c6068b0517a6309c3e18e50843b01b46cf839f001a367c1c88b50829b31540a64209848229da073c3d90bd10216073808504121da43b8806d073e1c2c0b04209810a039c3b487710bb601b4362869902c2176c362840d0a9627a20ecc65d102d05862a585af082603b2073c0e700da0e7c6cf40e781ce0e740b040e7810a039c09591bb03b1039e07384a500da2702073c471010a028c104829304c2039c10e8d53025646ec0ea81df074a14741b9421d88e20824149826101ce15040518085094a01b4006854b03b21c3c1c8850f0f5e15f2104c541010a028c3b7877700da16fc2ef82090cba152c40b41d980da16bc209854b010a16fc0518a2d074902160368a93054602120b0c06d1b3d02160368d9f00da0584006839d073e0e4432c8bb9178a488c87a84710526098404241ad84c20596006808482c30e741cf80a30842103403684a50926177c718914922323bdc00b81f90d421ebc5aa40bb846202ea042c0d315ea2efc5768bb080db1994250806d05ee0594312800b0532022c04680850b7e198c32f893f05e20f2c3248161094a117c249872923b6358439589f10fa206b43a1889b1ac6170c6948e0703b235fc4c9899b21de0ccc02841d9a12e44cc56541ad82ca18942df800b02c2124c03682f70532022c14882fb05e21ca420c83e30d3e207443a41658d8601b417b81650c2606b4046829908ba174c0b0867523960bc433b826101ce128417d85bf0cbe124c25284e5015e107c5d1892a835b01b40b28d3305ee0bc40b086130cee06b425085bf0bf2267433041ad84c2039c1f8812b011a472c33a928d0472464c14c879b063628fa0b2c16502c2128468584a50bf505960b0806d05ee184c250809705f60bc42df83f10cbe198c24984a50ce2229c3d683490652022c568416180da0bdc239884508ca0582036c66500d904064a8893f0c090326105827880db03243098101011a01b4361853f0c4a2bec33a829905da0c6a036c08d0f0a1b0c29f86250376476c8e5829905da0f1c94b924100da4832080c4a11222189430987510b7e22d444d84130192176c080874305320a4403880850116197c4a7893f0d3a1a6c34f8b81043a0bf415383131156118421b84a5135a06b408b816521762f9402890bd066607620b2c23f02ca105c02841659336059211fc99b212d06b60d681e31511087625880cd035b00ac55941019222189430985bf116a03242ed82ed05f2096432f82a3020204ac096801f020604141ac823f035a0c6419d8d6082cb05948328731100a2bc420b8552835b0f8c2df85db1c0e333415191d10c4a1d44324827d1c9a129429181f3043e09a44cd821d035909a60b287310b2622e4458893320ca105c13492ae9267266c7c481ac820303242df8613116a2444176825905461a7c1f18e070c4a226c28b827d04e204046b089b51ae217da080c61312221d4417680c9116a096415191d105f2381c34f851704fa294401585230926129408049118d86032245ac0c90d86184c3a88a58903b1b7452d47859bde06423a1c61d04e60a42079c22901e51b86045828e8cef0a4423a828e878724cc64240c98cca03221b2c3c106ca2442179cf3701de3eaa10ec2f31e3d06b65438aa08193128450887850f2a184c04681ad239619d40c8821d05f20bb412c86630b7e129424980c9126e02bc8b0812f0cee276408483c1048200ac54d8ba7187106b6508821d05f212943c282ed04b21e54309808d0b7e116c2388493052e22d44e68273129e06b433d881d20c906b6291812f228a041c944802b02030b0c32483c3035a0404179c0ef1f25087650887850c26023414c84670b7e28443c2808d0f2a184c3a18aab05e6472c0c8828f0532187432f8663094a117424980c909ca24946eb87d30dc208745544aab89520bf23a1ca110f0a184c04687429423184c33289a5157e1f2425285bf0ea21924232833b108a096417685df05f207d45558a5904e609c42498a11103a2b2a55fc9a50a7e04ac312895b094a1d4442282ed05f244ac18d8a58955309045548b912179032611a8125225e0324041819295670f0c85e49a58c4a1ca24cdc9a516ca266c65b4aab825619ea544c94902292a1e54c8aa706aa2a5a3efc7df16b9269e01489a68223137408842db83560b6a534c3e7257d289e1f48bac901f16fc40749d984962762288c2490a21111621a844492bb1e6451348f78b5629a22c0c58112b9112621884488d531ea435447df85ea23da163c7d1058d18d602187de847f14e411f42d78f9a0b5a1acc02506b104460888634939b1e5452c48b5962e1e542df823501921d9c52c42c9916a0b245cb466b8cd619b446349a5934a326a33bc65f176e)) (q (ReplayFast.packedGroup 6 0x12be6648b6d197e262c4528cd0881b418420b87c716da034c452891c81830f340e981dd018224ac002876686cb0d9407186a487b70e9413d8d3087ab2a94372813c8707215c1c143cd8826103452c42d9895e021215bc0d318d60e24645429f881e080c10781a5113d031e02492970bc62d1c46c80c72649076e0a684dc82ef08d42df8089010605dc0ed8970831f08d42df82dd267a267c8e940ab8156322c5e283cd18f502ae3a78db107aa0f6c636405f80be14fc3af84750155031e055805f0a7e1c6423a8190815708d402f853f0746063c05582350b7e0fac7299215018e2322055c2350a7e017c52583a30e52476c0c78215056e0644055879d130e021c14f85ae856f069416c40ab8b7e31a202fc3a300bd02768c180932745017e09281230a7e0694207823500be0184383842f0156027415b87a724821b741a382850c0a1ca42f085db09650ade20781a50e0e10bc02f82350a7e048c0928061013a44ac1f58a690b7e02ac15b8c230bf611bc133840f0b7e222c68685b30b7216ac34f872713ea12ca383c2b7046a103c0d2853f02460494030912d0c4a17ee39491db23aa222a15bc235081e069429f8123024a018402f80a1014a0ac415b82ab2672219435b83ef0e8a3584394870707c611da030c5bf00c224e202fc53f034a07a43f083c10bf60f1441e872900be079c0f481250246069420782350b7e1c7415884471271017e0f483c103ce04940d2840f046a16fc02f82d1088e23241558745a5ae118202fc675014a017a2fdc40f0f46476c6f587450bf50f060d28d4707811f8609281230a7e069420782350f4e44b443288070e3a0c8c14291db26650b6616c83c88cef19dc7fa47ab881210145e3401181a62efc0088bba8e4b089c2b7852b1a7d1c863be8b0a8d4b32e447645198d4a1462267c5cf099d1b9e25283028d1b00343f645cb85de0c6a171c17f18c505be2e582e302dd1a2e36e8b0a8cd7048c64446579b7607940be817318a5147e39b83d71c5513060768437259607da1a4c665016e0d2484d8349016e03347c280a92132171c33283f705861d3c0da83050d0a195c47288df0ffa1f6c00180ef1e0e09f46d9905088634d142594383a5961b140fb869d11f90d264c7866501520fdc1a491df0f9a32f4332898f0692477c21883f7016e0e0c3a0876b019a31342594383931e0d241c191de88631aec35e87cd07ee16fc49880cd22560c0c3b582a902010e3639e9290869315e41c683490a82095c13b86e7029e45c433283f70b7e1e24965869f0b86178c2188c23126a0d140638a2488630fdc3328789071a0d242a09171252e44421c6c0a907ee16fc3e686dd0e4a1af41c1876b11c609dc36e893b225e0cf21c1c7cd0cca0fdc9944349815236ac4c78acd025a35244c78665016e02a4069835910a504b659180d3071a31fa05bc665019a02dc2bf40f5924e4a0a05bd12100960fdc0668579225619ac8978349154a17843d880a90b7e123c234846508a6147c6ec80b7025a1c8407a823707060dfc6cd91df0d8a229c85690ab213e428c787868b21023e1c2e3862b086217bc02b8093006213021c1c27b0c120e0c09e83a4816f44bc2df8235032609ec05b466b8d3e281c5a346178b7e1f3430d8621198502a689080cd07ee15e4897912b0c2e19943728aa506061894286827f05120c741c0883d1f524b2c05445df8f3230da2ebc06d060917266428c6d0786320c50c8c808aff0fdc3cf450d8cca03346ec44cf80aa2012054c0a9058208d46a944838e823d7a20cc4190bc6279223fc5b10b524b2c4e7447d968a11f2010c021074911f60f081ee889330641958c9c81b7033406d4445859e1e0201cc0392776207206dc465096501e69cf88211b95004657a8537045a1f0c375897d12f213f4366813b1782175c72a87ab0a1a23346da8ad926d622e42f785c909da1a3402b803301f6224445880db0fd6200c477807922ce33a42b784451ad21124442888100221f840cc84cf090649ca222c4bd0afe25e4337930d270211ec5d9928f177a11fc23e844481b703ec01985ef0fae226433588c71ad2133c23e80db0971175e5e086eb10c22bd41c58bb1116e381214ac5dd010a176c2e9872901a6174c2ef82990bb6174c2ef829520ea117c62a80710e5200345a842958bba177c2e985d7011a11e492282948baf176c2e985dd001a1ca46e485d7172a43d244bc8970df21bd48264949a2e64d9c98a4707a57a0a542ea861b0e0d24ce49588a690ef0674930441d90ee1072496c6dd25b9248e09c8537045a39ec0b4491180161cc2014c019005204b245acf6716051b963cd86e491570fcc4f6489b8d6638f476546f781da0dc437b48758102472a40ec03904a5205e1888218900b00d452346938492232434947b3824a048c124802d1292331a07fc175024a048c11a82490d260074052858701fd1a4e15f82bd0e3a1a4a3cfc57903e91e16233808480bf017c072476f894202123a1c5790f110a8e3cc8dc0817702ec151473187e20c12387c00d178107663bb876f03b10dce5c183728dfb1e4470946bf8db628ca35acb7502362ca234cc4a70f1119fe1e287a1155e2d4a33bc1bf1f4519c64c0892d0f010876330821c8cc707546ab46618f361e8c3c144e789ce425232fc1091c1d18166b687288bf725d43b5811c872b) (q (ReplayFast.packedGroup 6 0x3f92004c83f2296002215ec4a11fc90ae6040818a853f0a9429a426b855a0aac547425f894e1b9a0f5c89719a640920d4c5bf054a20641e382fd0352096401681c384e2224a071c0931d91033e36786fe816b002c182409b8ed61dcc105407d80fa3b1447c40958f5a23f2048c29f0789015631991cf22a2085a001c28921fa09ec143905d1e5e01542f8809b006602d400183071b7e09aa001c09120f602d41438f2f013600cc08b827b20ba015400680952182277c7d18677000502461438f2f01360a2487e827b20ba003404a90c105360c2432a88371086213c871849121f2070c04884951f4502d604d8117051243f413d905d0be20a1c7978055001a02540778fa3016a277c34c40b5a0ba0c1c1358837108602d483d8a4d05d6129c2a589f3063902d6183800d0d25026e1438f2f1fea026c07781ea81373fd402480b504b6033c07190eb050e0a2413d905d012a026c0f5c0211f45026e79790fd0be2015405892e306061fac04d914b107a0d5c98e40e3a70e1a741d186c48137421487e8f2f00aa4b8c3f5914b0ea60c1c018809b01262ab487140cf9fea0a1c797827b20ba0a2487e910100423e8c07780cf01c64ba487940e380aa1bc497191f10fc5033e04a8743050e3cbc7fa80211f4603bc05a80950606440402490c1070a2a9c3ad80cf01c60e742dd8a951492034c4918aa0819f2a641e883a9152d02d600682871e5e00846ff8fa2812b033c1438f2f016a3e8c077800d0129033e06782871e5d033e067827b20b9033e05a8fa3051243f402a803120f603bc6df8654816b02d40da82f5008a09ec067905d149a391c006907b06122e9205ac28921fa09ec143905d1e5e003412f90f3016a3e8c17a8b4d0cae152c5b191011fea07ac378841b115e0e0c5fa40b580aa0034077803101224b8c17487eb0fde452c3fd8753016a0c1c049896f21c5097e1438f2f04f64174006828921fa1a348808b4d0e363e8c077809105d22d8c12f8015160e20ec3a9830705720af41f78d908d1b00341438f2f04f6417414490fd0d1a3e8c0108ff508361a6683d83090caa20dc4218693909e1254871441ba39a106c3e28a1b060e0e9c8428753106a3652346c00d050e3cbc13d905d051243f40778091012b0ba45384091806203bc058800d20f6024432a8dd10169000e3fc800280a7014c04a87d4853b0b9c315809311a6208414e467f894e3eea33dc68501de24f233cc679038607047ca467999ca4332334c13b16b113d60db85c285cb0b9433484f509d6443a31ac5c311c61a8c3c3451f8b72147a21ac3cd0c69026e21a809a8073173c01c42e3879a0b8a32bc3cd0cad03d612480f48b83159c43b41b78b8206da256c62509590bb611382ec83bb010c06781dd079a1f72339c233120517ee1e5867a888f111c0f9406f846a01ba2f4c71f053116862918ad48b3f1ea44ae45819dda296a2b4c9050531104e209859e805300a469845618d4e0a622aac2491969103e20785548ab71da458a451f8b8223da257c7bd0b0109761c5825c836f16cc0db44ad8746282224ec9b71fdd10e62ba80cd15f910362b78d170a3e2cc445d86490536204c339830088170e8c39443e1809645121d6c62307c109de4fe85c304ee0d42017c02f019e3b421c6c30512ee0c02197c5db00da199a172c6690c6d079e8ed8d610c8d07467fb846703ce0e3201cc09324a2074431582e5007215a493841e783ce128c7ad41e7a01a0cbc34285c701de00c4006893d03cd0e5602b868c871b11a4775432f8942403a0f3c48f1ff906de36f89ea81ff1cd42b0832e8143083c10381ee8137090c9ff402181364af42df83cd14824aec2d481b7149a21a440b81e7050e008407f84c7013606dc52692bb0b522d1408389191b3d00860ee81e503a62d1405083cd0086008408381030cd6246433f40218e3a1a4c016894d22760014205802083cf06dc04d92bb0b5229340f392e1257a0e341ca809b257616a40db8869102e11cc620438d83ba074c05083cd008619ac07f8060836f026c5aa838d013607941d6849d073a4aec2d5866b087239241d0840d03ce29049d392e1257a12b491190fb21861d740db44ad81360e340f292bd274e079c3c489ab178912761c681e5075a12740ee83cd0086354c58c93f101c912761a5840d84f63dfa1d6c09b1b3d0e56021938704822d521c6c09b17a90e0e1cf8a4281c71e541c88f7f02523a241c8895513c1026e17a809b0f2a2e4a04dcb93019a0f3404d817d01c6010c4d740e381360a1c13d828904b60bac17c82f50b7e010c2f483ad123e0c6472380e30d3a16cc1c681e7095a4ba42d083831c990e3637286c307462e4a1b2c1e70f110ca617c82f50d31041633c838c8137031452c82eb0b7e010c194809b041e04145ec8316865316fc52c8b9305d6096c17c82f50086081c0bf8317063624c413f82710f521e8c6b0802d13b2042435586c30183129c372409b8b7e29645c980c10086232417592db060e096c17c82f505860f34058811701ba1c74083810906ca103413f827d04e6064c291853f093a0ca4253849509460e5484d84af214a429c04d906a895f1a14830908886530ca45d3449d8b7e252c24e855a86532adc664832917060ccc5cc440d9726023402185bf1192064c238829686532adc664840d095e0ccc63b8cbf0651) (ReplayFast.packedGroup 6 0xb8631292ce820b00a408283ed19121a7c1a883e90eea1db4170837702c10b861f683e90772294a129c96307010416014869f06a632241f982ef069e052c3be842d22ca4a5c5a68e4b07961d3c082825306da09bc14c808d003e08ec3524253892a128c64482c305220a4c1c2839906e20e5c22f84730b42094c7f789d7171a0ccc74a4253a4520b842de885504a50416014869f06a6125464483f305de0d3c0a5801f252e2d3472587750eda092c2ea82c9137e170c08286a506ce34dc11d436786da08ec422809686cb1dd457b42db804a123457b85a905b50d8e1bb829086bf067c39c82aa803b004c00e801f00c24fc2064c30701a2249a031c2910532018c064432582e6161a126d30504990aae98291e884174c142cb4209a60a4d7a100d305270107c6982881a83c34c1410041a5a60a1f9a0d0d3051235052698288ca81eb1dd43b680ec80a32624028807b070d00a60148324816f18cc03540a9830a060c14c40a7823a1d6a014c0a7069200a42df91bb0152026c28680490bc64b2c0fb83da8137029c1a480a90cca0fdc6a980b704f6026c17f40b7814e02a401483491aa61aec35e866507ee143406380211f520c0c07a871f0dde0b043b58ce0813700a42df80a706921c7c4a886bd0f9a199404d820b0906104c95440a9819a15fa053c665046a02dc1fb8579019a44443d89309060612cc09181250a6a4f62014d121005102060468c40808f119c23482988053029c02382ab046a15e401483f701522c5c1b385350342048c0f84047834a0aac2bc80290b7e07845a1804704120c62023c0290af206940f08789055647ac2bb835f008e02340a4404780520aac2bc81a503c21e248f5835f010208d423e82b5008e46ec3d78a76808f16fc023808d19250d7e0f281d50246049438e835f09664b842338298834b0aac11a85790b7e069461183ef05620d8c0f88d41125507860f0854b06c9020611a81ef1852083c040920e86cb0aac01485bf10ba082618d8271042a03840468cf083c30aac11a8579237618ec8f5884b0bd64ce40f0857703de10bc0c385ed094208221b1c74111e10b663e6862508890aae8dd80290692367a131c00d04c500a616c82ab00521e7a155c2ab05b30fdc19242ab85b21d0a014c5bf0ede188415580290c3628ca014d12100521dbc3a181df02460494331871d014f46ec2d740298ede1d0c0ea81df07de15e4890862106ca16fc8dd83a506c612cc8f5870d08aa029c01f8281005111565a182831485029e05386a705250d8e3b791bb074a0aac89083650a3618548b188a71ed20042155d1bb030a19c41d282ab0c2a150422a869085571dbc2bc8185237619c41d2874303aa077c1f7862106ca16fc25987690026007435382ab1a8a343c1b147698ede1d0c2bc836508e612cc0c291bb0ce20e940ea81df0c4216fc23880a70e1b01241ed40a78f4e30fc06e80a701c919c63b78579030a0d9423284b30f9a354c33846219996177a30dc6170c42186c38681e90ed117ae05285ea8fc7189414c436583ca0d920a4c23523fe21bc0a485ec80ef01dc86147e1801a29c23eec7c71c7e3cc221ac17302fa10d23eac5d50996170a3e2c5db0ee219742ff85c2872b119c22e8f851e0e03bc811909b211e0b762e78394834716fc38e82a70f89063e16e81a3031d0c26108830882e316fc09281710be102062df8087010217c23e2c8c901b91ece01684d313590e1e591838718bd1eb632c8dfb042518de1dc86f684a7173c9378252879b2a9430483cc89d3082c06485c3124e191a172c4e905ca3a7c0e8460188221d7c3008dd7124e0d1c32740559fa23f7c7ee8f4d00aa3f6a274c2e50c6e07442748ffe8f4f29d414c479d82560af231ac56b121d0f361e6863480c30f340304177879a05da1eac3cd07a910661e6841889830f342604519879a14620ecc3cd03b11bde1e686f686df0f341b7478b879a1eca331c3cd0cc51da61e68a3c88c30f342304447879a111a3afc3cd1a9d1d761e68a0c8eb70f343c54555879a15523a2c3cd11810bc61e682f08e3f0f3456b463d879a18f22cfc3cd0b3d1c1e1e68a3e862b0f3418a4187879a061a0bcc3cd02f11bbe1e689e28cb70f3432d46e7879a27a235bc3cd13dd1a9e1e68806800b0f3400245ff879a17fa21bc3cd086d1a961e686ee8d470f3435b46a1879a1a8a34cc3cd0d4117b61e685ec8a0f0f3428344e1879a1382265c3cd099511de1e6847688c70f34231442f879a22721afc3cd085d0b261e6835e827b0f3409e411d879a0472076c3cd01d903761e680dc81bf0b246a180df115a344a34ac56f044e345c8d281cc85b7009496586c505b612322c4c3cd0b12009451d4693968a287a087c10f24551a361d1853f1b350fee01f88d887430fec1d0868c87f728ac1fd805f073610021fdc39b07f51a3657085ae8443088455d4677802a009429a4565802a159232bc3eb054a0bfc32ac27b04b6096414f46338c4a1d522f8c3cd046a276a2b2c0250d2914d62b2894c800f15bc003441b802e0d144f043bb879a0d7c105829687530b448c34383846a02e2173c2e711a50aae0c293868493092401682ab229109ae49a827504d50c261e683bb0d850af67f282bd08ce3fa215ecfe5057a128c7a742bd86123b8415e8feb0b8e00347f28031091e19ec7f3430988d2))))) (q (q (q (ReplayFast.packedGroup 6 0x11c427341d9867a0c4c832414b829607646e28283040a040c10c871709ce1e6c8ce826f272d086613780be83b30de40ec827f0432058c388806d05fe03d4361421982c60a0c102821905de109461d4219850a058c141833c83b30de407685fd048e1f54321863d0296058c03481d9005a03142f941d982c6040c13f828515a1058e13f828302c60a143f1416388ce11c41418147001a196484a410388ce058c0818147098d058e2388625001a0a1413f814705060cf40b1865918a1058e5228a8114fa14dc84a4147869205d40b1828304fe08341028285028e118410a854b063608642a5862503b20e521a4c28505060d220b1c283050a058c1a4c4710321058e142827f05060cf40ba8283040a0a1412380c502c50cf6036839486274674212879b0b9509a64eb8b8d0666376a117c48f08f108ae01d8814833f0ba495e4081978209a41898cba804f22dc6438405140a329c595822b027602045bb8aa3001a2f0401392db19220a6c15280d718ee489c0cd838303c21e3420e410b9eea1e72040c70f004e0202068c0291975020645b8c87165608ac137830701a20d2496d880f19760a6c1528c7707a2230c439886707660ce4989837d0e063102013caa31922035c45b8c87045e4b6c1528c77140a329c14d826f010200a465d83d1004e214c1d880d3033e250c19e8cad22ca042c2ba8c2a81032a8c64880d7116e321c11792db054a31dc5028ca7053609bc40785bf16ee489c0cd83b1010232ba1d8cc87080a2cac429813b01a607844a1886b07610c4e1d1808d0a7e18944d286750e661af4498426999660c4c5bb853f04d10c4e5158d9f07460eda134ca2b15c20e8c55189c9138a0034134926518ed09a664383dd0ade1efc5518d17001a22e445d8bc100d6224447a8c9101ae09a43b086ad0e521c9c9438319050a19d2134c7930e6a12e4656847b0931009e1c28d4b190e2a8c6598231005232ec1ed83b701a60e24633826f140a4b6c912831305360a9419c8269004e31da1dbcd4b190e00a465d805f18ee0f4439b8cb30f962a8c11883b9117623d41db87610d5a14fc4d243b7876e32ca1edc3851a9629621dcccb30f7a16441dbc56b19390e9e5d28a7106562f02131cc2923fd076603685bf09420a5431d8e9d074e11e432686e703b2028c2d68d9e83b301b414a85bf074e128423c861d11c6197425484a503b21ddc4468411076e09fc96b885d114e0fa413143b784820edc9468a76876f0a3c13089fe874f01b42a5806d08be11742df84a1052a0e9c14c89b503b2028c7188096874f0bc43b884cb0f890b2616485ff08f100ce01b80331da90e862e9862687371aa487043838336078443583b682e305c41c141f7806e07040fb437787363d347ec837708ce123c7ed8fe3001a3f8423485c71dbe00c433d439b89463f621bbc4a11fb10dc609581d086db046c1b6856d208a2f4a1b7c11b06db15b43ee43678a62226a1b2c70b01ea1aec35e892686c72a5c5308aa116622a9a129d19d084e081c129435180521b0a1a2c13b1d1d0c7e0a08c82862f1dac3b980ec85c7023431284ad05310b760838dec85b701248fe8029025d04c62ab813107c6252a166c88f017d094e174831682f303340bc424b91661a74742423b901e2a3a10dc30506020fac0f48e56806b00d466041f78a8e1fdc9e041f1920207c20eec0d3173e285c26a8b3113cd0626138858682f305d40bf85070b7e0b8c0ee80651255041681a8f2921e6311416e90d481cb1af435d8927144101ae52c82a51b3d01560bc854b0d3e01ac36285e3259e062407287750eda03d402a847905320dc431b86f7107a0fa41d282cd24fa0c6a02ac0f50d3e01ac36285e3259e023402a837106c501563bd810500520fec34f806b04961df43ba847f02f24ea41a89173129200341d383b907d200944309115074a0152035c18902f203943ba876d005207dc23580f50dde20f436d800d012e44540358fee83ef05e42a541898ef607da0bcc77b03ee0fb43be842d0ef605e42f1810508620c020bcc69f07da0d4c012877d085a0d3c3bd86c506ca12cc3bd810481cb1dec34f80e507da0c7c1a940e58d3e1dec16d80171bfa0054009877d020a07dc2598029068a05e42f18d79031208ec23891e50d3e392c3ba876d0496167c07a863d0c02032414b80e506dd06261d086c482f31dec16d80171aee04140fb83450d3e392c3ba876d06ce051c0bc82072406086c12981850312013a10dc377043505e60c38179009d0d9e3bd810505b607dc014812b08e6013a1a2c77b0d3e0d4418fc01705b50156246805485b707dc082869f0efa12cc1b685a905b60d444a4802509190b6e0fb81050efa12cc16d83ed07720fa41a2836701ea0ddc18f85ae86cf1df408281f709660d9c16dc77d0eea1a7c1a9842d05b50db63be810503ee12cc34f87750eda092c1b683511292009460084c086db07dc082877d09661a7c362869f1c961df43ba876d08d614e426e813105b647941b3c3ed0a9507de23287750d3e07dc1a7876d0bc20d9c23586c486cf119c34f81f7069e17843ba80290496249c2c486c5185a0e6c11d41f7877217843b6824b06ce03d40fb848f0c8d0d9e34f8367003e00941f485e10052092c3d4892701ca1d1436284670d1a08ea1b3c3ed0a961a7c1a883b90bc2092c07a848f137d) (ReplayFast.packedGroup 6 0x2fc03680dd0b72268c238845d22e204144848a630e5903761828301077e2614208838d0fa502d6024815903ba06b4025804303be07740d6804b0092010c17b803f036e0a4c05a82dd02b2002c1668d5b001a006400b80150026055c1ce812502e605f40c282131abe0a94154827306220ff406e81b3047e11e4127877d01ea144c6228a9b1aba1844794423f852609cc726421382b2084c11f424fa49e13d211fca9b01a614c4550421383ba0e7483281dd02b206dc01f80490526010c02581ad05ee02d41ce82cb024a05cc0be831101ba0f2c1c28117032e084c11f8333171233d42b6841e847f34e45d08cf90ada359a109c5310c0d06de0ac81dd070a06b4024803f0096010c00c860b0506002c0db880f04260e7409281850c46117408284e5085208fc127825d0a4e34e41998cf484bb34541998cde849f339c1998d26847f19cc11f8ad90a62341c1998cda847f08fc2928832847f33ac1998d2c8427010c02581dd035a01240ac81df874a084c09541b783ba010c0d68049009602d417b800b02b2086c0db8645096611744e3812b009606b40058049007e010c1ce82cb020906de0d6804b03ba002c02180490436182c0ac8385002a26141c685b7157a4e843398367272d056631281dd035a0124025804305ee00fc02481dd035a012c0218015002617a40ac856108f2196c1df80b482b307741d1812b002e06b4152834d007e01241498311055207740ac83a3035a01240258043002a004c00580b5249e07a418a8931096606dc24641598052006400981b5035a0a9401f804905260c4413985e903ba0e7c1d18385001a012c02186ad02b21bbc184872f1296069c05a85c50796077c0f4831508f2037428a823f188a41946ae8d931f3908fe11f860720ca14cc1278b3b26022cfa127c3331ace15ac5b0423fa0ca2a842998a5d149e15ac6b341dd835a00fc0248299008601b419e824f009607745998cc9174e352411f829883bb06b401f80490532188c009828f0bfa09e4021806d06020c44498888f0bae093c14084e10fa6108c6a58013007e012414c828f0bfa09e40d6804300da0c04152829b067a093c130804b08ba11c40ee91a104b90a0601f80490532093c0d6806d0086004c14785fd04f20c0431182a90096006422e84710a32097612a8104849f00fc02487e282031af408042139222352a0d6cd9f042606b41ce80491089084e0d68a2b251a1f3c361800d1bea00fc1ce80432346084c79e8dff1f5d06b611e803f009206b4147826f1ed506b601f8049047a0a64312803f009208f40d6423f88e2117408241ad835a0a3a11ec0111ed508665e6805283e343cc7fa84f3220107662d385b30db21812094d11506e100466cf8011073e0e741c8800d17722f145df800d1762034c070c58315e9029600681d914e502160068e01160900460088d9e809f003451b402f893e11e2008c39f07220e740d687cf0722152c0178011073a0e7c0148385001a228418c831d014a013c144828d01c2119c04240e1879602c44c0865908410216006845d08e21964082404f944e0afc2d487cf001a00a43f0804f010a26045aa8659222a04ac070807108e62ff411f40e18a960a4c2619149002e1a62042ca4d14460a4a027c00d25c20a4c0388b5080231f3c2a58403010a17743e785bf0a9609cc47180ed17360e741cf800d0dbe0042017c7cf0a96132c017877b0bb610ac450820704e6006a017c54b073a0e7c3e7839100520e14027842b1142081c141828104f60c6c0178c3119124ab47a192cb057d00be2a587cf0996003401487e1165a04a401780ef222a04ac0704129801a00a43f08129222a3d4407780e1847e3b9c3428ee8805f10540148307001a44540958f571eb23d240178685066d013e3be854b07d21f3c265839f009e2cb49658692809f00a42a587cf09961db43be83cb001a2d8c1ce82ed073e36141c883850b7e0c6c18c820f04c2013c3b284e9087e15f432c9115096602c4572836d17a20974604404f8a960c6413d839d05021f3c265839f1b0a0e4424a854b01ea0c6413986e906360384014877d0eda16fc09586c5259610fc246804f0f6507665e3833317a5074600685b4832b1ee447f876082c74d245af415b8bc21e3a084c1090d3a0b6a0acc185025600a46d641558bc64c920a9ca61154e2a5c91187a482a3020c0448916829718943454147a22a04ac1bb410d83fa056450741038d86488c0e840698a7228d423c40678ea2027c281405380a64614787405380a642ac233909480a7014c229909480a7014c856860b00e2427c23c805b22d9014e3249095094242b201dc03b041a0814383828504fe051c0b181030506085402980cd0679014e1bb805304d100ee0a381630c4a0a0c0818377040a09bc01d859d14b2034c08d84250ca6352c5bd83cb1aaa2dd2029c313067900ee13f8147050a01a40b182c30506040c1bb8205041a17f423b835702a60dd40698a590b3a1094453805300760bbc19e405388e2019a01dc03b049e209c41781951012014c78b862f1e01014e01d823d0266182c0ad805308e24202029c19501f218bc19f83410242393c83787010b46066c02981f080d3119c0b182830206091c034827f050a0cf40628ad102a101a60b182830206051c0348215040a08340a5827f050a1c1c0aa810d03b2)) (q (ReplayFast.packedGroup 6 0x174c142846f1d3a247c25285e71a55059614882611ed63d8c0b2408b832a46740e7806d15261e5c21285bf011600141ff80b503ae0f2414a8e9c83af1b24046919281170654212919d0fa2073c0368a930f3236ec007812b03d229a4724806d011601c40068493052a3a742c08b50832b01b40078207039e075c0ca85db15be0bc418687d1185a36bc03141d780da08e411b81cf134a0752007c1cf00da128400784a50952124c0eb83a1032208e433a91cb23264aec186846083af01b456f8a9301462b7c1d0911903f20754910879903ae4aec14c845d0b4200344cc90ee83af2b7c0ea823703de083c1868f6a83ab0034094cdf50251073e03684a10052129457f87cf251a04ac4e0400f8ea2003c4d287e308821662007c7d1229a0e8400786a10db618944da400f80760654007403b8fa200ea007c7d1001d068e4448484832b01b43128adf0f0a2bfc6cf401d844628e48d2801c80b3001402c4193800a1f220c7c6d70d55062691d91a5247d061633787c72619060e46c8005168d05e6002818e82e7066c39b82aa82a31a143874125a5b60a9c11d412388d24402056c5cf1c2d02ae35987350d9e0652054c44103a611b2047cac514ca158c561406f800a04ba032c38b0441018634480ef1f72073a02fc56d0ae232da01dc93f0e5500be2e0879103b900762b7854501660732004c62d14aa002446e4019873a352a002c05f093e00641d180290d8600bc091812502e6017c0eb8e0f003a0e740c08397030a00ec11a85bf02ae11e4002855512560f04006808f015637d47cc807d1e4900be0918125003205cc02f81d71c1e00740c08185007608d425583030aaa00ba02fc019073a01842d7805f00c3006400e8181030a08d430980cd223e0c0c0f9806f034e114c218405f803205cc0918125046a16fc38e8325015a0ea200ec019074600a436181e9024604940a8871d073a06142fc40198076048c09282350032352c00e871d0f2a46740f481e503aa0f9c3cd86a306360a648f58957255612ca00ec01d007641d200ec05f0032352c01d8123024a08d401092bb25c2169c2d4806503aa0f9c00e80610576023433a91a1225202ba032d3710031017e00c879500be048c00c8d4b07ce00ec05492bb0b56204202fc019046a352c0ea81830076062495d85a702f1006600c803b00be14fc20581250246358429a92bd20e9017e11a803b0032064c0ec805f08164a5c92080651561064e29f8018831300ec054417988ee0a5a0bacc8707a231da032c47710ea09e200cc0290312068c0bc801902ea084c0698193157a148c130806518fe2a641e18c17244615ac76580d51a7e0e3c45c83cb0e5e1e4c39a87371092320c636830f034e4a7a032c523046601947058187a44615ac5798791071d019611985230712061c1078065064607f454d92230ad624bc69f838f152e0f2c96441fd83fa0c9c60c41fd8466488c2b584171a7d061e0ba8523024a08d42df81870be20b440d3827518b2266c1aa41938052062410e80198312023401d8125046a16fc0c984790032123c24f8937225e255c14c4179811a08d40fe8179234209540294179843607f40d18189011a00a4361803b02f208fc1228c9a847f068c0bc8523043607f40c4808d00521b0c01d824718fe08fc3ac87571c81091e0bc803b048b488c11fd0a11e2e42cc02d8f8e843700a465b821b011a00a411a823f0a4614c48d089a0847f00a40fe818900a608760ba82132741086e0fe8189011a00a411a8ae319fa347c69e91dd1a5e1494029817504260c9c62b41fd834600a411f826f2742068c11f808d225a00a4361824503fa09bc10d88410a4609bc08b93970ad613ec45188bd0b15086e1198523022e086c10e8a9a843705e4324832d064e306410d8ba4848b08fc0d1826f157908fe0468029022e08d455b8ba71992477411881fd04aa0adc10ed2230ad6133210dc2350436075c0f486a70f160c0a10dd22318090626046823523ba06220d1c08d00760a5a0c4c08d0076491414b40ad8b7e062201dc08d08e23acc3128123024a08d42df80290d8600ec1ce8795233a352c8d191cb00c207a41f3879b14820d342308d63056a02b41d6861f054500ee52c845d024a119c31280290d8602342388eb3024608d42df821b0426472c03091dd00320874546803b174e08fc0f481a3001a26f211fc24109b6122430f421d948209fc2b2421b8246049438e82350b7e0a2419281730506054421a82d10bae461a109c5bf0ece161a0d1c565034609fc17e41fd8f9627e2016c02d04e22532080c7cd0201077e3a489a882970e640a541dd8a520d120a2c1450571070e00981c283a71b7c28f405580aa28520e4c025083506de1238276836716fc10e406fa25e01ba0d8c245083101e61698078835b06c41ec41698d0609320acc7cd088905460be866281bb2d3c1998b3681872f747f940b582a2472a01fc7cb243a046c2b68227178603bc45e88bb101a204c0b481fd0391006606680c3139608d40e9866b00c1005e17d8c868017005c05a8399002e02d41cb812b01ba06b400b804b0092010c05a803f0a3a0064137880f0c3a188c2e1800b002a004c22e847117d624cc08240dd835a012c0218049002e002c10d80b5072e04aa00bc0b5035a012401f804b0086006400b8015051e0a6413786250c46) (q (ReplayFast.packedGroup 6 0x16fc09240558b7e01520d7c5bf035d00ee2df803a816b16fc05a413b8b7e04ea125c5bf17d900b62df802c848f16fc1cd42458b7e0d92072c5bf01c908fe2df83cc847b16fc1d640958b7e025211dc5bf122d04062df8100842716fc1be41c58b7e193a0d8c5bf1249067e2df82c6832716fc35b41918b7e25a20bfc5bf129505f62df861882f716fc4a341638b7e24fa0adc5bf126d050e2df88e2820f16fc46741038b7e2322073c5bf0b85037607381030f0d00ce29783350666327424d80dd0a4e034a012cf19004a12847914025820e0094342800d0b8e3c640a18ed5093e123c78f8f1b0c56460c46e88e510fa1ff410b8f1d032a0af476d80332781050e2518f18820f119c78c40a9870e31fa037c37319b900c66bf8e5c804b42fc08380b100de422c3b790cf08d23c8424f90cd006207d40e2802521a21e243ab80ef14d90096037908b0ede041c24f90cd091e431c01882bd02c643242f081c5016207d42348f210b7e056c343871b0e2a0f5486587870b62057c27889dd1a3a2bac01281430151058e05884eb01f60b0c97081628063123c863849f219a041c2348f21006201bc845876f219e00340778265032640ba083c17b1f2901be85f846508d23c84037838503220af40ae90cb09460af424f90cd0cf207d43f8406f80de05f408390cf1e4200847ca8031001a03bc0bf90cd0326431c24790be832700847ca862b1b0e084c3ff90c911ce042448590d082ff127c85f417d80de40520bdc4a3217d041e25090be80df11a485f40498092041c0378ec682632be45f3933f178d04be96581b0808f011c09540d98e6e0362048c66d108d01f6002826280b7001473b404b801a44541858d9e808f012c0c98235047604bc46c85e102fe05f422984670942128c24791db03b2011c02d8091033e269a02dd2bd02fa05fc0ec8d61093e178410185bf032a04c411a916100962364920817b0472081c0ab81bb04f20c6c49882e90d76037c015807d1e3e4314866805b1f2508ee0c9817f02fa119c3944193874614fc0c984690321064e11d804b0326118a11dc53f08d219d2056c5d10159068e0d185a4824b096412d826f024908ae4bd90f08443320c2a68c6c843b0a94415421b87fa00ac15e421982560ddc35a8c9a842718ac4758d8681272ca44868b1e80fb3ecc79f910b012601f2104c6db049501f6006807c83fb0f7c20041f998ee2ddc65d8695196507de933930b24a507ce015829f14b106be2bd8491035d07be63b854f1959076e006911483ab002c9c3418d8dfa036209ec2a5146101fe3ca85bb186a3dfc09e87950256063445b807f084e109497787990f2e080c102837f03aa076c17284970af5075622b84590ad106363ca807f25c217940268427084a1e64102818d093e0b9209ec79500a601fc2dd813d0902034c50b89e7093e21c209ec7950b760034677407f8ab201fa093cd4b26e204aa03fc5bb0bce244c10c813d1a964dc42408427084a049c2a8857b0f321e6c102820704b609640c68503126201fc29a418d8b7e0dfc688826b22c904f69b885bb25de3dfc0ea41278bce129c2eb4105875e0c62047c73f25e1015635d80c90279010e23384710e320154146899700861df43d482890ede117425381050bae00343d640558e321b0c021871903dd010e2ea871905060a2402a85bf02ae1dbc238812712ce060400291610d8a0e7434d846708ba0634006810521de010c4d6808f1aba43cc79484cf20b1023e64e8cdd0666023a0c6c5bf25961d7412a412788ce1c642ea932505060a2402a847108ba11d40939373031a050c6e286c3073a367c0f980c50aca12c2093c0550472081410f847508ba1c642ea932505060a241c284710d5a1b143da869d024e367c2b281f3a3a649f456885bf0876232408a4055847a1754238871903e6015414485d70506187422e81f70ede221c17f820903f207f2104c719259507f62df85c305821a7c7a186c283f311c414480550bae129c2ea871903e60a0c30e845d03ee16fc3b78d830b861a6c8de86c283ef1dbc44385bf070a1ab457483a518aa032c46781271b06170c34f82c480ab1c6436187190eea01542a5875a80ab0a2438c805507e61b0a02ac7190baa01541d2828303ee031406585bf1a8a1e643d087a9014d07de38c8283051a0e942ea805503e6470c095876f24661c642ea86c308ce12c4568880f0aca0ef46a241f38e320d42093cabd0b6e233409341ef8ee61d6a0e3c22b1f81059e2338f0681f703ec0fb413b84ce476a05cc30b16de28ac1858b2301722a6c0eb8c9b193a059c64b852d227a22f442d839f038e3d1409d807102ba0dac13081ba827728ac1858b2301722a6c0eb8c9b193a059c64b852d227a071c7a28409027607bc10441c7916e0cac60c4167993a2c8c1958c190b7622dc3348c970a5a44f445e88bb101a204c0b383cb001a03bc07881c7033631bc64f83e917ed07be06b8c8c828b45840a241e98d9e0e2c37f41e5801a41ca0eec12b1bb60dda0ebc625073e28ba0e7cb7516de157c5b941958c2a00141f0410387a61d0407340fd8e9e040a05cc2ed145203f2043c005046a05144b68087017105c63e686171979059609589d706ed02260028a008107020c04481708117159c655400f8ede073c0368195233a2a4c3e88adf0116025c00792c702ca) (ReplayFast.packedGroup 6 0x10c00786bb0d7a181455286dd10c6476c01487cd016e2d3401e8063052230c4046802d263e04ac1f680c2816f00a4046812b0086003c35d86bd03b21f3423484b3242202dc190830104fa247c52c40b7801a003c0258bc1016e2ff2021c0df0efa00a4021853f006a04ac15e89d71bb60cc419091148087037c3be802901da010c23a8d61098a0af4046839f04d1010e3b587790efa1f3402182d7093e0b22021c6bb01da1df431f810f0086129c05e404380861ea406f877d00521a3409581db0579043e1708d6081db1dac3e680ed0dde047436d810f093e26d2087c0290106037c3b587cd01da1b6c3be8469011a04ac15e877d0ae62ad44b090ba821b0cac530410b8642296206fc6bd0d76037c0648a590642152a06fc77d0ed61bbc06f87cd084d03fe5b48b7116e62dd466c858c81bf1dac3e680ed0efa03fc35e816308d61aec08782b301be16ba07fc76b0dde10dc3e680ed0db600a4382846b0aba020c483852500a6105c2b9855281bf11ac076840f055a058a041c0b920c901a6034808281bb181c55040d987ae036205ec76f060502ae007873081531dbc88f40a58a76093a051c04302cd007e00f81c280071dbc0014097801e2132042c1231e8d00fe299803e80ef055c085406d87ae02f2034c18102ed01563b78656809f013c1ce8d9e809f0b8c027801b1b3d013e0068d9f14e22f140699371177e0f2c118804f07ce2ecc39b8a8b1771013e069800d1ed6367c45b8bb10d9e2f045388bbf04624dc41e58bc516c60b7c68b88bb11ea013c2918df50df61a1421e404f9ed6152c04680970cea002c002831b08020ffc158824a805f01dc85e401b8f9e4802007c00f0a4601b4006854b1782015400d80a9009e00a45b182ed177e44f42b6802f1176204c0518085222a01a2051c523001a2f0489e88bb102600bc0148b630ada152c08d80691b3d01862b6810d00c101a63b792ef08e601a2017c00d177a148c0068bc1227a22ec40988b9116222f4454802916c615b4199876f033a028c97785af010a00bc6248bdf01de14e45028130814700345e087c716c60f2c88a84e2809f01b40068bc101520cac00d8055001e148c3b7864901ba0e8406f8999009e150456f80a3079602945d58ba9175e08c407f40a580da2a4c89a8511001a1dbc3248a05123e09840528c0b18122ffc45a80ab17a102960068231014a04445768bcf01fe2f5a088cc0301fe3042052cb0901fe2c02027c06d0ede0e840068bc10666148c29c81bb02220c34137820726ae013c05d81d117be2f6c0528be10f5619bc36a84ae822301b40068bc106561dbc32485af17562ea45d7875104620f2c07f40df80da44d4549876f01ba0e840738639001e05fc06f8539094a379206fc06d226a2a4c3b780dd0742039c691800d00362b7c09440dd88e6003a054c06d0fc101a639f876f07420f2c3bb877f03960eec0cb81b10aae18e427080e680370154036800d1782003c291876f0c9214fc29d808d0742006c5408a7d14f21f0436680690cce2a0c35980a91a46142c53d40a9801a19245b18d9f0e4a0f2c3ca4069a072367a00dc06d1b3e01b4006800f0a7e01543ca928d0f9e37d40368a93226a0f2c0068bc10a46192400d844f0c6a2eaa00dc76f011a0e8400d886f1c6a211202ac06d16a9003e036800f1b3d007665d89c513922ddc00e8c7680a30144312805480a301b4312892d0cee1f241bb81bb053209cc138825b04b2037403480a908ca2ff48ed80df0b7200ec02840df88ca09cc312806d01ce08fc117864681bb116c22882a103a61812054c1bb04e624b4312829904b209c42fb825b00da1f241bb806908f2037464f82a5103e02a494481110d8e1ebc073849103bd0376139892d0532096413885f704b619dc1bb80c30b72064c06f843701ba067c8b280a902be335206fc69b059d037636b85b90a460a6412d8377086e03b40cf818f0f6e02a405d8989043612f426b8593019a123445e84b31146157427c40c384e60d3c0738931047e083c10a811509b21d1c494405580da11a40af8ff2806b1c24389853f025600d402a827504be08441f1857b043619f48bd4055806a1c2422d84710a7e14e406186bd00a9030e09584a5092215ec25380c30bc609a410d81fd2621030e363869d035a09a410d40358a7e04ac384871308b611c401a8a5900aa08443638b4b07c6132c34d832f04ce03746eb826902c209c412c821b0476071202ac6bb00aa03241398608806b14fc095871308ca11cc22d84710a721bac2d585db0bc61af401a80dd04ea030c15e8401058609ac29f812b0d7a1c4c2ed85e301ba09d410d85a90e12037c3a5875f04cd030e10d83cb004625cc06f84d91ff240242f780c284eb275c5c6832714bd037629f847308b611c429c86eb04d2086c13a840101ba0af213ac2c3054a18a406f826b9ff23b9480487d91f89099e38d833a84bf1c2435e86bb0e3611c4390831701920cec6eb825f0b5d099638580430ede1ccc12286bd01920c0c3778317054e0aa439f92b4818748a495c80c282bf1a147fa40578946003428790f908e211742e790ef21ae015c402815702be04ac7f840d182ea034483042639dfe2caa12ec565123e074c12c86e084ab0454505424f84720e7404691a0847f0c4449841c78dca08fa01ac035038d09364978a96824b)))) (q (q (ReplayFast.packedGroup 6 0x90c34b882280af3c1c24f8195091e3c4478682171e1500e6783803900ab128c76940399e0e01447858039009901462478f06809b127c788404b9e223c1c769810906ee070401b85c7001a1a1404e8047891e3c2a021c0130e5100f6642803d18fe2a640238b6d0446321c63e866f01ae1f1c298856d185e14cc29280d308862c7c2c78c80807b31fc54c804716da32142b6803d08d2127c251846505e500f60238b6d0096322c0218c7d1532321c0238b6d18fe32142b6804d0f8e035c3588d9f007a1a140388c4508e23e82026c04b1916011c5b6800f1b3e010c01e8fad08ca3e8a025cc7d1532321c0238b6d18fe32142b681f708f6088c3e38591117219bc06b8c2f009a32044a98c8300a20164025405198fe011c5b68c8112a6320c2b68a99190e31f411187c70b2222e443381f708f60ce426e8d25251e31b2025c04716da31fc642856d1532321c11187c70b2222f4454804d1902263462d89531906012c0068bb5117623d492080d301b231b409e8a58809b012c6428a99190e31f40238b6d18fe15b411187c70b2222f4451866f01ae30bc221858f2036488c25e84f680971d3c63e8a99190e011c5b68c7f190a15b40fb847b163e2e34095821b01fa012c25e928f190615ec4a98b8f0a723202025c047171a31fc09580fd190e1894007804b190214e45fe404b9532321c0238b6d18fe32142b682230f8e16440068bb5117a22a402b404798fe01446408a99008e2c7c6438c7d190a1f1c29984b5030a22e423d88911692110c0258577191600345da804d01a6160c62d869114b213442698c3306a617d2026cc851532011c58f8229190e31f43378533030a11ec0258577191615ac0068bb5034e150c3e384b5117222445a48443117623d446280511902035c4d889b30c4a14e4563874d029a22cc62d8205042a06441058099009a31b439b82010da21b4c02a83cb03c6111c0ca847880ab1f1c3b191570c96068a026c3eb262d012e0238b1f190a31f454c8c870f8e12d445c88911692110c45880511902320c2af804b0c4a14e436d8209029a22cc39184bd001a08845da83eb1289012e6428c7d008e2c7c54c8c870f8e12d445c88911692110c0288c8101a601342bc8c8b001a160c5da8c5b00961a4452c805522ca17d2026c351009a034c6428c7d008e2c7c2998a99190e061423d800f001a21c406d8bb480a301446418047163e14a454c8c8718fa19bc64287c7030a12d423d88bd117215dc454889119162d240068bb500ae016625e8505251e08046364057990a2c7c08f898d01a6316c3128a59073209bc092829080a3011c58f852909fa2a646438543097e01440698c850b921f1c25a88bd1152263462d800d176a0cac10e8c1680a312fc0238b1f023e3212025ca0514b100f66438c7d0cde2a6406b80cd16da02c464287c7092a128c25380c501960f0c007803d0d6230bc02b84430a1243dc31284710c46034c87790370a560bac1238c80807b00f46424047808e012c64283c302f201442ae857919161ef45bc88bb11ea018c02c8c7e80c715741e587610e6a15d4641405980a215e464580050f92488a028c00500b202840348088809732141e185230a7e14ec0698c8118fe1f0c3668593117a240402583851c2601360148c8a8097321429f80d30f86148c1e18593117a22a40238c7f0a763204291808d000a08d45f9807d18b615d418f4047819a013a021c043153202cc5da80b1190e296407480ef18fa012c63f8c6d0336101c3378a9901662ed40588c850786003c2b6925303ee22e423d804701a614c40d28133009a1d940478573035612cc509846508ce1942026cc85153215b492988b9116231b43e38c830b9208846e784bd0d961482025c3ed0e8206a2023c00f002a004c3e6802d0c4a0fb44c086bf0b91010e54c8c87088632143e383c318fa035c3378c2f007b15b463f4035823648e2016c02d017200541f983f50a7e14e4291800f0796004c3e6814b0c4a0e7c0ac855d233a087c018858d117a22ec4068813001a012c57a8a710dc601845b14031801a2efa016c523005200b400780150796004c3e6855d0f020b6439f838500de073c301890d011500b6009814b005200541e5853f0a72148c0188625025629646cf80dd04d21f1c016838512b60142016c0931c82089200ac029002600543b789f702f60e7c1cc85df0c2e28cc29187890aba1d043e6895f07460e1405d906501ba09a42a980ff121a1f2c0c48705122a2c7200ac013001e05c2009c625005a004c14c839f0d7a00540a1802d00260a4c1398a58802b010c00787cd0f0e004c0168299048a2962009c029002a011c35e8013229200d41f6876d001e0c8435d87cd14b203941228101019214d44078755018500d600a800f0d7a010c35d87cd154a00d4232872a806b09ec22981c6802b1af400991490642010c3e68015006a003c372878723b609ec52c82650fea0c6201ac6bd0052004c8a483210069005635e801322920c8401686bb002a03d40648a58802b1b6c384870b1369004e0168013009a005436c86db0e12393200ac01501ea09642a54015809a005402280430f9a003c2ad8786805b11cc016803d08ea358201ec02d0d761af4064839f14b100b6234803d005a1bbc01484c50086020c0bd8d1d136e12745bf90ee807b1f340be80a6805b) (ReplayFast.packedGroup 6 0xe146bf802714b100ce0ab8415154600cc1c28d7f004e4eb2019c001193a00cc069800d17822a8c01f8b770086026c2b58cba808700cc0698157082a00345e08001001e29645e48d7f0062359a019c415001a2f04000800f01ee00c61e580d1004b01ac011401b80262602000c03101ba006c0008c8e80372a84111822916ea006459440019542035c659866f00020e140128c751a962dd42408cb71a0a1eec00d8c65116e287200dc7370336101c00d836106ba07841da401b8e6e101c0d0803310da0d6c6924001991e000406e839d16520e44632813908120e7c06986cf19661f045508229001a2efc33780d7008631d400d8b7508720d7c655404381ba00345df8025993e287200dcaa101ae000406e839d16520e44632813908120e7c06982290336069440586c11935000606e801b1456000200dc0dd001a2efc6a58218800303740068bbf1a962dd465980d30f822a841118001004a326c006801b26e22efc65b805f07ca488c63a80ef00d900ce1118172805704ac37580fd13ae1ad40158685006500ae2b5800f24461d3c042802b01de19fa019c12b0dd603f435a856b1452275c911892106561b3c52f88b70065010658e811b16d500ce7a28b1a8047008c181402b8d86488c88b4009801211cc01581eb128100ae239800f006600ac234822b0d0a07c2015c033001a11cc39480d308e6003c056800104a220a43ed8469045636dc37c86f3005500ce00780ad001a000412888290fb620b447480330082010c23490fe808711cc0078001015a0034128882d11d220a43ed80330dea11a4878404188e62502019c0330de644c46b2403388e6003c03880850d0a36dc2ca86f90057441422c90f480130a1c004800180e2000200fc30714b1002602180330dd600ac00180090bc60a1c020827d011a007c02391de803f0dec109801f041a08542d885b9055e0124057404380661bac0aa8008806700cc069847300120a1c14580431385012624580e680772c340824033805609f40468287006600ec2a4804780ce140c1748104807716dc09291de806709f4143894308e60024143828b00863584015827d011a178c356800f00660f2c174831914b2352c01d935703ae0f940f3821f008e121c01c8a1d13061eec8db88bb11ea1d8439b873518e5011e5518be5003900ce04685bb1afe264c017c333007900ae6d7800988e60024143828b0e5211a4007808d001a2f0432c835880130234015802f08e609f4143825b134a2964092825d114e0022015c00308e6003c0178303051600cc23483f1011a09f41438105134a00ac2a482570bb2229c64e8c1917fa0cac4eb402b80562874281816500a60cac4b2402f811a011c174847304fa0a1c04f89a51a9601fc212842718323274102879906564b440174047806611a4239808d050e269452c81250012477c5e68c9d15360ccc59a4033811a00cc13e800308d20104239800f06060a1c699825b03aa04ac1208c1f1a964e5a019c27d0092010423982e9050e07546a9825b134a049c00f800917f6203c04a8032803b00746594045804232ea017cebf02c900ae74081dc8047000c17f402186662a9a00fc10706f5000e06680030bc60bac02282f50042031401182bd008e0054362869d0d3e007c13d8517005d007e9778a5904d2007c081802a808f000c4e182f50042008c15e80c505d601148fe86c30d3a16ec52c8269003e040c1d1802b811a483c12a402380060bd401186c30fbe16ec015402385ea000c00a8023005f02fc52c87cf025d008e17c82f5000600542f186c50d3e1a7417580450042145c13d827d01820c6c437804a80070bac02282f500420334017825b0652000c2dd826914b20af410d801f03e6195411d827f059e0f1a001c32900420be417a82eb019a00bc01180450006007c023804b04d21e8c10d823b2645000e52c8003084e109403f879704060f1c2a080210946129c22d82d507f2140a001c02101620a2425184a70f5e190408980030d0a07e2025c047063209a413d826f23be0dda011c023002a008c3308d2b008e0c64134812d04f60dda011cc9d0046011c68c8c18804709a401182bc808f0d2c13d84de805f0bd43ca84a3094e419417c82f5004200bc17a878905d6008488885fa80733094553832b197500261d291df00a500060128475007200940049099001e426c3429023001a06f484c845f08e6423c02985ef1b6e05bc46888db11ae23541bb87d7106223a48be92510dda3e14000844b09fa13fc849865f27e6425c84e84ef0eae368c1364009804a00e422f908f04fa414402e8475213211cc007909b0b8e17bc029800d02a21a146de800911a2235483487d7229645f417488e117de12ec8c19093060e0d5c8489173155900e623480259e0e2e2c7838055008e0ddc78380391dde014478580251e1a013427592f901f5009678380391dde02c40128f1701463c4c24f804a804b0144785804706ee00dc01c8eef0c923c1c2e6829d004a127c7888b87038201e44ab8ef8808f3c1c02380391dde015c0248f0080af3c1c02b8f170d1e01642338f1280b33c1c01c8eef093e3c44232805300ae3c5c2778649170e18ac0108ed30de209b42cd88f31df245f44ab82e70049015e315843300723bbc0108ed31e0e028c22980c702123c4c78480571e023c342e385ef0fca)) (q (ReplayFast.packedGroup 6 0xccc6cf801d0089005e009800301a6005c515800d0006034c0da839f028d005e00180d3073e06d400180d3002e28ac0958c9f06421f440098001044e00142b691b7117623d440988b910ce1d448ce83770796081c020802b0e6e31e420691d90536094c356831b04fe256a00bc00301a600345d28321002d004e1c281b5001a003c0138013003600940168a7100620ff41b1829b004500c600180d315c22a540068a71054a00c442b853d22e604ec05a83c880632a9c0008227000a15b48db88b9116222f44548a9d0a4a34244c68a9f097a06b2016c03d06660012012c03d000a0ccc0da812b070a275c4c980330435006e1c280130006034c0008227000a15b48db88bb102606d400d8c9f14561d441e5802b004a2a5c4eb8a02805731ec01a8b2e804b22dc00180d3070a006c3a883cb1456327c0eb8001044e00142b691b71176204c45c8891117a22a43e3807b00c22c6c58e8b21164a10240cd8737030a2d2425b898c8037000c0698a2b070a006c1e5800d14e2000411380050ada46dc45d881315ea14cc030401b80061d4406940138006034c0008227000a15b48db88b91162003400780150f9a00b4009801b12fe009419083e9177a2eec47d8bb2804b000411380050ada46dc45c88b1001e00f41998d9f004a2a7c54e88fb152d009e00180d3001a2e940858017984a001400082270ada46dc542800301a622ec409800d174a0ccc01e81b50b7628ac1f28a5f14063052008c2a50045000e00b8011070a000c00085310dd606d40028027152a00ac01e8a59159e105c13792db244a0a6c035833921b22a5a015c0010a621bac00284810d862a9c0a980310055009e00b8011070a000c3758001044e00142b691b7117623d40da8333065600f424086c3004e00e406c802b182a00c61f28794804f22dc64f8c6b01b2316200bc003001a2ec46cf88b71ed500460018005001a00445388bb1066600f445b83a68023004400085310dd6089c0028017004e2a9c1b38685030d009e00180010a62089c002856d236e22ec47a88bd120206d40138031073a1e5494683cb031a31ac976803880631bac36180370009005e0088003000a00042408a6f002e009c2ce88b71635009e3e38fa706dd005e0018391152900460008227000a15b48db88c510f2003c01e801125620ccc00e40118002001c02240038d9e00042988227000a15b48db88bb102622f448088a9036a1f1c01380110006348437d83850d6600fc240937107960f9463d819b039613b44c680308007004401380010a621bac2b681b50c16005c3618043070a1bcc01f937107ca054c046928d0f2e08e40a28b1726e20a6400182e91e8212440d7815b228a062a021c017000a183c3068001044e15b48db88bd120214c436784091172224442d87c71d26033c55389d313a21abc64a866f030a2d240a48631104a208c19587e9110622549a8836b027e112a00bc0050c16004401380010a62089c2b691b7117a240400783f30f9e12041c280cf0d5a1e2404b87831302129c24f873b0e7a02a492788a10366039c2268016807f1bac00280010902457c361803780562cba008cf6b06ae1bac006804f002233ba018c0a51951009e00085310dd6089c002856d236e231443c88bd1202003c01e84c912d60ccc6cf8a67003b00941e78a96802f000411380050ada46dc45e88a9002e050454f832b1839005e0028a9d0656306a002c005007a00345e08001002e32ec01385bb003a034a013c9c513920f941f88c7703ca2dda00ec001001a2f04002803d002e2a8c0078795165614dc72a88bf100200dc00e80270062098a013c001000a00f40068bc1002e32ec0138795165614dc5518037003a2ddc72a88bb1026272403880ef00ea01cc72d80f11ab232b40ae811903324c5c4ac833910be319c1c89021000630e201bc001000a00f40068bc1002e32ec01387951656352c1c28d551939009e002803d079616ec06980270f2a2caa013c00f001a2f041e58023002e001401e8001154608c429b8e55117a2314406885b006e01c4075803f16ee33ec0138c9f055a1094213915f040608143cc879718ce0f140a7838103920d1c0db823d132100fe6a583850722319c09c836904160ce41d5891918ed00de0008e55117e200445c88b1117a203429b8157001e00345e083cb002e32ec002803d138a27245518263006233ec0da8d4b046e0e1480f816b03fe04dc09a811701e602c401b81f503da15740d380e303dd00c60118aa3193e308406a839101e6109c0588799060a053c0e4825b04b2092200bc005007a00045518231001a2f04240832114de00a41c280d316562ddc3e185371caa22f445f88c5101a200400b8027253205ac0ff81bf01e5009e55180eb0722319c03281b90415005e014800d1782001401e8a6f16560fcc03b4005801a2f0420a8027165600c452c8005070a005c092826f1519001620a8005197600a4007800d178200948308b770002359c2b69064804b0fb40124005882a00345e0800f007e2ddc00283cb004a05d201fc41514b200c44e289c9001a00040039073070a005c63b803380d64b6a002c4150062009c5958001000a08d40198d67070a005c0468bf2806715ac8324031804e2cac006841501022962013c001082a00345e0800f02ae00cc5f2802700622432013c157082a) (q (ReplayFast.packedGroup 5 0xc1c118801914de28ac3ca80d307961b3c4338003000200143e38ca113722dbc63781cd0e6e349480b8201166214048ec868f0121003605c80d28013000c05c800704c2000400283070006034c004800d073a00ec546400d80062c8a004c6cf0812494c45d88f5117a240442d880d11721f1c29b838b200205b482281e90fe61a3c07c80750c1e1d4c41d8839101223a442881210d720d0c0b49016800f2d54001c00d000e29c40018b63000a000400483cb066600f41fa830b07ce2f146fa9303176500260068013000e2e940018b630002002401e830b237622dc0698bc50f2a03845d84009800a00346e98007800e2964004800f002a0fac0084015801200a400b80d3000e00f40008015049a2a9a00bc009013600545538013150a005c0008005000e00f411991b7117623d445c8867080a1f1c00d83cb07d6359c54b838510b21cdc3408149019a00741d9918905362a7c96d857500b6264a00ec6cb070a0ce41ae92d91529006e0098015150a002404d8aa7002e0004003803d001e008c1528a9707a2359c1c280cd010e0c140928992802b0014003802e8013000c003803d00420012003c01300060014000801514c22d9c1188c9f16d6001c5158a6f01a62dec8d8873726020f2c9b88385072648ba003c0150006004c5b38c9f16d6003400d80d3000e2dec39b80010256001453085bb26ae0e7c1e5820726021ab4312800912b621fc14c401b8002000c00a8ae70a66005c0028a6124a622f4480801316ce22dc5b484d50b060e2c067826116f61ab404b88aa802b00a400d800115de0054069401b800208c4066801b0156003c002801700322bbc61a8a7f117222446a58c4b0f3636141f8802305521e641c286c301a622dc054825b04b20a24630938703060a8c073860908862d2464a8e9318b9006e1f8801300022a1461282310b76352c069838507223a4c609400b819a08dc00c83f12222002c2c24017800600042ae856b0abe007400f801b002e2dea00fc0010ad6000c002803d003e00861998a60803f001401e802900410076000856b000600345b180291789006e4ca873f00522dca00bc4391335004e1838a59060e3dac0028003021a001400980d300020cac00ac237003229246a58653045a0e141c88aa71d262a52009c003001a004c5388aef14c1001e00a832103f5000e00180d3000e0c1c00f801706423daa00bc007000a0cac00b80010ada000c0698007003e089c00291b71176204c0da8aa7152e280c51589d6802f000c0698007003e003400b8a7107ca16ea00bc00700270cac00240078002089c002856d236e231443c800f0026005c01e800710f6) (ReplayFast.packedGroup 2 0x18a9b0002000c2244001800e00142ae800900161574003800300022dbc2b1856f1932328439f89948013000c83240058012001445b802e8013000c62f8005005e000c004800f001a000c4fd400f800e327c000800524a622ec47a88131172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34936 : (runProg 6 (evenMask 217) (s34936,get4 s34936 0) p34936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h84 h88 h90 h100 h102 h104 h106
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,Z7159,(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R (R Z4624 u103 103) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1552 u90 90),(R Z5409 u120 120),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2633 113),Z6260,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3647,Z7573,(R u84 Z175 84)⟩,⟨(R u84 Z1004 84),(R Z4797 u72 72),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1887,(R (R Z5536 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u24 Z2863 24),Z6572,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3860,(R Z7768 u34 34),(R u1 Z426 1)⟩,⟨(R Z1125 u88 88),Z4947,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2192,(R (R Z5828 u103 103) u112 112),Z2192,Z2192⟩,⟨Z3095,Z6806,Z3095,Z3095⟩⟩,⟨⟨Z605,Z4264,Z605,Z605⟩,⟨Z1392,(R Z5141 u106 106),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6028,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3224,Z6945,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3464,Z7227,(R u65 Z26 65)⟩,⟨(R u15 Z759 15),Z4676,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1645,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1645,Z1645⟩,⟨(R u84 Z2688 84),Z6338,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3708,Z7659,(R u65 Z226 65)⟩,⟨Z1046,(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),Z1046,Z1046⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2952 113),Z6628,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3884,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u24 Z1184 24),(R (R (R Z4971 u26 26) u90 90) u103 103),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2241,(R Z5853 u112 112),Z2241,Z2241⟩,⟨Z3117,Z6836,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z645 79),(R Z4344 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1439,(R Z5190 u120 120),Z1439,Z1439⟩,⟨(R u49 Z2518 49),Z6068,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R Z6998 u34 34),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,Z7283,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4728 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5491 u106 106) u120 120),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2743 113),Z6464,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z281,Z3762,(R Z7695 u34 34),Z281⟩,⟨Z1075,(R (R Z4883 u72 72) u106 106),Z1075,Z1075⟩,⟨Z2086,Z5602,Z2086,Z2086⟩,⟨(R Z3013 u90 90),Z6696,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4032 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1259 u26 26),(R (R Z5033 u103 103) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2291 u106 106) u112 112),Z5878,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u127 Z3154 127),Z6880,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,(R (R (R Z4406 u26 26) u90 90) u112 112),Z689,Z689⟩,⟨Z1494,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1494,Z1494⟩,⟨(R u113 Z2538 113),(R Z6130 u34 34),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R Z7043 u34 34),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3581,Z7365,(R u65 Z116 65)⟩,⟨Z917,(R (R (R Z4754 u26 26) u72 72) u90 90),Z917,Z917⟩,⟨(R u100 Z1853 100),(R (R Z5515 u26 26) u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u102 Z2796 102),(R Z6536 u34 34),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3813,(R Z7745 u34 34),(R u79 Z340 79)⟩,⟨Z1093,(R (R Z4902 u72 72) u120 120),Z1093,Z1093⟩,⟨Z2135,(R (R Z5735 u106 106) u120 120),Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z6737,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z581,(R Z4108 u112 112),Z581,Z581⟩,⟨Z1351,(R Z5055 u120 120),Z1351,Z1351⟩,⟨Z2351,(R Z5990 u34 34),Z2351,Z2351⟩,⟨Z3200,Z6905,Z3200,Z3200⟩⟩,⟨⟨Z711,Z4448,Z711,Z711⟩,⟨(R Z1522 u26 26),Z5368,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2575 113),Z6200,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3324,Z7115,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3418,Z7167,(R u1 Z8 1)⟩,⟨(R u79 Z745 79),(R (R Z4640 u103 103) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5413 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z6280,Z2645,Z2645⟩⟩,⟨⟨(R u100 Z182 100),Z3665,(R Z7633 u34 34),(R u100 Z182 100)⟩,⟨(R u84 Z1011 84),(R (R Z4806 u72 72) u106 106),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 Z1906 102),(R (R Z5540 u26 26) u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2880 u40 40),Z6590,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3864,Z7807,(R u65 Z441 65)⟩,⟨(R u24 Z1130 24),Z4951,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2210,(R Z5841 u106 106),Z2210,Z2210⟩,⟨Z3100,Z6820,Z3100,Z3100⟩⟩,⟨⟨Z611,(R Z4300 u112 112),Z611,Z611⟩,⟨Z1401,Z5146,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6036,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3228,Z6978,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z7236,(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4686,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1655,Z5432,Z1655,Z1655⟩,⟨(R u49 Z2705 49),(R Z6412 u34 34),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3719,Z7678,(R u65 Z237 65)⟩,⟨Z1053,(R Z4827 u72 72),Z1053,Z1053⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5576 u26 26) u90 90),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2958 113),Z6668,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z507 u106 106),(R Z3976 u72 72),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u24 Z1191 24),(R (R (R Z4975 u26 26) u90 90) u112 112),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2246,(R Z5858 u112 112),Z2246,Z2246⟩,⟨Z3121,(R Z6843 u34 34),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z656 79),(R Z4360 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1452,Z5322,Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6084,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z7007,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,Z7289,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4737 u26 26) u72 72) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),Z5497,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,Z6484,Z2753,Z2753⟩⟩,⟨⟨(R u102 Z291 102),Z3767,Z7720,(R u102 Z291 102)⟩,⟨(R u24 Z1079 24),(R (R Z4887 u72 72) u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2096,(R Z5632 u106 106),Z2096,Z2096⟩,⟨(R (R Z3017 u90 90) u106 106),Z6706,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4048 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1277,(R Z5040 u106 106),Z1277,Z1277⟩,⟨Z2313,Z5934,Z2313,Z2313⟩,⟨(R u127 Z3165 127),Z6884,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,(R (R (R Z4411 u26 26) u90 90) u120 120),Z693,Z693⟩,⟨Z1499,(R Z5344 u103 103),Z1499,Z1499⟩,⟨(R u49 Z2543 49),Z6148,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),Z7051,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R Z7424 u34 34),(R u65 Z128 65)⟩,⟨(R Z939 u20 20),(R (R Z4765 u72 72) u120 120),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5519 u26 26) u90 90),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2806,(R Z6548 u34 34),Z2806,Z2806⟩⟩,⟨⟨(R u24 Z356 24),Z3823,(R Z7756 u34 34),(R u24 Z356 24)⟩,⟨Z1107,Z4910,Z1107,Z1107⟩,⟨Z2142,(R Z5740 u120 120),Z2142,Z2142⟩,⟨Z3068,Z6746,Z3068,Z3068⟩⟩,⟨⟨Z588,(R (R Z4136 u26 26) u90 90),Z588,Z588⟩,⟨Z1364,(R (R Z5102 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2358,Z5998,Z2358,Z2358⟩,⟨Z3208,Z6912,Z3208,Z3208⟩⟩,⟨⟨Z716,Z4462,Z716,Z716⟩,⟨Z1530,Z5372,Z1530,Z1530⟩,⟨Z2594,Z6214,Z2594,Z2594⟩,⟨Z3328,Z7125,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z7183,(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R Z4656 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5417,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6288,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,(R Z7644 u34 34),(R u1 Z200 1)⟩,⟨(R (R u84 Z1018 84) u88 88),(R Z4811 u72 72),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R (R (R Z5563 u26 26) u90 90) u103 103) u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2927 49),Z6600,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3874,Z7839,(R u65 Z450 65)⟩,⟨Z1167,(R Z4959 u106 106),Z1167,Z1167⟩,⟨Z2225,(R Z5845 u106 106),Z2225,Z2225⟩,⟨Z3108,Z6825,Z3108,Z3108⟩⟩,⟨⟨Z615,(R (R Z4313 u26 26) u90 90),Z615,Z615⟩,⟨(R u84 Z1425 84),(R (R Z5175 u106 106) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2478 u40 40),Z6050,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3237 63),(R Z6982 u34 34),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,Z7246,(R u1 Z36 1)⟩,⟨(R u15 Z767 15),(R Z4700 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5450 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2717 49),Z6438,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z247,Z3733,Z7685,Z247⟩,⟨Z1063,(R Z4836 u72 72),Z1063,Z1063⟩,⟨(R u102 Z1970 102),(R (R Z5580 u26 26) u90 90),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2976,Z6676,Z2976,Z2976⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R (R Z3994 u26 26) u72 72) u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u24 Z1198 24),(R Z4988 u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2254,(R (R Z5863 u112 112) u120 120),Z2254,Z2254⟩,⟨(R u63 Z3125 63),(R Z6847 u34 34),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4377 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1468,(R (R Z5327 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u113 Z2530 113),Z6094,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),Z7031,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z88,Z3555,(R Z7333 u34 34),Z88⟩,⟨(R (R Z886 u20 20) u26 26),(R (R Z4744 u72 72) u106 106),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R Z1817 u103 103),(R Z5504 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2774 u38 38),Z6492,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z300,Z3793,Z7731,Z300⟩,⟨Z1085,(R Z4892 u72 72),Z1085,Z1085⟩,⟨Z2121,Z5661,Z2121,Z2121⟩,⟨(R u63 Z3031 63),Z6714,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4072,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1285 u90 90),Z5045,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2326,Z5958,Z2326,Z2326⟩,⟨Z3182,(R Z6891 u34 34),Z3182,Z3182⟩⟩,⟨⟨Z697,(R (R Z4417 u26 26) u90 90),Z697,Z697⟩,⟨Z1504,(R Z5348 u112 112),Z1504,Z1504⟩,⟨(R u49 Z2550 49),Z6160,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3297 127),Z7070,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z141,Z3613,(R Z7434 u34 34),Z141⟩,⟨(R u84 Z949 84),(R (R (R Z4785 u26 26) u72 72) u90 90),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5526 u26 26) u90 90),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u63 Z2815 63),(R Z6556 u34 34),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z370 24),Z3843,(R Z7760 u34 34),(R u24 Z370 24)⟩,⟨Z1111,(R Z4918 u120 120),Z1111,Z1111⟩,⟨Z2149,Z5746,Z2149,Z2149⟩,⟨Z3085,(R Z6754 u34 34),Z3085,Z3085⟩⟩,⟨⟨Z593,(R Z4176 u112 112),Z593,Z593⟩,⟨Z1371,(R (R Z5109 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2367,Z6010,Z2367,Z2367⟩,⟨Z3214,Z6921,Z3214,Z3214⟩⟩,⟨⟨Z720,Z4492,Z720,Z720⟩,⟨Z1540,(R (R Z5399 u106 106) u112 112),Z1540,Z1540⟩,⟨(R u49 Z2598 49),Z6226,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3355,(R Z7133 u34 34),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,Z7197,(R u65 Z22 65)⟩,⟨(R u79 Z753 79),(R Z4665 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u24 Z1620 24),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u100 Z2681 100),(R Z6310 u34 34),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z212 1),Z3697,(R Z7649 u34 34),(R u1 Z212 1)⟩,⟨(R (R u84 Z1022 84) u88 88),(R (R (R Z4815 u26 26) u72 72) u90 90),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R u102 Z1956 102),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2940 113),Z6618,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z460,Z3879,Z7852,Z460⟩,⟨(R Z1177 u88 88),Z4964,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2236,(R (R Z5849 u106 106) u112 112),Z2236,Z2236⟩,⟨Z3112,(R Z6829 u34 34),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z620 15),Z4320,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u84 Z1429 84),(R Z5184 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2511 49),Z6060,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),Z6991,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R Z7254 u34 34),(R u1 Z41 1)⟩,⟨(R u79 Z790 79),(R Z4714 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5460 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6454 u34 34),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3758,(R Z7691 u34 34),(R Z270 u38 38)⟩,⟨Z1070,(R (R Z4855 u72 72) u112 112),Z1070,Z1070⟩,⟨(R Z2001 u40 40),(R (R (R Z5584 u26 26) u90 90) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2990 u26 26),Z6686,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4008 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1235,(R Z5008 u112 112),Z1235,Z1235⟩,⟨(R u100 Z2276 100),(R (R Z5869 u112 112) u120 120),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3140 63),Z6875,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z677,(R (R (R Z4395 u26 26) u90 90) u106 106),Z677,Z677⟩,⟨Z1478,(R (R (R Z5333 u26 26) u90 90) u106 106),Z1478,Z1478⟩,⟨(R u113 Z2534 113),Z6104,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),Z7035,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R Z7357 u34 34),(R u1 Z101 1)⟩,⟨(R u84 Z902 84),(R (R Z4748 u72 72) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1848 100),(R (R Z5509 u26 26) u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2778 u38 38),Z6520,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z314 15),Z3799,(R Z7738 u34 34),(R u15 Z314 15)⟩,⟨(R u24 Z1089 24),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2130 u106 106),(R (R Z5729 u103 103) u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),Z6726,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z568,(R Z4096 u106 106),Z568,Z568⟩,⟨Z1343,(R (R Z5051 u112 112) u120 120),Z1343,Z1343⟩,⟨Z2345,Z5968,Z2345,Z2345⟩,⟨Z3195,Z6899,Z3195,Z3195⟩⟩,⟨⟨Z705,Z4426,Z705,Z705⟩,⟨Z1514,(R Z5360 u120 120),Z1514,Z1514⟩,⟨(R u113 Z2571 113),Z6174,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3319,(R Z7108 u34 34),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3619,(R Z7450 u34 34),(R (R Z164 u20 20) u36 36)⟩,⟨Z969,(R Z4793 u72 72),Z969,Z969⟩,⟨(R u100 Z1868 100),(R (R Z5530 u26 26) u90 90),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u127 Z2847 127),(R Z6564 u34 34),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3849,(R Z7764 u34 34),(R u1 Z414 1)⟩,⟨Z1121,Z4941,Z1121,Z1121⟩,⟨(R Z2158 u34 34),(R Z5750 u120 120),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3091,Z6781,Z3091,Z3091⟩⟩,⟨⟨Z600,(R (R Z4257 u26 26) u90 90),Z600,Z600⟩,⟨Z1387,(R (R Z5113 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u102 Z2394 102),Z6020,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3220,Z6934,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z726 15),Z4530,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1547 u90 90),(R Z5404 u112 112),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2621 113),Z6248,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3373,Z7141,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,Z7163,(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R Z4628 u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1553,Z5410,Z1553,Z1553⟩,⟨(R u113 Z2634 113),Z6264,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3649,(R Z7593 u34 34),(R u100 Z176 100)⟩,⟨(R u84 Z1005 84),(R Z4798 u72 72),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1891,(R (R Z5537 u26 26) u90 90),Z1891,Z1891⟩,⟨Z2870,Z6580,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7786,(R u65 Z434 65)⟩,⟨(R Z1126 u88 88),(R Z4948 u112 112),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2193,(R Z5838 u106 106),Z2193,Z2193⟩,⟨Z3096,Z6814,Z3096,Z3096⟩⟩,⟨⟨Z606,(R Z4288 u106 106),Z606,Z606⟩,⟨Z1393,Z5143,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6030,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3225,Z6971,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,(R Z7228 u34 34),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R Z4680 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1648,(R (R Z5429 u26 26) u90 90),Z1648,Z1648⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6342,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3710,Z7662,(R u65 Z227 65)⟩,⟨Z1048,(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),Z1048,Z1048⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5572 u26 26) u90 90),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2953 113),Z6656,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z486,Z3885,Z486,Z486⟩,⟨(R u24 Z1185 24),(R (R (R Z4972 u26 26) u90 90) u106 106),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2242,Z5855,Z2242,Z2242⟩,⟨Z3118,Z6837,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z646 79),Z4348,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u84 Z1440 84),(R Z5191 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2521 49),Z6070,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3254 127),(R Z6999 u34 34),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,Z7284,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4733 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,(R Z5492 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6474,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3763,(R Z7696 u34 34),(R u102 Z282 102)⟩,⟨Z1076,(R (R Z4884 u72 72) u106 106),Z1076,Z1076⟩,⟨Z2089,Z5603,Z2089,Z2089⟩,⟨(R (R Z3014 u90 90) u106 106),Z6700,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4036 u72 72) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1260 u26 26),(R Z5036 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,(R Z5914 u34 34),Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z6881,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,(R (R (R Z4408 u26 26) u90 90) u112 112),Z690,Z690⟩,⟨Z1495,(R (R Z5338 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u113 Z2540 113),(R Z6132 u34 34),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),Z7048,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3582,Z7391,(R u65 Z117 65)⟩,⟨Z934,(R Z4757 u72 72),Z934,Z934⟩,⟨(R u100 Z1854 100),(R (R Z5516 u26 26) u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u102 Z2798 102),(R Z6538 u34 34),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3814,(R Z7746 u34 34),(R u79 Z343 79)⟩,⟨Z1094,(R Z4903 u72 72),Z1094,Z1094⟩,⟨Z2137,(R Z5736 u106 106),Z2137,Z2137⟩,⟨(R u127 Z3061 127),(R Z6738 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z585,(R Z4112 u120 120),Z585,Z585⟩,⟨Z1355,(R (R Z5074 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2352,(R Z5992 u34 34),Z2352,Z2352⟩,⟨Z3201,Z6906,Z3201,Z3201⟩⟩,⟨⟨Z713,Z4452,Z713,Z713⟩,⟨(R Z1525 u26 26),(R Z5369 u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2576 113),Z6202,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3325,Z7116,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3432,Z7170,(R u1 Z9 1)⟩,⟨(R u79 Z746 79),(R Z4648 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5414 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6282,Z2647,Z2647⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3666,Z7640,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1012 84),(R Z4807 u72 72),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z1907 102),(R (R Z5541 u26 26) u90 90),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2912,Z6592,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z7813,(R u65 Z446 65)⟩,⟨Z1141,(R (R Z4952 u26 26) u90 90),Z1141,Z1141⟩,⟨Z2212,(R Z5842 u106 106),Z2212,Z2212⟩,⟨Z3101,Z6821,Z3101,Z3101⟩⟩,⟨⟨Z612,(R Z4301 u120 120),Z612,Z612⟩,⟨Z1404,(R Z5172 u106 106),Z1404,Z1404⟩,⟨(R Z2475 u40 40),Z6040,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3229,Z6979,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z7237,(R u65 Z32 65)⟩,⟨(R u15 Z764 15),Z4689,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1656 u88 88),(R Z5440 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2706 49),Z6416,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3721,Z7679,(R u65 Z238 65)⟩,⟨Z1057,(R (R Z4831 u72 72) u106 106),Z1057,Z1057⟩,⟨(R u102 Z1967 102),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2961,Z6669,Z2961,Z2961⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z3980 u72 72),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u24 Z1192 24),(R (R (R Z4976 u26 26) u90 90) u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2248,(R Z5859 u112 112),Z2248,Z2248⟩,⟨Z3122,(R Z6844 u34 34),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4372 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1453,(R Z5323 u112 112),Z1453,Z1453⟩,⟨(R u113 Z2527 113),Z6088,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),Z7027,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,Z7290,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4738 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5500 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2755,Z6486,Z2755,Z2755⟩⟩,⟨⟨(R u102 Z292 102),Z3769,Z7724,(R u102 Z292 102)⟩,⟨(R u24 Z1080 24),(R (R Z4888 u72 72) u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2104,(R Z5640 u120 120),Z2104,Z2104⟩,⟨Z3018,Z6708,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4060,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1280,Z5042,Z1280,Z1280⟩,⟨Z2315,Z5938,Z2315,Z2315⟩,⟨(R u127 Z3166 127),Z6885,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,(R (R (R Z4412 u26 26) u90 90) u120 120),Z694,Z694⟩,⟨Z1500,(R Z5345 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2545 49),Z6150,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3274 63),Z7052,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,Z7431,(R u65 Z129 65)⟩,⟨(R Z940 u20 20),(R Z4766 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1858 100),(R (R Z5520 u26 26) u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u63 Z2808 63),(R Z6550 u34 34),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u24 Z359 24),Z3829,(R Z7757 u34 34),(R u24 Z359 24)⟩,⟨Z1108,(R Z4914 u106 106),Z1108,Z1108⟩,⟨Z2143,Z5741,Z2143,Z2143⟩,⟨Z3071,Z6747,Z3071,Z3071⟩⟩,⟨⟨Z589,Z4140,Z589,Z589⟩,⟨Z1366,(R (R Z5103 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2360,Z6000,Z2360,Z2360⟩,⟨Z3209,Z6914,Z3209,Z3209⟩⟩,⟨⟨Z717,Z4468,Z717,Z717⟩,⟨Z1534,(R Z5395 u103 103),Z1534,Z1534⟩,⟨(R u49 Z2595 49),Z6220,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3351,Z7126,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z7186,(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R (R Z4660 u106 106) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5418 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6292,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3684,(R Z7646 u34 34),(R u1 Z201 1)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z4812 u72 72),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R (R Z5564 u26 26) u90 90) u103 103),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2929 49),Z6608,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,Z7845,(R u65 Z452 65)⟩,⟨Z1168,Z4960,Z1168,Z1168⟩,⟨Z2229,(R Z5846 u106 106),Z2229,Z2229⟩,⟨Z3109,Z6826,Z3109,Z3109⟩⟩,⟨⟨Z616,(R (R Z4314 u26 26) u90 90),Z616,Z616⟩,⟨Z1426,(R Z5176 u106 106),Z1426,Z1426⟩,⟨(R Z2479 u40 40),Z6052,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3238 63),Z6988,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R Z7251 u34 34),(R u1 Z37 1)⟩,⟨(R u15 Z768 15),Z4705,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5451 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z6440,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z261,Z3735,Z7686,Z261⟩,⟨Z1064,(R (R Z4845 u72 72) u112 112),Z1064,Z1064⟩,⟨(R u102 Z1975 102),(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2977,Z6680,Z2977,Z2977⟩⟩,⟨⟨Z512,(R (R (R Z3996 u26 26) u72 72) u90 90),Z512,Z512⟩,⟨(R u24 Z1202 24),(R Z4999 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2255,(R Z5864 u112 112),Z2255,Z2255⟩,⟨(R u63 Z3126 63),Z6859,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z669,(R (R Z4379 u26 26) u90 90),Z669,Z669⟩,⟨Z1469,(R (R Z5328 u26 26) u90 90),Z1469,Z1469⟩,⟨(R u113 Z2531 113),Z6096,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3262 127),Z7032,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3557,(R Z7343 u34 34),(R u1 Z89 1)⟩,⟨(R Z887 u20 20),(R Z4745 u72 72),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5506 u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2775,(R Z6494 u34 34),Z2775,Z2775⟩⟩,⟨⟨(R u15 Z305 15),Z3794,Z7732,(R u15 Z305 15)⟩,⟨Z1086,(R (R Z4894 u72 72) u112 112),Z1086,Z1086⟩,⟨Z2122,(R (R Z5683 u103 103) u112 112),Z2122,Z2122⟩,⟨(R u63 Z3036 63),Z6719,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4076,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1286 u90 90),(R Z5047 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2342,Z5960,Z2342,Z2342⟩,⟨Z3183,Z6896,Z3183,Z3183⟩⟩,⟨⟨Z702,(R (R Z4419 u26 26) u90 90),Z702,Z702⟩,⟨Z1508,(R Z5349 u120 120),Z1508,Z1508⟩,⟨(R u113 Z2568 113),Z6164,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7071,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨Z146,Z3614,Z7442,Z146⟩,⟨(R u84 Z950 84),(R Z4786 u72 72),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5527 u26 26) u90 90),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u63 Z2823 63),(R Z6558 u34 34),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3845,(R Z7761 u34 34),(R Z375 u40 40)⟩,⟨Z1112,Z4920,Z1112,Z1112⟩,⟨Z2152,(R (R Z5747 u112 112) u120 120),Z2152,Z2152⟩,⟨Z3086,Z6759,Z3086,Z3086⟩⟩,⟨⟨Z594,(R Z4180 u120 120),Z594,Z594⟩,⟨Z1375,(R (R Z5110 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u102 Z2382 102),Z6012,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3215,Z6928,Z3215,Z3215⟩⟩,⟨⟨Z721,Z4496,Z721,Z721⟩,⟨Z1541,(R (R Z5400 u106 106) u120 120),Z1541,Z1541⟩,⟨(R u49 Z2607 49),Z6228,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3357,(R Z7134 u34 34),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,Z7199,(R u65 Z23 65)⟩,⟨(R u79 Z755 79),(R Z4668 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u24 Z1621 24),(R (R Z5425 u26 26) u90 90),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u84 Z2682 84),(R Z6312 u34 34),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3701,(R Z7650 u34 34),(R u1 Z213 1)⟩,⟨Z1023,(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106),Z1023,Z1023⟩,⟨(R u102 Z1958 102),(R (R (R (R Z5568 u26 26) u90 90) u106 106) u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2943 113),Z6620,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,Z3880,Z472,Z472⟩,⟨(R Z1179 u88 88),(R (R Z4966 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2237,(R (R Z5850 u106 106) u120 120),Z2237,Z2237⟩,⟨Z3113,Z6831,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z621 15),Z4324,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1430,Z5186,Z1430,Z1430⟩,⟨(R u49 Z2512 49),(R Z6062 u34 34),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3250 127),(R Z6995 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R Z7255 u34 34),(R u1 Z43 1)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z4716 u112 112),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5461 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R Z6456 u34 34),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3759,(R Z7692 u34 34),(R Z271 u38 38)⟩,⟨Z1071,(R (R Z4856 u72 72) u120 120),Z1071,Z1071⟩,⟨(R Z2002 u40 40),(R (R (R Z5585 u26 26) u90 90) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2992,Z6688,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4020 u72 72) u103 103),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1247,(R Z5009 u120 120),Z1247,Z1247⟩,⟨(R u100 Z2277 100),(R (R Z5870 u112 112) u120 120),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3151 127),Z6876,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z683,(R (R (R Z4396 u26 26) u90 90) u106 106),Z683,Z683⟩,⟨Z1479,(R (R Z5334 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u113 Z2535 113),Z6112,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),Z7036,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R Z7359 u34 34),(R u1 Z103 1)⟩,⟨(R u84 Z903 84),(R Z4749 u72 72),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z5510 u26 26) u90 90),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2779 u38 38),Z6528,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3800,(R Z7739 u34 34),(R u15 Z315 15)⟩,⟨(R u24 Z1090 24),(R (R Z4899 u72 72) u112 112),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2131 u106 106),(R Z5732 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),Z6727,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z576,Z4098,Z576,Z576⟩,⟨Z1344,(R Z5052 u112 112),Z1344,Z1344⟩,⟨Z2347,Z5978,Z2347,Z2347⟩,⟨Z3196,Z6900,Z3196,Z3196⟩⟩,⟨⟨Z707,(R Z4440 u103 103),Z707,Z707⟩,⟨Z1515,(R Z5365 u103 103),Z1515,Z1515⟩,⟨(R u113 Z2572 113),(R Z6194 u34 34),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3320,Z7110,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3620,(R Z7451 u34 34),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z998 84),(R Z4794 u72 72),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,(R (R Z5531 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z6566 u34 34),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3854,(R Z7765 u34 34),(R u1 Z415 1)⟩,⟨Z1122,(R Z4944 u103 103),Z1122,Z1122⟩,⟨(R Z2162 u34 34),(R Z5751 u120 120),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3092,Z6782,Z3092,Z3092⟩⟩,⟨⟨Z602,(R (R Z4258 u26 26) u90 90),Z602,Z602⟩,⟨Z1388,(R (R Z5114 u26 26) u90 90),Z1388,Z1388⟩,⟨(R (R Z2397 u106 106) u112 112),Z6022,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3221,Z6935,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z727 15),(R Z4538 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1548 u90 90),(R Z5405 u120 120),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2622 113),Z6252,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,Z7144,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,Z7164,(R u1 Z6 1)⟩,⟨(R u79 Z743 79),(R Z4632 u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5411,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6272,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3651,(R Z7595 u34 34),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z1006 84),(R (R (R Z4799 u26 26) u72 72) u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1896 u38 38),(R (R (R Z5538 u26 26) u90 90) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u24 Z2872 24),Z6584,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3862,Z7790,(R u65 Z437 65)⟩,⟨(R Z1128 u88 88),(R Z4949 u120 120),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2203,(R (R Z5839 u106 106) u112 112),Z2203,Z2203⟩,⟨Z3097,Z6818,Z3097,Z3097⟩⟩,⟨⟨Z607,Z4296,Z607,Z607⟩,⟨Z1394,(R Z5144 u112 112),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6032,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3226,(R Z6972 u34 34),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,Z7233,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R Z4681 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1653 u88 88),(R (R Z5430 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6344,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,Z7664,(R u65 Z232 65)⟩,⟨Z1051,(R (R (R Z4824 u26 26) u72 72) u90 90),Z1051,Z1051⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2955 113),Z6660,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z496,Z3886,Z496,Z496⟩,⟨(R u24 Z1186 24),(R (R Z4973 u26 26) u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2243,Z5856,Z2243,Z2243⟩,⟨Z3119,Z6838,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z647 79),Z4352,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1443 u90 90),(R (R Z5313 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2524 49),Z6072,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),(R Z7000 u34 34),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,Z7285,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4735 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1782,(R Z5495 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2745 113),Z6476,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3764,Z7701,(R u102 Z283 102)⟩,⟨(R u24 Z1077 24),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2090,(R Z5605 u120 120),Z2090,Z2090⟩,⟨(R (R Z3015 u90 90) u106 106),Z6702,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4040 u72 72) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1273,(R Z5037 u106 106),Z1273,Z1273⟩,⟨Z2300,(R Z5915 u34 34),Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6882,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,(R (R (R Z4409 u26 26) u90 90) u120 120),Z691,Z691⟩,⟨Z1496,(R (R Z5339 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2541,Z6134,Z2541,Z2541⟩,⟨(R u63 Z3271 63),Z7049,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,Z7397,(R u65 Z126 65)⟩,⟨Z935,(R (R Z4761 u72 72) u106 106),Z935,Z935⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u102 Z2799 102),(R Z6540 u34 34),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3816,(R Z7754 u34 34),(R (R Z349 u72 72) u103 103)⟩,⟨Z1095,Z4905,Z1095,Z1095⟩,⟨Z2139,(R Z5737 u106 106),Z2139,Z2139⟩,⟨(R u127 Z3062 127),Z6744,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z586,Z4116,Z586,Z586⟩,⟨Z1356,Z5083,Z1356,Z1356⟩,⟨Z2354,Z5994,Z2354,Z2354⟩,⟨Z3202,(R Z6907 u34 34),Z3202,Z3202⟩⟩,⟨⟨Z714,(R Z4456 u112 112),Z714,Z714⟩,⟨Z1528,(R Z5370 u120 120),Z1528,Z1528⟩,⟨(R u113 Z2577 113),Z6204,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3326,(R Z7118 u34 34),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,Z7171,(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R Z4652 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5415 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2652,Z6284,Z2652,Z2652⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3668,Z7641,(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1016 84),(R (R Z4809 u72 72) u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1923 u103 103),(R (R (R (R Z5559 u26 26) u90 90) u103 103) u106 106),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u49 Z2920 49),Z6594,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,Z7833,(R u65 Z447 65)⟩,⟨Z1142,Z4953,Z1142,Z1142⟩,⟨Z2214,(R (R Z5843 u106 106) u112 112),Z2214,Z2214⟩,⟨Z3106,Z6823,Z3106,Z3106⟩⟩,⟨⟨Z613,(R Z4304 u120 120),Z613,Z613⟩,⟨Z1413,(R Z5173 u106 106),Z1413,Z1413⟩,⟨(R Z2476 u40 40),Z6042,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3232 63),Z6980,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R Z7238 u34 34),(R u65 Z34 65)⟩,⟨(R u15 Z765 15),Z4692,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1657 u88 88),Z5441,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2707 49),Z6418,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,Z7680,(R u65 Z239 65)⟩,⟨Z1058,(R Z4832 u72 72),Z1058,Z1058⟩,⟨(R u102 Z1968 102),(R (R (R Z5578 u26 26) u90 90) u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2965,Z6670,Z2965,Z2965⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z3988 u72 72),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u24 Z1196 24),(R (R Z4977 u26 26) u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2249,(R Z5860 u120 120),Z2249,Z2249⟩,⟨Z3123,(R Z6845 u34 34),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4374 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1465,(R Z5324 u120 120),Z1465,Z1465⟩,⟨(R u113 Z2528 113),Z6090,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),Z7029,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,Z7291,(R u65 Z71 65)⟩,⟨Z864,(R Z4739 u72 72),Z864,Z864⟩,⟨(R u100 Z1799 100),Z5502,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2764,Z6488,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z293 102),Z3773,Z7727,(R u102 Z293 102)⟩,⟨Z1082,(R (R Z4890 u72 72) u112 112),Z1082,Z1082⟩,⟨Z2107,(R Z5656 u106 106),Z2107,Z2107⟩,⟨(R u63 Z3024 63),Z6712,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4066 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1282 u90 90),(R Z5043 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2318,Z5954,Z2318,Z2318⟩,⟨Z3175,Z6889,Z3175,Z3175⟩⟩,⟨⟨Z695,(R (R Z4413 u26 26) u90 90),Z695,Z695⟩,⟨Z1502,Z5346,Z1502,Z1502⟩,⟨(R u49 Z2546 49),Z6152,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),(R Z7058 u34 34),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,Z7432,(R u65 Z130 65)⟩,⟨(R Z941 u20 20),(R Z4767 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1859 100),(R (R Z5521 u26 26) u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z2811 63),(R Z6552 u34 34),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z364,Z3830,(R Z7758 u34 34),Z364⟩,⟨Z1109,Z4916,Z1109,Z1109⟩,⟨Z2146,(R Z5743 u112 112),Z2146,Z2146⟩,⟨Z3073,Z6749,Z3073,Z3073⟩⟩,⟨⟨Z590,(R Z4164 u106 106),Z590,Z590⟩,⟨Z1369,(R (R Z5104 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2361,Z6006,Z2361,Z2361⟩,⟨Z3210,Z6915,Z3210,Z3210⟩⟩,⟨⟨Z718,(R Z4484 u103 103),Z718,Z718⟩,⟨Z1535,(R Z5397 u106 106),Z1535,Z1535⟩,⟨(R u49 Z2596 49),Z6222,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,(R Z7131 u34 34),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z7190,(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R (R Z4661 u106 106) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1606,(R (R Z5419 u26 26) u90 90),Z1606,Z1606⟩,⟨(R (R Z2672 u20 20) u36 36),Z6302,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z206 1),Z3686,(R Z7647 u34 34),(R u1 Z206 1)⟩,⟨(R u84 Z1020 84),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R (R Z5565 u26 26) u90 90) u103 103),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2930 49),Z6612,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z455,Z3876,Z7850,Z455⟩,⟨Z1174,(R Z4962 u112 112),Z1174,Z1174⟩,⟨Z2230,(R (R (R Z5847 u106 106) u112 112) u120 120),Z2230,Z2230⟩,⟨Z3110,Z6827,Z3110,Z3110⟩⟩,⟨⟨Z617,(R (R Z4315 u26 26) u90 90),Z617,Z617⟩,⟨Z1427,(R Z5177 u106 106),Z1427,Z1427⟩,⟨(R u49 Z2509 49),Z6054,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),Z6989,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R Z7252 u34 34),(R u1 Z38 1)⟩,⟨(R u79 Z785 79),Z4708,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6442,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z268,Z3739,Z7687,Z268⟩,⟨Z1065,(R (R Z4852 u72 72) u106 106),Z1065,Z1065⟩,⟨Z1989,(R (R (R Z5582 u26 26) u90 90) u112 112),Z1989,Z1989⟩,⟨Z2986,Z6682,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z513 15),(R Z4000 u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R Z5005 u106 106),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2258,(R Z5865 u112 112),Z2258,Z2258⟩,⟨(R u63 Z3127 63),Z6870,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,(R (R Z4380 u26 26) u90 90),Z671,Z671⟩,⟨Z1470,(R (R Z5329 u26 26) u90 90),Z1470,Z1470⟩,⟨(R u113 Z2532 113),Z6100,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),Z7033,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,Z7351,(R u1 Z91 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4746 u72 72),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u100 Z1846 100),(R Z5507 u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2776 u38 38),(R Z6496 u34 34),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3795,(R Z7736 u34 34),(R u15 Z308 15)⟩,⟨(R u24 Z1087 24),(R (R Z4895 u72 72) u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2125,(R Z5692 u106 106),Z2125,Z2125⟩,⟨(R u63 Z3037 63),Z6720,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z562,Z4078,Z562,Z562⟩,⟨Z1287,(R Z5048 u120 120),Z1287,Z1287⟩,⟨Z2343,Z5962,Z2343,Z2343⟩,⟨Z3189,Z6897,Z3189,Z3189⟩⟩,⟨⟨Z703,(R (R Z4420 u26 26) u90 90),Z703,Z703⟩,⟨Z1509,Z5350,Z1509,Z1509⟩,⟨(R u113 Z2569 113),Z6168,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,Z7080,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z152,Z3615,(R Z7445 u34 34),Z152⟩,⟨(R u84 Z951 84),(R Z4788 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R (R Z5528 u26 26) u90 90) u112 112),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z2824 63),(R Z6560 u34 34),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z406,Z3847,(R Z7762 u34 34),Z406⟩,⟨Z1119,(R (R Z4938 u26 26) u90 90),Z1119,Z1119⟩,⟨Z2155,(R Z5748 u112 112),Z2155,Z2155⟩,⟨Z3087,Z6762,Z3087,Z3087⟩⟩,⟨⟨Z595,Z4188,Z595,Z595⟩,⟨Z1381,(R (R (R Z5111 u26 26) u90 90) u112 112),Z1381,Z1381⟩,⟨(R u102 Z2383 102),Z6016,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3216,Z6929,Z3216,Z3216⟩⟩,⟨⟨Z722,(R Z4500 u112 112),Z722,Z722⟩,⟨Z1542,(R Z5401 u106 106),Z1542,Z1542⟩,⟨(R u49 Z2609 49),Z6232,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3359,(R Z7135 u34 34),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,Z7200,(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R Z4669 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1629,(R (R Z5426 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6314,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3703,(R Z7651 u34 34),(R u65 Z221 65)⟩,⟨Z1044,(R (R (R Z4820 u26 26) u72 72) u90 90),Z1044,Z1044⟩,⟨(R u102 Z1959 102),(R (R (R (R Z5569 u26 26) u90 90) u106 106) u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2946 113),Z6622,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3881,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1180 u88 88),(R (R Z4967 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2238,(R (R Z5851 u106 106) u120 120),Z2238,Z2238⟩,⟨Z3114,Z6833,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z622 15),Z4328,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u84 Z1437 84),(R (R Z5187 u112 112) u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2514 49),(R Z6064 u34 34),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),(R Z6996 u34 34),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R Z7256 u34 34),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4720 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5462,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z6458,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3760,(R Z7693 u34 34),(R Z272 u38 38)⟩,⟨Z1072,(R Z4857 u72 72),Z1072,Z1072⟩,⟨Z2083,(R (R Z5586 u26 26) u90 90),Z2083,Z2083⟩,⟨Z3002,Z6690,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4024 u72 72) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1248,Z5010,Z1248,Z1248⟩,⟨Z2278,(R Z5871 u112 112),Z2278,Z2278⟩,⟨(R u127 Z3152 127),Z6877,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z686,(R (R Z4400 u26 26) u90 90),Z686,Z686⟩,⟨Z1481,(R (R Z5335 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u113 Z2536 113),Z6122,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),Z7038,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R Z7360 u34 34),(R u1 Z104 1)⟩,⟨(R u84 Z906 84),(R Z4750 u72 72),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R (R Z5513 u26 26) u90 90) u103 103),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u102 Z2787 102),Z6532,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3810,(R Z7743 u34 34),(R u15 Z318 15)⟩,⟨(R u24 Z1091 24),(R (R Z4900 u72 72) u112 112),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2133 u106 106),(R Z5733 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),Z6731,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z579,Z4100,Z579,Z579⟩,⟨Z1345,(R Z5053 u112 112),Z1345,Z1345⟩,⟨Z2348,Z5980,Z2348,Z2348⟩,⟨Z3197,Z6901,Z3197,Z3197⟩⟩,⟨⟨Z708,(R Z4444 u106 106),Z708,Z708⟩,⟨Z1516,(R Z5366 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2573 113),(R Z6196 u34 34),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3321,Z7112,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3642,Z7485,(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z999 84),(R (R Z4795 u72 72) u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1885,(R (R (R Z5534 u26 26) u90 90) u103 103),Z1885,Z1885⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6568 u34 34),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z423 1),Z3858,(R Z7766 u34 34),(R u1 Z423 1)⟩,⟨(R Z1123 u88 88),(R Z4945 u106 106),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2189,Z5752,Z2189,Z2189⟩,⟨Z3093,Z6789,Z3093,Z3093⟩⟩,⟨⟨Z603,(R (R Z4259 u26 26) u90 90),Z603,Z603⟩,⟨Z1389,Z5116,Z1389,Z1389⟩,⟨Z2401,Z6024,Z2401,Z2401⟩,⟨Z3222,(R Z6936 u34 34),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z731 15),(R Z4544 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1549 u90 90),Z5406,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2624 113),(R Z6254 u34 34),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,Z7151,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,Z7165,(R u1 Z7 1)⟩,⟨(R u79 Z744 79),(R (R Z4636 u103 103) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5412 u112 112) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z6276,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3661,Z7629,(R u84 Z181 84)⟩,⟨(R u84 Z1010 84),(R Z4802 u72 72),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1905 102),(R (R (R Z5539 u26 26) u90 90) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u24 Z2874 24),Z6588,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3863,Z7796,(R u65 Z440 65)⟩,⟨Z1129,Z4950,Z1129,Z1129⟩,⟨Z2204,(R (R Z5840 u106 106) u120 120),Z2204,Z2204⟩,⟨Z3099,(R Z6819 u34 34),Z3099,Z3099⟩⟩,⟨⟨Z609,(R Z4298 u112 112),Z609,Z609⟩,⟨Z1400,(R Z5145 u120 120),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6034,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3227,Z6977,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z7235,(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z4684 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1654 u88 88),Z5431,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2700,(R Z6410 u34 34),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z233 65),Z3718,Z7675,(R u65 Z233 65)⟩,⟨Z1052,(R (R (R Z4825 u26 26) u72 72) u90 90),Z1052,Z1052⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2956 113),Z6664,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z506 u90 90),Z3926,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u24 Z1190 24),(R (R Z4974 u26 26) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2245,(R (R Z5857 u112 112) u120 120),Z2245,Z2245⟩,⟨Z3120,(R Z6842 u34 34),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z648 79),(R Z4356 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1447,Z5316,Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z6080,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),Z7006,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3525,Z7286,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4736 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1783,(R Z5496 u120 120),Z1783,Z1783⟩,⟨Z2750,Z6480,Z2750,Z2750⟩⟩,⟨⟨Z290,Z3765,Z7709,Z290⟩,⟨(R u24 Z1078 24),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2095,Z5607,Z2095,Z2095⟩,⟨(R (R Z3016 u90 90) u106 106),Z6704,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4044 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1274,(R (R Z5038 u106 106) u112 112),Z1274,Z1274⟩,⟨Z2312,Z5918,Z2312,Z2312⟩,⟨(R u127 Z3164 127),Z6883,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z692,(R (R (R Z4410 u26 26) u90 90) u120 120),Z692,Z692⟩,⟨Z1497,Z5341,Z1497,Z1497⟩,⟨(R u49 Z2542 49),Z6140,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),Z7050,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z7423,(R u65 Z127 65)⟩,⟨(R Z938 u20 20),(R (R Z4764 u72 72) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R (R Z5518 u26 26) u90 90) u120 120),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R Z2801 u120 120),(R Z6546 u34 34),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z354,Z3817,(R Z7755 u34 34),Z354⟩,⟨Z1096,(R (R Z4907 u26 26) u90 90),Z1096,Z1096⟩,⟨Z2140,(R Z5739 u112 112),Z2140,Z2140⟩,⟨(R u127 Z3063 127),Z6745,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z587,Z4120,Z587,Z587⟩,⟨Z1357,(R (R Z5088 u26 26) u90 90),Z1357,Z1357⟩,⟨Z2355,Z5996,Z2355,Z2355⟩,⟨Z3203,Z6908,Z3203,Z3203⟩⟩,⟨⟨Z715,(R Z4460 u120 120),Z715,Z715⟩,⟨Z1529,Z5371,Z1529,Z1529⟩,⟨Z2593,Z6212,Z2593,Z2593⟩,⟨Z3327,Z7120,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3437,Z7172,(R u1 Z15 1)⟩,⟨(R u79 Z748 79),(R Z4653 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5416 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2658,Z6286,Z2658,Z2658⟩⟩,⟨⟨Z194,Z3670,(R Z7643 u34 34),Z194⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z4810 u72 72) u120 120),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R (R (R Z5562 u26 26) u90 90) u103 103) u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2921 49),Z6596,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3873,Z7836,(R u65 Z449 65)⟩,⟨Z1155,Z4955,Z1155,Z1155⟩,⟨Z2218,(R (R Z5844 u106 106) u120 120),Z2218,Z2218⟩,⟨Z3107,Z6824,Z3107,Z3107⟩⟩,⟨⟨Z614,Z4312,Z614,Z614⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5174 u106 106) u112 112),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2477,Z6044,Z2477,Z2477⟩,⟨(R u63 Z3233 63),Z6981,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3495,Z7245,Z35⟩,⟨(R u15 Z766 15),(R Z4696 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1659,Z5449,Z1659,Z1659⟩,⟨(R u49 Z2712 49),Z6436,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z244,Z3724,Z7681,Z244⟩,⟨Z1059,(R (R Z4835 u72 72) u120 120),Z1059,Z1059⟩,⟨(R u102 Z1969 102),(R (R Z5579 u26 26) u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2968,Z6672,Z2968,Z2968⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z3992 u72 72),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u24 Z1197 24),(R (R Z4978 u26 26) u90 90),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2252,Z5862,Z2252,Z2252⟩,⟨Z3124,(R Z6846 u34 34),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4376 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1466,Z5326,Z1466,Z1466⟩,⟨(R u113 Z2529 113),Z6092,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),Z7030,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z87,Z3553,Z7292,Z87⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4740 u72 72),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u100 Z1800 100),(R (R Z5503 u112 112) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2768,Z6489,Z2768,Z2768⟩⟩,⟨⟨(R Z294 u72 72),Z3774,Z7730,(R Z294 u72 72)⟩,⟨Z1083,(R (R Z4891 u72 72) u120 120),Z1083,Z1083⟩,⟨Z2108,Z5658,Z2108,Z2108⟩,⟨(R u63 Z3025 63),Z6713,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4068 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1283 u90 90),(R Z5044 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2319,Z5956,Z2319,Z2319⟩,⟨Z3177,Z6890,Z3177,Z3177⟩⟩,⟨⟨Z696,(R (R Z4415 u26 26) u90 90),Z696,Z696⟩,⟨Z1503,Z5347,Z1503,Z1503⟩,⟨(R u49 Z2548 49),Z6156,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3294 127),Z7067,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z139,Z3602,Z7433,Z139⟩,⟨(R u84 Z948 84),(R Z4784 u72 72),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1860 100),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2814 63),(R Z6554 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u24 Z365 24),Z3842,(R Z7759 u34 34),(R u24 Z365 24)⟩,⟨Z1110,(R Z4917 u112 112),Z1110,Z1110⟩,⟨Z2148,(R Z5744 u120 120),Z2148,Z2148⟩,⟨Z3082,Z6752,Z3082,Z3082⟩⟩,⟨⟨Z591,Z4172,Z591,Z591⟩,⟨Z1370,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1370,Z1370⟩,⟨Z2364,Z6008,Z2364,Z2364⟩,⟨Z3212,Z6916,Z3212,Z3212⟩⟩,⟨⟨Z719,(R Z4488 u106 106),Z719,Z719⟩,⟨Z1536,(R Z5398 u106 106),Z1536,Z1536⟩,⟨(R u49 Z2597 49),Z6224,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,(R Z7132 u34 34),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R Z7192 u34 34),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R (R Z4664 u106 106) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u24 Z1617 24),(R (R Z5420 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6308,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z211 1),Z3688,(R Z7648 u34 34),(R u1 Z211 1)⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R (R Z4814 u26 26) u72 72) u90 90),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u102 Z1955 102),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2932 49),Z6616,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,Z3878,Z7851,Z459⟩,⟨(R Z1176 u88 88),(R Z4963 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2235,(R (R Z5848 u106 106) u112 112),Z2235,Z2235⟩,⟨Z3111,Z6828,Z3111,Z3111⟩⟩,⟨⟨Z618,(R (R Z4316 u26 26) u90 90),Z618,Z618⟩,⟨(R u84 Z1428 84),(R Z5183 u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2510 49),Z6056,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),Z6990,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R Z7253 u34 34),(R u1 Z40 1)⟩,⟨(R u79 Z787 79),(R (R Z4712 u112 112) u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5458,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6444,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3756,(R Z7689 u34 34),(R Z269 u38 38)⟩,⟨Z1069,(R Z4853 u72 72),Z1069,Z1069⟩,⟨Z1990,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1990,Z1990⟩,⟨(R Z2989 u26 26),Z6684,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4006 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u24 (R Z1204 u20 20) 24),Z5006,(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2261,(R Z5867 u120 120),Z2261,Z2261⟩,⟨(R u63 Z3128 63),Z6874,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z676,(R (R (R Z4392 u26 26) u90 90) u103 103),Z676,Z676⟩,⟨Z1471,(R (R (R Z5332 u26 26) u90 90) u103 103),Z1471,Z1471⟩,⟨(R u113 Z2533 113),Z6102,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,Z7034,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3561,(R Z7356 u34 34),(R u1 Z92 1)⟩,⟨(R Z889 u26 26),(R (R Z4747 u72 72) u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u100 Z1847 100),Z5508,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2777 u38 38),Z6504,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3797,(R Z7737 u34 34),(R u15 Z309 15)⟩,⟨(R u24 Z1088 24),(R Z4897 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2128,(R Z5699 u120 120),Z2128,Z2128⟩,⟨(R u127 Z3045 127),(R Z6721 u34 34),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z565,(R Z4092 u103 103),Z565,Z565⟩,⟨Z1341,Z5050,Z1341,Z1341⟩,⟨Z2344,Z5964,Z2344,Z2344⟩,⟨Z3194,Z6898,Z3194,Z3194⟩⟩,⟨⟨Z704,Z4424,Z704,Z704⟩,⟨Z1510,Z5351,Z1510,Z1510⟩,⟨(R u113 Z2570 113),Z6172,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,Z7107,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3618,(R Z7449 u34 34),(R Z162 u20 20)⟩,⟨(R u84 Z952 84),(R (R Z4792 u72 72) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1864 100),(R (R (R Z5529 u26 26) u90 90) u120 120),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u63 Z2826 63),(R Z6562 u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3848,(R Z7763 u34 34),(R u1 Z411 1)⟩,⟨Z1120,Z4939,Z1120,Z1120⟩,⟨(R Z2157 u34 34),(R Z5749 u112 112),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3089,Z6777,Z3089,Z3089⟩⟩,⟨⟨Z599,Z4256,Z599,Z599⟩,⟨Z1382,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1382,Z1382⟩,⟨Z2384,Z6018,Z2384,Z2384⟩,⟨Z3218,Z6930,Z3218,Z3218⟩⟩,⟨⟨Z723,(R Z4504 u120 120),Z723,Z723⟩,⟨Z1546,(R Z5402 u106 106),Z1546,Z1546⟩,⟨(R u49 Z2610 49),Z6244,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,(R Z7136 u34 34),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,Z7201,(R u65 Z25 65)⟩,⟨Z758,(R Z4672 u106 106),Z758,Z758⟩,⟨Z1644,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1644,Z1644⟩,⟨(R u100 Z2687 100),Z6336,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3706,Z7655,(R u65 Z225 65)⟩,⟨Z1045,(R (R (R Z4821 u26 26) u72 72) u90 90),Z1045,Z1045⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2947 113),Z6624,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3883,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1181,(R (R Z4968 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2240,(R Z5852 u106 106),Z2240,Z2240⟩,⟨Z3116,Z6835,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z634 15),(R Z4340 u103 103),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u84 Z1438 84),(R Z5189 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2515 49),Z6066,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R Z6997 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,Z7263,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4724 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5485 u103 103) u120 120),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2739 113),Z6460,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3761,(R Z7694 u34 34),(R Z273 u38 38)⟩,⟨Z1074,(R Z4858 u72 72),Z1074,Z1074⟩,⟨Z2084,Z5593,Z2084,Z2084⟩,⟨(R Z3012 u106 106),Z6692,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4028 u72 72),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1256 u26 26),Z5011,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u100 Z2288 100),(R Z5872 u120 120),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3153 127),Z6879,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,(R (R Z4404 u26 26) u90 90),Z688,Z688⟩,⟨Z1482,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1482,Z1482⟩,⟨(R u113 Z2537 113),Z6128,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),Z7041,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R Z7361 u34 34),(R u65 Z115 65)⟩,⟨(R Z915 u90 90),(R Z4753 u72 72),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u102 Z2789 102),(R Z6534 u34 34),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3811,(R Z7744 u34 34),(R u15 Z320 15)⟩,⟨(R u24 Z1092 24),(R (R Z4901 u72 72) u120 120),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2134 u106 106),(R (R Z5734 u106 106) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),Z6736,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z580,Z4104,Z580,Z580⟩,⟨Z1349,(R Z5054 u120 120),Z1349,Z1349⟩,⟨Z2349,Z5982,Z2349,Z2349⟩,⟨Z3198,Z6902,Z3198,Z3198⟩⟩,⟨⟨Z709,Z4446,Z709,Z709⟩,⟨Z1520,Z5367,Z1520,Z1520⟩,⟨(R u113 Z2574 113),Z6198,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3322,Z7114,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3645,Z7486,(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z1000 84),(R (R Z4796 u72 72) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1886,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1886,Z1886⟩,⟨Z2860,Z6570,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z424 1),Z3859,(R Z7767 u34 34),(R u1 Z424 1)⟩,⟨(R Z1124 u88 88),Z4946,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2191,(R (R Z5818 u103 103) u106 106),Z2191,Z2191⟩,⟨Z3094,Z6791,Z3094,Z3094⟩⟩,⟨⟨Z604,(R (R Z4260 u26 26) u90 90),Z604,Z604⟩,⟨Z1390,(R Z5131 u106 106),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6026,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3223,Z6944,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z735 15),Z4546,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1551 u90 90),(R Z5408 u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2632 113),(R Z6256 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,Z7158,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34936 ok34936)
