import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s32102 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967321215016) (lf 57349) (lf 57349)) (node (lf 3825541157) (lf 1004417079266902084) (lf 3825541157) (lf 3825541157)) (node (lf 61028331806791) (lf 9002839860469435924516) (lf 61028331806791) (lf 61028331806791)) (lf 25233883192)) (node (node (lf 2885804043) (lf 138552290541646) (lf 2885804043) (lf 2885804043)) (node (lf 129753983303820) (lf 8707493781512778776584) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510733439179) (lf 7674674294856513683506) (lf 121510733439179) (lf 121510733439179)) (lf 3293449)) (node (node (lf 936836693155233932) (lf 860278798225293332) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101716973740197) (lf 6567707499954620760076) (lf 101716973740197) (lf 101716973740197)) (node (lf 6912794663) (lf 8707854103567829532742) (lf 6912794663) (lf 6912794663)) (lf 3195211)) (node (node (lf 121506572181645) (lf 990896932522786854) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389042221) (lf 7674611227969055965204) (lf 8389042221) (lf 8389042221)) (lf 7584211047) (lf 3359103))) (node (node (node (lf 1409359877) (lf 100067101294636) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 1004423676470984774) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271052884099088) (lf 9002947946860493013028) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 9298289549712696230074)) (node (node (lf 80999653353768227677749252) (lf 860278797419986952) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583670313) (lf 8560027915313891016712) (lf 7583670313) (lf 7583670313)) (node (lf 139103053766813) (lf 8117504239017405317170) (lf 139103053766813) (lf 139103053766813)) (lf 3490073)) (node (node (lf 14161240211) (lf 1004423673115541524) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 6272640659568023879692) (lf 31339772796967) (lf 31339772796967)) (node (lf 13282160193960349040680) (lf 9003074078436385194076) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359067)) (node (node (lf 1826971) (lf 1004413778987139114) (lf 1826971) (lf 1826971)) (node (lf 1613957) (lf 7305793440084505690132) (lf 1613957) (lf 1613957)) (lf 62129722695761) (lf 9297915697060171284496))) (node (node (node (lf 13221798021) (lf 102266661453876) (lf 13221798021) (lf 13221798021)) (node (lf 102266125508746) (lf 1099000918181838922) (lf 102266125508746) (lf 102266125508746)) (node (lf 1810643) (lf 8707745999584586399782) (lf 1810643) (lf 1810643)) (lf 1153060609606910172)) (node (node (lf 774704907479523466) (lf 1044940126038065160) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 133603213615283) (lf 6789203534629336137736) (lf 133603213615283) (lf 133603213615283)) (node (lf 1892581) (lf 8117459206319666413624) (lf 1892581) (lf 1892581)) (lf 3309867)) (node (node (lf 100065692762246) (lf 1004410480049553444) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653868811560468630) (lf 7674728317161321299980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040960235) (lf 3309923)) (node (node (lf 125905692598437) (lf 909832140035276850) (lf 125905692598437) (lf 125905692598437)) (node (lf 1908935) (lf 8707854076080038838292) (lf 1908935) (lf 1908935)) (lf 1990771) (lf 113259361976336))) (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (node (lf 3020201997) (lf 1099000919389798492) (lf 3020201997) (lf 3020201997)) (node (lf 16443482309) (lf 7674728333653995716650) (lf 16443482309) (lf 16443482309)) (lf 1958079)) (node (node (lf 1187857) (lf 882810539720867852) (lf 1187857) (lf 1187857)) (node (lf 3557187621) (lf 7674728314962298044424) (lf 3557187621) (lf 3557187621)) (node (lf 7852564517) (lf 9002920942854914785348) (lf 7852564517) (lf 7852564517)) (lf 3244349)) (node (node (lf 12550627467) (lf 1099000915631702052) (lf 12550627467) (lf 12550627467)) (node (lf 8254873651) (lf 6272631656766815633428) (lf 8254873651) (lf 8254873651)) (lf 13429788193594314358828) (lf 3178869)) (node (node (lf 127004935774343) (lf 909832140437930040) (lf 127004935774343) (lf 127004935774343)) (node (lf 50033081278475) (lf 7748398213060121411620) (lf 50033081278475) (lf 50033081278475)) (lf 2007157) (lf 98966515908636)))) (node (node (node (node (lf 155655) (lf 102265856147496) (lf 155655) (lf 155655)) (node (lf 57728185999397) (lf 1004423676336767044) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920481182758518798) (lf 8707745998485074772004) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 8389615675)) (node (node (lf 5033517067) (lf 131955220676686) (lf 5033517067) (lf 5033517067)) (node (lf 909355) (lf 6567707497755597504520) (lf 909355) (lf 909355)) (node (lf 8191345281055680184474) (lf 7674728338052042227762) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3244301)) (node (node (lf 1812111379) (lf 860285395295158292) (lf 1812111379) (lf 1812111379)) (node (lf 134702322573477) (lf 7674512144379207122956) (lf 134702322573477) (lf 134702322573477)) (node (lf 15638257831) (lf 9003056054142271029322) (lf 15638257831) (lf 15638257831)) (lf 3457359)) (node (node (lf 990879889489084556) (lf 1062954526560845862) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1423205655862738988) (lf 7231925398996240449556) (lf 1423205655862738988) (lf 1423205655862738988)) (lf 909419) (lf 3539327))) (node (node (node (lf 2483134469) (lf 1409068) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 1062972120894373958) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16174948497) (lf 8707908128071660404772) (lf 16174948497) (lf 16174948497)) (lf 8389566573)) (node (node (lf 9887652997285959254020) (lf 1004400582565707784) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 6789149491433807593480) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 8560280139982768406578) (lf 1827023) (lf 1827023)) (lf 3490079)) (node (node (lf 3557007381) (lf 1062972117538930708) (lf 3557007381) (lf 3557007381)) (node (lf 101717107957927) (lf 8707628891700623392780) (lf 101717107957927) (lf 101717107957927)) (lf 16175145189) (lf 3277149)) (node (node (lf 1826959) (lf 1044940128319766570) (lf 1826959) (lf 1826959)) (node (lf 1468229558850871302) (lf 8560172037099036901396) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 13577312605488510992464) (lf 94567664025616))) (node (node (node (lf 2617319431) (lf 131953475846196) (lf 2617319431) (lf 2617319431)) (node (lf 128655344099466) (lf 1004423677142073424) (lf 128655344099466) (lf 128655344099466)) (node (lf 14832787653) (lf 8707800042780114944038) (lf 14832787653) (lf 14832787653)) (lf 2105595)) (node (node (lf 5301739535) (lf 1098983321566609416) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 8117369107938839773192) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990887) (lf 8707800052675719594040) (lf 1990887) (lf 1990887)) (lf 3244337)) (node (node (lf 153935386148872) (lf 1004413778584485924) (lf 153935386148872) (lf 153935386148872)) (node (lf 466999) (lf 8707745985290935238668) (lf 466999) (lf 466999)) (lf 16040943819) (lf 3228009)) (node (node (lf 810742502202318980) (lf 990896933328093234) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15638077637) (lf 9003074038853966594068) (lf 15638077637) (lf 15638077637)) (lf 8255332435) (lf 131951059927056))) (node (node (node (lf 9740061023700435124228) (lf 1523770) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7315234829) (lf 1099005867393450088) (lf 7315234829) (lf 7315234829)) (node (lf 1098999269451923604) (lf 8707746001783609655338) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3162371)) (node (node (lf 44531361882121) (lf 1004413776973873164) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412517) (lf 9002893888271801679880) (lf 64324987412517) (lf 64324987412517)) (node (lf 15638241445) (lf 8707800059272789360708) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 1286173) (lf 1004400584578973734) (lf 1286173) (lf 1286173)) (node (lf 138001260044443) (lf 7305649324896429572116) (lf 138001260044443) (lf 138001260044443)) (lf 139104396091621) (lf 3309941)) (node (node (lf 126455112851590) (lf 1004418177973239864) (lf 126455112851590) (lf 126455112851590)) (node (lf 1486237360290619402) (lf 9002776810074652622884) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 139104664576181) (lf 1277980)))) (node (node (node (node (lf 1138821) (lf 131952670539816) (lf 1138821) (lf 1138821)) (node (lf 7046766601) (lf 1062972120760156228) (lf 7046766601) (lf 7046766601)) (node (lf 8781650092566125297806) (lf 9002902910864219226148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16980599019)) (node (node (lf 13624254603) (lf 8855419053356566134862) (lf 13624254603) (lf 13624254603)) (node (lf 1360147563424301070) (lf 8707529810309797806088) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 1810525) (lf 8707746006181656166450) (lf 1810525) (lf 1810525)) (lf 3457297)) (node (node (lf 5570453523) (lf 882810540257738772) (lf 5570453523) (lf 5570453523)) (node (lf 134702591025301) (lf 6789140486433576091660) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577781927) (lf 8560280156475442823248) (lf 16577781927) (lf 16577781927)) (lf 3244369)) (node (node (lf 1319067) (lf 860285396771553322) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 7748434233061047418900) (lf 1564855) (lf 1564855)) (lf 16175194319) (lf 85771570872336))) (node (node (node (lf 4630814725) (lf 131952938975276) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468488) (lf 1004417079669555274) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6107586579) (lf 8560054953404329705510) (lf 6107586579) (lf 6107586579)) (lf 139105067245805)) (node (node (lf 95118293049483) (lf 1004410478170505224) (lf 95118293049483) (lf 95118293049483)) (node (lf 63225878437907) (lf 6789167505832317108232) (lf 63225878437907) (lf 63225878437907)) (node (lf 2883664) (lf 9003056040948131495986) (lf 2883664) (lf 2883664)) (lf 3227941)) (node (node (lf 12147925139) (lf 1004393987374891044) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 9002812825677532119052) (lf 135802102669479) (lf 135802102669479)) (lf 1080992019110461608) (lf 3440993)) (node (node (lf 1351717) (lf 1098983323848310826) (lf 1351717) (lf 1351717)) (node (lf 126457663250566) (lf 9002902902068126203924) (lf 126457663250566) (lf 126457663250566)) (lf 132507057856721) (lf 98965710602256))) (node (node (node (lf 4765048839) (lf 138550545711156) (lf 4765048839) (lf 4765048839)) (node (lf 3020251149) (lf 1004423677276291154) (lf 3020251149) (lf 3020251149)) (node (lf 14161584277) (lf 7231925411090868355114) (lf 14161584277) (lf 14161584277)) (lf 2105535)) (node (node (lf 5301723143) (lf 860277698176778252) (lf 5301723143) (lf 5301723143)) (node (lf 1089971177462849682) (lf 7453313342881852227592) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7315726437) (lf 8707908139066776682552) (lf 7315726437) (lf 7315726437)) (lf 3227955)) (node (node (lf 3959644179) (lf 1004418176631062564) (lf 3959644179) (lf 3959644179)) (node (lf 101717040857256) (lf 8117504218126684389388) (lf 101717040857256) (lf 101717040857256)) (lf 15772246187) (lf 3195245)) (node (node (lf 1026919682631049348) (lf 1062954527366152242) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15637979273) (lf 8117315080136474017828) (lf 15637979273) (lf 15637979273)) (lf 16846332147) (lf 8855419019271705673744))) (node (node (node (lf 92918464454789) (lf 138550948364346) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315234829) (lf 6272523563778688778248) (lf 7315234829) (lf 7315234829)) (node (lf 51133398278219) (lf 8707800044979138199594) (lf 51133398278219) (lf 51133398278219)) (lf 3285391)) (node (node (lf 79724190736521) (lf 1044940126306500620) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852204085) (lf 8707800026287440527368) (lf 7852204085) (lf 7852204085)) (node (lf 16443547813) (lf 9002956971651933814852) (lf 16443547813) (lf 16443547813)) (lf 3227973)) (node (node (lf 51129237020685) (lf 1004410480183771174) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126004372998013082) (lf 9002749779680795328532) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1135039063399416036) (lf 3424633)) (node (node (lf 2751782949) (lf 1062972119954849848) (lf 2751782949) (lf 2751782949)) (node (lf 128657491869899) (lf 7674647265562168016932) (lf 128657491869899) (lf 128657491869899)) (lf 16980549813) (lf 119857237147676)))) (node (node (node (node (lf 1204363) (lf 138549740404776) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 1004417079401119814) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965263) (lf 7748569349845961801764) (lf 7583965263) (lf 7583965263)) (lf 16846315707)) (node (node (lf 13624369291) (lf 860268901815189512) (lf 13624369291) (lf 13624369291)) (node (lf 335889) (lf 6567779555349635563528) (lf 335889) (lf 335889)) (node (lf 8389369885) (lf 9002902918560800620594) (lf 8389369885) (lf 8389369885)) (lf 3293461)) (node (node (lf 14161191059) (lf 1004413777510744084) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319124) (lf 8117306059743079727116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7584161895) (lf 9003074071839315427408) (lf 7584161895) (lf 7584161895)) (lf 3359063)) (node (node (lf 1826977) (lf 882810541734133802) (lf 1826977) (lf 1826977)) (node (lf 178127595151364) (lf 7674674278363839266836) (lf 178127595151364) (lf 178127595151364)) (lf 1974385) (lf 6862945479326081286160))) (node (node (node (lf 10000375941) (lf 9298239971626505338924) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431499) (lf 1044957722653294666) (lf 102815948431499) (lf 102815948431499)) (node (lf 14698569875) (lf 9002812839971183280166) (lf 14698569875) (lf 14698569875)) (lf 139104664527069)) (node (node (lf 95118293049477) (lf 1004413776705437704) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816619602099) (lf 8117333079141820743688) (lf 102816619602099) (lf 102816619602099)) (node (lf 876647) (lf 8560172056890246201400) (lf 876647) (lf 876647)) (lf 3162407)) (node (node (lf 12147925125) (lf 1004400584444756004) (lf 12147925125) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 8117396131735627300876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315742763) (lf 3539297)) (node (node (lf 10773348927599102173188) (lf 882810542271004722) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13356277897) (lf 8117504222524730900500) (lf 13356277897) (lf 13356277897)) (lf 1085498367919587536) (lf 102264245534736))) (node (node (node (lf 11208351879) (lf 102266795671606) (lf 11208351879) (lf 11208351879)) (node (lf 3020251149) (lf 1099000918718709842) (lf 3020251149) (lf 3020251149)) (node (lf 1810581) (lf 8117396148228301717546) (lf 1810581) (lf 1810581)) (lf 2056383)) (node (node (lf 13892722831) (lf 860280996711710732) (lf 13892722831) (lf 13892722831)) (node (lf 3825639475) (lf 8560117987306438590472) (lf 3825639475) (lf 3825639475)) (node (lf 7852630117) (lf 9002902928456405270596) (lf 7852630117) (lf 7852630117)) (lf 3424567)) (node (node (lf 12550643867) (lf 1044957720103157796) (lf 12550643867) (lf 12550643867)) (node (lf 12416614568) (lf 9003001976861882023948) (lf 12416614568) (lf 12416614568)) (lf 110016824881924623630630956) (lf 3342701)) (node (node (lf 6912663591) (lf 882810542673657912) (lf 6912663591) (lf 6912663591)) (node (lf 1908873) (lf 7231889378995314442276) (lf 1908873) (lf 1908873)) (lf 16846315731) (lf 7600815248872875294748))) (node (node (node (lf 756683911430455428) (lf 1785946) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130303739076749) (lf 7453115184498247565320) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133398212635) (lf 9003001993354556440618) (lf 51133398212635) (lf 51133398212635)) (lf 3350935)) (node (node (lf 114909770817677) (lf 1098983321835044876) (lf 114909770817677) (lf 114909770817677)) (node (lf 3557072917) (lf 9003001974662858768392) (lf 3557072917) (lf 3557072917)) (node (lf 7449944167) (lf 9003056050843736145988) (lf 7449944167) (lf 7449944167)) (lf 3162439)) (node (node (lf 121506572230805) (lf 936853736994242598) (lf 121506572230805) (lf 121506572230805)) (node (lf 3959791645) (lf 9002758786880050085908) (lf 3959791645) (lf 3959791645)) (lf 1135037413930598572) (lf 3187075)) (node (node (lf 2751782921) (lf 1004411581708681284) (lf 2751782921) (lf 2751782921)) (node (lf 1053962173398212746) (lf 9002812838871671652388) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16577781943) (lf 94569274638376))))) (node (node (node (node (node (lf 90117) (lf 100066832859176) (lf 90117) (lf 90117)) (node (lf 2751766537) (lf 945863686705791044) (lf 2751766537) (lf 2751766537)) (node (lf 61028197556295) (lf 7674728330355460833316) (lf 61028197556295) (lf 61028197556295)) (lf 25233784888)) (node (node (lf 5033287691) (lf 138553095848026) (lf 5033287691) (lf 5033287691)) (node (lf 129753983254668) (lf 9002641686692668473352) (lf 129753983254668) (lf 129753983254668)) (node (lf 138003542139083) (lf 8707691962986127622194) (lf 138003542139083) (lf 138003542139083)) (lf 3326217)) (node (node (lf 936836693155233928) (lf 1004393986301149204) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101716973740181) (lf 6789068428839538032652) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040927463) (lf 9003002008747719229510) (lf 16040927463) (lf 16040927463)) (lf 3244363)) (node (node (lf 720662262378037388) (lf 1004423674323501094) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8389042205) (lf 8560054943508725055508) (lf 8389042205) (lf 8389042205)) (lf 7584211023) (lf 3383707))) (node (node (node (lf 2483101701) (lf 102266124582956) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 1044943978019749958) (lf 128105521160357) (lf 128105521160357)) (node (lf 16174948559) (lf 8117513238520078680100) (lf 16174948559) (lf 16174948559)) (lf 2072701)) (node (node (lf 9887580933094851559428) (lf 1004393985495842824) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583670289) (lf 8707601867903835865096) (lf 7583670289) (lf 7583670289)) (node (lf 16980353181) (lf 9002947954557074407474) (lf 16980353181) (lf 16980353181)) (lf 3522841)) (node (node (lf 14161436819) (lf 1044940126843371540) (lf 14161436819) (lf 14161436819)) (node (lf 1396146674501828646) (lf 8707610877302113878028) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 16175145191) (lf 9003074085033454960744) (lf 16175145191) (lf 16175145191)) (lf 3490139)) (node (node (lf 1237135) (lf 1004418177033715754) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 7453367392674450538516) (lf 1630279) (lf 1630279)) (lf 7584194665) (lf 6641602564839673528336))) (node (node (node (lf 7231862348606289805445) (lf 1474612) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128655344107691) (lf 945870283775557712) (lf 128655344107691) (lf 128655344107691)) (node (lf 1728709) (lf 7674737338654227218470) (lf 1728709) (lf 1728709)) (lf 1139548161054703836)) (node (node (lf 774704907278172292) (lf 1044957718224109576) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133602810945683) (lf 7231925392399170682888) (lf 133602810945683) (lf 133602810945683)) (node (lf 1925349) (lf 8707755016679445807160) (lf 1925349) (lf 1925349)) (lf 3326251)) (node (node (lf 3825377289) (lf 891817740586237988) (lf 3825377289) (lf 3825377289)) (node (lf 1515577) (lf 7748515293456293724172) (lf 1515577) (lf 1515577)) (lf 16846266603) (lf 3342691)) (node (node (lf 99517145063557) (lf 1004413779524010034) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630345) (lf 9003001981259928535060) (lf 1630345) (lf 1630345)) (lf 8255348851) (lf 131951059927056))) (node (node (node (lf 1140924423) (lf 113261912113206) (lf 1140924423) (lf 1140924423)) (node (lf 7315234853) (lf 1062977068226936936) (lf 7315234853) (lf 7315234853)) (node (lf 14832672917) (lf 7748515309948968140842) (lf 14832672917) (lf 14832672917)) (lf 9445859000902036996286)) (node (node (lf 9346855575561) (lf 1004410478438940684) (lf 9346855575561) (lf 9346855575561)) (node (lf 3557187605) (lf 8117450172732132589576) (lf 3557187605) (lf 3557187605)) (node (lf 6778560549) (lf 7748569367438147846212) (lf 6778560549) (lf 6778560549)) (lf 3277117)) (node (node (lf 14698111115) (lf 860280998456541222) (lf 14698111115) (lf 14698111115)) (node (lf 8254873643) (lf 6567779561946705330196) (lf 8254873643) (lf 8254873643)) (lf 139104396091627) (lf 3195253)) (node (node (lf 127005875298439) (lf 1004413779926663224) (lf 127005875298439) (lf 127005875298439)) (node (lf 58829174300683) (lf 8117333094534983532580) (lf 58829174300683) (lf 58829174300683)) (lf 8389566517) (lf 100066027552796)))) (node (node (node (node (lf 155659) (lf 8855274917277769089064) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 1044942878508122180) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300615) (lf 9002893903664964468772) (lf 114912858300615) (lf 114912858300615)) (lf 8255266907)) (node (node (lf 9597722763) (lf 131956025983066) (lf 9597722763) (lf 9597722763)) (node (lf 319503) (lf 6789068426640514777096) (lf 319503) (lf 319503)) (node (lf 9224371956933029675162) (lf 7748515314347014651954) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260685)) (node (node (lf 3422724115) (lf 1004400583371014164) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 8707529812508821061644) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040911047) (lf 9003074068540780544074) (lf 16040911047) (lf 16040911047)) (lf 3490127)) (node (node (lf 990878240020267148) (lf 1062972118746890278) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11658900732827557789724) (lf 7305712375291212873748) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 909391) (lf 6198808649475800924176))) (node (node (node (lf 4630618117) (lf 131952938975276) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468516) (lf 1098987173548294214) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131955422773392) (lf 9003056033251550101540) (lf 131955422773392) (lf 131955422773392)) (lf 8389566557)) (node (node (lf 9887652997286160605188) (lf 860288693024784392) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 63225610018867) (lf 8117315064743311228936) (lf 63225610018867) (lf 63225610018867)) (node (lf 23623073872) (lf 8707854092572713254962) (lf 23623073872) (lf 23623073872)) (lf 3522847)) (node (node (lf 10182836931262867980292) (lf 1098983322371915796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 7231925394598193938444) (lf 101717107957911) (lf 101717107957911)) (lf 132506789388457) (lf 3318163)) (node (node (lf 8191210140627507527822) (lf 1044957720505810986) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15503843527) (lf 8707745989688981749780) (lf 15503843527) (lf 15503843527)) (lf 132507192107241) (lf 7600833256674315042832))) (node (node (node (lf 4764803079) (lf 138550545711156) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 1044957723055947856) (lf 1417261) (lf 1417261)) (node (lf 16443482323) (lf 9002947947960004640806) (lf 16443482323) (lf 16443482323)) (lf 2105591)) (node (node (lf 122891) (lf 1099000913752653832) (lf 122891) (lf 122891)) (node (lf 133603213598867) (lf 8560090965708674318344) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990891) (lf 9002947957855609290808) (lf 1990891) (lf 1990891)) (lf 3309873)) (node (node (lf 18790940680) (lf 936853736860024868) (lf 18790940680) (lf 18790940680)) (node (lf 466997) (lf 9002893890470824935436) (lf 466997) (lf 466997)) (lf 16040943787) (lf 3309929)) (node (node (lf 1026919682631073957) (lf 1004423675128807474) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14027366537) (lf 6272640672762163413028) (lf 14027366537) (lf 14027366537)) (lf 8255332403) (lf 138548129792016))) (node (node (node (lf 92918464454791) (lf 113262180548666) (lf 92918464454791) (lf 92918464454791)) (node (lf 3020201997) (lf 1099008064269221996) (lf 3020201997) (lf 3020201997)) (node (lf 2801746) (lf 9002893906963499352106) (lf 2801746) (lf 2801746)) (lf 3187075)) (node (node (lf 5435957261) (lf 945860934504169484) (lf 5435957261) (lf 5435957261)) (node (lf 64324987412501) (lf 9002920909869565952008) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443613413) (lf 9002947964452679057476) (lf 16443613413) (lf 16443613413)) (lf 3547567)) (node (node (lf 1946378261) (lf 860288695038050342) (lf 1946378261) (lf 1946378261)) (node (lf 855786745484361882) (lf 7674584206371291693076) (lf 855786745484361882) (lf 855786745484361882)) (lf 132507057823917) (lf 3342709)) (node (node (lf 1035927981128999046) (lf 1004423675531460664) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1486246156383641610) (lf 6789203550022498926628) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 16443662517) (lf 113260167282716)))) (node (node (node (node (lf 1204357) (lf 138549740404776) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 1098986074036666436) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125265038) (lf 7674755351953225105444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16980599003)) (node (node (lf 11476787339) (lf 9298239996915272777818) (lf 11476787339) (lf 11476787339)) (node (lf 368681) (lf 9002677715489687502856) (lf 368681) (lf 368681)) (node (lf 8389369947) (lf 9002893911361545863218) (lf 8389369947) (lf 8389369947)) (lf 3178773)) (node (node (lf 10134659219) (lf 1004410478975811604) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 7305649320498383061004) (lf 134702322458773) (lf 134702322458773)) (node (lf 15503777959) (lf 8707854109065387671632) (lf 15503777959) (lf 15503777959)) (lf 3162451)) (node (node (lf 1319063) (lf 1004400584847409194) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 8560090972305744085012) (lf 1613893) (lf 1613893)) (lf 16040943823) (lf 85771570872336))) (node (node (node (lf 9463472261) (lf 138550008840236) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962452104) (lf 1004418179181199434) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7718199315) (lf 8707628905994274553894) (lf 7718199315) (lf 7718199315)) (lf 139105067180253)) (node (node (lf 86321394720901) (lf 891817738707189768) (lf 86321394720901) (lf 86321394720901)) (node (lf 11289920815357227335731) (lf 7231889363602151653384) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 843877) (lf 9003074055346641010738) (lf 843877) (lf 843877)) (lf 3260709)) (node (node (lf 99516339626117) (lf 860280998322323492) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 7231952416195958210572) (lf 100617327796375) (lf 100617327796375)) (lf 1925227) (lf 3473761)) (node (node (lf 10773132750418941878276) (lf 1099000916034355242) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14027382981) (lf 7674755343157132083220) (lf 14027382981) (lf 14027382981)) (lf 141303419347153) (lf 98965710602256))) (node (node (node (lf 10134560903) (lf 8855364995867386429492) (lf 10134560903) (lf 10134560903)) (node (lf 3020251173) (lf 1044957723190165586) (lf 3020251173) (lf 3020251173)) (node (lf 16443400341) (lf 8560090984400371990570) (lf 16443400341) (lf 16443400341)) (lf 2056439)) (node (node (lf 647183) (lf 1004392886252634124) (lf 647183) (lf 647183)) (node (lf 1089973376486105234) (lf 7674674271766769500168) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 7852597349) (lf 7674737355146901635140) (lf 7852597349) (lf 7852597349)) (lf 3309875)) (node (node (lf 6107389979) (lf 990896932388569124) (lf 6107389979) (lf 6107389979)) (node (lf 12416630964) (lf 9002947933666353479692) (lf 12416630964) (lf 12416630964)) (lf 9224444023324234301610) (lf 3244397)) (node (node (lf 1368103) (lf 1062972119552196658) (lf 1368103) (lf 1368103)) (node (lf 1908945) (lf 8560036937906308562980) (lf 1908945) (lf 1908945)) (lf 16443662515) (lf 9298239956233342550032))) (node (node (node (lf 9731907717) (lf 113262180548666) (lf 9731907717) (lf 9731907717)) (node (lf 95119232770189) (lf 6567671468958578475016) (lf 95119232770189) (lf 95119232770189)) (node (lf 67626206978131) (lf 9002947950159027896362) (lf 67626206978131) (lf 67626206978131)) (lf 3293443)) (node (node (lf 114908697059469) (lf 1044957718492545036) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638464533) (lf 9002947931467330224136) (lf 31339638464533) (lf 31339638464533)) (node (lf 15369543845) (lf 8560280149878373056580) (lf 15369543845) (lf 15369543845)) (lf 3260741)) (node (node (lf 6241361941) (lf 1004411579695415334) (lf 6241361941) (lf 6241361941)) (node (lf 9224227823600260169882) (lf 6272640663966070390804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9298240007368016167084) (lf 3449251)) (node (node (lf 31338833174565) (lf 1098983324787834936) (lf 31338833174565) (lf 31338833174565)) (node (lf 119860593516682) (lf 8117369123332002562084) (lf 119860593516682) (lf 119860593516682)) (lf 16443547829) (lf 138548935098396)))) (node (node (node (node (lf 80273610948740) (lf 9298239969427482083368) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716168335497) (lf 945864786217418822) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465169) (lf 8117504231320823922724) (lf 5436465169) (lf 5436465169)) (lf 16846250203)) (node (node (lf 13624500363) (lf 1004384089891045384) (lf 13624500363) (lf 13624500363)) (node (lf 925737) (lf 6789140484234552836104) (lf 925737) (lf 925737)) (node (lf 1567320846287716380) (lf 8707773027779420438578) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3326229)) (node (node (lf 12013723795) (lf 936853735786283028) (lf 12013723795) (lf 12013723795)) (node (lf 1098977826827436180) (lf 8560027917512914272268) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7047274537) (lf 9003074072938827055186) (lf 7047274537) (lf 7047274537)) (lf 3424599)) (node (node (lf 1269911) (lf 1004410480452206634) (lf 1269911) (lf 1269911)) (node (lf 178127595151364) (lf 8560117993903508357140) (lf 178127595151364) (lf 178127595151364)) (lf 62129856946281) (lf 92368640737296))) (node (node (node (lf 11074117765) (lf 100067638165556) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 1062960575552520266) (lf 129205167038635) (lf 129205167038635)) (node (lf 16309182611) (lf 7674674288259443916838) (lf 16309182611) (lf 16309182611)) (lf 9445872513900345131228)) (node (node (lf 6346382602072256233604) (lf 1004417075240370184) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100617462112403) (lf 8560054936911655288840) (lf 100617462112403) (lf 100617462112403)) (node (lf 942183) (lf 8707746009480191049784) (lf 942183) (lf 942183)) (lf 3326247)) (node (node (lf 810733704834072708) (lf 860288694903832612) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 8707691942095406694412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449960523) (lf 3162467)) (node (node (lf 10773348927599370608644) (lf 1004410480989077554) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1712327) (lf 8560226080294565445652) (lf 1712327) (lf 1712327)) (lf 1153054011731837136) (lf 102264245534736))) (node (node (node (lf 11208417415) (lf 1490998) (lf 11208417415) (lf 11208417415)) (node (lf 7315234859) (lf 1044956072647655516) (lf 7315234859) (lf 7315234859)) (node (lf 2007237) (lf 8560118005998136262698) (lf 2007237) (lf 2007237)) (lf 2023663)) (node (node (lf 13892706443) (lf 1004400582834143244) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 8707691939896383438856) (lf 31339638579237) (lf 31339638579237)) (node (lf 7315693637) (lf 7674755369545411149892) (lf 7315693637) (lf 7315693637)) (lf 3506487)) (node (node (lf 14698127515) (lf 1062954526426628132) (lf 14698127515) (lf 14698127515)) (node (lf 1531963) (lf 8707908114877520871436) (lf 1531963) (lf 1531963)) (lf 13429734148749317144620) (lf 3285391)) (node (node (lf 10847144912192706764806) (lf 1004410481391730744) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1044949476048404616) (lf 7305676355290286866468) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 16846315699) (lf 94568469331996))) (node (node (node (lf 1138699) (lf 1966192) (lf 1138699) (lf 1138699)) (node (lf 95119165653132) (lf 7748263089678137262088) (lf 95119165653132) (lf 95119165653132)) (node (lf 50033349713947) (lf 8707908131370195288106) (lf 50033349713947) (lf 50033349713947)) (lf 3178761)) (node (node (lf 720655664502898824) (lf 1099000914021089292) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852171301) (lf 8707908112678497615880) (lf 7852171301) (lf 7852171301)) (node (lf 7047274567) (lf 9003074065242245660740) (lf 7047274567) (lf 7047274567)) (lf 3211591)) (node (node (lf 121506572230797) (lf 1004417077253636134) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389091373) (lf 6567806583544469602324) (lf 8389091373) (lf 8389091373)) (lf 1135039063399366828) (lf 3219847)) (node (node (lf 7046766631) (lf 909834889686761540) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 7674674287159932289060) (lf 1695823) (lf 1695823)) (lf 135805928259766) (lf 94569274638376))))) (node (node (node (node (node (lf 155653) (lf 9297978760649094119464) (lf 155653) (lf 155653)) (node (lf 7046766629) (lf 1004418178778546244) (lf 7046766629) (lf 7046766629)) (node (lf 43435743043599) (lf 8117450188125295378468) (lf 43435743043599) (lf 43435743043599)) (lf 2056315)) (node (node (lf 2885902347) (lf 138554572243056) (lf 2885902347) (lf 2885902347)) (node (lf 352295) (lf 6051198663690790535176) (lf 352295) (lf 352295)) (node (lf 138003407855819) (lf 9002839868166017318962) (lf 138003407855819) (lf 138003407855819)) (lf 3178765)) (node (node (lf 936836693155217544) (lf 860280997248581652) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134702591025331) (lf 7231790286609372577804) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577798375) (lf 9003074066341757288518) (lf 16577798375) (lf 16577798375)) (lf 3293515)) (node (node (lf 8117288054694580748428) (lf 1044940128051331110) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8388976669) (lf 8707628896098669903892) (lf 8388976669) (lf 8388976669)) (lf 925807) (lf 3441023))) (node (node (node (lf 4630585349) (lf 102266124582956) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 1044957722384859206) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448465) (lf 8707854084876131860516) (lf 14027448465) (lf 14027448465)) (lf 8389615733)) (node (node (lf 9887652990688889487364) (lf 860280996443275272) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583637521) (lf 9002749773083725561864) (lf 7583637521) (lf 7583637521)) (node (lf 138553297944732) (lf 8560235103986494619698) (lf 138553297944732) (lf 138553297944732)) (lf 3359007)) (node (node (lf 7748434236364146507923) (lf 1044957719029415956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 170428060852274) (lf 7231889365801174908940) (lf 170428060852274) (lf 170428060852274)) (lf 132506789404841) (lf 3539291)) (node (node (lf 1826967) (lf 990896932791222314) (lf 1826967) (lf 1826967)) (node (lf 5302181895) (lf 7674728321559367811092) (lf 5302181895) (lf 5302181895)) (lf 7584194641) (lf 6862963493724590800912))) (node (node (node (lf 1105927) (lf 113261777895476) (lf 1105927) (lf 1105927)) (node (lf 128654404575370) (lf 1004418179583852624) (lf 128654404575370) (lf 128654404575370)) (node (lf 2007251) (lf 8707755006783841157158) (lf 2007251) (lf 2007251)) (lf 1153060609204256988)) (node (node (lf 774704907479523460) (lf 1062954524547579912) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102816619585683) (lf 7674647250169005228040) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990885) (lf 8707773031077955321912) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 18790645768) (lf 1004411579561197604) (lf 18790645768) (lf 18790645768)) (node (lf 3825655861) (lf 8117450174931155845132) (lf 3825655861) (lf 3825655861)) (lf 15906726091) (lf 3178857)) (node (node (lf 125906229469349) (lf 945860937054306354) (lf 125906229469349) (lf 125906229469349)) (node (lf 15637995657) (lf 8707908119275567382548) (lf 15637995657) (lf 15637995657)) (lf 7852679251) (lf 138548129792016))) (node (node (node (lf 1140924421) (lf 119858981978166) (lf 1140924421) (lf 1140924421)) (node (lf 368653) (lf 1062977070374420584) (lf 368653) (lf 368653)) (node (lf 16443482261) (lf 8117450191423830261802) (lf 16443482261) (lf 16443482261)) (lf 17249050865)) (node (node (lf 1140973577) (lf 1004411577950584844) (lf 1140973577) (lf 1140973577)) (node (lf 7852171315) (lf 8560172030501967134728) (lf 7852171315) (lf 7852171315)) (node (lf 15906709733) (lf 8117504248913009967172) (lf 15906709733) (lf 15906709733)) (lf 3309885)) (node (node (lf 14698373275) (lf 1004396186532397094) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 6789140490831622602772) (lf 102816351084699) (lf 102816351084699)) (lf 132507057873069) (lf 3228021)) (node (node (lf 100066833784966) (lf 936853738202202168) (lf 100066833784966) (lf 100066833784966)) (node (lf 58829979607051) (lf 8560054952304818077732) (lf 58829979607051) (lf 58829979607051)) (lf 13724936101522781798452) (lf 102265050841116)))) (node (node (node (node (lf 1161938600137375748) (lf 1376296) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3825541129) (lf 1044957722250641476) (lf 3825541129) (lf 3825541129)) (node (lf 8781650092566125297862) (lf 8117459195324550135844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8255135803)) (node (node (lf 10403029131) (lf 138553095848026) (lf 10403029131) (lf 10403029131)) (node (lf 909351) (lf 7231790284410349322248) (lf 909351) (lf 909351)) (node (lf 9224371956933029609626) (lf 8117450195821876772914) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293453)) (node (node (lf 5570207763) (lf 860288693830090772) (lf 5570207763) (lf 5570207763)) (node (lf 101716973625493) (lf 9002677717688710758412) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040911015) (lf 8117513262709334491216) (lf 16040911015) (lf 16040911015)) (lf 3539279)) (node (node (lf 990879889489035404) (lf 1098983323579875366) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1423205655460020252) (lf 7453286327881157722132) (lf 1423205655460020252) (lf 1423205655460020252)) (lf 16175194347) (lf 6346382602065745772560))) (node (node (node (lf 2483200005) (lf 138550008840236) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 1099000917913403462) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 9003074047650059616292) (lf 1728595) (lf 1728595)) (lf 8389501021)) (node (node (lf 86321394720907) (lf 1004403881100640264) (lf 86321394720907) (lf 86321394720907)) (node (lf 63225878454323) (lf 8560036922513145774088) (lf 63225878454323) (lf 63225878454323)) (node (lf 23623073872) (lf 9003001997752602951730) (lf 23623073872) (lf 23623073872)) (lf 3178789)) (node (node (lf 99516339626131) (lf 1099000914557960212) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 8560090967907697573900) (lf 135802102669491) (lf 135802102669491)) (lf 15638241449) (lf 3375457)) (node (node (lf 10805813393) (lf 1062954526829281322) (lf 10805813393) (lf 10805813393)) (node (lf 13893165191) (lf 9002893894868871446548) (lf 13893165191) (lf 13893165191)) (lf 132507192107217) (lf 8855211853688846254096))) (node (node (node (lf 2617368583) (lf 113261777895476) (lf 2617368583) (lf 2617368583)) (node (lf 3020251173) (lf 1062963874087403600) (lf 3020251173) (lf 3020251173)) (node (lf 14832787605) (lf 8707908129171172032550) (lf 14832787605) (lf 14832787605)) (lf 2105583)) (node (node (lf 5301723147) (lf 860268902083624972) (lf 5301723147) (lf 5301723147)) (node (lf 837769598330101906) (lf 8707664918298619166728) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 133056612319460) (lf 8560280143281303289912) (lf 133056612319460) (lf 133056612319460)) (lf 3326257)) (node (node (lf 3959660571) (lf 1004417077119418404) (lf 3959660571) (lf 3959660571)) (node (lf 466985) (lf 8117459182130410602508) (lf 466985) (lf 466985)) (lf 16846250187) (lf 3342697)) (node (node (lf 1026915284316102788) (lf 1044940128856637490) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1908933) (lf 6789149506826970382372) (lf 1908933) (lf 1908933)) (lf 7718199347) (lf 8043708236831480463376))) (node (node (node (lf 9731907719) (lf 119859250413626) (lf 9731907719) (lf 9731907719)) (node (lf 7315234853) (lf 1099008066416705644) (lf 7315234853) (lf 7315234853)) (node (lf 2801734) (lf 8117459198623085019178) (lf 2801734) (lf 2801734)) (lf 3219847)) (node (node (lf 5435957257) (lf 1004418175020449804) (lf 5435957257) (lf 5435957257)) (node (lf 3825639461) (lf 8117504215927661133832) (lf 3825639461) (lf 3825639461)) (node (lf 15906676933) (lf 8117513256112264724548) (lf 15906676933) (lf 15906676933)) (lf 3178821)) (node (node (lf 1946378253) (lf 1004403883113906214) (lf 1946378253) (lf 1946378253)) (node (lf 1126004372998078634) (lf 8560027921910960783380) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 139104396091565) (lf 3252619)) (node (node (lf 126456052375686) (lf 1044940129259290680) (lf 126456052375686) (lf 126456052375686)) (node (lf 1486246157188947978) (lf 7231925407792333471780) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 16980549861) (lf 131951865233436)))) (node (node (node (node (lf 1138823) (lf 113260972589096) (lf 1138823) (lf 1138823)) (node (lf 101716168335525) (lf 1099000917779185732) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092016033906830) (lf 8117477209723059650596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980598971)) (node (node (lf 13624270987) (lf 860264503768612872) (lf 13624270987) (lf 13624270987)) (node (lf 368657) (lf 6125057697579801018376) (lf 368657) (lf 368657)) (node (lf 6241869853) (lf 8117459203021131530290) (lf 6241869853) (lf 6241869853)) (lf 3195157)) (node (node (lf 10403094675) (lf 891817739512496148) (lf 10403094675) (lf 10403094675)) (node (lf 828761849185206420) (lf 7453223273088327909388) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076870068535266164902) (lf 9003002014245277368400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227987)) (node (node (lf 1319055) (lf 860288695306485802) (lf 1319055) (lf 1319055)) (node (lf 21744091205) (lf 8707664924895688933396) (lf 21744091205) (lf 21744091205)) (lf 16040911055) (lf 8855139796094808195088))) (node (node (node (lf 10000343173) (lf 8855364991469339918380) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1004423676739420234) (lf 1400875) (lf 1400875)) (node (lf 1522279352254488594) (lf 9002776811174164250662) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 141304224719085)) (node (node (lf 95117487743109) (lf 1004411577682149384) (lf 95117487743109) (lf 95117487743109)) (node (lf 11289920813158069854226) (lf 7674611221371986198536) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 876645) (lf 7674728341350577111096) (lf 876645) (lf 876645)) (lf 3309861)) (node (node (lf 10537312389) (lf 1004396186398179364) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418983) (lf 7674674273965792755724) (lf 135801968418983) (lf 135801968418983)) (lf 8255283307) (lf 3490145)) (node (node (lf 10773348927599370633253) (lf 860288695843356722) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1630405) (lf 8560199058696801173524) (lf 1630405) (lf 1630405)) (lf 9445818464107210014928) (lf 100065222246416))) (node (node (node (lf 11208302727) (lf 8855419039062914973748) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 1062972121699680338) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810629) (lf 8707664936990316838954) (lf 1810629) (lf 1810629)) (lf 2056431)) (node (node (lf 9731956875) (lf 860278797688422412) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322962) (lf 7748461248061741924360) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7047258181) (lf 8117459212916736180292) (lf 7047258181) (lf 7047258181)) (lf 3326259)) (node (node (lf 10537361555) (lf 1004423674189283364) (lf 10537361555) (lf 10537361555)) (node (lf 101717040857256) (lf 8560280119092047478796) (lf 101717040857256) (lf 101717040857256)) (lf 1941613) (lf 3260781)) (node (node (lf 3691323431) (lf 1098983324385181746) (lf 3691323431) (lf 3691323431)) (node (lf 1712265) (lf 8707610890496253411364) (lf 1712265) (lf 1712265)) (lf 16577880275) (lf 6641584557038233780252))) (node (node (node (lf 11342520453) (lf 9298140900131284402234) (lf 11342520453) (lf 11342520453)) (node (lf 130303739125925) (lf 6789032397843495747592) (lf 130303739125925) (lf 130303739125925)) (node (lf 51133398278171) (lf 8707809052178392956970) (lf 51133398278171) (lf 51133398278171)) (lf 3318163)) (node (node (lf 88520417976457) (lf 1062954524816015372) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864357) (lf 9002956938666584981512) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003074085041038983332) (lf 9003002007648207601732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293509)) (node (node (lf 6241361933) (lf 909832139229970470) (lf 6241361933) (lf 6241361933)) (node (lf 3959857181) (lf 6567788569145960087572) (lf 3959857181) (lf 3959857181)) (lf 1080994218402152620) (lf 3506553)) (node (node (lf 57727112241189) (lf 1099000916973879352) (lf 57727112241189) (lf 57727112241189)) (node (lf 128656686538890) (lf 8560090981101837107236) (lf 128656686538890) (lf 128656686538890)) (lf 1135041812513980596) (lf 8043708243428550230044)))) (node (node (node (node (lf 1089541) (lf 98967589650476) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 1004418178912763974) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434513) (lf 8560226089090658467876) (lf 62127843434513) (lf 62127843434513)) (lf 16846250171)) (node (node (lf 7453250302387237781643) (lf 860277697908342792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 925713) (lf 7674584199774221926408) (lf 925713) (lf 925713)) (node (lf 16980353243) (lf 9002920932959310135346) (lf 16980353243) (lf 16980353243)) (lf 3375385)) (node (node (lf 14161207443) (lf 1004417076045676564) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296204436) (lf 8707601870102859120652) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7584161893) (lf 8707908158857985982556) (lf 7584161893) (lf 7584161893)) (lf 3490135)) (node (node (lf 1269903) (lf 891817740988891178) (lf 1269903) (lf 1269903)) (node (lf 178127595151364) (lf 8707691946493453205524) (lf 178127595151364) (lf 178127595151364)) (lf 62129856946257) (lf 92368640737296))) (node (node (node (lf 13221601413) (lf 9297978767246163886132) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498123) (lf 1062972121162809418) (lf 129204227498123) (lf 129204227498123)) (node (lf 133605361344659) (lf 8560118003799113007142) (lf 133605361344659) (lf 133605361344659)) (lf 1153060609606975724)) (node (node (lf 702640716170477700) (lf 1004418174752014344) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133602945179827) (lf 8707628889501600137224) (lf 133602945179827) (lf 133602945179827)) (node (lf 942187) (lf 9002893914660080746552) (lf 942187) (lf 942187)) (lf 3162411)) (node (node (lf 12282159251) (lf 1004403882979688484) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 9002839847275296391180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8255266891) (lf 3195235)) (node (node (lf 99517413531813) (lf 891817741525762098) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638077639) (lf 8707800032884510294036) (lf 15638077639) (lf 15638077639)) (lf 1153054011731804368) (lf 8855274904083629555728))) (node (node (node (lf 13356032135) (lf 113261912113206) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 1044957723861254236) (lf 59926403964941) (lf 59926403964941)) (node (lf 1613973) (lf 8707691958588081111082) (lf 1613973) (lf 1613973)) (lf 2023647)) (node (node (lf 13892706439) (lf 860288693293219852) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579221) (lf 9002839845076273135624) (lf 31339638579221) (lf 31339638579221)) (node (lf 7315693605) (lf 8117477227315245695044) (lf 7315693605) (lf 7315693605)) (lf 3522871)) (node (node (lf 12550627475) (lf 1062972118612672548) (lf 12550627475) (lf 12550627475)) (node (lf 3959840811) (lf 9003056020057410568204) (lf 3959840811) (lf 3959840811)) (lf 13429788193594314407980) (lf 3457393)) (node (node (lf 100616656707719) (lf 891817741928415288) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 7453250307880231714852) (lf 1663051) (lf 1663051)) (lf 16309182643) (lf 8043555121041219354652))) (node (node (node (lf 2885787659) (lf 2064508) (lf 2885787659) (lf 2885787659)) (node (lf 129753983303844) (lf 8117197971152999383048) (lf 129753983303844) (lf 129753983303844)) (node (lf 67626072694811) (lf 9003056036550084984874) (lf 67626072694811) (lf 67626072694811)) (lf 3211529)) (node (node (lf 7674566190327676371080) (lf 860277698713649172) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7852171285) (lf 9003074032256896827400) (lf 7852171285) (lf 7852171285)) (node (lf 7047274535) (lf 8117504250012521594950) (lf 7047274535) (lf 7047274535)) (lf 3293511)) (node (node (lf 88521223348365) (lf 945860936248999974) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389091357) (lf 7231889370199221420052) (lf 8389091357) (lf 8389091357)) (lf 1957999) (lf 3391869)) (node (node (lf 57728185999399) (lf 1004413780731969604) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523139655) (lf 8560118002699601379364) (lf 44535523139655) (lf 44535523139655)) (lf 7852597305) (lf 6715425583125804515368))))) (node (node (node (node (node (lf 90119) (lf 102265856147496) (lf 90119) (lf 90119)) (node (lf 31338833158153) (lf 990899682979577924) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920481182758551566) (lf 8560172045895129923620) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8389615707)) (node (node (lf 5033385995) (lf 119860592590926) (lf 5033385995) (lf 5033385995)) (node (lf 352271) (lf 6272559592575707807752) (lf 352271) (lf 352271)) (node (lf 9224371956933029675210) (lf 7453367409167124955186) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195149)) (node (node (lf 1204243) (lf 1004396185324437524) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 7453151215494289850380) (lf 99517816152213) (lf 99517816152213)) (node (lf 15638257863) (lf 9002947967751213940810) (lf 15638257863) (lf 15638257863)) (lf 3359055)) (node (node (lf 990879889489084564) (lf 1044957720237375526) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1423169371576303644) (lf 9002776801278559600660) (lf 1423169371576303644) (lf 1423169371576303644)) (lf 7449960527) (lf 3506559))) (node (node (node (lf 1409392645) (lf 8043618180232095678508) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160329) (lf 1062958376529264710) (lf 128105521160329) (lf 128105521160329)) (node (lf 132505178595473) (lf 9003001990056021557284) (lf 132505178595473) (lf 132505178595473)) (lf 68727329366109)) (node (node (lf 9887652997286160605194) (lf 860285394489851912) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1369155862324903952) (lf 6272640657369000624136) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 1827035) (lf 8707809056576439468082) (lf 1827035) (lf 1827035)) (lf 3440927)) (node (node (lf 1220629) (lf 1062954525352886292) (lf 1220629) (lf 1220629)) (node (lf 170428060852262) (lf 8560054939110678544396) (lf 170428060852262) (lf 170428060852262)) (lf 15638257833) (lf 3244381)) (node (node (lf 1564815) (lf 1004423674591936554) (lf 1564815) (lf 1564815)) (node (lf 6912794631) (lf 8117450179329202356244) (lf 6912794631) (lf 6912794631)) (lf 7584161873) (lf 94567664025616))) (node (node (node (lf 1006706695) (lf 119858847760436) (lf 1006706695) (lf 1006706695)) (node (lf 1053944578930204810) (lf 990906280049344592) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1728661) (lf 8560226090190170095654) (lf 1728661) (lf 1728661)) (lf 25636585582)) (node (node (lf 139279) (lf 1062972116733624328) (lf 139279) (lf 139279)) (node (lf 133603213631667) (lf 7748434226463977652232) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925351) (lf 8560226100085774745656) (lf 1925351) (lf 1925351)) (lf 3211569)) (node (node (lf 18790940692) (lf 909832139095752740) (lf 18790940692) (lf 18790940692)) (node (lf 3825655849) (lf 8560172032700990390284) (lf 3825655849) (lf 3825655849)) (lf 15906726059) (lf 3211625)) (node (node (lf 125906229502117) (lf 1004418177570586674) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712325) (lf 9003056024455457079316) (lf 1712325) (lf 1712325)) (lf 7852679219) (lf 113259361976336))) (node (node (node (lf 2751602697) (lf 131953610063926) (lf 2751602697) (lf 2751602697)) (node (lf 892973) (lf 1099005865245966440) (lf 892973) (lf 892973)) (node (lf 16443285653) (lf 8560172049193664806954) (lf 16443285653) (lf 16443285653)) (lf 17249042672)) (node (node (lf 1140957193) (lf 909832137485139980) (lf 1140957193) (lf 1140957193)) (node (lf 29140480991253) (lf 8707745983091911983112) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443580645) (lf 8560226106682844512324) (lf 16443580645) (lf 16443580645)) (lf 3326269)) (node (node (lf 8043618171440365453450) (lf 860285396503117862) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 7231862348601457147924) (lf 138001260109995) (lf 138001260109995)) (lf 139104127639725) (lf 3277173)) (node (node (lf 126456052383911) (lf 945860937456959544) (lf 126456052383911) (lf 126456052383911)) (node (lf 1486246157188972619) (lf 8707628904894762926116) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16980549875) (lf 9297996768450533867548)))) (node (node (node (node (lf 1106053) (lf 113260972589096) (lf 1106053) (lf 1106053)) (node (lf 7046897705) (lf 1062957277017636932) (lf 7046897705) (lf 7046897705)) (node (lf 8191291231262545068174) (lf 8707755005684329529380) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16980599027)) (node (node (lf 11476770955) (lf 138554572243056) (lf 11476770955) (lf 11476770955)) (node (lf 909327) (lf 8117233999950018412552) (lf 909327) (lf 909327)) (node (lf 9224371956382669815962) (lf 8560172053591711318066) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326221)) (node (node (lf 5570256915) (lf 1004403881905946644) (lf 5570256915) (lf 5570256915)) (node (lf 134702591025317) (lf 6272631652368769122316) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577781959) (lf 9002956978249003581520) (lf 16577781959) (lf 16577781959)) (lf 3211601)) (node (node (lf 19193348110) (lf 1099000915765919782) (lf 19193348110) (lf 19193348110)) (node (lf 1564859) (lf 7674647256766074994708) (lf 1564859) (lf 1564859)) (lf 16175194343) (lf 6862891436130552741904))) (node (node (node (lf 4630683653) (lf 113261241024556) (lf 4630683653) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 936859785985917002) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7718264915) (lf 7305676356389798494246) (lf 7718264915) (lf 7718264915)) (lf 14020088513050675347548)) (node (node (lf 95117487743115) (lf 882810539452432392) (lf 95117487743115) (lf 95117487743115)) (node (lf 63225610002451) (lf 6567806576947399835656) (lf 63225610002451) (lf 63225610002451)) (node (lf 2883676) (lf 8707908135768241799218) (lf 2883676) (lf 2883676)) (lf 3195173)) (node (node (lf 10537312403) (lf 860278799299035172) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 8707664920497642422284) (lf 101717107859607) (lf 101717107859607)) (lf 16175145129) (lf 3408225)) (node (node (lf 10805805200) (lf 1062972119015325738) (lf 10805805200) (lf 10805805200)) (node (lf 15503777927) (lf 8707754996888236507156) (lf 15503777927) (lf 15503777927)) (lf 141303419347177) (lf 6715425569931664982032))) (node (node (node (lf 4764852231) (lf 131953475846196) (lf 4764852231) (lf 4764852231)) (node (lf 368683) (lf 1099000918584492112) (lf 368683) (lf 368683)) (node (lf 16443400389) (lf 9003074048749571244070) (lf 16443400389) (lf 16443400389)) (lf 2105567)) (node (node (lf 122887) (lf 1004384090159480844) (lf 122887) (lf 122887)) (node (lf 1089973376620331187) (lf 9002812823478508863496) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1876069) (lf 9003002001051137835064) (lf 1876069) (lf 1876069)) (lf 3162419)) (node (node (lf 6107144219) (lf 945860936114782244) (lf 6107144219) (lf 6107144219)) (node (lf 101717107974313) (lf 8560181039900245147660) (lf 101717107974313) (lf 101717107974313)) (lf 16846250155) (lf 3178861)) (node (node (lf 1026919682362613892) (lf 1044957721042681906) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1613961) (lf 7674593222366639472676) (lf 1613961) (lf 1613961)) (lf 16577896691) (lf 8855364976076177129488))) (node (node (node (lf 11342520455) (lf 131953878499386) (lf 11342520455) (lf 11342520455)) (node (lf 59926403915789) (lf 5460866824533992112136) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794139) (lf 8560226092389193351210) (lf 1794139) (lf 1794139)) (lf 3260675)) (node (node (lf 10035389073414974177288) (lf 1004423672578670604) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3825639445) (lf 8560226073697495678984) (lf 3825639445) (lf 3825639445)) (node (lf 15906676901) (lf 8560235113882099269700) (lf 15906676901) (lf 15906676901)) (lf 3195205)) (node (node (lf 1946329101) (lf 882810541465698342) (lf 1946329101) (lf 1946329101)) (node (lf 1126004372998078618) (lf 8707601874500905631764) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 139104127590573) (lf 3375481)) (node (node (lf 1384489) (lf 1062954527768805432) (lf 1384489) (lf 1384489)) (node (lf 120410416439435) (lf 7305712384087305895972) (lf 120410416439435) (lf 120410416439435)) (lf 139104664461493) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 1004413780866187334) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 8707773020082839044132) (lf 1712209) (lf 1712209)) (lf 16846315739)) (node (node (lf 11476885643) (lf 1004379691844468744) (lf 11476885643) (lf 11476885643)) (node (lf 925741) (lf 6272631650169745866760) (lf 925741) (lf 925741)) (node (lf 68725718605853) (lf 8707755013380910923826) (lf 68725718605853) (lf 68725718605853)) (lf 3277077)) (node (node (lf 12013707411) (lf 1004411578487455764) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319140) (lf 7674584201973245181964) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1908841) (lf 9003056057440805912656) (lf 1908841) (lf 1908841)) (lf 3293523)) (node (node (lf 1564833) (lf 1004403883382341674) (lf 1564833) (lf 1564833)) (node (lf 21743837188) (lf 9002812830075578630164) (lf 21743837188) (lf 21743837188)) (lf 1080995317913796814) (lf 6346436645261274316816))) (node (node (node (lf 11074084997) (lf 9298140892434703007788) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380184383498) (lf 1044946177043005514) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16309248211) (lf 7231925408891845099558) (lf 16309248211) (lf 16309248211)) (lf 141304224653533)) (node (node (lf 95118293082253) (lf 909832137216704520) (lf 95118293082253) (lf 95118293082253)) (node (lf 11289920815357093109778) (lf 7748398197666958622728) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 942181) (lf 8117450199120411656248) (lf 942181) (lf 942181)) (lf 3326245)) (node (node (lf 12147990677) (lf 860285396368900132) (lf 12147990677) (lf 12147990677)) (node (lf 135801968418967) (lf 7748461250260765179916) (lf 135801968418967) (lf 135801968418967)) (lf 7315742795) (lf 3514795)) (node (node (lf 10773348923201055662084) (lf 1004403883919212594) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 15637995717) (lf 9002920916466635718676) (lf 15637995717) (lf 15637995717)) (lf 1153054011731837160) (lf 9297978747454954586128))) (node (node (node (lf 13355786375) (lf 102266795671606) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 1098993770618060882) (lf 59926403964965) (lf 59926403964965)) (node (lf 2007261) (lf 9002812842170206535722) (lf 2007261) (lf 2007261)) (lf 2056415)) (node (node (lf 9731956871) (lf 1004393985764278284) (lf 9731956871) (lf 9731956871)) (node (lf 1482805) (lf 8117396129536604045320) (lf 1482805) (lf 1482805)) (node (lf 7047258149) (lf 8707755023276515573828) (lf 7047258149) (lf 7047258149)) (lf 3359031)) (node (node (lf 10537361547) (lf 1044940127917113380) (lf 10537361547) (lf 10537361547)) (node (lf 12416630952) (lf 8707854071681992327180) (lf 12416630952) (lf 12416630952)) (lf 13429788193594314408036) (lf 3309933)) (node (node (lf 3691307015) (lf 1099000916571226162) (lf 3691307015) (lf 3691307015)) (node (lf 15638077577) (lf 6789167521225479897124) (lf 15638077577) (lf 15638077577)) (lf 16577880243) (lf 92369446043676))) (node (node (node (lf 11342585993) (lf 1687630) (lf 11342585993) (lf 11342585993)) (node (lf 130303739125901) (lf 7231754255613330292744) (lf 130303739125901) (lf 130303739125901)) (node (lf 67626206978123) (lf 8560280135584721895466) (lf 67626206978123) (lf 67626206978123)) (lf 3326211)) (node (node (lf 114908697043081) (lf 1062972117002059788) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864341) (lf 8707854069482969071624) (lf 64325255864341) (lf 64325255864341)) (node (lf 1892455) (lf 8707908145663846449220) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 86322065875085) (lf 1004413778718703654) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389091381) (lf 8707610881700160389140) (lf 8389091381) (lf 8389091381)) (lf 1135039063399415980) (lf 3539321)) (node (node (lf 3825541159) (lf 891820491177246788) (lf 3825541159) (lf 3825541159)) (node (lf 128657491845258) (lf 8707664933691781955620) (lf 128657491845258) (lf 128657491845258)) (lf 16577880247) (lf 9298239962830412316700)))) (node (node (node (node (lf 872488965) (lf 100067101294636) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 990900782491205702) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965201) (lf 8707800041680603316260) (lf 7583965201) (lf 7583965201)) (lf 16846119099)) (node (node (lf 1155085) (lf 1004392885984198664) (lf 1155085) (lf 1155085)) (node (lf 3020234769) (lf 8117306057544056471560) (lf 3020234769) (lf 3020234769)) (node (lf 14832853149) (lf 7748569357542543196210) (lf 14832853149) (lf 14832853149)) (lf 3424537)) (node (node (lf 12013756563) (lf 1004418175557320724) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9002749775282748817420) (lf 1499191) (lf 1499191)) (node (lf 7584161833) (lf 9003056064037875679324) (lf 7584161833) (lf 7584161833)) (lf 3539287)) (node (node (lf 1564827) (lf 1004411579963850794) (lf 1564827) (lf 1564827)) (node (lf 1876165) (lf 9002839851673342902292) (lf 1876165) (lf 1876165)) (lf 7584211049) (lf 8855193839290336739344))) (node (node (node (lf 11074183301) (lf 102266661453876) (lf 11074183301) (lf 11074183301)) (node (lf 129205167022219) (lf 1098989372571549770) (lf 129205167022219) (lf 129205167022219)) (node (lf 133055538421906) (lf 8707691956389057855526) (lf 133055538421906) (lf 133055538421906)) (lf 1153060609606975708)) (node (node (lf 774698310208405636) (lf 1004423672310235144) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816485367955) (lf 9002776794681489833992) (lf 102816485367955) (lf 102816485367955)) (node (lf 1594336947366314084) (lf 7674737348549831868472) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3244331)) (node (node (lf 12282159239) (lf 882810541331480612) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 7453367388276404027404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7181262891) (lf 3228003)) (node (node (lf 95119098552453) (lf 1004411580500721714) (lf 95119098552453) (lf 95119098552453)) (node (lf 14027382921) (lf 9002947938064399990804) (lf 14027382921) (lf 14027382921)) (lf 1153054011597586640) (lf 1179664))) (node (node (node (lf 7305658333200028598407) (lf 131953610063926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 368677) (lf 1062972122370768988) (lf 368677) (lf 368677)) (node (lf 2007189) (lf 7453367404769078444074) (lf 2007189) (lf 2007189)) (lf 1958111)) (node (node (lf 927820697673220230) (lf 1004403881369075724) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64325255864371) (lf 7453367386077380771848) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852564549) (lf 8707773037675025088580) (lf 7852564549) (lf 7852564549)) (lf 3178813)) (node (node (lf 14698111123) (lf 1098983323445657636) (lf 14698111123) (lf 14698111123)) (node (lf 3959840795) (lf 9003074034455920082956) (lf 3959840795) (lf 3959840795)) (lf 13429788191944845590572) (lf 3482023)) (node (node (lf 127005875314855) (lf 1004411580903374904) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829979639883) (lf 7674611236765148987428) (lf 58829979639883) (lf 58829979639883)) (lf 9224480056519836713138) (lf 98966515908636))) (node (node (node (lf 5033271307) (lf 131955220676686) (lf 5033271307) (lf 5033271307)) (node (lf 1062944631225090188) (lf 8559919828922833928200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12765696388745191309338) (lf 9003074050948594499626) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3227913)) (node (node (lf 936828446616682632) (lf 1004392886789505044) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987297813) (lf 6272559594774731063308) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449927751) (lf 9002947965552190685254) (lf 7449927751) (lf 7449927751)) (lf 3162443)) (node (node (lf 121506840682637) (lf 1004418176765280294) (lf 121506840682637) (lf 121506840682637)) (node (lf 3557138461) (lf 7453250299084138692628) (lf 3557138461) (lf 3557138461)) (lf 7584211051) (lf 3416479)) (node (node (lf 57727112241161) (lf 936856487451033668) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806795) (lf 8707691955289546227748) (lf 61028331806795) (lf 61028331806795)) (lf 25233883240) (lf 98967321215016))))))
set_option maxRecDepth 524288 in
private def p32102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3a341c6e90d051b5637486d48ce71cac339468d8e561a3238bc72b0e2d1d763af875c8e131d7c384471b8ee61c6a3b3c77f0ef91cfe3c1873e8cef1e0c33b47218f061c8238cc7830e311c1e3c187068eb71d6c3b347298eb61ca2371c75b0dc51c9e3b687268e231db438847038eda1c0a370c76d0dc11b263b686c88d131db4344470f8ef61c3a363c77b0d8d1cee3bc873a8cd31de433447138ef21c4a323c7890c8d1d0e3c386468e831e14323473f8f02191a25fc73f097d1cf639e84be8e771cec25f46ab8e8612fa354c741097d063e354818e8d4f1aac0c746a58d4e063a33bc6a5031d003633b800c8ce719cc006466f8cde0032334c669001938ce2538e329c530e3c7144d61894e358270bc2171c2d383e1c78e0e9be314fc6f84dd18bba37426c6c4dd1b1936c62538db09ab30e3c6ac4d478942351a69bc03f1a6d10562548414890f129c243440f8952103a206c4a90819104e254841286770e4419d433f87220cfa1a0c39106810dce1c7837286db0e3c1b6436b871e0daa19cc39106710cf61c8833c891f129c247448b894e122a244c4a709111236253848c9c3313bc70c4ddf89e2377a726c3c701fd392e08582b51c93376c0954e379c6e040a723c1471c8b1cc434fc7730d3d390e0958de70735390636d871d8e6e1c7236cc7730db138fe0f281e7001e13040e74e3d873638ee37a87689c731a643b44e3780b207a271ac5630ad21332719c1631ac138c602e8513076138be30a860f05a934be0b08d2e9c5b0a7c15087c29c5713040e64e298c2a0db2713c58f0b1a1332712c7310ee31dcc3b84e23869a0d244014a8f951e05cc0ba8a6e951f2a3c0b78a7c9c4314242984de589e6379270fc1570162060a70ec6650ada18f270dc5510999386601d827903990dbe1c7836e9c2f00dc70ac05500f11b0e37486c29c2705841b84e118a2214343314e0f8c2a0dba706c53904b6363a6d6c6651b59382e27781cd0ace1332704c74b0d031cac3404e078a12079a1b8c38f06e138161c7861506e1380e0d680b702013806278830903a12ca6133824f165137fe03e8236873b09741ce4dfd89aa0e6a6fdc215067a07b253ac0eb01da29d26fcc34b069220ea6fbc03f0275222e4458493111d352e29f8d4b1be137d601583989be70e3c2e885d306d937c60448236873b136c29c807d005608dc35e839c8deb1cac37a4def89e601040e74ded89e217d234cc72b0d3137ae01d81c89bd300ec0e84de78dee1a6e374869a9bcb01040e64de3898e13243104d438a26350a6f0c0b70162191402c801a9bbf0c4c6eb439989b60e626eec4d90c52157a6edc1050d251b3e25483b0820b1de436740ff820a065407f4dd9861a375e01f81ce9bab375427084dd19f5375660484d91815374e6e98ce909be34626e9c4d909b633aa6e8c123087d373e33e86ee9b9b13a40e64dcb804a0e626d9c4a91b6625ea6e4c01b1a920b2419e4dc789d237161398dc3807607326e0c09107e536fe20f84190f8d1b163c186c49b7b184430784cc818b15242cb40c1818200440624dbb81220fd26dcc54d07e2185c2664db789ce14c26dac09107ed36ce02e83b09b63185c21b848a8e6b1cdc39a4daf8072353400d4dad8b1a198a0c6c4a7071e187c331418b831606440c64d8f897e363c2af4dab85d636a6085812a9b4f135c0dc4da5836e368e03486af0cfb1dec33e4da181ee02f26cfc6150cc536763a986b09b371c643c1869c9b33082c0db4d978c4e157a6cac66b0dd9364e102824d036d364625f8d8f8e9e1de439d4d8d805209bc0dd4d8b8a6e156a6c4c2fb04a606ea6c3c53904ba156a0bec0bb02ee05f40d54d858732360e2af8d818de21d4e3b687529aff0bec6bec6290bc91af66be86bc8ce319c43b385e49afb1de43764d7b82e202a26bcc4df1aef00bc1ce4d758b5e16ac3314d73821a04aa6b8c18f095e1a943c1872c9adf17146b6c10d086935ae09586b30d2f1d6c34b4d6982e202aa6b3c14b1acb180c6b1c6a10e6e1dd236bc3270c061b5c3c1876e9ac3184c2454d5f89d2072a2b0c0910a8a0fd425484130c9a19542d5863f0ae115762b084b50ab916fe6a6813a8b7316e432685be9abb14dc2af4d5b8aa2026c1fa4d598c3a0db26a6c115022606aa69bc30d042a0722693c6cf0ef21d82322c17702fa02c40d581131a4d190e32186490c89349e05e801b02ee05f46934705861634da35dc0031a99104625484108cf319e435d46fd8e561bf237fc7050d791be63bc86fe8cd719ac37c4d4f800a0b946a74d578df21de43a24d558ef21af26a9c6fb0e01317e29c853718bd3546000874789f60ea2336c66d0e8d353e1ae85c7056d1bee33686fa9a9b14dc1f54d4b87d619d436047058ef21d3a33ac6750e091ae63bc86b88d7f1b44348c76d0d7d15ee3af86908aef15ec26185769a9304fc09e801a9a8f184c0ad848a9a8b16ec27285bc9a8701740f54d41860634fe08b82d09a7b01ac038801a9a772ce40738ad69a73169c2d28cd09a6f045c2e982d09a6b064c0cd81889a6706540ce81889a630ca41a94c8199020b641768bf09a5f1944324823906e12fae5f582f105b20bb45fc4d2d8ca219240ac836e97d734b417282fb17d534b660082e1190934ae2d285a7195d320664082e117f534a602c8d2780b606aa692c2150505) (ReplayFast.packedGroup 6 0x2284011820303661acc37186ad1aaa069c0cb80390f1a25bc4b1827d06ba13941c38df1071205a44ba8623012215146dd8571017a109c081496f8f1a3c8416b81c7125e2284011820303661ac43a98517071e09dc04789890492137479784c7098625bc7a58f49100d3d2e2ac85990a613d261be862d0fae06044c0496f838e262479086590ca20e441148311131a18f431486d710c11e361c788231e4a3c7a0e3c96f038e1e344b58391103f0d2440f496f838e25bc792824f12c53c961c78f2492df23540e38f21032e067c4b78f4906263d2a7a4c1c711aa25bc0cb819f1e923d2e480818302de1f6a7a4c98d0f1a25ac01f8f490bfa26127a4c1c711aa25bc0d381971b9a089445080fb1e83039c3d3496f84e209647a3478d838e3c840d38197033e0c3c180830d131a259c4808f4111aa060c0b78f4912de379411088a101f60994073878c9e9305bc2e3810b1e420b5c39186930d2e041437982b71bea0d747a3c9891e86258a7a0cf210602259c18781c7071e3d041118f3f1e86258c7a2c24f06ba208a7a1c38f1d093cfe4c2898d0cb219843288f3e9e8300ec790830f131a071c32c86610ca2373470c89851e7f16dc4c4863d0b463cf631482671071071e7908659071e19440de81c71e7a371470c896313123cfc4b5830f0602263431e89670c520d744384f3f9e7a3c840e381bd1b8a258c70c838f0cc219447a0830912ce0d744038299053608343dc8f3f10dd3d064c486590cc219444c6863d0c52204c14c829b041a1f144428f3f914203dc2dd4f3d9e4206f479e8f3f12d6240446a8197033e0e440b781830fae0d1c3f14f3f9e7a240446a8f21037a19641c78197033e0c3c1808183131a259c0b787d70fca0d7414d89630fda09d470e89890c521fba79ecf21060e259c186896b06260e3c1c88f3d1e7e09d44b1835d068e215a79fc96b131a19643288391131218f4314834710c13cf6790830712ce0c4c4c681bd0cb20e3c328880706ba258c13a89890c7a18a44094f3b89a23ce62d1855a9e6f174c1674f3589de09e46f44f3380fa02a2798c4db1b093cbe1c785330a6e092404d89749e5b0d7429c8dfe9e570d7415b4f298d121ac2793c39106a53c9604782409e470e446fc4f1b80623c6a790c39106a637e44b54f1f86ba258a78ec4e31e370f344b74e419c8211b278cc0371e2f13c40e74f1587223c4e02a81e49a97109c6a54f118c121cfa787c0311d2b0e5473d81b68bb7176c74a4f0d9732332c17f8bfa9e1700b40d94f098c96196c2db470981921c242584dcf9b9e0e5a783c1470d3a1a7c35087190e621dd423684b10c060e8c20b851707b53c160b2861f09153c0e06a80d700353c062fc83409dff1adc3554efd8552178418d4efb89c60e6a77cc20f040230a256ccad90422080c5fe4ad995b2081454d47398e621dc430146dd8962048436e87389def352400d82bb06793bd615f836e9b5f023c6d74ef3811e030a778c3d304653bbe1a48e4482430d24193411d824204740d54eed801e00540614eeb871e05640d54ea981ba16447544ee982b20dc26a2c6490c3218746a284cc9dcf0ee41db822c9dcb0c1c7494ee385ae3b445f54ee1811e3b7e2a382449dbb05647074edb831e1b6c1924d939b2612c276cc4eb0be93b5e02481da9dab0eec20a4ed3827a0ce2384c4070e121cca768c11705993b3e36e86469d9b05640c34ecb802e04ea764c6a502951c36353870c9d8f1df426646a58d3e1a9205dc03901753b16336873c8d831a643604ec387363b060528ebf8d1e1bda75ec66d0ddd3aee03081d30a2e08c275cc18b1a66062407e803500da3a7a75bc3d90b793ad630e823b06e13a5e1c78e969d6706740814eb1882e03fa757c56d0b753ab60b2836e9d4708e47514eab89de0742754c3ad08253a9e73d839a9d4b1c6439684b09d470b1400d4ea182aa055c69e4e9f82aa055c00d4e9d82b2381274dc64b0ca6190274cc68f0eb13a5e30c836f1d2b175c3314e93807e0742748c66d0d5d3a3e01580a89d1b0f541184e8b8a9e0922744c61d06e13a1e33486ad03753a162a382429d071d0438d846c9c8b12c4722814a9d030cfc6fc47518cda1d4273fc06103a608b273ec1b91cf71adc37b4e7980e202d407f4e779a920cfa204c0d3081139d630f848e9ce714bc2de4e718ad61332737c0b5015e006a736c039017939ae06b81029cd301dc07f4e67882e399629785b89cc701540f44e61878a040a72fc50903d1397627781ca9cb7056c2464e59833a03f272bc14f092e181c23f4e5582ca187c24647258d461c92729c037039d394604880c29c9f184c2464dfb8cd21bb26f0c0371b55372637a86a88d871b0c3554dad807e36ae27481ce9b2f1cfc3964d938cee1cb26c4c3b107b535fe27285309ad3063c3a14d4b8b22104a594c4e51c411e2601b81c88f0f12642574785885216e23c1c1230bba0b4a2b0c4e50ac11e0601c8de082fb00e40be477f9bf607a23bec3911b911dee1328b288ef3009c6b4477389c235fa3b6c4d91b2d1b5e1a486d68ebf00946fe46118c2236b239bc0891a951cae2708d888e4700bc6d546eb89ae364a353c6eb0d4d1b7637586dc8d471bac351418f8e6e063a385c7370e151ba639b87228d431cdc350400d8dd20032373c6e90dcd1b3637486cc8d6f1ba435b468f8dd2)) (q (ReplayFast.packedGroup 6 0x19ac7b4c6ed07353d9e01882ad04c63d2a37dc2ab00620ab439e86ab0df61adc3c681ef1ecb098c0db478d92d60e440f281e71e2a011400a84c7116622dc1fa83fb0e8d0aae01882ad0a6e098c3c682ab10b3102c35442ad92d60e4427b84fb03da015445942ab871e0e4415682ab10b13d8e330865112b63d762db8a438b4621ea2cdc96b071e0e442cd81ef041607940f3893f1286256c0228015098e13dc012824912660abc4a383f507f61d1c33586ed1b950abe29c838f072202241cd86ed0e7619a415882af10b1166e4b5859b13ee250c018839b0dee1adc7ae459b948624fc4ad8a2f0b36251a517c02509f6012c29b839b0dda28bc377459b89f63d4c49985391eb61d2c35485210b9a172c2cd8a1a9ec3131c0f64f5b804a102a521c4fb009625ac33081a700463d6c5078f5d14861ab435a86af133219ac340866d1ea61d1c0348521082a3d7e0708599083a10ac4ff4f5d85c2369a7adc0231eb313ec025875f0dee1bbc34186b70cda3d5e03481b7054614827aac4fb1e913d4e1c78f4d8aa2026c1244f4b836e3d263578f478cda291e2d18520948713ec025853904ae06dc35686af145f19ac39d866d0e8e17342e585210b06286e235871d0e8525f601182e91b4d25be27d866b0e761d1c29f853907f60fd451d49639d221482147c5390e75054e14780cb12d60f3c45983c7034e1984209844308aa25bc4b18153116d21ce29f83ea90c708546ec428f819625ac33081a7078e104c4be83c7079a032c4b58391088611544b7886302a6287c50d847110ca3904090415390f2032c4b581a70cc2104c147815290c728bc51b80610cc2069c32881970b7a040c07685a70f910a3e1fe8a4282a70e3c1c8887310c6054c30681210db61b640c7828f0e81290e523847114853cfe1fe87c69e43132416a4f1f92ae08544f6498d81a6063a4c4c241132126161218990930319cc35a497d92c625be32c819f08861154245496b8722259e289805d03d9258e1c883f107e624be263801503d924062a28db491ab005405e47b989c61e3601880ce88171bd41cd438780fe3d2a0e3c40b1ab5033e75381ba8197071c49780cf130a135c79082d71e921ee401681bb0d6a1a647a688d50196259c0e3892f019e261426b8f2105ae3d243dc802d03761ac43a9838f0f1a0e1c1ae896304ee023c12489890a663ce21c3c1c70f723c8406589671202263449780cf130a135c16b8f49005a06ec35986e30d5a04147a682b7070e17340b9897d08962602065c901131a033c4c281c7125e3c841c7830512d60824065896e91ab23544bcc16f0255032e0e3892f019e261426b8f2105ae3d243dc802d03761ad434c8f4d025624044c681c7125e033c4c284d71e420b5c7a487b9005a06ec35a837d019525be11588069203071c49780cf130a135c79082d71e921ee401681bb0d661d6c35a8699024e0e3c1c885e112f20c7418d834305523cbc4be8d7302de05ac2f2877311aa0df44c4882310ae09dc76d828712c51ee60678f2112021ee41a183110606259c7a3835d12c625bc78f8f3e9e8f0e3c1c888571b43048436d86a1028d25be79089010f720c444c680cf130a071c49782d71e92135c7a381ef036a1ac43a98da1131225bc31485a30ab13686480838f0a8e09dc12488d500f63d4c0ba8da09ea7071c4978029019e261479082d71e92135c7a381ef036a3d2e35a868d01513d1e3dc8f1d87220d5a3dcc39112d6388c06781c70455033e0e3892f1e8e071c4978f1d0f71032e34c8f2105ae071c497802d1e9a04ac1c783910be221c44308121029a1b6c0c780cf019619ca3dccf4b131a071c4978f2105ae1ee401681bb0d6a1a647a6812b02e6115c4c049798b8e25e44b34f4d821a042c4be8f2f12cd3d2e0e3892f1e420b5c3dc802d03761ab40828f4b12ce042c2e382b50a2e1b5a7a5c1c7125e3c8416b87b9005a06ec359875b0d6a1a6428b838f072225e4797897d1ae617941be86d710ad3cbe1c783910247048c2ee82d49e3715142b84979871e0e442e085c505aa048c4be47b99202071c4978f2105ae3d243dc8967061626342708f1b03761acc3ad8f2f12f13c6e0e38f1b125d3cbe3158da188b226024bcc38f0722045c16a85c1038e24bc790830b131a138416b85e492df14e479789628f733d243dc839112de089c1ab49758ea615624b7c1c7125e3d2c4c484dd1e921ee401a8f2105ae25ac10081b50d5a1ac46aa875312de1e3413e808f1e5e157c2ad862d0b4a26044bc81811b4125be7a589891e92071c497838f11aa0a0c0148f2d1046258c4ba8f2f053a25ba7a5cf490f720aa40e3892f1e420e3c78f8f4d04ee151c46a8249005201ec00a8f4b1ea61ad43468f55062e02a40ba837d130218e443e4f55806a069c0cb822700f20f5c0804f53838e24bc79082d7037606cc2708201131a0c444b54f519e5202927a6cf4d12c53d3e0018005046e1afc15b4f4d86ba3d2e1c788689e3f3d241c788231e863c7a7a4c1c7125e3d1e125826d04a63d1a4bac1c7125e3c8416b84dd1b1a3cbc35a86b10d1a1d4c055837d0abd25be0e3892f1e420b5c6c686b10ea613742ad48a18692217a3dcc1c7125e22840118f2105ae0e3c0d381970722080c0d986b10d9225bc46a80fb01ce1ee43da82a706c21614767812092df3c8416b81c7125e) (ReplayFast.packedGroup 6 0x386479a821506260ab64ec82ab82862442067c153019e081e10384d709aa24fa103ca0b09c6255a067c1530196033c42c82ab133a0ab45058031040e0b7c12b82031181081e4f688b303de081c78a88c0916722cc4f683910466388a459c03103721acc371839100aa07b426084c709921e342b885750c46092c7af863907120e3452d817302ea248c478830b04ee27341ae89a88f1b198432888b28df7131c2b842ad8196054c4ce80cf10b23d8437d80cf10b226742cd8031071e0e440f7820b03ca079c78a8989055a005426388a70492171c4528f630d5a19ac39d853f0f193d8e1c782490e56229237dc0cb02a61bea7afc31d1eaa0c5a37dc96b13ee13ec37d88af0046012c10581b90d5a1ad4357866b0d0219b41d480690a420fec7af4f618196054c4ce82ab019e21641c88f6100620e6c37b86b7037206ec0f7820b0496079c78a84c1098e23242f885789ec3054c0658a1309d617c47b081ef04163c544574f61819625ac0a989f709f60e447b086b50d5e1a0433685210b3215c426381ed008a01544578023053a01a27b0c391037206d4011824b115e15e402a8f609eb7094c4cc4f5987aa27fa7aac38f0722045c16a4d638c02358c0a3499d8556033c49f899d12ad3c862cc8520944f15146dd499d92d6250c1c8899d03de289c44e805505be07b449d84c1098e3c843a58f498dea0e52790c4fb0a4217f42cc895f0be215c2513c4fb00961d7c376866b07520fec377866d0dee1a0c01280690a42038420e85990856252a4cec3911c460d5c49d48b387aa16f2155c2ab072237e41a9893a8557033c42c896b055622cc5118a2b12d60e442fe835313b922ce4ce88b3143f0e446fc835313d922ce79384fb006222cc79089d1919217f445548b380623c540f781b90d5e19b42908f230b4e0f544f242ab933a0aac01680cf10b225ac4e88a231e4200b4275896b072222cc78a805503de07b40dc84c90d661b8c2fa86230c72287c0b9825f071927461c889d1144e166c0f782091e2a0d444554a27805a23044b78f1493a33d540a18f2713d90aae067885913a200c41558a271e92012c7aa8f2713da081c51781b913521ad47a182770d0223c47a5c0e700d13d26018885912d6288c790c20b04ad28be1c7835d107d289e513845f1245289e4e8859b03de082478a8f271155274622f8910933b0e446fc835313b1261626585f490b30b5c7bd8859127e0b844dc485990b20b5c7bd893705b23c9c49d48c581ce22de33486850141216616b82e105550b7e10d8f1485573dec4e682ab03de082c78a88a685573c3c1258f4304a62642067c0cf05560b5c7bd885905be255c17489cc85bf0b5c7bd896b072222dc4a1895b126e171c16f8f211276227451781ef06a122de16b8f7b12d60e441748031137a27447be81e503de3dfc7b24859927e0ba44dc42ab819e25ac15589f7141624fc50784fb0df622bc10580231e9206e237dcf15043617f44ec42ab819e25ac42c85c71e9623144a182ab04163db44be42ab92d6289c15586fb116e14e47a9899c918b3d2c4c2895b1eaa231478a821b0bfa27ba7aac03104163d624c2cf4b09f6171c1c78391130a3c8444e804b004a28bc0f781e503ce00542638249126614e415786a9128e1bf637e8f6307e928be27d8a2f128e3d4c49985391eb61aa2790cf15043617f449d49858b8e0e3c1c8859b03de082c0f281e71e2a1bec00a84c70a7209244524859819e21644ab89cd006226244b7c1ef04ad21664b58859128626f45138031131207bc0dc86b50dea0e6242cc985131207bc42c859b12b521664c481ef1e5e13ec1c783910b36253c2e2896f03da131c26482d50032045c12488fd126600bc29c885892df0e3c1c88045002a005c02a82d5113a132c3af82490dda25bc4994989871e0e440f281e7002e3c822cdc03104af3a9c0dc40cf92d60e3c1c8859b019e095c16b89851eaa005c02a82d50992174c0f38a13145623244af8a6b03de00944c44f5584ae0b5c4c2839103ca07b40f784f71eaa24fc5078f6f1e9206d27aac39103ca07bc16b896b1f063d547c089429f07256c7c0c0311eeb3a9c6d34f55871e0e440f684c905aa045c27b81e503de0b5c7aa88fd1e8f00bc1cd8f470ddd3d5601889899eaa369a4c2c96b072226e44de893713a200c47be81e503de3dfc6d3425792d60e3c1c88f751e6e3dec49b89d1006226242638f7d03ca07bc7bf81b70496095c4c24f7f83de3d527bec989098e00c41c7801500aa0924453899104163d5412b81b6931300c41c7839103ce07b40f780151eaa06dc125825713113dee1c783911ef30b3c16684c91eef005c0f64f37871e0e445098f3713713dd61c78391137a3cdc5154f6f927e09b450740cf871e0e44505895714ce298c4e680310ba60b3c16b826d019d166e2cd8a0b1e97255c7a58f6f11813dce1c784c709ee0abc4d48f71811e09227b7c9570062298c1018263036e3db67ad86b49ecf131c27b8dbb1ec70fec1d44f4b8062298c78a81ef04c63a52526c07d0149166e2cd8f63149a284c4578a0f1e2a086c0f789d904c60b6c0da86ad020a111450185cd02220d2415a4a4d855a00c47a588c51e2a086c0f789ef05b6369c357866d0a42169c1ea8a4c9e970aac7b348b780620ab445b82631e2a07bc7a54f6780623d9c0f7878d1ed7))) (q (q (ReplayFast.packedGroup 6 0x7b400a8045001e381c0f7821f043210cc49f88af09c20bd401181b90d6a1a04371806901c2039c470818101791b8e27088af00460bd40dc86b30dc61d6c50382f509c2216412f878e90b3281c32c819f0722111c501848b0b8a17941a4849710c91e8e03e807f13323d4c4fd4433872214240f68015008a003c70381ef043a087c10c843309be0ac4012839b0dfa1bdc07086b70dce1e8c40f82f50371207e07388d08f4717841c78391017e02f41258169036e3b8c4a9878f8c560e32158c4df05622272219c4df072214240f68015008a003c70381ef043e08642198181018602f412580e10dfa3c3c44e46fd804a27b2219c4df08662274468802501ce27b2219c4df05630bd42cd42ad850609ec2a38248819f0e44703821d13b20e44703821d043e22ac10c893b006207bc28481ed008a138c15681b7019e1ad2156c24b049a22cc4ca40cf8d0201a407683d313c900760a980cb12d6033c42c82ad0f1e0074125881f086607bc10a81bd13b222ac4ee8f7b09f626d43d182b10a661cec2e385cd13e611144f342b192d62774455804b13b2009437e89f3056201ec334811113ce114c085890c8563277433583a907f635541c7824913820fd44ca873b13c202246f882b10cd11bf64b589dd1156012c33589d9004a171c37e890d0e762704455896b13ba012c4ec802500f619a4088844713cd1e8e012867b0e8a287c13c87a28dfb171c085839b0dda19ac39d866900f62702219c81f003a1e3c156885912d60e440f281e71c7e262402280150982131c27b8433115e22ac4538dd9133a2264464802f137910ce1c7839103ce131c0f28015049238fc16b84f7098201144c4881f003a092c156896b086627dc4ec89b9133237644ce89111426042c2e3835d0d860adc4fd86fd0da510ce1c881e7098e079400a84f70992005c02289891c7e207c00e824b0f1e0ab44b58025086624bc4de89d10b9a288c4ee891513cd288e1c881e7098e079400a84f70992005c022896b133a28ac52b89159ed619640cf83a907f60fd448a49d1871e0e440f384c703ca00541248e3f05ae13dc022896b07361bb433581050e7627044ce892b1362042c79549c1871e09244ee8995075214fc1fd83f513c126f6125892f07220d5c2f08318925f0e3c124830d1bbe27744ca89f30b8e0d7436189e107ea0fec7b587468d8714fc3618df0886700944b5838f0722079c26381e5002a092427b84c9002e01144c482ad0cb2067c4de899107361bb433583a907f60fd44e0853f01121cec3348433138a245621f84410919207e1c88e23003a06f479142df803e3d2a157c3911c4500763c782ad10b225ac49781ef042a00744ec89f7115e0abc3a5868105be00fc15542df93b2207c0108911118217f450942af92d627dc27d821513b207bc15685210bfa168c5098a0f09e20b7a00ec92f042a07bc459896b071e0e4400e89d1004a288c48a89dd132a287c27d804b00d2038405f807b002a006404881ed13c2130426384c90a7e0b544da82af13de15d42cc8521049e0d743a28d55046d24564b5801d125e08544e88a23004a07bc40f8143122a23042fe8a2a903f012c0348391052a207a511c02512d624bc10a81ef007e00ec50f8a2301ce050c4664a2380d2012c0a18914943f277446e804b1e9524be1c881e5001e24ba4e8c8b310b222941c788ab13a213c478a8a1f1c023d144534a1f90b222cc452803f0076070c44c88951ef6094445382dd1039274642c89d08817102c3a5492f872238ac0f3401d90b23d8c00e8025005e226469b89d1118313c418981d08f4727bc4ee84fb148d1e3e1568a0b0f1e3db41c887a30982079c0e28a1e8f471e8c531896b14462164460804b004a06c41c88f1503de3c7c0348f6f01c2039c0a188f1124602fc7728015012227340f68f73146d1e8e49789a910b2230401284ef1e2a3db40f7885909de3c540d88f1f1ede07447a0896b1446230402586590ca20e4403480e10286030405f89230f46005418981ed0c7e3df626385788f4723040c087a29e8323040d3819711e203ec1288f409edf230401f87a29e2b0e440f2800f03991e3e1568a0b125e26a44b58a2310b223040258025034e065c78a8a6309de09e447880fb01ce1e3c4f6cf6300d11e3e47888591182039c1c78197033e07bc106898913da2734431835d1246060c0b7878e9e2b0ab4505892f135225ac51188591182012c01283911ede3c540f781e503ce262400a84c709ee27341578a3707ea0fec7b583a89edf0ab45058f6d90b223040128f638d063d8637b839a9e2b216446080250736092c4b58a2310b22304025802500d21bc43a9829d125e26a452dc5390ab524be4b58a2310b2230402580251ea628dc5178a630a6e0e6c37b86f10d061d4c459824b04e6156c478829b1e9522ce1c78391048624bc12042ad855a282c26f84db14ce298c4ce88b3135228be13a8f42933b0e4410a830f1c7d22ce1568a0b09be299c42c89ed133a3dec45989cc933b27b446083130f47050c49142ad899e21641c884d109aa134c5078a13115e0b7c71f8ddf061e0ab216fc859115e284c10a89d905be26743d1831305551e8e7a18999034e065c79a81d11e6e238407d803f04a21e8c16e8910933b09d40de89991e6e22ce16c8a2e85bf0b7c42cc2171e290b7e45780e711c2) (ReplayFast.packedGroup 6 0x740e9807907b208aa126c24d01ee09b60a1889c849b252c49b801d064219843288391049a256c2dd85a510cd093600e891b01970a1449940838106032c126893f0dd20b5c136895f061623f421981f3805e0e6c37b869b03e509b604180cb049a234437482d71e5e253c49f826d1eaa23f44ce8933123624bc4ad496b8dea35e2486c6690d2509b626589dd04d923e62f287650ea63772374c38f07220b341678019071e132c124826d933a24ca126c01d071e0e4446c86e9059a0b3c00c84cb049209b41c783910dd20b3416784cb003209243b9801d049a0a14482424d8dd2093446c85550cb2194431e82fd0c52212a374c24d0ee6032c79782d706021ba447c89d9121a279c497c02f1c7a27b247cc6e9049a236432885550cb218f400e862903ee099c41688eb837a204a374c8d911f223344ce89b0849b2364041824d0dd123661c783910ba60c24167424d849a23d4466899d135923361398f24849b0074517824d050a23623b9c38f07220c1c768424d945e13bc70c82791e6a3b94180899d120a26540a188a5044a17f44d440cb8106007406584df09b224fc5078a2f125d032e0418f2f071e0e4406584db0dd2174c16a82cf06120c2c083894f049a23f2374c01d12be29ac517826d850a26c2126c02f09aa136c25b801d071e0e442e982cf05ae0c244ab88d112b6246c49981f30d261c4c21a846f1202251c04486690092014444e83c5128507ce095817308ae254a065c2a9127e3cdc1848a1281070aa40d88083040e138c2708f3714260c1418589d91222050c1ec88ae81070074065826d006207cc466808311f211fc4e088dc810709b4065877303e6233479788eb021a00c41c7839105fe171437481b901061ad435986990eb625ac09541f3849a07ca4e0c9c113c10936018824d0dd2279450f4a23802a02fa50fc6e90062270412b49ff8026006405e49c1871e0e4416b82f3059e174c4f9496f873636042ad424d87220d5c0f78031072227041a941f380620e3c1c881f3121a093416782d712de3c72126c4cb13ba2414018801d03e2093474a41f3806200740f982ed04ad10ce083843293cb0bfc12b408385fe020c0dc46e983e2007223fc38f0722174c18282ce84db032c3b98f2f055200744708a03122200b450f89e504da27fc39580838b8a043400e86ad0d6a1acc38986990eb610d46b985e50c0e125c0a786031ace1dd402486e9031e19a4041847e93ff1714016801d071e0e440f981b90d6a1acc34c875b1ae625ae2f283490d930df442b426d81c20aa450f802d003a3cdc509830513b207cc0dc86b10d92050c45780f713fe25ac13685a5054d287e16b82ff1e6d27de29c855f06fa37c24f2c02d1e5e280c086801d071e0e440f889e5049606dc35a8699133a266404789dd09960be416a8013017a05a409549ed8b8a35f24f2c01d1e4a24ba065cf550996032c47089dd1369032e1c8838f1da20b5c00e803101961dac35b872b83e206e2065c03107220e3c768830305ae007406589e111b9032e1c8838f1da20c0c16b8f550996170415489dd01961794395862b08b22692395c0311d4e1caa065c031003a032c4f0c1f304ad27761c78f7093830b5c12b4773803a0e3c1c881f50ee600c44e08ed105ae3dd24e8c91500d127063b989c100620e3c1c889d105ae0b34167801909960924482839b0dee1adc37549c18ee627044e847258e4a052a4e8c031003a07d47ba49c18ee600c400e84fd1e5e0e3c1c882d705fe0b3416781070032170426585d3049223e44d88a570dd61ab4389873b086a14e429f846f14d6240451f477385520e3c1c8877305ae3b4479b82ff12211dce7978a0311c2007427e81f5071e0e443b982cd1da20b3c083801912221704265802d0492369c4cc86ad0e261cec21a85390a7e11bc507890113f51dce470801d03ea1dcc0da89bd84963c947ad477391c21acc3ad89bd141e168c507801d03ea145c0d881d30cc219443b98a13060a16dc1158810937b246c4dac999133b0a1400e496b941e246c497c2851331246e1c785471ee11dce7978a030b8a1dca48ac29d0a41239e13781b6919314e43b648b388e20fb2455c4c903d9107627d804b0a4201a420e83a8913306d444acd9d0ab5219627d85a10a41216627d878e903f01a470485208f1f169c29046e386ba3d3a35dc3fd0d76354c6a842b18562009400f88e0856322bc0158894855723647a988e682a713ec29040cf8b7a04042d380eb0f9d032e1c889f30e0a26d200ec0cb0722054c00e8e070432087c06782b105561b8c3c78031004a22723c7c3911c0e087c10c878f12be1c1449b82d9103e216414e852f10f521661c8850903da003c00a8859032e0e4470381a7043e0f4c0814859817a04dc3d8481f913a069c0cb80fb103e1efa3c7c2ed09c60e444b78e068dc70aac158845f14250b6e26582488557033c1c88e07043e0b6c1554433821a1e3a16dc3911c0e087c28481ed008a07bc21984e30062216444c82db03721ad434086e285b70b5c16d8f7b1211216601884e305e6095a3c7c38f07223cbc16a85d314ad10ce1c88e07043e08643c742b1819e0e4428481ed008a381c0f7821f043210cc15582b10f1f22740a188fc8563137c17a803103721ad434082b102861b8e03480ed07a6246a155c2ab115d10ce06783910a12)) (q (ReplayFast.packedGroup 6 0x360c4434f75939e28341e78f748feb129c25483fd08e21fd27bac9cf141a230c22a8a5d11e606a40cc81a108ba24940c28171078e292c07e80e90f25360e1fe83b5144929a607e87c781d21f1a4e7ca69139e00bc492844714a6171401588f3000a137c25384a908b229741ca86ed0e263dd421a49cf94d2273c6c18127085a0e4c23484911f320bdc7cdc739095d3e662e284df07361bcc3ad86f70d363e562538f919ae63e0e2f28f8182d23e026c1ca69139e17147c884df07361bcc3ad89251b0617947c18f949b07249453489cf1f22178c22c8a5d08e2360c51c4f8388e2189c7c18a38939f29a426f839b0de61d6c37681050dee129c5298dd1139e3e5c22389249f2f171c34d84df05d61c8c08585e506fa0ada7c8ca6909be0e6c379875b0dee1a6c2538f9114a637444e785c708822974223892505d61c8c24c85e49f2329a426f839b0dda1c4c2e28435021a24947c88f9588b229727c9ce47095d3e4653484df07361bcc3ad85c50dda1c4c21a810d124a041c3948f91006a3e4c16b813b02d218ac24d4f9189be0e6c2e286f30eb63e447c9c62b0bc93e4626f839b0dda1c4c2e28435021a0bc41c98f069f1f015c3674f8d87fa221a338c6710de53df62608f7c8f9b03a41fe87cc9f1709844ac48c984ba23227c4c4a709520fcc1f88019099610fa7c3c4a70952026c2a883f89f0b174c1694f839e4629927c0c62309493dfe20284031ad13dee22b863c81a3033406886689eeb11c46e08a389ee7129c6e84f7186820d4a7b7c5f10c7d38e671c85e49edb0cf419f82bd03be13326c1c4a7095237041f88d5b1e4623cc29989ab14ca097426d8d831be93dae6e884689ec700fc4604f5b885216f27a0c6890cfd3a0608c843e84af23cc26a8f4104ae3a04467802f07361bb437b86b90d361adc7ad8f6b11f6115c477817302560be417182ef11a6236c46f835906a634c47b14f6b85fa17f40dc88df11a60d641a982151ec7088418f88d7129e225a7adc4a7020e043408588ed11b6177421f4e8184ae23cc26a81990342116422f844711de062447d88ed0c561714740839b0de61d6c2f282fb05ca234c46d8f53822e37da740c257034a1974018802511a6225c7a28221042e3a0446f425791e6135412b8031005e234c4678f5306263d2e46f85fd11f5095e16b88f31e82135412b88df07361bdc34d86b70372234c2fe88fb06260c2446788db021604ac0b9845711dd095e16b8f4109aa3d4c12b88d29e83135410788df1e963d047a9c2d7061a0c3c18088cf11f6236c0178f4f8b8e042c4c6c39b0dda1bdc37981050d3626327a5c1ef040a084446988971e8b13bc7294f41840a234a797c6ef0cda1bdc34184fb00961484151806891cb239471888d69e5713bc7494f23894e12a478fc54507e13c7630f816506e13c5629b8f0b89b625ba2e5c5cb0c120ada767c4230825367e3328d9e9bb7376c15b4ea79d7a148272cc211148d38fe0c88e589c7b092c2bc4a99865207b2459c07f11652a1654c82e905d62a1254cca8905fe2a62515c4bd086909ae1358a2a9c5704340b884711e6610d438986849b2335ac6c64d7d8e2e1b4a6a9cd911389295e17e816f1ae5184e3098486947f151c2ba4a2b85f205bc6b581ba943f15141fa49e7878e16e24f2c55107ed2196268886513c33a440db49dd80fe02924e4cecf064d27162d0855a938313ec02583a8937b0bf44f6816f0ed21a646b94999865207aa4a7c4fd1dad17be2f7863c929700c40dd491b847205841b549098032030a47ec1f1036d1cae03c8083123623f439582e109c600c44cc472b89c600c448482f90e561ad434c894b02e6253a47ec4e3006223f44cccea70e5526363ad82b70e46257e1be85e492a70f54114494f88ae27224a5c12b021a11144e249438e7e24ee3b7860291fb23f448482ff13a9246e03c808311c226e400e891112760c844ec82e7005a250c39584dd141e246c4cc825303aa3c2a4a1c9b91222042c173802d07221ad434c812b02e6281c22b831b06a524ee00e81f102160b9c0168933142624ec4de81b29277042c35686b5020a1a6415a812b0b9a05cc501844b140d24de00c80be926713842e381b9056a0414356492f8032092247ec2e905ce24aa44ec1110b9a10d243ac98d0e85219e00e838f03b2075c355883d8cd214cc03d82488fcf002c15b472b8e560072065c875092a1f9a03cc083127e234403c893b01963c9a0f9c01d0cb219441c885e10c5218f46c781d91079032e49d893705ae032c47e831112be137c2e381f312663c9448d89dd0496256c299862911f1215e2f2826d8eb61d520f9c93b0622257c26f82d704da0d742e382b70da61b4408287170d221d842f286230c5218ac4ad8953030207cc6f88947120211bc2408435129d032e49b812701960c6a374c5cd1e5519e615b86d50d5510ce08286de83e70e3c3f2838f070a21c2065c10b05ae0074065891b12b6136c0f9404d81020134006424d872220ea03cc93711a201e426d895b123624cc00e8321071e0e441ae885680f324dc03c88fd05b2117c4af824d0b8e0074190839102220ad436981050e2e1d8421a85e51bf204dc22c87e3092e254a136c111049b111c4a74079926e234412688d1005e007419081f704da00cc03c804500ae250c280839b03b619e437b40798686) (ReplayFast.packedGroup 6 0x25fc27e85210b0a2492218c40314350e9e01584ff1165052602684d5088e22f41e1839b143a1bb437c83a707d5033623d844f0cea00ac02684d5088e129c25480cd1466296403f839b0dda052445e83c3143a10c402783d5148a0ff444384790cee17f434e814a8863111c1e18a1d0cd628cc3a383a787fa063e1ea8a448293039c01584d507361bdc34781750145038e01584d507361bdc347804701c61bf4052820b042607fc125895113d234dc4bf40cd897a11ec22786750056013426a84a907361bb437b87130d1e052421888b9019a227421a800b0012043c1d38587031e25dc718860b0d46038c37e80a50416084c12589491a6e278a351c70d080d182e20b83da831f1bb435c81ff129e0d240698eda819b00ac26a839b0dde19b4376866b097212a43058475019a270450b8e3112ee01240ff86fd0a4216140718d68819b161c23a860b005613541cd86f70d1e1cfc3a1872d031e03344ac84b08863113c0a48a4108f619d4015804d09aa0e6c376866b097a12e4512860b08ea28e42c3843101a235a2323c6a30c8d2566015849512b128e61e18a1700c20ea402786a50289289601584d507361bdc34786ed0e26129c254889d086a270c0058107110e00d42fe89e307aa0c0c518813b02d2256620d80a2829311ec22786750056013426a839b0dda1c4c37c807f0a6e14fc23883ff07d2052453689b313ae1c544b0895911960f0c1ea8a2d07fa293a4acc6f70d6e00ac1058da70696358a0a4c44f08f619d4015804d09aa0e6c37684710df201fc1f481490bfa3c1a0a4c0610bfa39140a483fd0d3a1c64236494b831204ea33ac447009a27f450a8a0509a617142388959139e252c33a4a0d861a3a4a33ac8b30cea1aa24e7c4a909fa13ec4d5c9711c6227e24acc9fd094e12a41e183d513f23e34500494b8a7614f43a1871d0e6a11b41d183db082e12c2492c47908ee35a2479c4a9131e38c451648c3894e3a023eec11705a511ee23d844714a111ee2278a35009a29843ee845d1412134c1cd86ed0cd61c1425384a90bfa230c1ea83c3149228841fe88870752051c23d804f0d49230e227804d14c21f7422e809f1412134c1cd86ef0cda1c140d48199095222fc108852111860eec52480fd1b7d230e026844f14c2134c3828a0907361bbc33688bf14420f6c025889189521bf429080e10b3210aa3eec02b08ba282238ac4ef04ea3b92382c4a909fa13ec381c9831c6228822b9c3d5117d13fe37c8f68896f00ac05484b58d1e3d82239c5470ae5113e026845f1242246403f8265096a113c48984d500560e6c37b868f08e512d6490809f033206840c284a7123e11c40ba87f088e705d405441bb89ae00a40dd43ff88e22272185c5d3022e0c2c169406386521c12026c9cf009a23cc239824b00c624947b18f8a80c70ffc7cf8a0d009a23cc01589cf112229742228a53021a12d41cd86ed0dee1be4389869b0d1e10d403184bd135622cc7ce44b5939e0ffc0268891088a294c0868a5d1f3e283447984b5096e136c21a8a650e2a1c0c4598f23147111ce4e784ff08e63e7c50687dd12b2138c02688f3005622444a5839a9123115c4e747dd939e115c44888c3124a0ffc7cf8a0d009a23cc01589cf033206842538a5d030a1f742228a53129637d41cd8a65096e3c8c13a8a391c5626aa4a5c9cf009a230c2228a5314ba24947cf8a0d11e600ac37686f70d361a3c03180a9135601fc7ce48c388be273a448c9cf08e613fe22f892488e701340b788f28803138c4a54063809a23cc03e8f9f141a00ac4e78171021a04ac79980a30cd20b5c125825d04aa018c5328959118613ac01b81d087ff3e7c506804d11e600ac4e7844508ae117c5298a5d124a11c40b88a391f0e3c8c4d58a6504ba0e967998ebf073101364e7845714ba111452983e7147211c40268a4b07ce28e41d283bb14490f9e25384a91b810e964e7844514a63e7c506845f124a00bc1cb86ed0e26043421a86f7074e0e9400685c9010f021c7bf43a7894e12a4443404d9f3e28344e7845f124a00bc22b8a5d072e1bb438986f9088a294c086804d074e28e423883fd086a12f41f343a79f3e28344e7845f124a00bc22b8a5d072e013437687130dee1114529810d1f0e26ac1ff840109760e9c21a800d08ea020435344019f3e2834253890114ca136c7c389ab0a72197c20b864f0b6a273c2228a5308be24940178397009a1bb42f08fa30e761724200873f0ede17fa200c4a70952100423943ff9f3e2834253890114ca136c7c389ab0a72197c20b864f0b6a273c2228a5308be2494017845714ba0e5c02686ed0e26043425483ff1f461cec2e48f990c8e11ce2ce889087ff12ec27f843508e6191a026c6f7139e115c52e844514a628941ff84711472013438f846c87ff289437687130df21bdc4e7845f124a1114529810d086a12f42e4846d0e3e1c740268a3907ce0ffc3a1404d895238c44c38f9f141a273c22f8925005e1114529810d1f0e26ac1e1804d11860124353808500193e8e4e7845714ba11145298f9f141a129c238842f14723e1c48089ab14ca14e426d873a9f43129c31c84a49f3f116c4e74f419e8201a27cecf8714713e6620086469eeb014428083a89b07171471c8d72939f273c5068f7508aa29742218a53078e292c25384a91b8228e423884a70952)))) (q (q (q (ReplayFast.packedGroup 6 0x1bac48344bf925a013401f88ff09ae19d425f89128ceb0f1c4968675073a24a4026803f11fe135c07e891d0e86244c27688370e7a19b4441c4d7040a1e3a41cc4d701fa151c13b82051e4215d241bc4a7019a233c1ce89291202246432f864f0a6614fc48382770b7a15d23a1c4d7097f00c41cd86f70d6e081417d81b8873b00fc47f8743073a24b433a804d01fa135c35486f5097e24741e389130d8700c41cd44bf8e8603f44968675097e1d4c2d085570d86189c48984551241209e25384a901220fe23a1c5370a72125e48c8f87120d0e7601f88ff009a0e7422d8912873b135c018839b0dee1adc1028f64807f14f4026803f073a125c3a189290cbe193c7ae474388c2244c26a844b123e13c407e8f351c3209e431c830903de15dc2bc890b0b3214cc2e6870d9d8a148224bc53d073a00fc02686570342125c38689291e6a386413c830104420dbc44d874308aa244a3a1c4a9094e370448c892d0cea134c07e875f0dda3a1439d853f120d1c3629e87430e1a244a3a1c455007d1c3629e84a9073a129c4968dc1123214dc33a804d09a603f4361cf490d5119d625385c50b8e191e48f8dd11215125e026853d092e24b2305c1a90332040a29ec459007d119e31e84a4873b00fc066828f88b2233a0e4c25708c6238a065c4d1051d00fe32b864f0196190423380cb007e117c0e48a6d0c5a29820e4c62b0c52297a01fc46701960334026865f0c9e16dc01f839d0392297c2d18884873b129c44141c98496129c1ce85a311ee182c13983e7135e28f433a8dd108a2230c4e98a110b820d7426a86c2807f197c32785b7007e013446081c90a7a168c53685fd13e114f6323839d894e222a0e4c03f061a34dc74981c9099e130c26284f303de0884461839d14be260c50488bf0b46012441c82950df90e7625384a907e214f41ce8675947a11c452a453d906e0a5c44944679242032c494804d0cbe195c32784a70c8216dc1cec5a31115032e066865703320684253839d119e248401d890104f224640658e0112160dbc0c380c3088a023c48f890708e20d741278826819703341ce892d119e09e479a803b1242195c0cc81a1030e030c047890706e214f4065890a873b119c1ce804d1e4623a45208f35061a17f44f1446786263cd412b846711c50e7632b864f0c7e19d4253839d1e6a095c47188fb08a218ac476847111190e76026830d1e96193c32b863f073919d602688ef1e6a0c4c186864794c217f44f5439d84f215dc1ce8429026e030229ec92d009a0c0424bc5fd121d032e32b864f03320684253862b06ba061c31f80ca873b195c026864f06260c3431f8f4b0cbe193c13c85bd0aed03360668f23019a3e1c026853d09a20e7407e89070a72125c220845708aa247c49687431225125e026853d073a03347c38907124214e412e80fd09a2125c496845b122637d437887531e71125e29c825d0e1a189c48984430cea247a1cec53d0a760334323804d1f0e24d422c8955073a11744a0439d8a72097403e84d100561c344b0844712a237d41ce86ed0dee1bc41ad87130d1e1d4c18580a90abe24e424b889c8c8f14f406684590c8d2496070842a9193267c71889648f9b117c47947438b8a37246fa464788ba01342688f87088e117c323899b140a273c5048a1504ba14e431386758b8a363a323c4d11f0e00ac1cd86f70de21a3c3a98647134e26cc2fe8997061a09a425384a90eda14cc1fc807b003202a40b48df68c8f00ac12e86470cea14e412e802b09a236141cd86f70d1e1264799467594c20c4c33a464784ba00ac223870d14a21714323470d919236046fa46758a7213446c286470c4617046f646478a7213441cd86ed0de21cec3a985190ab514f602689290a7a135422e8a108a7b013406689290a7625747c48a551f0e26bc30584a709520fc429984c308ba28440158f690a7a1cec12585cd1dca274a305c4a909fa13ec1f54587803204ea29ecd550e7637fc2e685c506b6274c1858a6c8a770334791804d08f61abc336820509ae033429d80fd148e24a229dc04d08f61ac43a9826109ae129c2548f8907e60fc400a8533098e1b3c79c86b50dea1adc01484d714aa28a41cd84fb14221aac23385c514d913fe08b813a88f700a426b8261040a06da23cc3fd1ee911de1ba895e819f039c76140cd819a1164067444f8b8a18a4706443189ae36621f5ca291c62262a1d3c4fd09f6038e4988e311289033e066891901c60e9c48e83fd123a027c026865f0352193c0cc84a9019d0e9e1d3804d08ae24b42fe83d51e0d0e9e1e3891d07fa24741d383cf11350e9e04f81a9033212a40308a6881c7245c07183b51225038e0268917005613542548e31120603f41cd86ef0cda07ec1e1889b00921bf444880e912390336026844f019a248448c892d00fe134c071891300560e6c37686f9074e0fb429d853d0bfa191c0a343a781fa134c015839b0dda129c2388477123e374448585c70e7614ec50d40fd895213f427d89031c62245a071c443123e11c41e3891d013e06a40cc84a709520ed41e78917113603f43e640cd88ba11ec227804d088e19d426a802b019a038c5198a410b8a0e6c376873b029312a427e84fb12ee38c450b40e38056013426a8447095201fc1d381490ebe038c37686ef0df219b41f683eb08ee08442188a1d1c62) (ReplayFast.packedGroup 6 0x1adc17c83628e83116c28d453f8a7e1114479453f894e37440a4853f00c61aa4105897d0d661d6c1748023085e24cc357866d0d5a04142e384d701fa179409085cb0db21d042cf85208a7f145c223839c8a7714cc29b882712ed146e25489aa864f1734193442f821a042c29f88370bba052212bc32906a1018e1e1806307aa2862031c3c312e6095c32f864f0a2e105c2de85a700c6251410b84b304a6083c408406380c60b5c2d380fd09ae081412f89630369018e1e185a70c9e105c28b865f0b7a25cc12b851b098e03f423a894509ae14ec102825f021e209c50b8063073a0f7e01682f91071018e25384a908a620dc031885310aa06d41ef842f1dfd018e17082ed0292018c129483981fa07aa29dc51b0992145c26b853b0a7e1c5e016826a8a7f129c083810d087e20da12bc8f3074e0f0c12b43a7894e17142e388371ba2052212bc257128a25cc02a88f309a6146c26484c701fa145c41c83a7019a0e74102810f006a224c4138a170e7614fc4cf808f0036045c38b8148874f095c4a288f305fe00b41d3483989a61bb441c802d079e0e6c4fc48398d5a25cc269851b0992145c1ce8205112606e4018883891270ba417a814904a60ca46a0425792e623cc269851b098203f428b803f042e00dc72981cd05ae095c12983010292171c08583cf13f200bc7b481050e760adc1ae899f1f0e09d450b853714511f3619e81e48a373e3c4b9851b128a085c7314705861211d228dc7050292146c12982ed1f1e1f3441cc3cf13f11f3638281490a36094c10484d70b351c7e790842a8e0b3e3c4b98055034a19741548705067a07b238bc2a9011e3e1c50b865703420dbc12f81b50d5a1cec2998537048e09dc51447059f1e25cc10d8e6289670c3c23a43a781fa0f5450c81eb89ae08144418e91037103f628b84f709fa13ec0f580fd0d523e3c259803f073a0e9c382814905d21f32382c4f709fa13ec07e86a91f1e12cc28d88c304a5146e7c788c0896713f427d80fd0d5207ac16b84f712e612cc1d3847505fa23ca259c2e705e60524449825288eb085c78c40fd83d613ec27e851701fa23cc23a803f05f60e9a23ac4fb09fa03f441c88f2829312a438b40fd89f613f428d89cf004a12cc25d84a908be03f422b844507361c1441b86ed021a1c4c21a847108ea05247c3846d0e3e1a9c023866901022322461c1eb0a2e00fc17683a68a37146c27d84fd1072116c479483985fa07aa28dc517107107ae27d84fd0a2e07ac4e783cf0d52146c41cc45d0739146e010851a8ffb043421a85e50c0e3a0a28dc4fb09fa07ac4e78443106e13f427d81eb139e146c47984b30d9e115438246cf82e618ac6c1451b83d6116c4e744f9842a37ba1b1c20b037107ae472802f09f613f41b18343096612ec25484f911e60e6c37686f70e261a6c0f58e310ffa25a47b98837021a20e20f5c8e5005e12cc1b184fb09fa13e4479839b0dee1adc3768105068612ec27b89730d9e1ff44df85d3060a0b4400b851b03d606e410a83a68ffb00bc1cd86ed020a042c193c2b51c820c9a367c31f065226fc08582b489f3239401788c3074e13ec27e836309f212cc25d84f70a361ff44b986cf07860eec6d980450d5223a607686fc8ffb00bc1cd86f30eb617941a184a91c62085431287410db223a44df832306020ca43fe48e9805e0e6c37681050216048415a48c38966230a472c4b30a2e00fc1d3803111870e6c28d8e7c918325cc449c21b00aa26622abc6f10ea6155a38bc9bf1c6225a21b1c4fd09f6094c38b86a902860d8a41bc4a912fe38c450e43638a2e0d8c1ce471789fa13ec12982570e2e0d8c07e83cf139e3dcc27d83c3143a20dc08684b309760e6c37686f70e261a6c41cc4350256115c24a8704906f00bc1e789ce8e2f0d8c07e84fd09f6094c25487171c620f0c0a188a28e2f13f427d825306c603f40d2865d067a1c5c0a186a88e2f13f427d897309ee01540f646a9895222d471888a286c7117c27e84fb04a6095e2fe88f284a712a44ef8e3112d90726105897c821f12a44724057819a013425481c909fa13ec472804d039213f437584fb11e613e427b8837073a129c48081490e86135c1818f730cae06841b88ed1065225fc4b989650d9e022412982fb008a015c12b88a3036a008c35686b50ce63554340810f1be201a41b180c71ad10726026883709ae0e7418181171ee61bac06684a7039223ec52c80391202290441c898f03ea04ec0c08a6108e21d0c7b98a590cae06844d983710a7e094c16985c10e761aa43568717036e001421a48398606195c0d083290e860dc4768425783ea082c45141c9809a20dc26b839d0606045c37586570c9e068412b80390276060431f81c9049609dc102837105a6132c26285710b3214843a686b705f606d20e4c39d04ae1bac0e4883884af0e74066825708ba238a41cc1170cae193c0d08039027606041b8863f05a6132c262857883930e7408b80cd033206842a38ee1048a0724008894a906f0e7401f80cd11a620e47708836874f12a41d34837926a0c0c32b81a106e220da41cc3030cae068413b8371126a20de7688329050a24c23a1c54704ee1cf604782448dd7117c1ce467584ae238a25fc20500990e7601f80cd009a233c47f839d125212fc26b845b122600c41cd86ef0cda1bdc35b84eb1072)) (q (ReplayFast.packedGroup 6 0x11f449e80a3115a11d416b8978814703f426a8517019a009c1cd86ef0cda148437b86830dda1c4c37c866b021a1784030804b1382107437e85830c02032422b877501461c2c28d840688fb018c07e84d50a2e0334013839b0dde19b429086ed0e2619ac071810d010e178402b86a90d9e227c02589c10dfa160c30080c90ede1ddc353873f08fa172421a46cf824e06640d084a904360f5422b894d12aa06140b884190fb11aa603180fd09aa145c066802707361bbc33685210dee1a3c34186ed0e261be433580e3021a049c04380570332068425484f109660c3c10a81cb0496167c22b88bf030a05c428d87d90156160c20c87088b3f178420e853f8c021dd439a84b081c7021c22285e111da038c235842f8c020fb638c876e81c7145c066802709aa0e6c37b86b70d36015c1f682090426254407188bc87db009c0a188bd031e2544071c4750e0a0b5c4e3816f1b51021e0318445010e14ec01780e307d9063e17981b881c713541cd86ef0cda083c0718859031e22f21f6c063010e14ec01784d507361bbc336844500ae03f44f480e3117a12cc1ea895111062912071c4d507361bbc33686f70d061bb433580fd0096084420e88911489021e29d842f07da038c29f8087040a2572043c02f00c613541cd86ed0e261be408683ed0b3e021c22b8954810f129c48080871291167e07183ed085e081429fc02f09aa0e6c37987290dee1adc34d84a70d522404275853f064e174c2fa86230c720be42cf46a980c61354017839b0dee1adc02b895d037206dc17982e71e5e27c44e98253118d167e4a48955074e11c424d453f821a04ac0dc81691f420e9a29dc5170dd510be28b86eb05ae0fb407184d5005e04341cd86f70d361adc09581690a763e8421781b9074d14ee4ae820503710fb607184d500ae145c01f84f1005e04341cd86ed0dee041434d83ed05ae0c24095853b1c3237144e986e9135d14ee02b8517007e00ec1f5821708ae05cc05143ed80760fac23a8f35118e050c4f843eb89e20c3c1f640e380ae038c1f584f1061e00ec1f6c215039d0fae28b80e308be0e74086851708be0e7401784d507361bbc33686f70d360fac193812b08ae0fb4217c205074d0fb607e8a4687d7135402b80fd06520c141a881ef148d0e9e0b98954864f0b8c17c893881c70c9c10781ef00ae069432e8211040a22b449e805501c50c9e26a80fd0a2e117c7a3839c80af145c1d3839d019a235c01f8931088e25fc26b80fd07da263c2e283eb08ba25c4193839b0dda1164389873b130614cc29d8827131625dc02b83ff12d10fae1f683eb131d0fb628b83a70dd50fae2fe896c874f10bc4b88517064e13541cd86f30eb61bdc34d83eb12fe0e9c4c18457131e0bf42e28f94874f018c21789710a2e0c9c26a839b0dee1a3c37687130df20fac4bf83a7094e12a404389771f0e0fcc7918dc112ca01ec4c588d704ba35ea043c4a7095211c421a8887097a172404383ec8a3711c451588b2885f0f1c1f5897f08b6263c2e284d308aa260c03180fd094e12a44bd842f12ee3e1c1f3896511ae0fc47918533131609746a9442f894e12a41fe8471110d0fae1f5844312e10fae28b84d5064e0e6c379875b0dee1bb408284a71ba225a42228f97131d0e9e253810d021625fc6e88968864f00bc018803f1261094e10d82568393015410b80e2821f069432e8055042e12cc071c7050f99028e4f58143117d018e03184d311e613543a0406380c61aa428b81c901c600fc01080a3021e23cc22a8443106e0ed4510814985fa1b3a087c45b0147028c41b8445014620dc254853f1c62146c03186a90ebe1bcc3ad86f70dda145c0e480e3007e167c22089828147146c03186a90a2e0724071803f085e028c0a4810f064e23ca087c4570a36018c354875f0dda03f405181490b9a1cec29984a90a7e38c438984a713060ffc1f88976814712a429f8e310a36018c354875f0de61ca40e480e3014613c418485d3021e115c4c185f50c46126c23889771f0e195c32781a1094e12a432083710a8a0b4c00c83f8821f018c35481c901c6145c01f851b0ebe1bdc34d84a90a7e38c4094842f004204ac22b81731305028e216851b00c61aa43af86f30eb61bdc34d85170392038c01f8021024e129c4798469074e3e440e480e300c61aa428b803f0286094c180853f095238c428d875f0dee1a3c010812901461ff41f540a39e6a3c8c087897700fe039c05147fd8a36018c354875f0dde19b407e8e588a7f146c03186a90ebe1bcc3ad86f70dda145c0e480e3007e10bc29f88f30b3e28842208837064e05244b980630d52145c0e480e3007e050c12982150602095a193c75f0dda04141758143064d167e47981050a36049c253849108d237447cb81488a7f25cc28d80630d521d7c37685170392038c01f80fd09e2111441b84571442050c1298215061e073c008853f06aa0ca40a4453f8e26129c25485cd07fe1cec50b853307f1038e25480e28393214c47980630d52008c26b80fd0a2e21541f5853f06c6072417f82f50292015c129453f8a7e20dc42988f30b8a018c354820b09ae03f428b86ad0d6a1acc35787130dea1d6c336875f0a42146c2cf845d073a0bfc3fe48558046135c72c82630e9a1adc21843eb89520faa429c5170dd6018c354802309ae116c28d875f0dee) (ReplayFast.packedGroup 6 0x273e54a81fb154127165428aa4937b178c29f47c3852a1f0a408c8111c5a1e7a4d7c4b10e621a7c36c8771064a051c17586009357168c674499f933e169c2d28bc4933f2ef42d18bba930f178c300405380aa014c1a0497f9c8e12c24b8c1a301f525ae704806892d318346cb496382523c1a3bdc425020502ae055877a92b31ce4258494b8d1a2772055c2671051029e0558003014d204614f8810906b106c41a48f38f4e0a943fc48b382b20dba3bdc77b11e622cc4a58c290a5a1dec47988b31296130c4b8875c9297193432a863d09d2348c66882f112b207144a5881c92b3130c4ac875c91e7139c2788c2891671dec45988f30a5a30a2479c6550c9a18f426184e91a4623cc4acc265049e2d6c39e8c7a91e7071441685e3103922ce32a864d0c7a1dec261875d049e22cc4b489209167093c13284c309d2258c5ad8c7b054207ac6f5830112b11d76459882a8b531ccc3ae85a891670a6c3fc489192d61b4a3bdc891098620a447988290ef622cc5ff85fd185922ce32686550c7a25fc12782971022083c4c388b318b9262e1ea8ada930f07ec1078c3e8ef7224426188290ef623ce27889708ef720a43bd851709861954326863d12fe248427a824f17ce23cc0f5497f838a252e14b894a92fb023c05f497b865225e67bb82d0921b243409548f38caa00f44794977884a165a4b9c191033a03ea412c81d10660ddc41248f38e7a1fee1b88ee902c2030a3bdca430ef623cc3bd84c30ff625c6490824f12d31cf45f34965806602fa4afc1ad03051dee3bd88c98b4e21ea3bdc77b1123168c13388308ef7195432684f10c7a130c4af8265049e258c15081fb0422252c18089590ef62c8c0f58c328ef7093c45988910ef6232455e496392c6195447b815910260dbc1c083010ffd258e409837b86f6201a4afc8310a3e1fe2479c1fb042223cc5ea49598caa0dbc0ac8885070a1fb24a7c5c702160ada4a5c88507022122499cea7073524861338265163922ce26184c1116523de40983850fad23ce2608e631545239e095800b015123960d680fa91af042c05148c981ee385a463c75f1187012437b86ef0d0619b44e848c19d7a1fd2459c1e9002a091244cc4c509820ca44cc8893802e0b52448c267049e31c2443c4dd113121960148d9090ab19546a2485385fa27b241bc4d913791ff626889c48feb134472c47d989b60e521d3c503074d0d8e26b83628f9b00a4473477789aa35da3b7c38f1b3d1d060138a568e7f00ac1cd472989b63572385c25b1e591b0e27186c286ab04fc1aa4431804610c2384c1ff129d1c162c88ece8dd708946f0441d806e107229ec1270a791ba606c8d4a8d9f108c75446bb894e351a02bc057130d1aa66378285188d1a9e0c8819d0201172627d84fd1885167e56c8201041e2a8229dc41b102912ce24083f688fb06b475c44758a061414331441d844a3732203c15b09150fae32d86550bbe389a1d3c54109ca13321aac1dd067d0d1e1068ad8864f06b406b81aa85bb0b7417382ff19450b765df82e9171d09ae13582e905ce2ec2135cb8b05fe326212bc25719620bfc5c9425785d20b9c5e34253895203640d54247892a12ba109c5bd045a163c0f642098b2613320f5c08f048d07261fe888881c729047c389b28147171c15a40879d4a11aa016c5170dd6116c04380e31282135c2228a05021a00b4051826b11c5063e2e985f4821f00b46b581b88147021c071845b128200b42228a05021e284405180fd031e280417c81ea831f00b408684d700c603f41ea88b10096063c33d86ad0e8a3d5a0c7c0630096129c48089fd0cd202243a1899a821f021c22d80e31282043c50080fd07aa2154458410f810e038c22d89410146018c25384a90a2e063c06688e3021e1aec6e089fc831f021c071845b1282018c051802d021f098c43240e388b6145c01f80a3010e015c08788b101c6050c4ed40e3807e0c3c1f582150076238c09381990342060c0b787d505c60d5419489ba8147021c02b80a308b6043c10888b0814714ec043844500c606640d08127014608144a0895107ce0f1c2308949129a25540c383a70fe9028e05184d7005a111422d8a0511c6043413540a388b62502043c51709aa021c07180a3031e08240e488d3019a009c0b7810d05de390a0e4c21309aa015c28b803f005e04341cd86ed0dee041434d825304ae11d438282d712f2236a0c7c0a30686038c04384d500ae069432e8517031e00fc017810d02860e6c37b869b0392095e12b8896831f028c07180870a2e1bac26a802f021a0e6c37b869b0d6e063c469825785de25e2129c10d0b9a0b741a382b48147038c28b825308be0e7408680a303de021c02b8327060a095a193c02f09aa0e6c37b869b03de0814193830f06b10c9e469832712f1094e05180e3010e135402b851711be0334013810d07361bdc34d8253127a05bc09582d708ea08444564253840a028e04384d5014600c412988df07361bdc35b847a84a7028c018808709aa015c28b845f073a0e6c37b86b703720b5c173840708f6236c1298896880f028c01884d500c60e6c37b86b701fa1bbc3368521036e012c15186fc8147021c03184d500ae145c05188d311be00fc259802f112e0e6c37686f70dde19ac341866d0b3d028e071806309aa015c28b80cd004e04341cd86f70d36))) (q (q (ReplayFast.packedGroup 6 0x31602383d301fe02dc7408e0107820f34296864d0cc2197c32a84750a2e399407081ef0496196c7d8893b037a088c139833f06e237e47d98e37018a0b3c65f87370b4a3176424886f06ea1fb239bccc3198a317464183fd06ba1cda7d9cdf9008e19542c980d9081e36d47378209087a122c7d1c4911f3524ee023864d0cc2197c32a84751cca3e8c790446b927611aa7d8c0d700bd3e8e114804707a603fc7408e01078214b432686610cbe195423a865b0b26036402f8fa31eba0d027d1c0471f460d4a4b4c6550cb610ec4b44faf8caa0dbc7c84f15805e3c527d6c50b0b260eb47ae4fa3815e3e8c7374f95837a03cc07c8f949f57012c6d2c0231b493ea62d281c89f4f008c6d181b29f4b016c75f4fa38caa09f477a8f909f3f042c3344ef786aa3bda7cec4a50892123a7ccc21d1ee13e5e330865f0b7d3e5605780b50cc2197c32d8353042a04fc6a4834114a7294c7374f918a9609227c6c1ad016e03ea7c5c01905a525c60c98970827f035c09f805e9f13005400781dd1a92017a7bfc1bd045a08cc1a78ebe973b3ddc5ce82fd05c632127bbc8850fda0df44374f698caa19342f3863c9ecb17a470e4f6386aa1df27b0cdf91d8f0d547634f5d899a0b247374e01832638027abc353042a0d027a5c4090fd52116204884489eb070427a4f4984f203fa7a3c6550c9a12743204f398a0614341164f2f90f63cb620c88769e5308b47088f218b2e152c13e4cbf95a6332465a8cbf1dff012c772c4db0df93b8632a865b0bbe10ec00d4ebf8cc2195432f864d1d7d15262a483f49d9f115c3204ec58cc2197c761c08d011606aa29dc53b0f3934e60468d389d7f38440f64ebb8a0614341184eb98e5a12ba759c177018539962148e649d0306447594dff83360cf2023c0471d0221ea109ceed03d9011e32a864d1bfe084c2518f6f008d30fe21d8124842737fc414829316da011c40684290c9a01dc29780ff0426070c06180150be2163c2c886550c9a0ec41ed807188aa18fa023cb6d1bfe20a41498047101a10a42c886550cb601dc2978071045a08cc61f8d311c4e179c22185de842708cc1a782129d5b097c1278bde80e307446f4807101fd37fe5b68829052616340238dff10193aa632a864d1c5537ae0c98dea9d4b0a543df49698bce177a123c969048d1dee06c80770ef53a0e24a814f1ae13a0614b88289cff011c6c248b3858222ca6aec49f1ab9352e25887310ee2195432d8d4a9cfb12740b34e5986923512723c41b096139061ec80fe9c6f132426585969b37366c2354db1893a36c2219c433071538b632a864d0c7d38ae25186409c4b0b047564e0d9b86073401b80fe9c130cf419d813f03d137fe2148dfe9c03068c0814dff8af239926f5c1a3020135162588e251a89352e0438601085a352a6f0c7310ee2261a6b2c9af0252169c6b281469b6700e409d4da980ee08c26d3c54b0e79367e281853082f3198432f817902663c0c0d54d9980ee08ca6c8c0231b4610c26c2c5410ae908262ca82089af7166451c4d6b85820dba5cecb9d0b462e6a6b1c3830fb5357621b84069aa70c3c31e4d4b8bc2177a6a3c6550c9a18f22eec5dd0999351636e8eef1d76180a69ec3d3045934e60bd80c29a6f0af419e459f8caa196c38d86d90b3d24ee38c893a8b3f11ac192842d0552177a1a3c3470b3d31c606f81aa97eb20b41498812842703fc1098bf51823003c00a81ad0185011e608882916da011c637852b0b7213b42778591187d31be149880c97eb040c06b82128fff0d2c3ff4aad840a07c4556410f821a043a5e7cbcf17e930fe03b83db1c6208b2614c4290a5216e2608cb6d0852011a5facc1d03e2311a5f7ce631c6d2f4e0a68d68979f08140fd8bce977708440fc820317a52e2e27984f119f52db63df8295105112b672384ac8ff30d2c4bf47a78ff22db414987a696db1e6c3fcc299052a1fe25b4c48d163b110424749c59cc627441ed48359cfe3bba135c8350f59095e12b826b163a30aa16ec2dd18422dac1758bf091e723cc4e24b1d85d60bfc5fa4ad985720c6a550cd9b02952a561a7831c808f011c5144a85883216a2534c34f0455011e41487c300ee011a532c2b91c1d27b615c89639c1e066c1a0426b84ae2db2055c26b13d9011e5148a39098613042cb80d9008e13b427784e5046608b41a180ab084a0f6c08183ad035a07b41a782971092258c3f640ab884a036408181ad06860f6c1d681ed069e1f6c4b1881c808f02ac12f804694bb012c52bc96b02a520ae6a681408b5316a42584047808e20aa2f9c39f0be613d2023ca39145201dc296804714ae16942d38afa94af28a451c80ab036201dc296823310470d0c72246a58fb60dce1ba8822808f02ac0d88a39145201dc2968233068608b407081ef0986133c2608655004606dc35a868100d20114023859703da0364212834f065203fc081881d0e7a06440d683730fb6208c094814d0d4a051a529c11f0355292e01184310096368a523c4c30982165a51ec6550c9a190251cc7c3105128ae0148a4d1e5206da514c9df0eb923ce0d88a8515260b9c56745ef8caa19342f742a3854623cc4154a2582ba34f250ec20f03ee2f4a3e1c2970f85286e69c8cc90b46331a4f6cc1116d20bac5f74811812202fa151c8111c5a0a8c3cd49df852e21ea4e8c05d03d1) (ReplayFast.packedGroup 6 0x1fbc064841b197d17fe0de85910bfe0a0c2d581bd107e21122ffc34f0bfd261e1a589869f8304dc0c54fbf898a19127dec5e90635217e42f87b49f770dd41bb87ee9f2f054c6b9869b0e993d96047827c9e9708cc197822c9d9f169c2d28d229a970be45df486d86a63e5a322c5410ae1181e303886c8523011c3b3858f074e164479c883f0522191404f80b9016212c4399857b1e96018411981bd04f20704754865b0b1a3d8413986551dd23b3a322c3a7008e1d9c2c88f39107e0a442c7858d013e031425887330af63d2c0308233046206f40df81c104e63d940d7865511aa02f40f6808d1d8a13341b883331a963edc1a586449f6f0d2c4254f4b818e03ba41fc41b10ed19163ef837d107d0a460238291068619543228279037a09cc7748ea909623b3e39687310ee215f46618d93930e21f2661c84b1e2220fa322c3431c8a018414883a70c8a0d3c422c83510b50a463b380c5008e0a440de8fb706a50a463b385911e720d0c2588e4500c21cb438383a7008e15f411681d31986364c01e82910b5a15b41ed83a31e962114204838311010a46722857d01ca12c439686c50521364e06281af074e0d0c7228061045a330c1a9832f1d8a02f2661c3431c8a01847674cbf829a364a61fc7c50f220e0c3d8464586a6011c05887670b22163c2c683a7018a08b4698832f03ba037c65f856b016202e4330865f003619142668155187d32fe0588cc302b232fa661c0b119853ee60308e449f6f06bc1a181bf038202f47628e270656352a148c2911f6b08d413e4ecf808e0e9c0628ece9f67195432682790c7921be1bb886e828b051409383149f5b15047ccc56f09993e5e119822b00aa3afa3b3cf39053a21ea317c7670c5d3e56094897e906b20d436e4f658ada07046b3cf691c4d17be32a8f650ada17bc71343a7874e14bc79c8f210696359a7b7ce0510dd359e6b38f389eaf27fc6d94f4787b208a26ffc34b0f61217e14e885e91430a743f645ff8caa196c15c8dff06dd140e14e8884874f011c0de85030a2e14b42978f3911423b841d382bd0caa196c25880870e6210b43b885df0bc217fa450cf390a5e359c14e88a09acf145c6b34f39818a1efa1d3c4cd0a960e9c13e4f2986921ed2790c29d10913b8620f887a9acf359c07689589d9f23547bf4ebb875a017a6bac3530cb63e446a482c71ead235600788d4818b01dc0624b9d831211640c14af1825a060a577cccb05fa2e62534c0d30521294e0de8a68944b0a4411a827a92d313ac2b845f58bd20af418b4561837a0a0a2a4c1611449091e6a483408243025c7c840c5818a150402386610caa197c32d82470b2215ac6ba85ad01fe02dc13c8dbb045a074c1198e810b2238c41ed845b08aa110c1f583290caa12340908731095e0e7e3f4849510f1048636c812110b5091e0628541008e091c07f82791e72165c1238e810caa031407f8743008e0dc413c80af016e380473c8541073e15241d68561046608b41a18d31003617d42b88969041117d62768c5d15de294c21685f495df1df4529c125024e3c1a423cca305c230823bec42d010d17d62d3846a8ac303fc13c80af1c0239e432d856104523afc3be83a68ac314b432d821d06a62bbc7cc454981b23a0407f85410caa103c2a48233045a0f6c1a98d3109da116c0ee8ee104111526480852d0ae212742b0844509150e7e12380c501fe011c1cf83ad07823dfa1cfc0d90a82103c480839f0ae214b427683da873f1954326849d1edd091e0628541008e195432d8417084a38dc2cb85030a16143475d822d06863e540de827512e625c41b88f570f061f7416980190a92123c4af83c70afa14fc12382fd1e0d091e41f8847048e1f7a062ce65008e1954062839f173a17d407f8e81016e294c119827306e23172529c0470bea03fc05780b71cca03147408b9d073e0d4c5298af09987294c13e4af18caa0dc45788f76973b0e7c06280470cb617d407f8e010e6e02dc5ce8233143637e419e8f530286267a5cec047018a17d407f8e81015e0e7c1a98a53068602dc39b8e011cca195432d827d06e2070410a8f571ea6267c0108aef1c6e152457882d31986129479784b10e62021c3b886030c02168c28e81491a252bbe2ca859301b23eb402f8f5c94a709cc7d78a47865208b22face65008e10945778ebb0b2e152c2fa80b7050117d62128e6515de3aec2cb854b018a08c4119839f008e17d46fc828101e603e452945f5884a39945778ebb0b2e152c06282310466291c71b839f008e06fc20b8281015e03cc07c8f970bea294e05781bf0cc2197c32d83551a92294c3bf45f58cc2195432f8fa51d7e06ac00b82d106da059c7a38d450bea2e7441d4cc598821ae43844cc38872123a577ce65084a38dc1dd839f008e196c1a98aef037e08547ca813f12e23d5c1408ea31f163e42578c6550c9a3b3c31e4aef9cca109406280470cc2195432f864d1e510e7e0628e65008e198432a865f0c9a06f47bf822d002a384402e8cc31d020f6c32686610cbe19547088047073e09f239bc7370b4e168c578473795de169457d439f873e1cda661c047084a3c8265fcf9104f9031602383d301fe031410e821903a602bc296864d0cc2197c32a84750a2e011c73c865b04fa152c2668f6319071b5c42d493b81b2103a39bc54b1f223ebc2cb82c10411)) (q (ReplayFast.packedGroup 6 0x5960b2861f06dd39d60c981829c4b13ac712415f82be006a30dc1651ce9185e30b861b099939c606c84129ccf02641fb4e478cca18f2719c5430a8a121a712c5450999384e26385748e031c3c3804e0b865e05026f0c0910035368e04580910821365e08c801a82a31adc21840859aaa021411b81510cd10ad62e682b49b2709d476f48fd89c623f26bac01f00d135c602084f303a1359e31484d90ab1357672984c11cc534a6084810b1db52fb62b28e7093cb026c4f24937802624da5b3cd2903d90bfe5b382ff05d22e225b3cb6705d62fb22eac5d90baa198a6abcd5702a51c4638886f08b9f17442e786628c3b36d430e855106e1354e2b685b89a6f06f418e4cc78ace3e62393c1bd0465126e6bc87270935311626f87230b8e38e2287c50f0cc51ec679087b0987b07c41008c3c95e30c7418a85d305a904ce0ca819d016e257c57881331e0530ee25186429857195432485b69777148c2948dbc9717195432485ba8a5714942958dbc805b00b40264b35861e37ba52bc4e5098e14c2529c04b0b4613441088a5693ef026c7a68ef50035204e3eb881306fa201a429c4d910a520de013883692ef08e4709454b8a9625da440c55511010c1e1838f52864b0d2419249d18c3e3892459c4ef171510262c5840886c7008c1b147cd89ba1f32364c6171ab9167e30c88b2895b144c4e841f389b207ca0bcc25b13ed053631c831c81a70d3440640c59b020e52038c5f10caa193431e85f1008e1b2413a80c51c3219542b68071029a15bc03983d50d4e37ac1b884ad177605e432d833f0caa193431f84911b3e034c2cf820881a73cbc6638c3b03f6034a364c14d0d9120c607b85b8829b0314038814d14a6195432d80470ada3874622827d050630ac047819b166920be1ec85b88a1b20bc20c8830829b053432a864d0a192f3e272857494a7015452947278e4e1bc22cdc4e30b3505365dd807107aa05346f583d9018a196c1ab834106020af4023856f041220347978bce977701c403680c514a527b627781cc935f2eec40b414d818a01c407880f500da294c70c86550c9a0d5c2f8814d065626bc18d414d8cb60d5c4f685f10cc2195432f864d03563b141a0811f0c7e05ec73e4071829a01c4661c42901fd30ae66183568b3f216c257859f0e6105360a68aad853621ea0bcc1ad02f206220a6c64d0caa0534286c5f10c7905362f8814c895b196c7118d37067e1434705414d8caa1934615863f0922053413a807112e60dc407f842512e203146a980d2829b30ac03882830be2053455680c500e2196c4b88541084a25dc19f8e231ace1954326831d0c7e049c24884ac9acf01c4758414d985601c40a682829aa706b40bc414d8a8201c407f842512ee25cc32a864d1aa60c14181863f12be12444bb80c50cb60d5c4f680d38fae201c407814d01a635c26a9c07112e2031432d893a9a8b135c02581b899870c141a04cbf89d2367a622c6550c9a354a615c0c514512eee20c881490e702244394ad39cf6100250fce33143d2ab607f8071808e17bc2f88070939f2eec55689ce80e301c46a346c98caa193436449778a1a165a038c5f11cfe2b4c038850d0a8225da4e2c4df185501c64e285f10caa19340384c4384063e9a4e2ce7f0ade03144e285f115a639fa4e2c50d0a62271259ac30f060a3ebc13e4ad38caa193431f8fb30c7a02bc05a80c508b20c7418d83570576352415e8e6f1e063eb4285805e94eb0c74194831a938b14344e24a538a1a07a2515c5c50b8e2b1a512c5c70bc926be22c863e9213004c484494b8b8a179249dc34106ad164e2c98db5127506e60118da30371228602580491889220626d8dd490db012c0248c4282f3060c096817890d70de4434484589c63c3a3b3c5f10d9318fc22c831c8bff0d3c7b6425584aa28aa2c7c4eb031d15f656e80e716790a46281838311410486330865f0a96092409080930355032602387670afa15b406485ff028b21f4421837710d103260238f390ece1644064857d0b5620fc2b5858f0b1a0a440de827b09621cc434f86c91f2200547bf84cd00c221141a782bd02891b2632a88b31c4d17fe02387670ad616ac064858f0b1a19540ac8ee906de09d426682c710d915f60648ea91e721d9c2c8883f008e0a442b085ff0afa12c439686c90696330a364c4b10e621dc46c98047052215842ff84b10e5a15f466145ff8ece399c2ff834b008e0a442b089af1102216a2ffc0470522032414181bf0ece1b2432a8ee9047215842c7858d0cb621ac4408f610bfd032606480470ece15b414886c91acd22063b3858f0b1a0a44023865b05060a0443581bf038208e4763486b8ece163c2c68291008e0a0c14081bf038208e46ba84cc8fd729d459a80e715a51b260e0856b05050e9e4a586b483b701440ed40c9818a1d9c2c880c9187e0e9c36487eb0fbe391c1a58de0906b0d2c42146c9818a1d9c2c880c9187e0e9c304c383108517fe1a98d4510750e9e7db884b11021fbc20d8f948193011c14887671e7217fc0de85910afa032430483490d920e9c529883f03a620d425887e51e221cb241ac0c70f0e1cb43628a248d931b243f14609808e1d9c0de85910afa18241a7852f107e3ee41194609906a1f943f586091b2e391a41ac7870e621dc4364837d0c0621ac28b841b106903262c8888110e2) (q (ReplayFast.packedGroup 6 0x377479d855d1426282c31182b5044a060c409426989ba22543e641d7836a23841c78f4d13f604ec12580a1141e075c49f87cd00520e9a0ebc38f1e9a27ec0508a0f036a238429b813b049609ac4dc81d7056209a44ee8a130d1e1d646ee426b871e0e4409188d90ee6280c50988371221075e135813b071e3d344fd80a1141e14dc125801d0cb219441c881d7056a284c31e82e50b8e18a40f98d8f037a076440242b58142283c33086510626377c3758221141616dc4ec85a305b221220ebc38f1e9a27ec0da88e10f4604ec125801d032e067c1c889110306009c085816f13ba075c342426b836a23840508a0f032e067c26c84d11426282c46c89b904d208946ef8911030605bc3eb4269871e3d344fd81b511c21e8c09d824b003a22bc158804913ba1a1433481110216280c2298910836b0284507838f1e9a27ec29b813b013e09cc49f872b003a07c404f808313720b8409d824b0142283c26e81b50d621d4c1c7855f0c5a281c0c081b38fd20df4434413b8142283c4da8f2511c209a441440a181423d0c4da40a1814209d44da40a1871e24fc4da854704ee092447080a102760b5c17d82e11e6d04ee49f8029003226d400e81f1049606cc35686b50d6e1a64346826b13720b341e8816902ea281c0828019002204ec188844d1426280c27085c70222219c15a43d1927e00a41c789b51e9a27ec03f80a8859b0e3c4da8f4d13f601fc00e81970722244470f816f0216075e33481d70fc509ae1c78391024611fc1358a0314261d0448840a1871e26d42a38249003209dc470893f0496065c1c889d905da02844888e1f02de2bc43ef40a1803a24fc0f8802913b20bb40d986b50d1a0e3c4da8f4d13f601fc16680a102ea116450342cd81ce03ac7ac88ae84d70e3c1c883030599061629c855e800306141f088bf07a201341eb84170cbe193c25485bd0b4e000403b87c304d5000625f83d707a201342d3865f0c9e105c2de818507c222fc00089550952370c26084c31f1e209c51081c914690616000895507a214f401f804d07ae105c32f81a90c9e06640d085bd0b4e172c13c810111de0614075816f0f29172e1eb83d1009a169c32f864f082e16f400089550a7a195c0cc81a1097e09cc3208371030e3dda25fc3d707a201342d3865f0c9e105c2de81a9033223bc08080eb0f910f86000895507a200fc010870300c2294402680fd07ae105c32f81a90c9e066425384a90b7a040c2d3821101da1f3c03487d10cf61a0c334874d07c21fd473f8a3487a30f5c25f88ef01d60f44504802b0b961bdc34782651d8d172e1e88a09097e23bc0158396897f0f4450483d7000225541ec88bf0e06009407684bf14be38640f785739b9e01a225fc3d7000225541e88a0907b222fc076870309d2136c25f85a51dca1bc40f787531b8600044aa824b04e6296c4d344bf87a21f6450443d187ae105c32f81a90c9e06641e883e71e4623bc52f81010b7603ac2d287c887a328d41e88a5f076e28841eb84170cbe193c25485bb1f510f461eb8417000225540d481a50332197425f8e1907a2040c10c8223117e03b44f5833f1e5112fe1db8a2107ae0ff420b81a9033212a4477810107a21f1c45f43d794920f5c2b9443184ea27b21ebca49078e28241e9804d09aa00044aa803f005e0e6c3768a510e060f5c51a8f8707ce269c477840380fa19a21ebc70314920f1c50483d3009a13540008955007e00bc1cd86ef0cda03f41eb802d03fe245437e43d78dee1a6c1e38a09000225541e9803f0a7a29841eb872313963dcc23443d787a600044aa803f0e0604a45308e7b0de61d6c37681050cd600044aa83d3007e294402680fd078e282426a853d0bca11a41dd8f731442272c1d48403080a172c5e982b6868b0d1442f425581ce294a000c431009a135c25f800104aa169c5244255886212fc026825507ae282412f84a9079610ac45f80e10e063642218c3d7079a282212ac3d71412095426b83cd009909562cc83d71412097c38b8001009a0f245248255117e008c38181b70d6a1a04076806884ab0f5c50485990e2e3b6c000c25507ae28241f38a3504be03f429087450e9a19ac35b81b70862000445f83b914421d1c1fe83c714911c5e25f83d714120f4410188be87af0f5c45f84e304be080c78743d789c600c412f83d7097e3a521ebc3d7078a2884271803104be292438b80e11c2a28d41fe839b1e1e1bdc37781ef040207c435b870f13d6260c200842100aa14242cc89991b6e3bd270ac3e704a91c5e2548255094e1c5c6e08a348e2f29241e28a2104aa00cc271803104be0ff41cd8f0f0dda07bc3358f751c2a260a12ac8ef0052097c38b84bf04aa22fc1eb8a491d8a2824271839b0dee1a3c0758ec69deb298417489ca9d8f0294526807f134e3e1c51a4ec584aa22fc38b83d1097d1c5e7628a090e2e138422d8a608e2f23bc12a88bf1d8a282438b8ec69db70f440264ec787a2033238bca510e2d3b16477802904be138c0db86b51d631bd439f4e7f9e46297a73ecec11b950956477802904be080c0738255146a01fc05287031e81095625384a91f0e269c12a84dd1e3e297a381c4a90092012c3814a51821a042c5284e7b8b8e1714528c9cb1ee62942701c5c5086906262768f1a82c706b405b8188826704cc701415f82c6057a6f0c0331bc1) (ReplayFast.packedGroup 6 0x170418f82ce8397033c0ec8e7f05ae06640d0849703061c54026803f01fa22b445f84f1005a072c0f788c5112e008476088e3119f135446348c5835207640cc88bf092e03ec01f804d1f0e373c00088c5117201fc0b5868f0dee1ddc23088b0918b00fc0b780e70f21072e32f81a90c9e06640e582750b6e03ec15248ad892e3e1c11a81d905ae038c47d889b119608846f787891e8a092c53685a31bb1226e0b7802700fe29640868d6b04ca23123dbcdfb0ebd1c5624b8235019e076473f82d70dd6088c6f78d5f1d0e092c13a8eaf01c623ec4658a1513b229b2067c0cf05fa00fa24bc03b05ae09cc0e884c30f9d033e17e82d709d2076411181cf0076357c12586eb1cfe37bc74384a70952226c48988cf09be0e6c3788753092e24a478f82751232241c04480ce892f137c3148729030a125a0ecc53d06960b5c32b81a9034a193c0cc81a10cba129c4db8dd113d23abc4fa85c505f60bf449e890f007e1bac2748e931bae22b4125833f12da3b441b88f870e2a09cc4f189f10c7a237c07d84d90a6e18a40738d8f03b21eda29ec2e305c20d2c1728eaf125a258475d853c9d83373c23080009d7b003c7654ebb93ea29a44b04eb39b9e11640004035806a13fa757cdcf08ae000274ac9f51d2224b228dc6f90e26146a0edc6ed0692076a6ebc4e90432375a748c14311953a1e743802f004a226a743c913004222c21d8c4a9076123a60fc88e88763141c1d84e7f94d214f273dc5a3142139860868397805e04ac6f38396927317142e3893912a138562f284bd1bb924e67b98938988b0bac6224df1850a26ca6ecca1514da3c545204dcf9b9e129c1cf4dcf894e124c24886570c9e06640d0863f08be061a446c2fd0a7d124e43c849310f91fc61a5853e892b12543f984930fe1125624a8499111937261e9804c9b6f132c26285749b2f0f4c48e4d9187a628026bec4ed0ae935ae024804b00c5288e0078a22890717142e38a051ee626ea06cc0d9084a398420942ff89060bfa6b2c6651d5d30465f78c1103d13576332856d0bde16ea534c4e914d135162e384d90c5214e42f287611aaa04143614d0f84463792665cf1d05a931c62c884231ce5312604d8551048919065dd8640987b109452f4bd381ba006a42cc04b01da25ac42c426384c62112534c2231bb12266284850700be006a3bcc61706d2059a3b6c34f0b7d162e2c58a688d170234759450f8602085444c81ce8a17142c28746278ef2189c345868f0eb61d642f284bd0ed92d8e52f83b08cf3042c2e3867895e319542de42b385ca0aca47ec03111f92b4e0478fae83af138c0eb4aad842e3572550c34b1ac9164e2c98e70950b17dc7b145838b062a1253cc20b1a89298606e8eba94bf03642084a5b89620d240a38730930326041b14a5180563cca34fc5f10c85051e34f86d90ee2051c1928601024e3bf22a7c36f06d6153c39e43ed8c060fb42364a4b8b5a16cc2e74a2b94562b3c2e68af49493343c2e68ca2946b13942b84a2180ee1c9a50ec4df0735284e0d68b9c941f06f41144a0b87a616da504c6530c7d281e26a877709f63722501c4a308d121d62698d828e5f162c43a462f8c5e1cba088c5cd0221076e35c81da8223044435fc35d056e1afc6f849fb82b20daa4f5c02900fe3a1a4ecc0e700fe136c73e43d185720cec19c865307a1272e26d8dca938b137c37e41db8a02076a4dcc6530c7926d60b484a488e329f453d847114f126ae15c8316934f066c0c98186933308946ef49858b2210324c1c155025a061a4aacccb05da3082381c95505f61c0a4aac95516e20b945b1495585c60bf45fc493f8c6e18cc33147118e22108248ac2990f7d201615c83588fcb109c2dc44858fca287440242ff890a11a20d8c2ff036115062a085430cc524461a4814a91df3b0c63846fb89821bea475ce9f035a06ac08080ad1a910a963df82a510192386261898491b323642d389aa91b3339c2d28cf690e30e0c438447b91063a4423d48bf861e088478c48af80563b0244ac5a31891219e24084a484a3094401580eb149920ae6be82b6854b0a9443d482789aa13f449948058fca2f340fd8bfc8fcf16e402385790cca16f23f2c20518791f8e09680bc8fa33d9414147cf84e61cf20dac4d501d606d20b5c265015104260b5810902551f36325865b0b790a1e1438d688d870d743f382368543166c36182a115a51f1e550846c877f0efc2dc47a381b2164421384108f2b097c49041b18362302a12ac01f04a91c5e2a6848307ed1c0e17c82e1172d1bfe12d855f0dfe37c2358c20b1495172e15287c4897f1f7c7dd87e488ff233439544538bb60b52226c4c50ae10f860d6818687af00d46cb43d183360dba1d3c5f7067e0d0415e835885cf3af43af42d98c3235aa166c4290b750ad626a86fc8567171c1ae82b2856315141fb426b905606aa134caad101906c60d882ff19260b9c5d641f389b6135426f8d2283af13544e241d589ca04ec2b841b5896a029a09dc4c7098614c2050c9b5003a0e4405081d510b502861c78f4d13f6028450781b511c21e8c29b813b0496196432881d7053a039c4578269127e09ac4dc82b10eae1a340548911056a284c31e82e50b8e18a447581f28153009c0b780a88563028450781b511c204ec125838f1e9a27ec29b8269127e09ac4dc8197033e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c02887151281014601f8023113e01444698199009a0f044a2804b1d6623fc00f8dcf0002115c220896112a2287408686ed080624d47c3894900fe19a20ccceb311fe0e4c00f81ca804706e40cc8dcf0002008c130826f88b20e72130c3cd1d66244a011c1b90046014401f80131b9e000425384a904de3c7c38a88e313fa01fc22b8441142a2814270810d04c201346b5898084c312a42538f1f13fa004c1e089f9009609844f5426f8026373c00084a708ae115422088e3142228546ea8a051b1a120c08686b310ca1d6c7c141b99b9e00040dc8455116101460288dcf00021154458803f113e06e600981b90d6a097c20041b980621bd477d4051853e373c0008455007e004c0dc804d04de2804028894c84df00fc14f83b1037201346b580fd1b9e000422a80131d663a1c1ce81cb09ae0d8c13786ad0d6a1adc3898dcf0002115c2208a15140a120c08684350d560f9433941cb8026373c00084a71282135422b84410ebe25844a886f70de624e4086869b0eb617947c0812a8373072c6e7800108aa364400983f90372019c2cd43f98782012c1e98a188373004c271820303710ec61f38dcf0002115401f88b913fa25245188dc904df138c0098d6b041606e4070826e853f0f9c6e7800108aa00fc009829f117227f44a483b100a201321d8c29f07ce22e401f894900260f0450b804b07610a7e20b8dcf0002115401f865f0c9e12a414f85bd07b638c44e7822d135d0a7e6e7800108aa00fc1e0829f116225044fc804b00260ec607682a184be310a14fc3c1007e004c1d8889f116a138c01883fd0736166c37b86ef0d6e1c3c20082a1053e10821d8c03f076203b41e084a903323cfc4a243b1882e182a137c4e3002612a407e820b06c61abc336871e83b71abc33681528353131429841a5894e191a0ccc0130406166a028c20b0b3500fe01f8dcf0882000201fc051007e27a46e78001094e004c7578051007e27d42e2845513b6137c22c8e87143a1bcc3ad85e50c4614f4487403f9b9e000422c845503323abc02881431d2a00fc48983c109be245c025834d0dfa0f4c076891c83333abc4658199034317f40264199834206a40cc84a907a6040c45d834d0a7506860d08219034a228c75788cb03de373c000845508b20f0474388b1116a076c50e41a5834208647578dcf0002050c22a8459078224b448b89131206012c26f88e91b2d0686757804d007e17f474840519b9e000422b81a5044600fc10a80570342013426a802f01fa09bc46581a1034a088c02684d5042a015c0f7803f005e03f413783431b9e000422088bd0b8a135401780fd04de01443e341a18e2a0694111821500ae195c0d083b1061e0c040de836f07f20a14742899a87f32854026865f0cae193c2db8a111cf618f479e43b1834a0854111805707620a144cd82730e7a130c6f443b1916206a4009819901f6238c07387b2834b11841d883f9034a00fc0268e7f002606640d0830f166a00b40c188e309e222c2230c3b107f2125c73f8dcf00021154220846114290ec61fc8497034a00fc0268e7f1b9e000432b864f007611541d88e87142218f450a84d10c52004c6e78001094e12940b484411b0628121fcc1a5009a00fc24b83f91b9e000422084d5005e03f41cd86ef0cda143c08688bd0fea2952287c04d09aa00fc017864f0cae00ec1d8863d07361bdc34d80131b9e0004253850e8a7b043437b869b0a1f26d409544f183fe05bc3ea4497834a00fc0268e7f1b9e000470c84551d0e19d424b8457088213c43af86f70d361a3c009816f0256002c0b544f1919622f43a08de70eed125e0cc81a103060134743867502de004c6e78001094e129422b84410c46285443a8a0487630c3c78b41a586b20c0418784e91cfe0fe401d8e191b8e370c32786570c7a373c000865f035206940cc81a10cba129c2548dc1094a154c70f84410bbe04941d843f986b2066473f81a103060c3c0d480fb07f1118648988e3142220dc50243f99b9e000432b84a70f4e0a9470e84a48763226426643a589d2073c0078e5e84df07ec46341d984222162028c051021a03f425384a90eee281c37688c30a661c4c3348d6d00f60f941fc88b883970f4c4a640cf84de2112009ceaf0026033c4b082f91d6624b2067c01305f60bf475988fe802714f46e78001019e004c2258f7313ad004e06781d90a7a373c000801313ae271c45f84f11152072c026802d074a11844dd43a583fe03f40ec8e7f0a7a242c01088ce8397076473f853d1216008408682d7044637bc6af81cf1376092c007803b0762236c4df816f0096125c4c98f8704ea270c4ec89d28027033c0ec8e7f05ae195c0d081cb06e20e94375822309d237bc6af81cf1d0e092c007801300760ec47c28a2d125a296447d89b311962854025810d02de125e201868514a10e960e580cf05ae373c00084a70952013401f8497013e009c0b783a50a1e35c41408f1f08c2290444d88ca8a1f00fc013816f074a01347578a591366232c50a810d00fa35ac3db43a583b20b5c11088bf1bde1e247a289b3142a092c1d28a6c892f195c0d081cb06e2033c0ec8497117e00dc2878df100ad125e32b81a103960dc406784970e2b373c22a8000892f013407e81d905ae3abc47d89b31196285401d8f350ebe143c53686ed131e1ae406581ff1dae) (ReplayFast.packedGroup 6 0xff414b887e81c703546cc80ba81ab093c12f805101c62f941ec825f049e099c0288be70176277c0718be50b62040454b8e81041a03543eb88f706f2381440340e38202083c40640bb859a1f0c29782cd0496011c127825f00a209945878233006620445ee83d507862f7c2068bdb07fa0a543e040518496038c0bb80510a8e090c76f80970e860404125804704ca097c05d8e3d0cca047402b8e350a0a3d6a0bbc0510e86092c2a382650202097c05d857481c7092c028854704863b7c04b8f43059a1f0c023817701c6199430a85690456015c02684cc82ef0b343e1824b00a2151c1218edf012e1d0c132810104be011c0718b1b0bfa2c7c275857881c7149427285af00ae133205dc4e509d62c6c2fe8b1e80a3092c3ca8da703fa092c3ca808f04821cf42638da70202097c1338c4900a202ec1148aa301c600e419c40e384ce097c60b8795049605dc06b81dd00ba016c20a8c0f047e038c061423f81f2307c1fe834910b905de00d81ed02ba0b142a740bb811e090439e803300d6152405d854e80a3092c3ca808f12ca014205dc23f00360afc6fc405184961e5404782410e7a131c133825f12b604041148aa300a2050c5b780bb007205dc2a78395047e0682028c24b0f2a023c133825f12b6064c0ca80510673050c5b741fd8202097c133833903fa0b3219cc1f7041a3be45ea81bb15450b3612587a683fb040406a89df11ee1994166410184be093c133826517ae2ffc3a18b1081ab277c711843508520e440d680d5016602b46a483390202040c03681fc82033c0c15d87fe81ab06b46f580ff0d4e040419c806d00e6060c06a844b822e006a21ac1ad0496277c2188bef0982131c28487e6886310a44ef423f858a08fc00d441d87f20cfa202c15f0915100e30b848687f3192c32d85ba87d3009c34c868d11cd0bde08d814085e70bcc17b8c2087cf03f416843e58a721bfa1efc617091905c60868171004e146c349812a87bb1e0c72a8dd0878b0c0414142638406098a1d8c17d1dd90e760e281bd0af104f609e8124872b016c02c801286c7084427e88c2864f0bac46b429f8e46379c50e428f869e3bda137c3f507e6153424540cd81f20332000c0010ed909ae000850a84c30004525425d800223ba128c0010a81087e000893e83fb000447541f5800209aa0e5c00108a507260008ec2835700042ea41a58002173a0d0c00116cd05f60008326829f000423a411d80021dba07ec0010bb5038e0008eea819b00046d740638002047202bc0011d2d0146000817c809f0004308404d8002384201fc0010f0100de0008d4c804700043314013800206aa004c00102ee16fa002c00b000a0292000c009000200fc0664001806e00fc026800100a2053c00980311071000600480510046013c26a84db09be013400088ff039624a2000c0231b9e00040c08057044a38646ef8a6c80af373c000895d1f422582027c0091b9e000413780230376008c1e2800900c6015c48b804f1289018e0048023120624c4027c999009d015e1f380090046004c2808057083a089470c8dc70496018c071804f125a24a44838d450349038e0048dcf0002112c6ef891e80c7008c20e824b044a371c37583e70012004c03183091bbe242c48c8111120d018e01182251b8e3864004804f1252241c227892c80af053c0288949072a365423c404f9b9e00040c080230cae193c25382251c32119a01bc0091b9e0a3c0004009807e0022016c4bd0bc9002610f8051005e01346fe86f10ea600241ee8f871e460f9c01681fd03ea00dc02884d5029e008c027806300ae29b44f888bf12b9018e01188d311be22fc47d404f8046038c4cb88bf126900b600483e71e460f740a78051005e01346fe86f10ea61354016804f14da23ec07180578b42361a027c1a1006f00241f38f231f0e0144017804d1bfa1bc43a9821f006e014426a8dcf0002147c22088ed1346361c52a403780120f74028802f009a37f4379875b0dee1a6c376871309aa008c0308013009d0026028802f009a37f4379875b0dee1a6c376871309aa008c03080131b9e00040048037005a29042fe84411466013e0868d731c06252c3928e56806f01340fd821e8013013410f8023006e002403181f507862512004c009009e197c327814f082e16d425481c8809f013428f821e806f053c028802f009a37f4377870f043e008c2d381fb00c6015c1fe842101c2385a004c037009a087c0fd814f00a200bc0268dfd0dda1be433580fd0026018c1fe83a9000e002402783e91d060e5a01bc051005e01346fe86f70d1e087c0f7803704ba252201bc14f00a20e4c01180371c3210c433a82511341097602683df029d087e028802f043e00fc6fe804c843f00fc377866d029e014402680fd09aa1e3a0e5c2251c31053e028802307b2013426a83c307aa286403080131b9e000422c891d005e115c220839b149e291437686f70de6043433587130d361d6c701812b0bfa252c0a7814b0d3a1c8433b8e57009e10143a341bb80aa087c72f40518e2a008c1ea8050837336746c541999ea206ea028ca0100460f0c4fc805113fa0ff40cc84a9004622246df83d900ee013428f88148333008c32f864f1d6d014650080231d5e28542418f871e460f9c4cd8a1111c6097429c83d9009a03f4065874f0ff900fe1ec8023807e)) (q (ReplayFast.packedGroup 6 0x57e0af8e66887b10f46b045fd867e0d0418083588bef0cfc40283408bb735241ab410183fe04022eac711073110861fe84210e0221ca2e7c25b164916fe1c884cd04ce03f470445bd8a0a17ea2ddcf3501fd0e061c2884a834b069407e831a86ff0dfc1c087ee85eb3c0c47242f380ee330a12fc25f05e60bd45df45b184ce0d020d5c1a5035515e62148e408ae7080c0fc8bd08ad310dc252456380da39aa2a7c4e91b85153626f84e3110230b22a4c0390d150ffe5e48d211a36342c1ff8cb28a8304c400d453d8ca614f21ffc10b07fe1734415406380c610fa29ec55304cd146e09184688a1f19942db43e7834a3b620a0c01502810cd619a83e681f7065c0d380fa8a171924578450189e207240b34335866a0cb411844f181f203cc00944c784ce008a241c483094912a64848db2894f2c5c2cd8b4089333954241c4410c3511d60d78357065e004a233c125003510d62a1861909990dee24c87e086131b743da41ab835611a214bc03b12f90a4e1a4885a84cf17e42fb84cc84cb130c0f5424f842210d2120c197034e040a11fc6510cc216da0e1ce390255035e01284d514b90146637837b00a20c2424140518612014412582230442035c6b881c3049e13bc0e880111b2609920e1c24b00a2035c6b88221044637a479a84c30e7a08fa06bc0d71d49056631f86530a2a36f206bc05106020c340e1822104460a4c12581ad0ef605642148e011d02040c23383e101ae3c0c09284490442088c6c4415985260564028830d0442088c120823f078e115474083e084830c24125829300a20c340e182210aee09040cd8e9f1d020eec7d8424189460f820e2c5fb043d0566125805106020c340e2822104460a4c0ac82410f8611d44f3824e848325cc4af4159811e11e40ac8240849f0c2414b423f8612093c1338c3318f62af411f8c68892f0f4c07f429385260dee29789de85270a4c7524265849e09945908b2714e208fc5924293852639944ef429784ce09945408b5b16462d2411fc297047d0a4e03b824b00a20a4c2778f3501fe25cc21485750a8e0dea241c23100ee3a92149c29313be39947524479811e153c12042938612092c4ef8479046201dc24180470b7a1994149448386123a3423ccea513be092c02384290b7a01440e1822101fe39443d1866501c20c240e2830108ea0c3c18683430b3207bc12780c31dda0e747be807b0a66362423c8497094e2abc55d8483157d129e024802100d219ec2538f9f18a5129e35c802100921c241458d290cd1125e5c18b7b170e120e27e85c709a61c3223ccc31154e2dcc61a802109a60ed452e8c2e88eb151c6c98e85012e383c2bc44738bf60942229cb031666398459b429589de11ca149c2950525113e0e9801d01fa0cd412884cc86130c247524431894a185c58e414180320502184c05104960c24274821907a638321bdc29706f61fb2184c43106110ce60e9801d002635240d0430986120ce21bdc38506f23dbc4424309849e074c00e8051049613bc7068077042a03fc7008e8100763cd43a189df008e16f432586490cca0dec23385790a8a0c2405681ad051e0682184c1d3003a3bb43bf83091f3a123424a8c7718f217f462c437b9e6a00ec03b83db12ce0a3c6d18e3085cf06540c342b582fe05ec00942938f220e143e2425f85e62daa0fec2bf0035033616584cc818318d40d240bf807a02fa028c0c104be014412580cd056a277c297842901fe3a04173824f04ce2a8c5f38c1f1892023c1208c170f46153c14983fd181e04745ea81f903f90b9e15a80cd13be10a407f80c10a5e097c3a182e7049e2a5c5e581f910190b9e15a89df0852033407f87431d5a03042978e5f095a016422741fd95462f540248c1f03fa0f3460442b58182092c0bb41fd81da00942b941778f4e14bc51c40cd87b2030612f82b51242092c127826717ce1cf4263808f0482256c1bd82e700a205dc11680c1085203e40fe829701e6099c4ad824f17ce0d3c0ee8329109203345fb82e316dd07f60f681a102b23bb2060c73d098e023c1208da7147216dc06081fd12f90dee15a83398b72277a173c25f056a2484019824b13be20c44be824f04ce2f9a15ac37b078e0ce43a1845304be093c54b8ea506f605dc1dd8bdb00962f940f780e1056a0b9a1bdc45306721d0c12f824f17ca2a5c1bd845b0886117422a8be917c22d845f184d308c300840a4437b88a60dec11684611d4a3a0419c805104960f6c4b3834f0652011c2a785bd0cca38c43bd81ad097e0e141bf884a86f7118419c874304be093c5f28453152e084475685a71d4a3a04125846718222f2c11f8bd909da1f9c2a1856306e20dec5fa44678982131c3f3446186721d0c756825f049e23245f2445386721d0c752807701ee03c41e18ead089f1d0c12f89df0e0a289c149824f17b60ff45ee443589aa24ca19ccea5067210c407f433980ee0f0c12f824b13be05dc3748293049e09945878b17162631241fe8b1485270a4c40742e7849e2f6211fc04909fa084401284d5047d0b36173815284871354753873e847f148414a896a83fb003c54c8d2c82ef092c21887a6823b0ca44b34101809213f440f40e389ca28fa06ac61906dd02ee42a837080a3035405d824f04be01441328b0f04ce2f9c071852f0496011c1e98bdf07822f6c7388a2717ba) (ReplayFast.packedGroup 6 0x1fa23cac795168a05cc582479582ea05bc5d3478f857a3ef23c4c6350c62131a3c2c9690f03199c128477f833639d2262c4c51995100617c84008a7b196c29e4777805e390a3b7c05304d11ae60298a288237046c35c476d80a615da3a3c2ad06ca09ea3a0c0510e81090e27d82428e830814422473f91c225a239ecdbf0f92106c4444725909a1064427472385ca0bec5f8472189ae278238fc8af0e7d1c561a687fe8e23103c206819503460482387c84f083e1eca386c2510ae1131e1c884c68e132d440b78bb88e03154412486ff82ca2792374c56704ce1aca2bcc5790fd91ace038821e8d5f0d9416dc2db05a91a9e4f281651e990fa60b783e8835313240d4467780fe0662331c27b0c33151c51a45fd832e060a2eeca57179d172e2e588848b230824209458d84be09a22bcc29b0fad132e6f1804c89831304709444d899611322b1c87b0a3e2032294c7e110820df44284525865203f4136448f8e262272246c04911d110a61728d4486ff0dfc331429f805e0a7a0dac02b0369109e0288f3a854f0144153441d8c321aca14bc273052d0a5613a829487f3014447e43c580ea01bc00d404d83a601321d3c0251cf906d602881b4868f20fc3df426d8ad62fb4713851484bf014c11dc9151019073e17c82fb173d037e06f80128377006c05dc15d0175064e09b8e6c81eb15440af89f681b33c746e84073824608ec2ee406d84be3c32035c2fb05ca2fca029c42900e6156c06c806b04ee014c740836b0ada03d2035c06d0ab6036405a80af00e610a41fc806b00a63a045c580f106b235741b780f5816e19ca078cd490679014e036839101b203c407a855b016a02bc6a48013016e01cc0c9856d0aca15ac133805300360574339419381b203dc41740d98af201cc035806d0ab610a43538deb0f9a354c285833d06b204cc1b78672819b09b42ac40738ab6033403586e900da164403987e5084e0fe43d181bb095a0cfc0c980d883770ca419585fd0bee3d3413e40cd885206ec2ad80b700da03346ae82b90ce50336036807303760e9c2ad80b500d6148c29481cf019a0b1c266813f847609f2066c06d0ab606ec05780b5027e01cc214806b074e14a40e780cd1d022e2c05b84ff0f0609f46ad8f91091e3594252818f079a11a2066c55b015e02d46a4839101ee033420e413f8ab606ec0368329074e0f141a382bb1cde0f0409f43c580da0ca4196855b015e02d407a80f701e2158c30543a780e61e120ddc429074e01cc0368deb01fe0fe42dc81bb067d0e9e039855b078a0d1e035835880e701cc2ad806d0ad61594133834705760af47378bed1c4e078c29183af0a290d1e2ad807300da02bc05a8d490ad61594133806b06b20cfc1a385ab0b5e14242df43478ab601b41c88073015e02d46a4856b0aca099c0358359067e033470c81f1868e2032066c0f501e20154066801280e710a42ad806d00e60ae4099855b0ada19ca039c42903e2156c2b5806d0aca099c0358deb01fe0cfc729805504f601cc7518e63049213247c542f397f6211465a41f180da156c1c881f10b5616bc07e86ae83e301b4194832b0ab615ac2b2826700d60e9c5f68e270a2a10a41e180fe80d701b42ad82f3016a02bc6a481f10a5e01dc2148e651d02142c3e6806b0682077c0ee8bed1cde10ec09e845f0bbd0b2e09f8e6e80d7156c2b5856504ce09e405780b5069e0e44698806b045a14942d585af01fa2fb2035c0f501e201ac30541f180da156c73285650ad60bcc05a80af150a2fb413381df1ced033608f8e6e80db01b4297806d1cca156c036848d019a09e46cc40cd85e601b62ad80cd00da15b42148523185235942c68f69099903362ad867700db388c036880c817703341b8406d8852156c165806d03e209cc05b852307b23a0405d867283e301b4703848d03e11ae608f801283e30f640f846b385820db2165c2cb1985193e2f1887c890b277474c8d8a85970f64036c785090a0b2c036855b04ee10a428586b280db156c41880f704ee142c1b68371023e01b473742cb9986121416587850ab609d4214850b0d4e0dc2165c55b050610a4242855b04f608e428586a706de1f342ad856b00da01cc00d82cb17da389c32744858f0a12142ad86b9016e123413c834710251ae666184858f0a1ae47a2848d1e261214400881906ee202235cc6b90ce51be66ad827a8d73156c21481328d673a041b846af8a462fb2342c2bf06d519a633484831d15197e30b85de891b0d5c2ad848d0ada3992246c357091a3992066c23b019a0dba246c4290cbe1a141a983570686123228dc51b06351236740855b04f202dc297822d0a16074c4b386e907b6289c22e845b0cd20c6c24682a9092a12bc39886d90646216a355cfbb10e11a767a682d91c351a2e2ef8bec8d0b197c66146778ada1e1233ac097049119ce43487e906fa21f2334cb1d094914ae29580228cc7358c416465f80ee0d5a100cbf11832304c0888bde83e307c454d81f9179907c60f8820304022aa232ec44108b204f232bc2bb06b102ce05680b3003515ce2b98aab03e22a7a2adc0511051031626d80c50ab5066601481988c9f3c4c1e185148c8f074c0f3804d803a01322dac6490caa16d230fc19b013a352230dc37f0fbd0bfe17f89008c23187c5b4460b8722352400d8013023e0d020a0c1410025))) (q (q (ReplayFast.packedGroup 6 0x27941f7870084d7151c2b78831085609dc13a835306b2099c11681df1a6236f466385df088e10ec22084370086036c71689e511750366135827901b208b4091c9cf1019036606c826b024602dc05a80af09e209e418888db03a6007422686fb01e603e419c866705961f1c0f6831b002e332c469431189e2236c1358123088e036422c84f106060c440e9801d089a1bec07082d704f2092c21280f301f2289c01b8e6f008a199c13481ef069e17ec1288571099e21f426287b90dfa2a943158a9e898b2104315885482cf02c405c801a824709ac0b380d909e209ac13c812311b6074c00e86fb0cce0b2c3e381ed0636005400b805911aa13143e188bb0caa3ba2165c1d3003a0cc43c28a74824709ac278812d11790366278826b04f2027c2b7856701b208b4091807105961cac26483db0bae18c431a85e90f121f922ebc26b09e2036413c822d02460b2c26483db06360d5c13c878f0576331c1d78e6e899309e404f872b077603cc07c84c90be20c6a264c0b5015e046c73785db1f610b2e278812304d609e406c822d06220c0c16583bb1c021ba4435893a859704c4165835682cf09e446b412384d609e446b80d989e209ac13c81d3003a238c091886307b6109407980f9144e059c18d811b1cde238c53a831b03a600741ab80d903c21acc2eb8cc682cf02dc0e9801d0606111c01b8e291cde059c22c8612824709ac27884c91d3a048c471c6310c6a17a442c4123825a09e418d8a750246280a096c1d3003a04b2264c4f104d623544ff88bd0992236e43183da899317c413c831b14ea07b475f84c905aa332c7028901033a22ea45ec9ff11aa074c00e80391c161ffa431c8bd095913c6135886309e209e411680b70549235e11682a489e309ac43180b704f2235c46786fb089a1cfc4bd84f091af09ac43180b90162235c46d83db0a2601744b3811d198e237e74f801b087604f246dce9d0ace15bc05b88db106202dc13c84f091b70ca47bc48d784d6218c467c1d3003a04bc01f486384d609e4467826b10c6074c00e873f089a12fc78e88c906a6234c194836a91a706740c88062919300e46d984ff022a0daa278c7030f61044e6d98f5702260454278486384d6218c13c88c9119f08b41ac48c98ace15bc1a9826706520d640ef81dd1cde331c2f6843b1185218e2b3856f04d609e47ab886311630f6c3d882a5045a04744b3870301921e22431c7b1054a08b41a9883106521c0a135c26b04f606f413446e98dd20d5a135c27b04d622c413586310c6a159c13d84ef119109ae431827b04d625cc50984ef0ae23a2425f486384f609ac4b989711c0a218c2b384ef06a6099c1ac821506821e0c23486330c6e2322431c27b04d625cc50984ef12e21164431830710d63dc2465ccd50d622b8a464c35306b2032426348c78dba217a197c96707b5037e1ca832f01bd23164628b8f05fa328a462c2e305ca2efa461ccc71b7a177a135c27b04d606f415248bf81ce129a45ec34f12cd1e4648d824684d709ac13d84ef0ae23c6c3228543116a1e440c588af092222ec38cc3db07461c6423648bb9daa10aa3c8c6ab0cce0d4c011832d06da12fa135c56f0ace1e4431a883106a60f6c1c8826a8f23159c2b78343116a22e43d882a506a60324783839104ce087c0948469085a021c77087909173128c0c548b5824e0d0c78345b1860e37dc08983408b1f163c2d848b1861e11346f645b191c216c41a948af833a06540c148ad83a6007217ac12f026a0bd2386c3310e1922a678e891b07ed228e6f98ed88d570e3c25fc5290d5612fa44fca9d0f722b8244dc0db0829225e5d2884516d5222660a8be317e6044461147238e46008a06dc0db17a522160b181351d3d21fe42187e906ea21a220fcc5d083e1efa43acce5108a306a418c5e70be210ac41883528c1f183c43588730f1e146a439c4470606177a438cf6b06351936326851490d7192c50448659e020d5a42eca1f1e3d21660268cc68e4701342cb42018402211439146e9872215bc374485599e23384649811118d5213e0a78d7e909336f431f484782de2d52270c1d709c2135c67c4841991a3194676811119b920fe0ad84888a3f147c39c48399c6e0692418c2090f1109ae2f3863104d6331a391cc611912336c0888ce281b30c6c23480d90a350b86391884680d701ac61382e119591ede3db8c2105fa2daa416c09b06ce0922415c1d3003a05fc0bd839504bb05fc0bd825c84872ce41218cb6903f024c009481590d61fa224ccf1d1ab61262407c7d11cd920266de863c900f039c57947e781fa0c5a02bc0570fcd18be31784ae82a305440a9425f900e08c412f48078a5e097a30fc1a30c3d1c6638c8eb8848733341218cc0900b194c28a45578872101a1ccc4db0aae0e620fec97703fa0db22f6c5e70bda13320a8c1510e99200605c80b11ced1ffe0d781c9839202f2096c12d007d154e6a48091047a154a3fec03b1b551fbe00b81668fdb099c19f47e79d1213323f2c02304d617ea0b3c01502ce0e5219dc26706751f861fd89248fbf135426d8cd08a8304e42a047d7841230f23eac20908191f1e4b486fb0bd611ca3e1c1cb1f7e0b52031c4a500c611a23e0c62d12e9131615884c51e351ede17d8d4a8f6b094451a47b38f663012065c0cb18e51ece67a82e919191e8e421887d0706) (ReplayFast.packedGroup 6 0x230a188c7810ae103d602183a103a6007410a832509da0d4c07a8455078e110c18885710df6113433384728623259c0e985671c5a0c44206841300b2140a07ac3a103a611541e3818b035e03d4188c73d118d03d6276827b12ce151c18d8311081a20b407a45f7879e08b22f4c3cf0241178e1da85148bb70ecc44d842a8b7b38cc2b844e1900e2d4a218c3cd00850f5e43588c2864b117402142ff90d6145446142d39b42217a021c043012a089e113858c8403113478d87d50e79075e27081d71816134c603414b9b36052a04ac3d70129036e06d8412812b010c04a844d0b1a080419285bd1db208841ea850508620d4c1c8832d05a609ec3d886670f6e008c39e82ff08190b4e100804306a60254226858d064a01d4037822104ee3a8c1698019055916f603a806f0442350401a81170fba0f1475180b104f50c9604a844d04023b64021858d04420c9438185050f610c9604a844d04023b64021858d04421414218832504f63d5c058812f07890c962c6822107aa1414353840d0f621cf417042018086163411081ef07aa025422686fb0a0a10c412582d7064a13ac4b48e25060a1f542a384450e7a0802192c0430b1a0d3c110850500c216f418d82a90649172e2a38507125e0b52192c85f064a1b6c35089108b7b010c2c6834f00ea01bc110843106060f5428281310a821ba448d873d094217a22cbceef10bd14a603a87e30789141e11c82bf078902561eb80948943036c6f0840e87af03242c64095808610c41ea858d012a141439e80611045025603780750a0a159c2b7840d0826141c0af8195012a036c4ff89010d7612841eb81868a0f086c110827b0bd2185411c83c50176057428a836f0bf20afc1a9450580ee1632281c90102be3582218c3c300850f7e46484be83d31fbc0f442b18b96206c14e87a084a31ec42f181ba83ab218c09041bb8a061f12090c1bd045901ae7c4860a8087048437d80431afe010c27281210376075478d8a350df602dc13b82790cce0ac41a988e1072209441968d5907a63a0421883df092a01ac29442b18242010c33381d5069e0f4c12082b083ab010c090834307a60f040ea43ef813e0fba21ecaf303f2312a165c2c70f2107562728517089a3c6c3ea82ca8377048402181bb03a90ac622685bd0f6906ee02182230242198a0bac17302ea2c2204dcf4d013606ea090c43d0242010c15880af016a2ca46bf85db0a0e3ec473783570cae3c0221ec1210086087421e82b104ee38140cd8e8102ba39bc1de8fb0887b010c111821d0242159c27285270562331c28283d307823a0470082411f6239bc21e85930b2e0304435860f08760d4c16488c28a0b010c29382b1198e139410e81210446159c31b83d307823a0470082411f6239bc6d8844108b2164c41c81251eba0d4a1f7c0a1108a01e2158c043092e0486021812105621854774827707de3b741c784e5165235fc6cf81a90a0a087c0c58d350bee35021f7c2b10242010c10e856709ca149c663859f07de0d4a158c2b1054917a613d82ad1e9a184a158c1210ace010c28b8527198e0f4c2f480b107820d0c2f684a30d9238b4158840d05951ba652d885e8bd3010c1e982230a2e0d0c13d8f4d07821c44165c73d12b104861528043043a04842b384e50a4e331c1f782cb04ee10741a942cb8086159c0908527198e0b2c111827b09ca08741f782230192217c1a982d913a206744f28a5b08221cf21f7c267058e258a090c12105490b2e1e980428243010c29382230ace13942f482d70dd20e4413381211eae17b43818783059611a2090c6e9035e17a416b80430a4e088c2b385ed116a04841f787028243088c13d856709ca099c1c88639043e1c0c19581208dd317a416b83528bd317a43d8461381261052150c2a11806271461045e98086149c66385e90446183c021851706863e8a308c51b1caa21c22ebc06b09921312278c4a510e113260738436898b2b8c3dc8a9e886f2c645aa874116890fbe3c1846886c72d440738aec86731b743d742f586c61d7a148c7b1052230fa165c0c9043d010e021826884d7273c40940d992e60bd44af40438086036413b80ff084a09d4135854712d21bec20b897314261e8c6ad822d06860d3c0f68015055a19a430882ca84d703640218275045a09dc07f84250a9615bc20b854704d60d4c698878903be0cc43be88c284d703640218275045a09dc07f84250a96356c20b897301f60d0c471834f04d6393c165c871024e25fa135c6b30c6e116428881a50bf504764658cf280870a94064804281bb22fc44f4043808603741ed80d90a8e09d44b482a5045a218c08e87b1116a1c0a06ec04301b209d420b80dd013627947a687010cce06341968357045a074c46340dd854a010c06c8275045a074c00e80dd1a62199c1f3827704ea22ec0ce819501262e7415686691caa1ec424a806a81bb0364021834f04ea08b437d842b117603740f6404381b209d402183db04d6218c46b426b808615bc06c854704ea0d4c1ac8267045a077c69885ed1186111c45840438ade03642a38275106209ac46b83bb085615bc13b82750596010c45c831b14ea06bc18883390126036c15f82ac8673074c00e842b023622ec71780f4862308247d282c1024103d60e9801d13ca0fbc07a874707290b2e18181390262116406d8e2d082a)) (q (ReplayFast.packedGroup 6 0x35c1ea87cd078601bc04e822104360d4c13686c90222049c05882b905920f12093c8af0e0a210c1a387b6822308841ea83cf00de07bc1258459058e02c43df849310ea03ac21b409d813a04440c58279022a210a088c09d0f7e00d406b83d507860f3c0f7824b093e044413c8901022a20d417980c9083610344264111915e1c1441a8843068e2bba04ec0350a5e035c1ea850b078601d41e7806f03de15941258459088e0b1c20280b11a661c141f8809d04ea20d41a382f281af00d429780d7078e142c3e684430742117422a811106a60e440938c3f02be09e47a587fe82bf057c25f8f050929049e01a852f01ae115422e83a1078e110c3e6850b0222062c13c8324822308cc13c818b043e37e46ff835502be101424a40d7824e00d429785650ad614a40df827502221aac06b821506a6099c0d5850b097e3c7416588d306e106ae2b5856504ce16cc2d683bb0412145413683630355035e088852904f209d40df80350a5e07bc2cc811f01ae0eec10fc7eb187d035e25f8f1d094a125406b411f8a5e08c42b2856b1bf2077c5f68a85023e0f6c71884bf1a5e31c208fc5b30b5a108c263844f1b72047a088c52904f2049c01a852f0aca15ac3bf818b0922044410a835304ce0d0438c8209872216cc2d683bb0a49044601a852904ea049c13c818b093e1104297824b0462074c1048df9043e105c2118f1f02221efc2be82fd1516039c58141119bf2062c248833902220aa425587310db20c8c41d411182d204440738452841300d429782310a5209d409382790316127c0df856503be2fb4542841f07e2108c1044529824e00d42978233064b08b4698832486c712942b4865e864b1c0c42142b9817202c446f415f85720d8a093c12702bd082641a81a38fd61efa0afc8351e0d035e56b8cc1196e333469d80d682232b045588ad502222b4206dc85d02be082406d859103460c92239c2c508e5107e457809c85f70bec20f885c8a03179c318863510b110e645184be84a30a4c12843b18762288a004c19f00110bd601282f4885b3b8c08a4429812e1aba209c25b08510eb624f855686930d3c2c643358c960cd20a3c349028d0dde07c8500801306440044001872200021a5c0970ef10cf61758678849f009412743378afe160439d432f89ca149c26642fb8c3e1fb2168c52707860b42178c52707b6144c11642ef865e08b2176c3ad01b50b4e672859b1835047e133811e85230f0c14842d184361452167c0110b0d0b1e09a812f003505d60ba8708857303b40758a7c85230f04119425197f61ee465a421f865e08c2096c365072904a640a8828823f187c19e40f585a20b3c08f8e04806b28e407a803480db04b40588529141d00d60368129026e00d20e7cce7108a3072094c06d1a6e0a92036c0f5006a04a413a806d09de15c42a18ee91e3609e40e787b1043e396c1a582510926333a10fc12709220d2c7c941cf8aaa062c3d884910376094424f83770c0e18ba01fc1d3003a00fa094c7b1025201b4226803517d61f7408b8d3f1eaa073c13b8239054a0f1421c41cf84f63ba401f86531001052e7a3822a82531ec408ac11505da0bc41778b70822b073c60082fd16c901b607a8035022a09e403684170e7a20d445c845d025e04a208ac03500da105c41a870f17d6045408b873d08ba04a615280c9024e04d478383c301b5045608a806d006a1c3c5f588b904ee3a743c18a0280db1ec4036803504f222e409387f8822b0b4c152406d854a0cb43d8806d05e2255201ac035054901b64aa82fb17f500d607a82b908260e442ca8035038206fc03683f701920a442b38267043e04541e683cf078e0ed4221823115de077c39e88c3198e0b2406d411588d210b40a5808700c203b478381290f2501b60df82750382116427f8df7088e3b4c08a81df06d60f5c25f403585720a4407a8595006a0cdc5f584130572159c2b7841f058e01b220fc267099a082429381df07561452036c41f065a01b201ac59501ea2fac15c8f57006a10e420980f5057216545f58035081e13fc0088f57198e0b1c156459585721ec2209c2b901ea1ec442f8e591dc221ec5508792866f10ac39e806c85a70f341e78232857303d40de8d37062e0b4c22686671ebe104c15c8139035e0cdc3ff827b055a151c33a881e882706f407a82d31a6e165418b42d3837a03d416985f5198e149c20942d381ea34dc0de8317022e049c7178767027219442f4827b05260b4c1ec806f0b9622ac11545e991aa0bdc3ff4337866e0ccc3da822a8b2b113408b81bd05aa165421c850704f51656226811705aa1bec46a8e6d04ee02340f68e89146a08aa169ca0f03a60b4a281c2670bfd10e6331823281770b4405d82ce8827077c115440f8a4e077c11743f79bfe0d2c790432d87aa3bc20abc3ab0b2a103204ec15701390c9600c812508720fda07ac043079a03d2188c3cb04f20f2411642ff881a103c02c8ebe82c30f1c02140f5854a0c9402184ed068603d4188834f0826010413c827504420bfc0c485710c3e11541da818b097e3a246ac8191033a0584196805f0c1511ce697801a885f10bc23642ff89da159c1338455078e0ed42218e2d05fe145466382c901b61cf43d8888d12fd104e07a85f700850c4607a80430bd20d4a07ac1d3003a010c27680f506520cc40ef83110886) (ReplayFast.packedGroup 6 0x2ea4677883719f104de64a8c0d05d2340a098c57709822122096c41d0999049e26c862681eb0b647028eb50df61332046c013023610a2036c895188d017e04680d708b2017c332863b177630aa02fc0d7025a14bc2dc8b6d01ae04b42978c2b011a01b41dd83d508b203d41a98d31065608b40df830702620a04699805f024d01b60968b6d07760f54297808d088e116407a80d718563c242ef84f507d60d4c09b822d00da0a0a09bc1bf042a16c428a8341099a154c69a412d81ea0d62091cbbb0b69023604680f501ae16e42978358811b2db406b83d31856387406b83d301ea048c1ac8f09185607bc1a983bb07aa108c2cc812d016202e46a4813708d204e46e88341042a0234421413982b60eb400d82e71f1104de415822d026309cc7748144825b035c1e980f502463c241dd83d506b20d4c3bf88af05020a0c6928f89037e0d04093cea30289048e06b83d31856387407a87a2823f173c5a441118c7a201440440f581ea2db2087c02b14dd03d606b80f507aa20ba07ac0d7047614bc6158e1d0b72108c11f8121037a0d3c141827d0fa203d40c98d5b0c22043c0bf817b072a0bdc415410f890619ca07ac2830fa2064c18d40dd88262aca06dc3810c35035e0008b6c815713bc506409d8dba2082049c26f091102360eb8257015606c416688f28117003c037c01705d9008e54f8af905d22b2200cc1db036d0006000801900de008c0458567011a179c197408d8a0208aa037c0190046022c0de82790002159c275806f065e089410c85d3067637e41e981a280df022c0de8001003209d413c81bf00460234556806f00c2159c2b683c307aa18e427585ed08be179c22282fb01ea165c06d81570e79023628082308047000400c856d0045022e00c856d054901b64678f56803301b400080190e7d01b6000806d003213ac22d844508ae022c2c681ef037a0a4412586fb1e360804201849310e9022e03683d307aa1c9c00c82a480eb192c326406d80020064011c45b00850066000845b003215942cc800109d6111422f845700da3b640c785d10b1a07bc297808b00de01d41e18023011a09dc21c89a701623a7c233408d8316125441a8242811714bc0008ed9003208cc12f827504f206fc0e9818b023e007461f82610fd501b6000845708be111400c856504960b5c2f58bed0a4616340de832d062a08cc115850b00de01d40ef84050b9609ec6da8157068e094201ac4d505e90066000845f0032000411d852f006a142c22b835309d6063c76c806d0b1e066c4d3836f097d01b60ee87a30572062a01ac019000216cc2d68f2707cd006611d852f000213ac2f58bed1c4e00643e6803505a2048201ac21b0a2601b200cc23b0a5e00641ea812080331594000830f084600641828035088a115c7e0883f04ee27ec0454035800208ec10d852f03a6159418784230032105c1a7830505ae07bc125845b088a115c3398165092a00d426284c9061101b622d83da806b09dc4208845111100666dd86f8800300042b68034800300d400083d907aa142c04e856500321634037807501ae0c5c18e822b089625dc036827b012e024c0e9801d026e06bc0468333002501b60e9801d00da1ffc19982f681af000404e80190b1a00d41ec83d50a161f341e1821b04da035c13b83d907aa1f3428580d70b1a086c0f783c3079e0b5c2cc824b10e60c6c2838f4d0e220d1c0eb8897094e073c2e4852107d21d2a06bc58d00ea01bc13d81fd013e0d241e183d5079e21cc18d851b0e560bdc16185e90942097200cc0350aca006404e409986ae097a011c48b080a121c04c86cf07e9000604e80350aca000400cc39d0475000604e803500020c7418d80190a5e148c5f682bd06ad006604e8001063a00640118ad906ad008e0118019013a000418e835714ea09aa011c019013a000418d831d05ae00d42b2856b04960d5c1338a75057a082415d89cf04da2fb41da83af075614ec3cd816701b9006604e8001063600d42b28121152a074c00e801908aa0e841da83c70886142c01181af0bd209ec04682bf12ee0d941ca801a811b092433a80930281008e2858121152a0b5c2b281690316101c6da82ff092607bc1a38d111772343460d8d1509a6043a00cc09d00022a54090831b006a008c177842300321264278401983a600742d985ad039600644ff82ac8047027409081d3003a2a5418d80350ad602342cf8bed1c4e0784178851105ee16cc2118023031a0d9c438825d04f5023654a81210a36127c177808b83a600742b285b30b5a06945f686210099000604e80350aca15ac000852f0a4616bc2d58bed026e1164098808b086a0b042638357062d022e0d785ab0b5e15942b5808b06ae0e44263861703d2204c24a857281170c5c12f8989089e072a000c45d013a092c09b813901ae39b4046808b11aa06bc06f800106ae0e4423a8122800307bc00083ef03e9037e11981f081af027409b81af088e04e422c803508ba15942b5827b01ae0e3c11c8f050a821b3c088812706060d5c133879101be078c1b4868a824f0e3c18b812d04bd044602282d7049607bc1198303092a075c26285d70dfa3e9c60240d784f606bc04e80350aca035c0f8835707220ab433a809308ea09aa06bc565024208cc0e9834f003a19d47a682ef034212242d984ca813b16343d180350a5e)))) (q (q (q (ReplayFast.packedGroup 6 0xd401b81ef007202dc6d9811909fe29a413e86a70496380474083530682196c0ab8a5f0045004e01b803500a600240098f35008a12a42a481ad1c0208b41298d31039e0b840d14045806e004c79a8009006a00e402980b7038a010c1168ebd09fe118c22880450a2607b41eb86670e19004e0048037006a004c2548549015a38041d882c68027002401b8035007202dc75e84ff008a004c10a827306a616c40ab83de80273a04116827d0a262b4c3538b62801300dc01a803901e603e40898009002602b40bd40378ab600dc02e821d006a02bc700854107823ec202ec035006e0c341a7845d05dd011622e83da806f00d418680451a7a03e41a78053006e152426081a0806f03cc07c80370606014c05b8e6f038a010c13b805b03c2118c228812d07ae16f41bb404587a600d407980f9061a0c0c1a7822d008a15241ca81f4808b08b407980f9006e0b5c01c81ef01c2092c05780b71cde09f402e8045072a078435385f3069611740bf844708b2121c3218495023a1bf42624023859e014c0708459079a0f040498137092a008a035c3c9008500d601a8497006a01ac2ad807380a610c2035c55b006a088c13e80b5015e149c296821d00e603546a388091b7a0d4c3258d4900d60f3407a8a610136297a07ac223049608740f78053078203d479787b681eb014c070813c80d702d405780f301f20ef403540d580e600d407e83530446149c296821d1c023a0405a80b707823ec406a84be80e700d4111827d0496149c296821d03de014c07082d7069e01cc6a383cd07a63a0434e8a5f07823cbc07a407384fa149c296831b00e602dc05783cd07a63a0434e866908d1035613e813f1d4603542664137826e1c94169413d8e4a03d2090c3c901fd03f61e9803481eb227c43682a0813b15d42a287d6806b003c07f809d06a603d401a822d016e0274194817c81eb03d404e819281eb00d407a809d001e08b474083531a6207740ef8e6f027a10ec663865d0c8503d604e8035045a34c404e800f006a014c07e87030aee014c02181c50312191422a8a5f01e903f604e800f006a03f40be827d045a3a0456986a703ba297c737813d1c62110c1ed40f5826e03d207ec09d06a503d602980e10e4a0ed40c6409d801e014c1a781b1013a03f40d680f5016e128c4c18ecd0c8636dc16a40fd801e03fc01a800f013a03f41a78053045a0484260821282433a0403880530086110c1da84551ce2358416b80531e5e03841cf818c81fb190c1a780fc81eb06b4090409d8362003c01a80f50139048671f8182813b014c1a7822d01fe3a0470081d310c60ec475f8e7100a2143404e40fd88aa0bba07ac34f00a604840ea80ff1d0203f413b844d0df607140f680f5112503f6090813304fa19cc09f80530cce19cc1b3804d019203f473885fb0e450276028809c839f014428641c589da010a0d8c0350635023622a83da801f00d40e28a47001e07140d8808d006a014c1168db7098225e20e2c00f006a1c0c0d881a2801f00d411681c506360d3c0d8808d00a636dc26081ed001e005400b8edf1c5e0b543fd897306e107160d8876d011906c6046811b80a60582046c08d039e00d4116834f038902360e7834f036203e40798035045a09f418d811b011a016c7374193806a064a0e7c035064906c601a81b103970d3c1168d25038b014420b81c183a602720d8c035045a34940c9c22d1a6205f638181a281b710942a54035822200d4036c2790ab500d601a8063837a156a01ac11100c600d401d81d109863804740805300a21f3c40e8057035a02b41f0817d04a6006c251850d104a01b4462405780a2207406d87e91c0a0dca01ac0631d02044410a80b7038209cc01a8193097e0dc432986490caa178c02b41939d0212fc78e861d06d612941ee846880db0b141a940358c8611541398e811c0a085405b8053032607cc62e8737006a169c2d2848d189900d603680350d51018e031855a82f735241a94063878e04440798273016e05ec07c84bf1e3a02dc252846900c637442ec836c82f7044401d8643094605ec69c80c3011e381402886a5103905ee08880af042a00ec0d8817b06a506c60888273015e351c07c80f3007608547028e2902ba0cd41a983bb00d505ee32184a3093a03e40798d4906ee005c0bd860a822303fc1e3811100a6010c2ad41119c9a0444321855b037a06be06c87a28223156c0df81c1037a08540f78110827305bc5a4411181fe03641a1842507760d4c3d1831f12e23ec41408d5b01fe110424880d9082e014c070817b02220d0423984ab18ba04e40d785a3168e2d3c77f8a7e835f038439c8e451616147401081ae827303840d885a3027106c607087390a3a391400f81af835e228433d86fd198906be45080688223351c08841ab80a2068c28682dc834b36dc26081c48347014440e419380a6236462e411d823a30120c7c53902bd06366888aed19fa29e460d417f8a9a375202ec05d003505ee32586531ef63a6a0b3c5a3102d05960f9816519f2136467b416589a2134c67d412d9ab204b20afc4d90abe36046bc40db86fe036a09bc37b10a1008e09b802300961ecc01188450dfa22046124125888a049206dc0db1039056e021827e82af192c3298e9b08ca18f20a0c4df0ce104e613881391bea00ac37b868f13ba029c0b78bb48273) (ReplayFast.packedGroup 6 0x32ca0a5c0630dd632c47a28def1ca632cc64984cf0056052c1cd86ef0cda0f0c2d181531931052e03186eb196201ac1078c848287018c0928acf0dd632c40358c85041e018c0928acf0dd632c4125814b042e050c61c86cb0d9a1a343ac828505160a3462b82751966109c053853502da35a20a5c125159e14143cd414380c61bac658821718720a141538c570b4609d4659413d850a30e2092c01f0496018c0358c85024a09d4659814b192604f465881551872375c0a18b9682ab049413a8cb30496052c649806b190a083407380491dc9052e073801f00c601ac6428def029632c410c8c3902aa19fc34489dd0d4e32720aac049041a0b7a0a5c06b190a083407385a3054e1b2c34680a702de11745cb4125803e092c62b80e7149a1a1c33e86c7024a324c0318def03de0a141538c39043232c42d38ca3076635d40258c98824b092c62b801f01ce293434786f700c61d7c6588285187208641d2406380c61632035c14b02aa32c41118e19024a05f402980ff00d617720bec0d7029505560a5817d1c322cc40c08c9309aa05544f680111b26315c12c807d0306038406b418399262cc409283a7159d05560c0814b0a2e05520c0c14b02fa38640928de51c9a00020bec14b13aa02ec06b4155806a02520a5c155026e2b3c659814b14d232c40be8c931bde13e46b881ef187213f402487f5050a1d2c62b868104e60b7c598417d9966052c5348cb1026e2b3c0bdc0250279052e0aa817b007605f4658814b192613e46b88c3904e60a1462b417d844636aa0a5ccb3026e052c567417b972e04dc5678cb3166209c40b781811926136c6e586f70d1e05f20aac30d02aa05ec6498181972e2cc40b78cb308aa32b40c5864302ff18b43f9417d81ce029a0bdc30d172e0554598816f196609c416b84db172e12dc005839682c712044f2415582aa32c40b183d31945058e65981551962088c6e38c570a72014409b8acf061a2e5c01085a51e16324c0aa83cd1961055609b8acf061a2e5c0108cb309a2055464983c7194607640abc3b5193105566598137159e0c340a5cb97004204f62d184d100a2093c25c896e826f08842c6412f844207941a48aac824b141406b411b89a214843a88d86821f345c2cc85a3012a346205dc221001102e61cd8dcb021d01be017802b1619013e2058152803701bc2f0804f007e005c05c801b016e02ec56d811b082e14fa08dccc90b72286c089c0ed0f9102ee1ea85b9143621ea00dc03f0036013c05c8cbb167600ac00b87df096a00fc05c804f02d22cec00b8cd1003632ec0da8cc90496029c073898a8173005c027801b017232e401f80ba817300fc05c80bb8226290a05cc0b9009e005c01f87df00de188c22f8b9b005e092c6bb8f310dee14e435b8c5b080209cc5fe408780fe1ca474c8e8e80df00fc61d404f80de37e4037803f0722128c61d8e9b0e2a021c0ef85ed009e02e405b83f6817300fc61d845f1171021e4008d35067d01be251803f0d3d019e0de858c807f00042828001016e036200dc01b000202dc01f846308fa058c1e58972807f006c00080b71171006e22d8c3a802f04dc61d81370946019c05c80171a6a08640df82250a4e062c043828100de178408d85ed025e08f400d8a61007d02e609b8017050501be00b813d00cd005e09b80b90162128c74d8017017601bc12385f106a501be08d85e100ce02dc09b84a3029606f451e803f017204941e9806e824b128c05882c7134e02ec05880b91d3e006c16381248297005c0a580668177005c09b84a31d36139c03385271b7a174c0aa81bd0446200405d4155802e139c03385270ba6133409b84a3147a02dc2f0811b04fa04fc70d830b02960c147c28155030e06541e98411007f1cf43f887b0802f139c0338527026e128c51e8e9b016202e405b811b043a086413e803f0ba6133470d813f0616055c00b815503da061c147819507a6104439e83f717f62e6417c87b082af006c0ee82d4807f019c09b821904fa087429384a3147a3a6c05880b9016e046c078896703da1a9c00b8059007e105418a842b0e7a32043d8413d8ac204de00080b7026b141424b412d8c9626e2033c067016e046c152406780ce1394274828280cf046c25188b91a6634d409a812f00ce14144428015113214c2033c8b909463f046d68066823b067c2fe411b8cca15b45dd8e2a82332b9c0fc8c40808b088c02241139d52128c28786650c8103f6115858c810f058c05b8086807303ec004402980520e1c01c40f983de163207acf331d32061206acacd0c522b3a059c009115a08b2043c9731d42163202fc05300bd019e000828280cb019c25887310e3611b43b880871c8a25644bf8601137a01942698f9680cf019c1a68e44815b171c08581c2813739a42c640938a7208da039c21b0b1901761a287b0808b0864112825e807300a40db403785d6253a01ac05301ad008e00486b880271dbc004c0130012125a009c00901fe156c02981610012004c01a82831a4a03640d781570b620d4a009c00901fe014400980350236105c186834f038208b2009c03500120c340e54009806a00dc00980091d023804011807309520ec405682c68047004c0048e011d02087401a80370072008c25483b1035a02b40c0844b0166094c23c811904de14b41a9853d0681008e0098009043a)) (q (ReplayFast.packedGroup 6 0x2ec40188033000201f2092c3d900a600cc00083be806301bc5b88bad07b22f1c2cc80198062135c02882050031048e26a82111aae270207bc4db049600944b78539170e09cc1318b7081d72a4c1ec8bc68067048c0f780f70e8a19ac1ec8bc701d62eb41dc8bb109f60f2c5df850500de2dc423d8125161a35441fe8032824714143d340f787b22f1c0758bad07722ec427d83cb177e01bc4418b7081d701440378b7107b22f1c102806f108a2dc2019c033176d01be2ad806f079e2eb203ec3cb0b7101be03e8bbf01d601bc07b8273170e0a1470b8b7881d70f645e380eb1792168c26a8051073625bc37784b90cda148410781fb173e2de402ac055025d03ae1ec8bc709aa014413a8279170e2c34037839b0dee1a3c52680e1000101f61ec8bc709aa01440918bc904ea09e45c38b0d00fa03ac38f412387b22f1c2d384d500a204a4586806f01d625bc2ea85390a6e0fec0914129882e0f642aa85b904e62e1c1428b79042e14141524123976e356c5c340338066204208ac3b3175902ce51f8b86815709d410c8b8700b70a145bc405983a6007446a805900b60ad203cc45900f10266190824c80f302ac05080f9013e026409e80788133026422f86590ca218fc05982a5147206ec0de87b10f7e0e3c14e886e8167233404f80ab0106026422f801d03a602cc08a8123068636a41574123803a048c142899082471964328863f024618ac31689f314d60c340218f2a824726744d8899505ca0c3442541158166233404f80ab0106117c00e86590ca229a431f8115050a265208ac8cd003a0e4408a8321050a26c43158860822b26744c840b3919a007414289a481571634055839106a60c341e6801d03a617da055c3cf003a074c1e68230813b299c3148a6281331984328808d012b00d42db408d8a5e00740e9839107b2026203ac21102a501c60048358809b0f1c2344023801208ca007c057009a14140298071004601d404684ef015638640988651001d023603a807100ae141405986b880eb008c038805700a60f1c04a402380e2013402b850500a609040048e19004602542b78e2d06ae0ed422e835914ea1e3c0ac8075198d008e2828241004601c62ad805704f21414119876e80af0f4c2ad813504ee00fc2828e8102290136091805700e20f4c026407183a60074319863700a60874427404d80ae1394319863702460134251805300e236dc5e7809d0276014c2728d850a0a086407f8eed03da113c18b84a9035501c631b805709ca048c0e9801d0c66013424e850500a6092c6638e2103de086473c807101fe3a0413b80af1c0a2a146fc842d0782164c392845505e5015e09185050252015c0a6808d095a3d24119414d8c6618dc091804d00ae331c2b78567025214140298425029a08cc02686471c6e16fa038c0710fcd053602b84a30a0a04e613c827512e60456702807680af128c31b81290246074c00e8633009a14140298459027228fc6c281a5089e0c6408a8f3512e6015a08ac319022904e6277814d022b04540d1409d80a60272094c12303a60074282800903a6007409486b306b104a619883568247156c3b7850500a6048c021800904820c4407d41238a0a08c41148a0f07a616ea08bc1391755034e2a28d7c80ef01dc43f80d3069e048c0b6887a81a706cc43e887f030201c403b81230ac60d0c0aa83ed12b20e8c7388f2e80ef04a403b887f036621f42f8818300a604a443f81b310fa04b408b856301a621ec0a885851285045e0de8d3702fa0c5c08b827d0fa20b6a0c1c87f025206040c18d3682a321a40d9887d0c8618340a84183837a203c2b0418182460a920bec1bd1a6e0d5418b8283022e39ba091c1b310fa04a42b687e910d20dd442185f11c8e0554091416d90b605b42cc82930fd221a41ba8843036621f4094869f09223e6c25785630e6206f40a3416d825201de00081b310fa04a42b6887b0fd221a41ba884300e205f4021816d037a0d3c42d815514b63cb403b8e711dce074c471801d001105f60be816d81a605b20bec07702aa04a40d9887d0ace15bc3f4886906ea210c3938a0f1c02145c0e98503190505b60d9887d025215b42b187e910d20dd4421807110f615540aa858310ee39c41d183ec82ab1fa44348375108606cc43e812902aa15b433285ef141505560aa87e910d20dd44218417025206f40ab8a5b10b60d3c0d9887d0bea12c439686c5084a01dc4a98877081e074c2c58cc71f69055e43d829d0f7d055643d8417101a034c28f84b082a3127443c414b83fe01a20a1c0510406369209ec051108904960288721110501ae26e805103720fe2031c063053a0492031c06317f201ac658813d0e82324a09ec06b196201440318bf9027a0f2c56780b10766326209ec125194603b409e412580a2018c5fc806b19620814092884519250496092813d879e2b3a092c06317f201ac65880510d62055a078c04b1ae901ae1ec8acf00d6018c5fc820300a2138c1e983c1194632640768faa8163135c105815080d70f3464940638ab6018c0928b3100d632c43fe827318ae086409e406b824a2cc40318f3500d6321428b82730076050c7848c2b1c3a0db425f80b101e237e20a1c0631e6a290c659412582860494567814b042e30e40f780eb1946018c3758cb102aa0f2c649415581c200ac41385a30002) (ReplayFast.packedGroup 6 0x1cc05884bd0b8e157c5808b891d621d5a058c30d00aa01cc18780190c52014426c82d70bca1da43b286f50ea6157c29b8b071bea2e8a055c5a50ab901ce187830d003218a402882d700e6171c05585370032136447c40ab85ae0c3c186801900a201cc2e3862909b217943b287530aba168c2d28bb507922eca039c30f061a0064314805109b20c0416b8b8d0a6e157c3aa875b00e617142218b9080e713642f24055861e0c3400c862900a20c0416b8073015601542798449016602c405f8b8d172214dc2e2809a80ab01cc187830d003218a402884d906020b5c06680c5019e2e345c48b7b0e521d5c37a828516ea01546e58a88819f18a426c8d4516fe2df439487570dea089c6e58a86819b02ac039830f061a0064314805109b20c0416b80d3019a033c0c28d450eae2e2437a875f026e2a22067cb7b16fe033c5be40d380760c041878273016634e441984c31c1e07aa067c5c70c52136442b87288183355408280c0819b2e4c5da8b8306ba0f92062c2231b8d03062e386c281570c3c1868051015502fe31485c70826026c29b8b7e816709cc14b8f2501763712058c5a30b4a02c42098b8f07922e4a058cb8107922e0a055c5550c8600643148833037a206414d80190c5215543218833037a2064447805305321f2a039c051061e0c3400c830105ae025c03980b1082602ac5c185a507a62e02058c30d0602025c039805116f62e4c29c80b3079a02c2059c5a507a62e3a058c0c5171101ce1808097061e0c3400c862900a20b5c2d180ab16f614e46b3809b0eae171437a8b91050a2dd4039844315121d7c5c440ab8c5213642e380a58bca1d943a9855c8137136406685e4801302fc0048de4812f09cc2a886ff03d501be2f28e3b0ebd01b65488acd15fa0a7c573405b883212c202bc4bf037a204a01fc2fd0216171c35f403d82ba1a12008c053002100c66ac88a8802b014c00a8282804706f402980b70ac2005613d8011802215dc2c680150046004414a832c80471d0c04d40158022151c0e285708023003c28280110062151c12280151e862f3c51f84c109de07b45148009045d00460188e850a8e091404b8a6501c628a40088eab1e86008a019c50501f500c62828031006613ac01e86310c6a28fc13a827701fe03ec0a78cc70352030406d8228807b18640194031806600c413b8121008500ce2758a3f04ea037c13b816101fd00c62758a3e801f000402b8033001e15b402180010a0a39340188358801f0004282803d04f2003c280822c807b00042b680430a0a116c01c40338066015c000403380021414019803f027208ca019c56d04d100c600085f1001d006600c803107822f1a018c05b179200f45d68019078605ec549401980662ec402d8bc9007a2eb45df803107b201bc5e38b710b420062018c06d00b62f245df8031152601f62d2811280db2ec45df80e100fa0f6403680fe80fb00f428283da80db016c5e4803d175a136c1ec8a9300961bf40f7806d02862dc2036c3d91526016c5e4803d175a153c2d280f680670f5454983bb176200cc02d8bc9007a2eb401880250b46294c3f0812280b701b402d8b7100a200f44228bac80db016c5b88203040a03aa02dc03d006224ac02d804300da386405d8a3880db016c0378a93161a039c03682230222035a036c031007a016c02184ef00a2073472e857700220c046c980631c522e1c1ae86b90f49016e0378a93173e083403e805b0156203202dc06f152601b458680e7173e0834028805b0d721e5a02dc07d09de00c410c805b016501f60378a93173e083401e8bad00a22f1c2ad8279161a039c027c4d5016100f61e6803c808f09e40078576807b00f41e78a92807b00f407680d2807b2f1c0278b0d007a2f2402382110b4613440a9874d0d9a0a9a01ec03d00fa011e1da8bb0807b00f401880e101da00044088937177e011c2ed407d80a200c43588b7104f215dc0078d7b0f59013e5e3821100a2027c00f80e7009e2f240678bb700fe0294343867d00fa0ecc034804b176101f6028806100622efc07f807d0b4e1eb2069c3c7177d033e5e3804f1792027c01880d3078e01f603080ff0001013e12a8bb10b46039c04f806100620ecc07f87c8806300c454980351792013c586807d178e16e412a8bb102f6045203ec0311526013c586803517920f345d6807d16e2080c067407d806a2f24028804f161a00c454980e7079a2eb426d807d01631bf400383a680fb0f34022803115262eb40fc820d16f22e7c284804f161a00d45e484db00622a4c073801f00a2166405c896f074e1bb437b86f1097a002c082868f0ea6029c2ae838306fa0adc031832903cd013e02880311526014c2cc807d16e202c45db8125009e0f245df80ed02522ec44c283fd08421eac1398b86825304941db804e824b00d45e4803115262f1c092817b1759049601a89e6816301f45b8803b00a200d45e480311526014c2cc809101622f1c2dc821109a20a5c05e8b870a72013c1d9842317620fcc0a9849f0e921f045e1404f806a2f2405885b9178e13440188a93042216645d680250776013c5d840b180fa2dc4274803b079a01140e6803517922eb40188a930b3203da03ec07d175a0f34028803500622a4c2cc8bc70b7202c41d98bb080fb00d45e4803104c62a4a019c3d3178d00c61ec8053024a))) (q (q (ReplayFast.packedGroup 6 0x13cc3ec8ae88103042c15b86d10d221b4c34c825b0a721b8c049810901023b22031c00d026e0c3c1ad835d00322afa01ac00d000a0b5c26c8629005a18a426c830f026e0c04515800d000a0b5c20985e50ec21da408287130dea00dc6bc835b006a29dc53d8a7108aa227405f8470806b003409b8043061e00645598ab7079a11541e3889d1576190c55c85b9156a11bc2d0888a80330c3c00c402d804e05bc0564019806a02ca006c13700860014180830f05ae0064111800d005a03541e68063158600bc05280250a9e12f41258f30805b00641e68089005a0c041878063001a00642748223000a0b5c05880c518a20a147108c3681630144314802109b22cac0b7883701ce03d40548c8b024e3144643816319190226187805e80ab017c215402d86020c3c03180050042003426c839b0de61d6c00c82d7068601544298173005a0c0400c83d31942110464f402d8c5200942e184d907361bcc3ad8517005a16744a14055800a008400680190a2e0c04187806305ae0d0c26c839b0dee1a6c6b9846a801b0064180830f00c604dc0218005061a0b5c56683cd1922003401d80d300aa190c655818b009b18ac3f9400d80860c0416b8005061e018c00c8137159a00841e68c910782325c02582231b9a092c0268cab09be0e6c37b86ed0cd613a402a816901a6031462a8089001a0434058408980f6022405e8c9b00a63d9c29840558042137c1cd86f70d3635cc058404d89be0e6c37b86e70c5605cc1c6401986020c3c09b8043000a0b5c00c804d195e2b3422a8c9100c6134c3af86ed0e261bdc34d86f30eb60154058c441194d01560108106809b006422a8301061e018c3148137000a0b5c02689cd191e004c0588b2d04e20152058cc8f00c618a414b80b118a50136180830f00c604dc021800505ae013456188a7014a004c56180630c520a5c55780b184b6063a052c62901620154539404d86020c3c0318019026e001416b804d0142004c2d180a50882322a052c0a50c52171441b809b165614e414b8c50814b096c1388c51052e2caa026c00500420c0418780630c52136416b80a48033013400c40a580de0e6c25d88c0809b0c3c18684170efa013200cc30f0602001409b81010086190c16b806300320294090844309b204946548acb08c23292092c30f0602001409b81010086190c16b8063003202940908443076a13640928ac91942325401081d8824b0c04187806305ae001402181370202006431484d9024a2b142308c9e824b010c18786430b4216e4447412180c632346478c890c56168402f888e814b13640524019995e2b3465584d3004205cc0a48ca708860064648410182420c041878063026e010c0028455191e04041ed412186020c3c0318005008607cc017813705ae35e437686f70de61c4c34d875b020e11046528ca702f62b1a083c10d1296380c6b9862308de26d2052cd770de61d6c378875300a2029200cc397020e18ac00c849b0b8211bc21f410189a632245618d2b004203b40808863186d04560b784d3151e2d4401083b503b22d32089c433006d02a6138853700fe377474c80a8822308546a140f781da1382078c4170b723b3c3fb40eb959a2af42e380ad0bca349c6a740e384b60d740448092805b00b41cc40df82e605bc5ab40db8c52171c2f287610eca04143a9803706f21572069c16f165d033e62280ad0b8e00842f28ae715be2b943b285370ea6109a066c173108d02e62e38e4a816329cc1388acc815705cc0b78b58814b18a426c8e1480ab015425e815e814705bc013810b0b8e0d746ed812a808f042c013816f0e161b04095403f807e337a012c1411439007e12080ba8033134c0234005861a04dc0028043152202945d58025003e2f140518bbd061e0064269899f01da07640808baf16ee085425640a5800a0c3402180a3177a04dc548801f178a16e4108899f01da11541868005124e0c3c00c8bc10c8618ac3e980bb1035028e20b834312fd01ce3d681bd0f3d011e315806e8087163409b830f0086014c05d804701f5010e2c681bd16d900d61398264803f0f4c00f8005061a00d41e68bab0086035a01ac30d000a007c01a83cd1755007e1868005061e006426f83d30782089c27482230a2e0c0400f8073006a2a445ca8b0b1b9603143768b85020a0acc14286d680e713a41118e2100e6035c5858b77018a0a145c24073844613a471083d307260f0411380e100862a445bb88a103f21bf2021c4e90446010c706401f844e027c00f80ff01ad007e113801909be027c05c86f70d060e4c5488baf177a03a4078805f1c4207e45bb4005800a0c3c186801905ae18a4058801f00ab13642f28e3b1be90016002801f861a0154187801906022c04209807315fd001600283c7000a11540588055061e0c3400c862900a2136416b85e50ed61d943738753015618a40ba838c800b02c4187830d003218a402882d7000a2ea400f8ba509b21684052401f861a00145d48137151a09541dd8ba0800b0c341138a8d0782145c18780190c52014418082d707a62e840258b89174a03a400f85a50aba1d3c3ab81050d021a34034800503f21b5c051407380e602fe18086a681630154187830d003218a402884d9060212f42e385c516022e442af87570dea37d42218b8880e70154187830d003218a402884d90602) (ReplayFast.packedGroup 6 0x3a4024814a808f00140b7800900060084006810b00860b5c05180b9025631a418f8697038e044466f8c4100fe01243374035806205bc08587768063171c010810b131a2d22016c0090c52010c187802702ca003400282d7006200b431485c7004a2d1a018c0090c52010c187802702ca00342e3800505ae00c401a802508262c9201ac629005900c60138043061e0594004862900620b5c002802d001900c60048043061e009c0b2800d000a000c18682d7068618a42e38021021602b42f2806f0f2a1d843b281050ea60c9c01b836106f200d45a18163006100d638985c71c0611bc4f28031967e14dc6b3873b066e13f44e44027801200140018021001a04dc18682d7004e136431480ad02e611541e381150199009e004800500860c3c18684550c86037c0c5804d000a002400180210086007e22a83b5078e34746898d0109a60762004c00500060084006810b00860c3c16b801f00122d7c0b78027006200d422a84430c86348468d812b092a1a4c237848e806b2d7c0b780348063009c002830f0086007c0048b5f02de00c463f825905021f6a018c00300860c3c00f83c11a0a012c002800916be05bc010800d02160c04018824b01ce1a9c5af8d0b00fe22da018c01f00860c3c013800500122d7c0b780510fb5009e00f8043061e0024186818b08aa33ec0028b5f02de009a004c01f000a00340858043061e0b5c00483c700620f4c01accfb02ca1dda018c01f00860c3c00483c719f6000c006800505ae05a40b9808f1a4231fc1ae810b0882346c2e682b70da61bd43af83d31a45002601d830f0086007c5358137060200240b4808f005e0dac0c8819b033a040c0e4402f82d201da004c043061e007c004845519f60014013c00d02160b5c1cb40098012010c187801f000a00340858301061a0b5c6908173072e22cc67d80b3088631fc1ae83fe8013010c187801f14d60014006810b026e0c0416b8091012e31fc1ae802f1a4205cc1cb8cfb079a00240188026805f010c187801f1a32000c076800d0602025c63f835d01221c5c1b6802704460f04017879903f2313c02c8e5e805f014c09d8cbf1ce20fd2013c043061e007c68c800301da29ac69185b91d9e08443de80bb005d007e09b8301003e088c274802700a614c41e98e211c022192013c30f026e000c013801f044600d41e6805e806b13a41e98e210f3a01f421e401f804e000c09b8043000a0c3c1868343003e11541e386430b72011c74083e1006a347c68b81730c5a03c2023c04700fa345a023c0510422168c03940358042294c217401f806a0144187801f119a0a5c13980bb00a61d7200fc55b003e00d41878301001a000c013804701e6014c09b81bd1f1a0154108816680ab33e463e80551a1200c403b404780a21ea40de879d042233e463e835d00aa1eec0188d08803f009c028800300860c3c2dc801f0f521f2403e810e803f010c2dc813706020c3c00f8e8106d628a40998076806b009c001813700860014187830d006a11541e380ab031603fc3c9403582ca00d45ae817b169500d60b78051014e1a1c347866d0dee1d646e58cf9084e12e43fa402780060c3c07680e7006a009c5a58b5307a605ec5ae4027808e038414b800301da0c3c01383d318e5009e023803b01c200d400180ed000a00340858043061e0b5c1e98ceb1ba601540138d06808f038414b803b006a000c002800d0216010c18782d702ca011c67c8c7d00aa009c684405593961af407140478b46000c021830f006a038414b80ed000a00340238c6b18e60eec031812307f60152023c16501da011c03183bb02f633aa031c17b19b1009e0488026808f14e42d1821101ca03b402880210096054c3a28d550cd6021407189c105121a8a01ac00301da04dc180830f09e60f341e38443076a345c07b8a4919fe134410885a302a602cc27d80cb0e8900be3cc80531015009e05e81690eed000e006813700860014187800315fa009c0178abd06ba00dc36986f51af21154573402f808604dc001800506020c3c1868035005e01b201ac16902de023c540402f88aa009e021813700060c3c57e800506020c343218af702e618ac03684f3004e02cc01a4027808604dc1878afd001a001418082d7157a03ac1ae84d302262bec1258d0e8007003409b8043000a0c3c18682d7004e000c2e384d90c5200940178047005a29da023c6290892190c547803583161fca017c2d7000a000c00685c70c5200940138137006a05a40b9808f008e11242098ab8804b00bc0124047811e037201ac003001a001414f80350c52136400681370086001418082d708262acc0628097019d00d622180268007009c002800d021604dc021830f061a0b5c01a8063008e13cc22480b315f22afc02881730c5a0e2c36f86e51aaa1a6404980030255011e01d8ae9005e136c023816902e62be4040808f157e14e46bb8f310dda1bc43118d550ea605e44338aea811f00ec1398ef28103092c12d80c3011e2afa023cae909b6042c16b8776806b2a0c0b78047089200d457440478c862be40c5817e806b136c3bb4027800a0034085813706020c3c16b8a2b006a2bd40408a83004e05bc023812b157e1a4c34b87130de622746fa846f15d2279422a8aeb02e22be2040c137061e0014006810b05ae0d0c03182b70daa1bdc0408abf0166)) (q (ReplayFast.packedGroup 6 0x16a41e3804f1979000e00081570022156c2c680230fd206f43c3837d0e6221a400a803d028e39bc42d81dd069e0f42000c05316da1634064852f000200242dc8007082e108c43e84b110ee1cb438384090746002c1c1884306fa06f42f988690006145452d81df10b5002e2c6852f00a62db400085b9082e12c4399857b01921664004800710fa1efc063800b01de018403283430e4e20d2005c58d0a5e014c5b680010b72105c25887310ee20324004800710fa027c2b089871085000e14187d1027e13342f582c10b3e39b4001400980a614bc0008f08800f00142b686650a5616da001c31b00060c62002c009000a00740e9858d000e17da004c58d000a0f340028009037a3c9c00e81d3079e08c2004c00509e6010400e81d3034e065c6f281d1000600242828103079208c2004c005003a074c3308651147205dc73983cb0461001e1e68005800a027c03c872b000e000c7934007800a027c03c872b010600242ad80670019001600380050a0a005a002c013001628bc002400b8032001e1c8800706a5001600285170cc219442db8156800f008409b82d7003e055c1c780131e9a08d40288005014200740708011004a168c00388d100d60aaa003c0050b460e3c7a6801d03f6014405084d5005612144a383f90332221c3568007001620f2012c8f512b619dc51d4021800a145c050801d03a603ec7938025003e235a009c02100260d0c00c4021933a2654009801f02b600cc51c401f800a145c3308651012900660028517003a074c07e40138026005c28280130b1a006451c81bd1472001400e81fb09fa0e44000805d13de265446e85a3023500660098017000a145c3c64017800a145c00e81d30462097c07d82a480270014050813701f62674452817b01ae26b2006c01d133a24144c8899505c60262002c55b133a00144d4800911e20e3c7a68a3700a2003407c8957040e00bc014400d8142267400289a9001223c41c78f4d146e01445178a63001a188c0178086801b0e3c00680f900ad0036050899d000a26a45178a63001a0e3c7a68a37001223c40288169010e02741898144801b2674002838f13523d3451b800911e201fc02880a1003a19843288013124605bc0b5868d0d6a0fe44ab8a2f14c616dc04385790c4607bc02b4005800a0034004c09f00f211fa002c55b002e09ec019828100121dcc0024017871e027c03c80830e56002405b80768027047405b811d013e0a5c3954005871e09e4002400d806602340ab4009801226444ca801d072207dc190885f008a200a004c2230722000c1a84005823a01da001c013079a0024002800d0006009400c801309d2088c021830d022e009c6e3805318d238841428c408007009400c80130086000c00f80348007000c1e980128007000c0258009002e1894012801900260014010800d026e010c1e68ce901da00b4620811900d219ec33581051eea00dc1af872e805b00140018021001a042c16b8e49002614241118009001a0014193831f03cd005e00f80170086009400c805100120034002830d05ae045c01880370da21b841c440178086009400c8089002613a41118009000a000c006813705ae00b40628b4901ce125c15880171c4204643c54017802e0a8a01ac3c119ad00b6634835d0226092c12c854f023d009e0b481170076371c2a780bd18d2092c048803e804b002400280030042003416b84df1e9d006600680090b8e001416b8629003e00940068005001200b43b08105006e0d7c3358013044613a400c8599004e000c010810b006a0f041e985311c4213dc02385a5168221b466980a90752034435140479b8e16946304035805a1d840068009003213642e38336805b0b5c006800909b218a4512402789b20d7429c853109ee0cf200fc3cd00250066004862909b20034002800300420b5c06d80ac8027003400485c7000a000c01082d7004e004c26c8629003e00d400c8025005a02b42f281690ec2023c082871318ca00dc1bc85a3013614cc62f8db5012212cc2378d6f18c500b631484d904b60d7429c80c10e9e156428c833c803300b400c40358c5213640b980ac805b00240098629001a171c00282d7004900660048013001a001416b8019006e1b44370862900a20e2200cc01f004e00341ad835d0032319a00fc009002618a426c8027001a171c002800300420c3c16b84f30166104c0568173003e115463b401f8c5213642f287630cda11541da85a300ea31b2009c027001200140018021001a010c187801309e602cc00f835d18f6134c221802d029231d200fc013001a002400280030042042c02182d7006e1b4c34c812b02e6007a016c455078e0ed468981d91a01004e004800d000a004c0168891006d00b600680090b8e001416b802506fa0a7a009c005001200340138031006e041436986990086028418781650076000c010810b026e0b5c016812b00f605a400980bc80630034021835b06ba0064634402d8b8e008408586930ec204ac08484770bca05a401b8625070a023c3688c690d2208dc2c48286804f003400485c7000a000c010810b00860c3c16b802702ca00b4018816f006a33dc051812b18d21a4c335804719ae012c27d89c1121a1cec1fd83e31ab6337a023c00502de000c01082d7001a042c09586950cfa002405c831f0086011c0888ce91882) (q (ReplayFast.packedGroup 3 0x1c400d8f950fd1002639a871d00b612c443b84171ce20e8c23640078002156c0ab858d037a000c43e8015016a21ec2c280c90a0a003c13e80070526216c52d84170b4e3cbc4a18e81187a022c30289f6800f000c43e80010ab6003c0ab858d037a005405780b5051e17c409640038002055c2ad858d0c46000c00387e90f0e1e8c39881bd0ac20df4434814710b60d3c00489ab09ce2882004c1bd016a02bc1be8d4910d204fc28140078002156c0ab80b70a0a0362001c0010c4611342aa81570ab6000c42188351db2193c30487e9016e06b4000887b0b0a055c070858d03de0144282877b01fe00e456e8f2f167a) (ReplayFast.packedGroup 1 0x443d81570b1a0324003883500121dd43008005000221ec2c680c902ae000c0038843106a00243ba86030b4e21f42ad85050bc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32102 : (runProg 6 (evenMask 217) (s32102,get4 s32102 0) p32102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h30 h32 h38 h87 h88 h94 h96 h100 h102 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u12 := (R (R (R (R (R Z5003 u32 32) u38 38) u76 76) u96 96) u102 102)
  have u23 := (R (R (R (R (R Z5455 u32 32) u38 38) u87 87) u96 96) u102 102)
  have u43 := (R (R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102) u107 107)
  have u48 := (R (R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102) u112 112)
  have u60 := (R (R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102) u124 124)
  have u11 := (R u43 (R u15 (R u12 Z519 12) 15) 43)
  have u16 := (R u48 (R u15 (R u12 Z765 12) 15) 48)
  have u31 := (R u63 (R u23 (R u15 Z1573 15) 23) 63)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u59 := (R u63 (R u60 (R u43 Z3024 43) 60) 63)
  have u64 := (R u63 (R u60 (R u48 Z3270 48) 60) 63)
  have good : Claims4 f s32102 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5226 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z981 24),Z6544,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1983,Z7237,Z1983,Z1983⟩,(R (R u60 (R (R Z3094 u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z206 1),(R (R Z5731 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6729,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2326,Z7571,Z2326,Z2326⟩,Z3357⟩,⟨⟨(R Z403 u88 88),Z6106,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1316,Z6888,Z1316,Z1316⟩,⟨(R u49 Z2610 49),Z7792,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3663⟩,⟨⟨Z715,Z6278,Z715,Z715⟩,⟨(R u30 Z1518 30),Z7075,(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u63 Z2811 63),Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5343 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1010,Z6588,Z1010,Z1010⟩,⟨(R (R Z2053 u36 36) u38 38),Z7277,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3175⟩,⟨⟨Z268,Z5966,Z268,Z268⟩,⟨(R u24 Z1195 24),Z6761,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2384,Z7614,Z2384,Z2384⟩,Z3437⟩,⟨⟨(R u65 Z450 65),Z6156,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,Z6917,Z1343,Z1343⟩,⟨(R Z2670 u36 36),Z7851,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3733⟩,⟨⟨(R u79 Z750 79),Z6320,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z7128,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,Z2871,Z4783⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5523 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1070 u81 81) u87 87),Z6628,(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z7360,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R Z3227 u94 94)⟩,⟨⟨(R Z297 u102 102),Z6018,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1268,Z6806,Z1268,Z1268⟩,⟨(R u113 Z2525 113),Z7656,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3524⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z6196,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1393,Z6994,Z1393,Z1393⟩,(R u113 Z2727 113),Z3773⟩,⟨⟨Z903,Z6418,Z903,Z903⟩,⟨(R u108 (R u100 Z1852 100) 108),Z7168,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z2912,(R (R Z4851 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5607 u32 32) u96 96),Z141,Z141⟩,⟨(R u24 Z1088 24),Z6700,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u106 Z2179 106),Z7446,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u127 Z3261 127)⟩,⟨⟨Z353,Z6062,Z353,Z353⟩,⟨(R u30 Z1293 30),Z6841,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u49 Z2550 49),Z7747,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3601⟩,⟨⟨(R u79 Z658 79),Z6232,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u30 Z1454 30),Z7038,(R u30 Z1454 30),(R u30 Z1454 30)⟩,(R Z2779 u38 38),Z3842⟩,⟨⟨Z953,Z6462,Z953,Z953⟩,⟨Z1886,Z7196,Z1886,Z1886⟩,Z2965,(R (R Z5106 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5249 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,Z6556,Z985,Z985⟩,⟨(R Z2002 u47 47),Z7255,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z213 1),(R (R Z5793 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 (R u23 Z1133 23) 24),Z6735,(R u24 (R u23 Z1133 23) 24),(R u24 (R u23 Z1133 23) 24)⟩,⟨Z2343,Z7590,Z2343,Z2343⟩,Z3375⟩,⟨⟨(R u1 Z411 1),Z6118,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1323,Z6894,Z1323,Z1323⟩,⟨(R u113 Z2624 113),Z7816,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3684⟩,⟨⟨(R Z721 u94 94),Z6286,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R u30 Z1522 30) u32 32),Z7097,(R (R u30 Z1522 30) u32 32),(R (R u30 Z1522 30) u32 32)⟩,(R u63 (R u23 Z2821 23) 63),Z3886⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5364 u32 32) u38 38) u96 96) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1017 u88 88),Z6596,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u100 Z2075 100),Z7290,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u30 Z3195 30)⟩,⟨⟨(R Z272 u38 38),Z5980,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1235,Z6767,Z1235,Z1235⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7627,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3465⟩,⟨⟨(R u12 Z471 12),Z6164,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1369,Z6944,Z1369,Z1369⟩,(R u100 Z2685 100),Z3746⟩,⟨⟨(R u79 Z755 79),Z6338,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z7134,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R Z2880 u64 64),(R (R Z4790 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5539 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1075 u81 81) u87 87),Z6640,(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨(R u106 Z2167 106),Z7381,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z309 15),Z6026,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1277,Z6814,Z1277,Z1277⟩,⟨(R u113 Z2531 113),Z7671,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3547⟩,⟨⟨(R (R u12 (R Z589 u11 11) 12) u44 44),Z6204,(R (R u12 (R Z589 u11 11) 12) u44 44),(R (R u12 (R Z589 u11 11) 12) u44 44)⟩,⟨(R u60 (R u12 Z1404 12) 60),Z6999,(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,(R u113 Z2738 113),Z3795⟩,⟨⟨(R Z911 u81 81),Z6434,(R Z911 u81 81),(R Z911 u81 81)⟩,⟨(R u100 Z1856 100),Z7172,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u49 Z2929 49),(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R (R Z5654 u32 32) u38 38) u96 96) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1092 24),Z6708,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u106 Z2187 106),Z7451,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3317⟩,⟨⟨Z366,Z6072,Z366,Z366⟩,⟨Z1297,Z6847,Z1297,Z1297⟩,⟨(R u113 Z2571 113),Z7752,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3613⟩,⟨⟨Z671,Z6244,Z671,Z671⟩,⟨Z1493,Z7044,Z1493,Z1493⟩,Z2790,Z3848⟩,⟨⟨(R (R Z966 u81 81) u87 87),Z6472,(R (R Z966 u81 81) u87 87),(R (R Z966 u81 81) u87 87)⟩,⟨(R (R Z1893 u33 33) u38 38),Z7201,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,Z2998,(R (R (R (R Z5139 u32 32) u38 38) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5265 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z989 24),Z6564,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2027,Z7264,Z2027,Z2027⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z227 65),Z5829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u23 Z1155 23) u31 31),Z6746,(R (R u23 Z1155 23) u31 31),(R (R u23 Z1155 23) u31 31)⟩,⟨Z2348,Z7595,Z2348,Z2348⟩,Z3395⟩,⟨⟨(R u1 Z426 1),Z6130,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1330,Z6905,Z1330,Z1330⟩,⟨(R u113 Z2635 113),Z7827,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3691⟩,⟨⟨(R u79 Z742 79),Z6298,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7101,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2840 127),(R (R Z4757 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5387 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1021 u88 88),Z6604,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u43 Z2096 43),Z7304,(R u43 Z2096 43),(R u43 Z2096 43)⟩,Z3208⟩,⟨⟨Z281,Z5992,Z281,Z281⟩,⟨Z1254,Z6781,Z1254,Z1254⟩,⟨(R (R u48 (R (R (R Z2479 u16 16) u44 44) u47 47) 48) u64 64),Z7631,(R (R u48 (R (R (R Z2479 u16 16) u44 44) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2479 u16 16) u44 44) u47 47) 48) u64 64)⟩,Z3491⟩,⟨⟨(R u106 Z495 106),Z6172,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1376,Z6970,Z1376,Z1376⟩,(R Z2695 u124 124),Z3760⟩,⟨⟨Z864,Z6346,Z864,Z864⟩,⟨(R (R Z1817 u97 97) u107 107),Z7144,(R (R Z1817 u97 97) u107 107),(R (R Z1817 u97 97) u107 107)⟩,Z2897,(R (R Z4815 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5558 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1079 24),Z6660,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u106 Z2171 106),Z7413,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z318 15),Z6034,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1285 u81 81),Z6821,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u49 Z2542 49),Z7685,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3557⟩,⟨⟨(R u15 Z630 15),Z6212,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1442 u96 96) u124 124),Z7018,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,(R u113 Z2745 113),Z3811⟩,⟨⟨(R Z915 u81 81),Z6442,(R Z915 u81 81),(R Z915 u81 81)⟩,⟨(R u100 Z1860 100),Z7184,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u113 Z2943 113),Z4895⟩⟩,⟨⟨⟨Z179,(R (R Z5662 u32 32) u96 96),Z179,Z179⟩,⟨(R u30 Z1096 30),Z6716,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2300,Z7472,Z2300,Z2300⟩,Z3324⟩,⟨⟨Z380,Z6090,Z380,Z380⟩,⟨(R u30 Z1301 30),Z6867,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R u113 Z2576 113),Z7758,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3635⟩,⟨⟨Z689,Z6256,Z689,Z689⟩,⟨(R Z1497 u94 94),Z7052,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R Z2800 u102 102),Z3860⟩,⟨⟨(R u24 Z971 24),Z6488,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R Z1918 u97 97) u102 102),Z7220,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u106 Z3010 106),(R (R Z5160 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5284 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1000,Z6576,Z1000,Z1000⟩,⟨(R u48 Z2038 48),Z7272,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z238 65),Z5958,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 (R u23 Z1188 23) 24),Z6751,(R u24 (R u23 Z1188 23) 24),(R u24 (R u23 Z1188 23) 24)⟩,⟨(R u48 Z2364 48),Z7604,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3418⟩,⟨⟨(R u65 Z441 65),Z6140,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1337 u94 94),Z6913,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u60 Z2652 60),Z7832,(R u60 Z2652 60),(R u60 Z2652 60)⟩,Z3716⟩,⟨⟨(R u79 Z746 79),Z6310,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z7111,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,Z2859,Z4772⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5416,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1057,Z6620,Z1057,Z1057⟩,⟨(R u106 Z2116 106),Z7331,(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3220⟩,⟨⟨Z290,Z6000,Z290,Z290⟩,⟨Z1262,Z6789,Z1262,Z1262⟩,⟨(R u49 Z2514 49),Z7649,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3498⟩,⟨⟨(R u106 Z505 106),Z6184,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1388,Z6978,Z1388,Z1388⟩,(R u49 Z2707 49),Z3764⟩,⟨⟨(R Z888 u17 17),Z6410,(R Z888 u17 17),(R Z888 u17 17)⟩,⟨(R u100 Z1848 100),Z7154,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2908 u88 88),(R (R Z4838 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5589 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1084 30),Z6672,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7430,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z335 79),Z6042,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u30 Z1289 30),Z6826,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u49 Z2546 49),Z7740,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3575⟩,⟨⟨(R u79 Z647 79),Z6224,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z7033,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,Z2775,Z3817⟩,⟨⟨(R u23 Z935 23),Z6454,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z7192,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u113 Z2955 113),Z5065⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1121,Z6723,Z1121,Z1121⟩,⟨Z2304,Z7485,Z2304,Z2304⟩,Z3328⟩,⟨⟨Z394,Z6098,Z394,Z394⟩,⟨(R u30 Z1305 30),Z6880,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u49 Z2595 49),Z7767,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3642⟩,⟨⟨Z704,Z6266,Z704,Z704⟩,⟨(R u30 Z1508 30),Z7067,(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R Z2804 u102 102),Z3866⟩,⟨⟨(R u24 Z976 24),Z6536,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1923 u97 97),Z7226,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3062 127),(R (R Z5197 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5236 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z982 24),Z6546,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1989,Z7250,Z1989,Z1989⟩,(R (R u60 (R (R Z3096 u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z207 1),(R (R Z5746 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1128 u88 88) u94 94),Z6730,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2329,Z7576,Z2329,Z2329⟩,Z3359⟩,⟨⟨(R Z404 u88 88),Z6108,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1317,Z6889,Z1317,Z1317⟩,⟨(R u113 Z2621 113),Z7793,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3665⟩,⟨⟨(R Z718 u94 94),Z6280,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1519 30),Z7079,(R u30 Z1519 30),(R u30 Z1519 30)⟩,(R u63 Z2814 63),Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5352 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1011,Z6590,Z1011,Z1011⟩,⟨(R u100 Z2062 100),Z7279,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3177⟩,⟨⟨(R Z269 u38 38),Z5968,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1198 24),Z6762,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u106 Z2393 106),Z7617,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3439⟩,⟨⟨(R u65 Z452 65),Z6158,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1363 u31 31) u59 59),Z6930,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u100 Z2679 100),Z7852,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3739⟩,⟨⟨(R u79 Z751 79),Z6328,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z7129,Z1765,Z1765⟩,(R u24 Z2872 24),Z4785⟩⟩,⟨⟨⟨Z87,(R (R (R (R Z5533 u32 32) u38 38) u96 96) u102 102),Z87,Z87⟩,⟨(R (R Z1071 u81 81) u87 87),Z6630,(R (R Z1071 u81 81) u87 87),(R (R Z1071 u81 81) u87 87)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7363,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R Z3228 u94 94)⟩,⟨⟨(R Z298 u102 102),Z6020,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1271,Z6808,Z1271,Z1271⟩,⟨(R u113 Z2526 113),Z7658,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3525⟩,⟨⟨(R u12 Z579 12),Z6198,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1394,Z6995,Z1394,Z1394⟩,(R u113 Z2731 113),Z3774⟩,⟨⟨Z904,Z6420,Z904,Z904⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7169,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u49 Z2917 49),(R (R Z4856 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5617 u38 38) u102 102),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u24 Z1089 24),Z6702,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u106 Z2180 106),Z7447,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u127 Z3263 127)⟩,⟨⟨Z354,Z6064,Z354,Z354⟩,⟨(R u30 Z1294 30),Z6844,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u49 Z2551 49),Z7748,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3602⟩,⟨⟨(R u79 Z659 79),Z6234,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u30 Z1456 30),Z7040,(R u30 Z1456 30),(R u30 Z1456 30)⟩,Z2781,Z3843⟩,⟨⟨Z963,Z6464,Z963,Z963⟩,⟨Z1887,Z7198,Z1887,Z1887⟩,(R u60 Z2978 60),(R (R Z5116 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5255,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z986,Z6558,Z986,Z986⟩,⟨Z2004,Z7256,Z2004,Z2004⟩,(R u63 Z3138 63)⟩,⟨⟨(R u65 Z221 65),(R (R Z5808 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u23 Z1135 23) 24),Z6736,(R u24 (R u23 Z1135 23) 24),(R u24 (R u23 Z1135 23) 24)⟩,⟨Z2344,Z7591,Z2344,Z2344⟩,Z3376⟩,⟨⟨(R u1 Z414 1),Z6120,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1324,Z6899,Z1324,Z1324⟩,⟨(R u113 Z2632 113),Z7817,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3686⟩,⟨⟨(R Z722 u94 94),Z6288,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1525 30),Z7098,(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u63 (R u23 Z2826 23) 63),Z4751⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5370 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1018 u88 88),Z6598,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R Z2080 u102 102) u112 112),Z7291,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u30 Z3196 30)⟩,⟨⟨(R Z273 u38 38),Z5982,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1239,Z6775,Z1239,Z1239⟩,⟨(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64),Z7628,(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64)⟩,Z3467⟩,⟨⟨(R Z484 u42 42),Z6166,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1370,Z6961,Z1370,Z1370⟩,Z2686,Z3756⟩,⟨⟨(R u79 Z757 79),Z6340,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1797 100),Z7135,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2886,Z4791⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5541 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1076,Z6644,Z1076,Z1076⟩,⟨(R u106 Z2168 106),Z7382,(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u23 (R u15 Z314 15) 23),Z6028,(R u23 (R u15 Z314 15) 23),(R u23 (R u15 Z314 15) 23)⟩,⟨Z1280,Z6815,Z1280,Z1280⟩,⟨(R u113 Z2534 113),Z7672,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3550⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u16 16) u44 44),Z6206,(R (R (R u12 (R Z590 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u44 44)⟩,⟨(R u60 (R u12 Z1410 12) 60),Z7000,(R u60 (R u12 Z1410 12) 60),(R u60 (R u12 Z1410 12) 60)⟩,(R u113 Z2739 113),Z3799⟩,⟨⟨(R Z912 u81 81),Z6436,(R Z912 u81 81),(R Z912 u81 81)⟩,⟨(R u100 Z1857 100),Z7173,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u49 Z2930 49),(R (R Z4875 u38 38) u102 102)⟩⟩,⟨⟨⟨Z173,(R (R Z5655 u32 32) u96 96),Z173,Z173⟩,⟨(R u30 Z1093 30),Z6710,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R (R (R (R u43 (R Z2212 u11 11) 43) u44 44) u47 47) u59 59),Z7452,(R (R (R (R u43 (R Z2212 u11 11) 43) u44 44) u47 47) u59 59),(R (R (R (R u43 (R Z2212 u11 11) 43) u44 44) u47 47) u59 59)⟩,Z3318⟩,⟨⟨(R u24 Z369 24),Z6078,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1298,Z6862,Z1298,Z1298⟩,⟨(R u113 Z2572 113),Z7753,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3620⟩,⟨⟨(R u30 Z677 30),Z6246,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R Z1494 u94 94),Z7046,(R Z1494 u94 94),(R Z1494 u94 94)⟩,Z2792,Z3849⟩,⟨⟨(R Z967 u81 81),Z6480,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z1894 u33 33) u38 38),Z7215,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u106 Z3001 106),(R (R Z5140 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5267 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,Z6566,Z990,Z990⟩,⟨Z2028,Z7265,Z2028,Z2028⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z232 65),Z5867,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u23 Z1183 23) 24),Z6747,(R u24 (R u23 Z1183 23) 24),(R u24 (R u23 Z1183 23) 24)⟩,⟨(R u48 Z2351 48),Z7596,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3412⟩,⟨⟨(R u65 Z434 65),Z6132,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1334,Z6908,Z1334,Z1334⟩,⟨(R u113 Z2636 113),Z7828,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3697⟩,⟨⟨(R u79 Z743 79),Z6300,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,Z7104,Z1712,Z1712⟩,(R u127 Z2846 127),(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5389 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1022 u88 88),Z6608,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u43 Z2099 43),Z7305,(R u43 Z2099 43),(R u43 Z2099 43)⟩,Z3211⟩,⟨⟨Z284,Z5994,Z284,Z284⟩,⟨(R Z1257 u17 17),Z6783,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u49 Z2509 49),Z7632,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3493⟩,⟨⟨Z502,Z6174,Z502,Z502⟩,⟨Z1381,Z6972,Z1381,Z1381⟩,Z2700,Z3761⟩,⟨⟨(R Z885 u17 17),Z6348,(R Z885 u17 17),(R Z885 u17 17)⟩,⟨(R u100 Z1845 100),Z7145,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2899,(R (R Z4817 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5563,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u30 Z1081 30),Z6664,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u106 Z2172 106),Z7420,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z6036,(R u23 (R u15 Z320 15) 23),(R u23 (R u15 Z320 15) 23)⟩,⟨(R Z1286 u81 81),Z6822,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u49 Z2543 49),Z7734,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3560⟩,⟨⟨(R u15 Z634 15),Z6218,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z7021,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,Z2750,Z3813⟩,⟨⟨Z917,Z6444,Z917,Z917⟩,⟨(R u108 (R u100 Z1861 100) 108),Z7185,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u113 Z2947 113),Z4902⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z5672 u38 38) u102 102),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1108,Z6718,Z1108,Z1108⟩,⟨Z2301,Z7473,Z2301,Z2301⟩,Z3325⟩,⟨⟨Z383,Z6092,Z383,Z383⟩,⟨Z1302,Z6868,Z1302,Z1302⟩,⟨(R u113 Z2577 113),Z7763,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3637⟩,⟨⟨(R u30 Z690 30),Z6260,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1499,Z7053,Z1499,Z1499⟩,Z2801,Z3861⟩,⟨⟨Z972,Z6490,Z972,Z972⟩,⟨(R (R Z1919 u97 97) u102 102),Z7223,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u106 Z3011 106),(R (R Z5164 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5311,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1004,Z6578,Z1004,Z1004⟩,⟨(R u48 Z2039 48),Z7274,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z239 65),Z5960,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R u23 Z1189 23) 24),Z6752,(R u24 (R u23 Z1189 23) 24),(R u24 (R u23 Z1189 23) 24)⟩,⟨(R (R Z2373 u38 38) u42 42),Z7610,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3420⟩,⟨⟨(R u65 Z446 65),Z6142,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1339 u94 94),Z6914,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u60 Z2656 60),Z7842,(R u60 Z2656 60),(R u60 Z2656 60)⟩,Z3719⟩,⟨⟨(R u79 Z747 79),Z6312,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),Z7115,(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,Z2860,(R (R Z4773 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5510 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,Z6622,Z1058,Z1058⟩,⟨(R u106 Z2119 106),Z7336,(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3224⟩,⟨⟨Z294,Z6004,Z294,Z294⟩,⟨Z1264,Z6790,Z1264,Z1264⟩,⟨(R u49 Z2515 49),Z7650,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3506⟩,⟨⟨(R Z506 u76 76),Z6186,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1389,Z6980,Z1389,Z1389⟩,(R u49 Z2712 49),Z3765⟩,⟨⟨(R Z889 u17 17),Z6412,(R Z889 u17 17),(R Z889 u17 17)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7155,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R Z2909 u88 88),(R (R Z4840 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1085 30),Z6690,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z7431,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z341 79),Z6052,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1290,Z6827,Z1290,Z1290⟩,⟨(R u49 Z2547 49),Z7741,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3578⟩,⟨⟨(R u79 Z648 79),Z6226,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1447,Z7034,Z1447,Z1447⟩,(R Z2776 u38 38),Z3823⟩,⟨⟨(R Z941 u17 17),Z6456,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u100 Z1867 100),Z7193,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u113 Z2956 113),(R (R Z5077 u32 32) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102),Z194,Z194⟩,⟨(R (R Z1123 u88 88) u94 94),Z6725,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2313,Z7486,Z2313,Z2313⟩,Z3351⟩,⟨⟨(R Z400 u88 88),Z6100,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u30 Z1306 30),Z6881,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u49 Z2597 49),Z7768,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3644⟩,⟨⟨Z706,Z6268,Z706,Z706⟩,⟨(R u30 Z1509 30),Z7069,(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R Z2805 u102 102),Z3868⟩,⟨⟨(R u24 Z977 24),Z6538,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1977,Z7231,Z1977,Z1977⟩,(R (R Z3068 u107 107) u124 124),(R (R Z5199 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5246,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z983 24),Z6548,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1990,Z7253,Z1990,Z1990⟩,Z3124⟩,⟨⟨(R u1 Z211 1),(R (R Z5751 u32 32) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 (R u23 Z1130 23) 24),Z6731,(R u24 (R u23 Z1130 23) 24),(R u24 (R u23 Z1130 23) 24)⟩,⟨Z2338,Z7577,Z2338,Z2338⟩,Z3372⟩,⟨⟨(R Z405 u88 88),Z6110,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1318,Z6891,Z1318,Z1318⟩,⟨(R u113 Z2622 113),Z7796,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3668⟩,⟨⟨Z719,Z6282,Z719,Z719⟩,⟨(R u30 Z1520 30),Z7080,(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u63 (R u23 Z2815 23) 63),Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5354 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1012,Z6592,Z1012,Z1012⟩,⟨(R u100 Z2063 100),Z7288,(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R u30 Z3184 30)⟩,⟨⟨(R Z270 u38 38),Z5970,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1201 24),Z6763,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R Z2398 u102 102) u112 112),Z7620,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3460⟩,⟨⟨Z455,Z6160,Z455,Z455⟩,⟨(R (R (R Z1364 u11 11) u31 31) u59 59),Z6936,(R (R (R Z1364 u11 11) u31 31) u59 59),(R (R (R Z1364 u11 11) u31 31) u59 59)⟩,Z2680,Z3741⟩,⟨⟨(R u79 Z753 79),Z6334,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u43 Z1783 43),Z7130,(R u43 Z1783 43),(R u43 Z1783 43)⟩,(R u24 Z2875 24),Z4787⟩⟩,⟨⟨⟨Z88,(R (R Z5534 u32 32) u96 96),Z88,Z88⟩,⟨(R (R Z1072 u81 81) u87 87),Z6632,(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z7368,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R Z3229 u94 94)⟩,⟨⟨(R Z299 u102 102),Z6022,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1273,Z6811,Z1273,Z1273⟩,⟨(R u113 Z2527 113),Z7665,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3536⟩,⟨⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z6200,(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44)⟩,⟨(R u12 Z1397 12),Z6997,(R u12 Z1397 12),(R u12 Z1397 12)⟩,(R u113 Z2732 113),Z3793⟩,⟨⟨Z905,Z6426,Z905,Z905⟩,⟨(R u100 Z1854 100),Z7170,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u49 Z2920 49),(R (R Z4858 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z5620 u38 38) u102 102),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u30 (R u24 Z1090 24) 30),Z6704,(R u30 (R u24 Z1090 24) 30),(R u30 (R u24 Z1090 24) 30)⟩,⟨(R u106 Z2181 106),Z7449,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u24 Z359 24),Z6068,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u30 Z1295 30),Z6845,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u113 Z2568 113),Z7750,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3603⟩,⟨⟨(R u79 Z660 79),Z6236,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,Z7041,Z1490,Z1490⟩,Z2783,Z3845⟩,⟨⟨(R (R Z964 u81 81) u87 87),Z6466,(R (R Z964 u81 81) u87 87),(R (R Z964 u81 81) u87 87)⟩,⟨Z1891,Z7199,Z1891,Z1891⟩,(R Z2990 u42 42),(R (R Z5127 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u24 Z987 24),Z6560,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2024,Z7261,Z2024,Z2024⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z225 65),(R (R Z5810 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 (R u23 Z1136 23) 24),Z6738,(R u24 (R u23 Z1136 23) 24),(R u24 (R u23 Z1136 23) 24)⟩,⟨Z2345,Z7593,Z2345,Z2345⟩,Z3378⟩,⟨⟨(R u1 Z415 1),Z6122,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1328,Z6900,Z1328,Z1328⟩,⟨(R u113 Z2633 113),Z7819,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3688⟩,⟨⟨(R Z723 u94 94),Z6290,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R u30 Z1526 30) u32 32),Z7099,(R (R u30 Z1526 30) u32 32),(R (R u30 Z1526 30) u32 32)⟩,(R u127 Z2834 127),Z4752⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5372 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1019 u88 88),Z6600,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2083,Z7292,Z2083,Z2083⟩,(R u30 Z3197 30)⟩,⟨⟨Z275,Z5984,Z275,Z275⟩,⟨Z1242,Z6776,Z1242,Z1242⟩,⟨(R u48 (R (R (R Z2476 u16 16) u44 44) u47 47) 48),Z7629,(R u48 (R (R (R Z2476 u16 16) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u16 16) u44 44) u47 47) 48)⟩,Z3488⟩,⟨⟨Z491,Z6168,Z491,Z491⟩,⟨Z1371,Z6968,Z1371,Z1371⟩,(R u100 Z2689 100),Z3758⟩,⟨⟨(R u79 Z786 79),Z6342,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1798 100),Z7136,(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2888,Z4796⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5551 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1077 24),Z6646,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u106 Z2169 106),Z7395,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z315 15),Z6030,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1282 u81 81),Z6816,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7682,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3551⟩,⟨⟨(R u15 Z621 15),Z6208,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u60 (R u12 Z1414 12) 60),Z7005,(R u60 (R u12 Z1414 12) 60),(R u60 (R u12 Z1414 12) 60)⟩,(R u113 Z2743 113),Z3800⟩,⟨⟨(R Z913 u81 81),Z6438,(R Z913 u81 81),(R Z913 u81 81)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z7176,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u49 Z2932 49),Z4878⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5658 u32 32) u96 96),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u30 Z1094 30),Z6712,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R (R (R (R u43 (R Z2214 u11 11) 43) u44 44) u47 47) u59 59),Z7457,(R (R (R (R u43 (R Z2214 u11 11) 43) u44 44) u47 47) u59 59),(R (R (R (R u43 (R Z2214 u11 11) 43) u44 44) u47 47) u59 59)⟩,Z3320⟩,⟨⟨(R u24 Z372 24),Z6080,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u30 Z1299 30),Z6865,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u113 Z2573 113),Z7755,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3632⟩,⟨⟨(R u30 Z679 30),Z6248,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1495 u94 94),Z7050,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2794,Z3854⟩,⟨⟨(R (R Z969 u81 81) u87 87),Z6482,(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,⟨(R (R Z1896 u33 33) u38 38),Z7217,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u106 Z3008 106),(R (R Z5145 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5277 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z998,Z6568,Z998,Z998⟩,⟨Z2029,Z7268,Z2029,Z2029⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z233 65),Z5954,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u23 Z1185 23) 24),Z6748,(R u24 (R u23 Z1185 23) 24),(R u24 (R u23 Z1185 23) 24)⟩,⟨(R u48 Z2352 48),Z7601,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3413⟩,⟨⟨(R u65 Z437 65),Z6134,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1335 u94 94),Z6909,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2645,Z7829,Z2645,Z2645⟩,Z3701⟩,⟨⟨(R u79 Z744 79),Z6302,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),Z7105,(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42)⟩,(R u127 Z2849 127),Z4765⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5394,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z6616,Z1023,Z1023⟩,⟨(R (R Z2108 u33 33) u42 42),Z7306,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,Z3214⟩,⟨⟨Z285,Z5996,Z285,Z285⟩,⟨(R Z1259 u17 17),Z6786,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u49 Z2510 49),Z7645,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3495⟩,⟨⟨(R u106 Z503 106),Z6176,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1382,Z6975,Z1382,Z1382⟩,(R u49 Z2705 49),Z3762⟩,⟨⟨(R Z886 u17 17),Z6402,(R Z886 u17 17),(R Z886 u17 17)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7149,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z2906,(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5578,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1082,Z6668,Z1082,Z1082⟩,⟨(R u108 (R u106 Z2173 106) 108),Z7421,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z328 79),Z6038,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1287 u81 81),Z6823,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2544 49),Z7737,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3561⟩,⟨⟨(R u79 Z645 79),Z6220,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1444 u76 76) u124 124),Z7031,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,Z2753,Z3814⟩,⟨⟨(R u23 Z922 23),Z6446,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z7186,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u113 Z2952 113),Z5059⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5701,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1109,Z6719,Z1109,Z1109⟩,⟨Z2302,Z7477,Z2302,Z2302⟩,Z3326⟩,⟨⟨Z390,Z6094,Z390,Z390⟩,⟨Z1303,Z6873,Z1303,Z1303⟩,⟨Z2593,Z7765,Z2593,Z2593⟩,Z3639⟩,⟨⟨(R u30 Z691 30),Z6262,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1506 30),Z7055,(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R Z2802 u102 102),Z3863⟩,⟨⟨Z974,Z6492,Z974,Z974⟩,⟨(R (R Z1920 u97 97) u102 102),Z7224,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R Z3013 u124 124),Z5167⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5329 u32 32) u96 96),Z35,Z35⟩,⟨Z1005,Z6580,Z1005,Z1005⟩,⟨Z2040,Z7275,Z2040,Z2040⟩,(R u127 Z3165 127)⟩,⟨⟨Z244,Z5962,Z244,Z244⟩,⟨(R u24 (R u23 Z1192 23) 24),Z6757,(R u24 (R u23 Z1192 23) 24),(R u24 (R u23 Z1192 23) 24)⟩,⟨(R u106 Z2380 106),Z7611,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3432⟩,⟨⟨(R u65 Z447 65),Z6144,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1340 u94 94),Z6915,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u60 Z2658 60),Z7849,(R u60 Z2658 60),(R u60 Z2658 60)⟩,Z3722⟩,⟨⟨(R u79 Z748 79),Z6314,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),Z7116,(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,Z2862,(R (R Z4775 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5520,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1059,Z6624,Z1059,Z1059⟩,⟨Z2128,Z7340,Z2128,Z2128⟩,(R Z3225 u94 94)⟩,⟨⟨(R Z295 u102 102),Z6008,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1265,Z6791,Z1265,Z1265⟩,⟨(R u49 Z2518 49),Z7651,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3517⟩,⟨⟨(R u79 Z550 79),Z6188,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1390,Z6981,Z1390,Z1390⟩,(R u49 Z2717 49),Z3767⟩,⟨⟨Z901,Z6414,Z901,Z901⟩,⟨(R u100 Z1850 100),Z7156,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R Z2910 u88 88),Z4846⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5600 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1086,Z6692,Z1086,Z1086⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7432,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z344 79),Z6054,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1291,Z6828,Z1291,Z1291⟩,⟨(R u49 Z2548 49),Z7744,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3579⟩,⟨⟨(R u79 Z656 79),Z6228,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u30 Z1452 30),Z7035,(R u30 Z1452 30),(R u30 Z1452 30)⟩,(R Z2777 u38 38),Z3829⟩,⟨⟨Z951,Z6458,Z951,Z951⟩,⟨Z1871,Z7194,Z1871,Z1871⟩,(R u113 Z2958 113),Z5083⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1124 u88 88) u94 94),Z6727,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2314,Z7487,Z2314,Z2314⟩,Z3352⟩,⟨⟨Z401,Z6102,Z401,Z401⟩,⟨(R u30 Z1307 30),Z6883,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u49 Z2598 49),Z7778,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3649⟩,⟨⟨Z708,Z6270,Z708,Z708⟩,⟨(R u30 Z1510 30),Z7072,(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2806,Z3874⟩,⟨⟨Z979,Z6540,Z979,Z979⟩,⟨Z1978,Z7235,Z1978,Z1978⟩,(R u60 Z3086 60),Z5222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5247 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z984,Z6554,Z984,Z984⟩,⟨(R Z2001 u47 47),Z7254,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z212 1),(R (R Z5791 u38 38) u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 (R u23 Z1132 23) 24),Z6733,(R u24 (R u23 Z1132 23) 24),(R u24 (R u23 Z1132 23) 24)⟩,⟨Z2342,Z7589,Z2342,Z2342⟩,Z3373⟩,⟨⟨Z406,Z6112,Z406,Z406⟩,⟨Z1322,Z6893,Z1322,Z1322⟩,⟨(R u113 Z2623 113),Z7802,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3680⟩,⟨⟨(R Z720 u94 94),Z6284,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R u30 Z1521 30) u32 32),Z7081,(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,(R u63 Z2820 63),Z3885⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5358,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1016,Z6594,Z1016,Z1016⟩,⟨Z2066,Z7289,Z2066,Z2066⟩,Z3194⟩,⟨⟨(R Z271 u38 38),Z5978,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R u24 Z1208 24) u32 32),Z6764,(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7621,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3463⟩,⟨⟨Z459,Z6162,Z459,Z459⟩,⟨(R (R (R Z1366 u11 11) u31 31) u59 59),Z6943,(R (R (R Z1366 u11 11) u31 31) u59 59),(R (R (R Z1366 u11 11) u31 31) u59 59)⟩,(R u100 Z2683 100),Z3745⟩,⟨⟨(R u79 Z754 79),Z6336,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u43 Z1785 43),Z7133,(R u43 Z1785 43),(R u43 Z1785 43)⟩,(R u24 Z2878 24),(R (R Z4788 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5537 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1074 u81 81),Z6638,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7380,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R (R u63 (R (R (R Z3247 u31 31) u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z6024,(R u23 (R u15 Z308 15) 23),(R u23 (R u15 Z308 15) 23)⟩,⟨Z1274,Z6812,Z1274,Z1274⟩,⟨(R u113 Z2530 113),Z7670,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3546⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u16 16) u44 44),Z6202,(R (R (R u12 (R Z588 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u44 44)⟩,⟨(R u12 Z1402 12),Z6998,(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R u113 Z2733 113),Z3794⟩,⟨⟨Z908,Z6428,Z908,Z908⟩,⟨(R u108 (R u100 Z1855 100) 108),Z7171,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u49 Z2921 49),(R (R Z4868 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5622 u38 38) u102 102),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u30 (R u24 Z1091 24) 30),Z6706,(R u30 (R u24 Z1091 24) 30),(R u30 (R u24 Z1091 24) 30)⟩,⟨(R u106 Z2182 106),Z7450,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u24 Z365 24),Z6070,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1296,Z6846,Z1296,Z1296⟩,⟨(R u113 Z2569 113),Z7751,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3604⟩,⟨⟨Z669,Z6242,Z669,Z669⟩,⟨Z1491,Z7043,Z1491,Z1491⟩,Z2788,Z3847⟩,⟨⟨(R (R Z965 u81 81) u87 87),Z6470,(R (R Z965 u81 81) u87 87),(R (R Z965 u81 81) u87 87)⟩,⟨(R (R Z1892 u33 33) u38 38),Z7200,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u106 Z2997 106),Z5137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5260 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z988 24),Z6562,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2025,Z7263,Z2025,Z2025⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z5815 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u23 Z1139 23) 24),Z6744,(R u24 (R u23 Z1139 23) 24),(R u24 (R u23 Z1139 23) 24)⟩,⟨Z2347,Z7594,Z2347,Z2347⟩,Z3380⟩,⟨⟨(R u1 Z424 1),Z6124,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1329,Z6902,Z1329,Z1329⟩,⟨(R u113 Z2634 113),Z7822,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3690⟩,⟨⟨(R (R (R (R u15 (R Z741 u11 11) 15) u16 16) u31 31) u47 47),Z6292,(R (R (R (R u15 (R Z741 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z741 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7100,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2837 127),Z4756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5382 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1020,Z6602,Z1020,Z1020⟩,⟨(R u43 Z2095 43),Z7298,(R u43 Z2095 43),(R u43 Z2095 43)⟩,(R Z3198 u64 64)⟩,⟨⟨Z276,Z5990,Z276,Z276⟩,⟨Z1251,Z6780,Z1251,Z1251⟩,⟨(R (R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48) u64 64),Z7630,(R (R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48) u64 64)⟩,Z3489⟩,⟨⟨(R u106 Z492 106),Z6170,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1375,Z6969,Z1375,Z1375⟩,(R u100 Z2692 100),Z3759⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z6344,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u100 Z1801 100),Z7143,(R u100 Z1801 100),(R u100 Z1801 100)⟩,Z2896,Z4813⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5556 u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 (R u24 Z1078 24) 30),Z6652,(R u30 (R u24 Z1078 24) 30),(R u30 (R u24 Z1078 24) 30)⟩,⟨(R u106 Z2170 106),Z7397,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z6032,(R u23 (R u15 Z317 15) 23),(R u23 (R u15 Z317 15) 23)⟩,⟨(R Z1283 u81 81),Z6817,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2541,Z7684,Z2541,Z2541⟩,Z3553⟩,⟨⟨(R u15 Z622 15),Z6210,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1422,Z7006,Z1422,Z1422⟩,(R u113 Z2744 113),Z3810⟩,⟨⟨(R Z914 u81 81),Z6440,(R Z914 u81 81),(R Z914 u81 81)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7181,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u113 Z2940 113),Z4880⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5660 u32 32) u96 96),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1095,Z6713,Z1095,Z1095⟩,⟨Z2295,Z7471,Z2295,Z2295⟩,Z3323⟩,⟨⟨(R Z375 u16 16),Z6088,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u30 Z1300 30),Z6866,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u113 Z2574 113),Z7756,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3633⟩,⟨⟨(R u30 Z688 30),Z6254,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1496 u94 94),Z7051,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2797,Z3858⟩,⟨⟨Z970,Z6486,Z970,Z970⟩,⟨Z1912,Z7218,Z1912,Z1912⟩,Z3009,(R (R Z5147 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5282 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,Z6572,Z999,Z999⟩,⟨Z2030,Z7270,Z2030,Z2030⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z237 65),Z5956,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 (R u23 Z1186 23) 24),Z6749,(R u24 (R u23 Z1186 23) 24),(R u24 (R u23 Z1186 23) 24)⟩,⟨Z2358,Z7603,Z2358,Z2358⟩,Z3417⟩,⟨⟨(R u65 Z440 65),Z6136,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1336 u94 94),Z6910,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2647,Z7831,Z2647,Z2647⟩,Z3704⟩,⟨⟨(R u79 Z745 79),Z6304,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),Z7106,(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42)⟩,(R Z2855 u87 87),Z4768⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5411,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1048 u17 17),Z6618,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u106 Z2115 106),Z7322,(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3217⟩,⟨⟨Z287,Z5998,Z287,Z287⟩,⟨(R Z1260 u17 17),Z6787,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u49 Z2511 49),Z7648,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3496⟩,⟨⟨(R u106 Z504 106),Z6182,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1383,Z6976,Z1383,Z1383⟩,(R u49 Z2706 49),Z3763⟩,⟨⟨(R Z887 u17 17),Z6404,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R u100 Z1847 100),Z7151,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R Z2907 u88 88),Z4837⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5587 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1083,Z6670,Z1083,Z1083⟩,⟨(R u108 (R u106 Z2174 106) 108),Z7422,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z331 79),Z6040,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1288,Z6825,Z1288,Z1288⟩,⟨(R u49 Z2545 49),Z7739,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3572⟩,⟨⟨(R u79 Z646 79),Z6222,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z7032,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,(R Z2774 u38 38),Z3816⟩,⟨⟨(R u23 Z934 23),Z6448,(R u23 Z934 23),(R u23 Z934 23)⟩,⟨(R u100 Z1863 100),Z7190,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u113 Z2953 113),(R (R Z5062 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1112,Z6721,Z1112,Z1112⟩,⟨Z2303,Z7483,Z2303,Z2303⟩,Z3327⟩,⟨⟨Z392,Z6096,Z392,Z392⟩,⟨Z1304,Z6879,Z1304,Z1304⟩,⟨Z2594,Z7766,Z2594,Z2594⟩,Z3641⟩,⟨⟨Z702,Z6264,Z702,Z702⟩,⟨(R u30 Z1507 30),Z7066,(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R Z2803 u102 102),Z3864⟩,⟨⟨(R u24 Z975 24),Z6534,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z1922 u97 97) u102 102),Z7225,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u127 Z3057 127),Z5191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5341 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,Z6586,Z1006,Z1006⟩,⟨(R u48 Z2050 48),Z7276,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u127 Z3166 127)⟩,⟨⟨Z247,Z5964,Z247,Z247⟩,⟨(R u24 Z1194 24),Z6760,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u106 Z2381 106),Z7612,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3434⟩,⟨⟨(R u65 Z449 65),Z6148,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z6916,Z1341,Z1341⟩,⟨(R u60 Z2665 60),Z7850,(R u60 Z2665 60),(R u60 Z2665 60)⟩,Z3724⟩,⟨⟨(R u79 Z749 79),Z6316,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z7117,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,(R u24 Z2866 24),Z4781⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5521 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1069,Z6626,Z1069,Z1069⟩,⟨(R (R Z2135 u97 97) u107 107),Z7341,(R (R Z2135 u97 97) u107 107),(R (R Z2135 u97 97) u107 107)⟩,(R Z3226 u94 94)⟩,⟨⟨(R Z296 u102 102),Z6016,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1267,Z6792,Z1267,Z1267⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7653,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3521⟩,⟨⟨(R u79 Z555 79),Z6194,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1392,Z6993,Z1392,Z1392⟩,(R u49 Z2719 49),Z3769⟩,⟨⟨Z902,Z6416,Z902,Z902⟩,⟨(R u100 Z1851 100),Z7157,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2911 u88 88),(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨Z139,(R (R Z5605 u32 32) u96 96),Z139,Z139⟩,⟨(R u30 (R u24 Z1087 24) 30),Z6696,(R u30 (R u24 Z1087 24) 30),(R u30 (R u24 Z1087 24) 30)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z7445,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z349 u87 87),Z6056,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1292,Z6840,Z1292,Z1292⟩,⟨(R u49 Z2549 49),Z7746,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3598⟩,⟨⟨(R u79 Z657 79),Z6230,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u30 Z1453 30),Z7036,(R u30 Z1453 30),(R u30 Z1453 30)⟩,(R Z2778 u38 38),Z3830⟩,⟨⟨Z952,Z6460,Z952,Z952⟩,⟨Z1885,Z7195,Z1885,Z1885⟩,Z2961,(R (R Z5104 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5729 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1125 u88 88),Z6728,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2319 u47 47),Z7488,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3353⟩,⟨⟨(R Z402 u88 88),Z6104,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1308,Z6886,Z1308,Z1308⟩,⟨(R u49 Z2606 49),Z7781,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3661⟩,⟨⟨Z712,Z6272,Z712,Z712⟩,⟨(R u30 Z1517 30),Z7074,(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u63 Z2808 63),Z3875⟩,⟨⟨Z980,Z6542,Z980,Z980⟩,⟨Z1980,Z7236,Z1980,Z1980⟩,(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64),(R (R Z5224 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32102 ok32102)
