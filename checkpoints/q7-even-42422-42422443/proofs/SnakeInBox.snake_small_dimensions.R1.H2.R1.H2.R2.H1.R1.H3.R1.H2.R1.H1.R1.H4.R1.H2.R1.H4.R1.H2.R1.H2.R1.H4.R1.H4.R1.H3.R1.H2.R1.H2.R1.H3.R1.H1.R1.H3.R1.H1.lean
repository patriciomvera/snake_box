import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s29913 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043537104443686584344) (lf 57349) (lf 57349)) (node (lf 1315106069458231300) (lf 1004411580500721714) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 15637979273) (lf 8117540277710028996676) (lf 15637979273) (lf 15637979273)) (lf 136905775554793)) (node (node (lf 2885902347) (lf 9150404808059149271080) (lf 2885902347) (lf 2885902347)) (node (lf 1053937981860438154) (lf 882780298319003656) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 9076798001593970114710) (lf 9445872513900345131228)) (node (node (lf 85772108734610) (lf 119861129461846) (lf 85772108734610) (lf 85772108734610)) (node (lf 7010591510958326464662) (lf 972868784883023908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16443613413) (lf 3195173)) (node (node (lf 12550643867) (lf 1826852) (lf 12550643867) (lf 12550643867)) (node (lf 11658900734477227884572) (lf 107764085456946) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 1135037413930598572) (lf 3342675))) (node (node (node (lf 1409359877) (lf 136349643374616) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 1004410481660166204) (lf 100617059360903) (lf 100617059360903)) (lf 1663117) (lf 9445854497302812360920)) (node (node (lf 9887652997285959254020) (lf 6863008545114027376684) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130303739125901) (lf 134149546344456) (lf 130303739125901) (lf 130303739125901)) (lf 9224371956933029675210) (lf 2023663)) (node (node (lf 12282159251) (lf 122604673597448) (lf 12282159251) (lf 12282159251)) (node (lf 11511308765289750265880) (lf 15838576676) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 16577781927) (lf 3359023)) (node (node (lf 10478164998020038606868) (lf 129757338239012) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 134152767569976) (lf 1564735) (lf 1564735)) (lf 16846332147) (lf 3162467))) (node (node (node (lf 1105927) (lf 8043555121041219354652) (lf 1105927) (lf 1105927)) (node (lf 57728185999397) (lf 1099000917779185732) (lf 57728185999397) (lf 57728185999397)) (lf 1728595) (lf 16846315739)) (node (node (lf 18253709320) (lf 105564793733166) (lf 18253709320) (lf 18253709320)) (node (lf 1071961176664227982) (lf 8117333081340843999244) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1827035) (lf 3285391)) (node (node (lf 10330573028832560988168) (lf 1062972116733624328) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9150449853405433495704) (lf 1099008059235991588) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1117020816129425576) (lf 3522875)) (node (node (lf 121508719730837) (lf 1004406082405629994) (lf 121508719730837) (lf 121508719730837)) (node (lf 9445602264933595545760) (lf 134153572876356) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104933028069) (lf 3457393))) (node (node (node (lf 1122313) (lf 94569274638376) (lf 1122313) (lf 1122313)) (node (lf 32438613270539) (lf 1098993770618060882) (lf 32438613270539) (lf 32438613270539)) (lf 1761367) (lf 139105067245805)) (node (node (lf 12013756563) (lf 117660629778496) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 9932406804) (lf 31339772796967) (lf 31339772796967)) (lf 1990891) (lf 3457297)) (node (node (lf 119309428007049) (lf 105013292859412) (lf 119309428007049) (lf 119309428007049)) (node (lf 7010609527555859234970) (lf 8560280133385698639910) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 15772246187) (lf 3342661)) (node (node (lf 1564827) (lf 14094426194) (lf 1564827) (lf 1564827)) (node (lf 14430036103) (lf 129756868477016) (lf 14430036103) (lf 14430036103)) (lf 16577880279) (lf 3416479)))) (node (node (node (node (lf 155655) (lf 6715389545532692463640) (lf 155655) (lf 155655)) (node (lf 56628003282983) (lf 1004423675128807474) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638143113) (lf 9003074085033454960744) (lf 15638143113) (lf 15638143113)) (lf 136905775456441)) (node (node (lf 11476770955) (lf 117659019165736) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898341) (lf 6789149491433807593480) (lf 33538124898341) (lf 33538124898341)) (lf 66526426882073) (lf 9335178535360133824700)) (node (node (lf 1237015) (lf 138553095848026) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 846770192460890148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892455) (lf 3326245)) (node (node (lf 12550627467) (lf 122607894986788) (lf 12550627467) (lf 12550627467)) (node (lf 103916399599773) (lf 127555295051826) (lf 103916399599773) (lf 103916399599773)) (lf 24696946792) (lf 3211609))) (node (node (node (lf 2483134469) (lf 9150404799263056248856) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531660455) (lf 1004421476776607804) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1810629) (lf 9445854497302006923448)) (node (node (lf 95118293049477) (lf 102266124582956) (lf 95118293049477) (lf 95118293049477)) (node (lf 129753983303820) (lf 666609713080860684) (lf 129753983303820) (lf 129753983303820)) (lf 9224371956382669815962) (lf 1958079)) (node (node (lf 14429905047) (lf 14966390792) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184567) (lf 972880879511109668) (lf 136902151184567) (lf 136902151184567)) (lf 8121032807) (lf 3162419)) (node (node (lf 121506572230805) (lf 1004403883113906214) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 118759872987196) (lf 516143) (lf 516143)) (lf 16577880243) (lf 3342691))) (node (node (node (lf 4764917767) (lf 100066027552796) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160359) (lf 1004423676470984774) (lf 128105521160359) (lf 128105521160359)) (lf 1522266157846519826) (lf 16846119099)) (node (node (lf 3422724115) (lf 102266258800686) (lf 3422724115) (lf 3422724115)) (node (lf 1378164161762451474) (lf 107761535320076) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 2883672) (lf 3178761)) (node (node (lf 101715094462601) (lf 860280996711710732) (lf 101715094462601) (lf 101715094462601)) (node (lf 33539064422427) (lf 103365233573926) (lf 33539064422427) (lf 33539064422427)) (lf 7315742763) (lf 3375425)) (node (node (lf 8117414157133615939732) (lf 12819251250) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 21744091205) (lf 120959567364166) (lf 21744091205) (lf 21744091205)) (lf 136355885498596) (lf 3178869))) (node (node (node (lf 9740061028098481635332) (lf 8043555127638289121320) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10994736881380184383498) (lf 1098997069152944216) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 65426781003847) (lf 139105067180221)) (node (node (lf 1220629) (lf 1785946) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 101165002326036) (lf 65424767508503) (lf 65424767508503)) (lf 7852597349) (lf 3277077)) (node (node (lf 7969822186296669536392) (lf 14966489108) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9224227823600260169882) (lf 107763548586026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7315742765) (lf 3162443)) (node (node (lf 1826967) (lf 14765514844) (lf 1826967) (lf 1826967)) (node (lf 15637995717) (lf 134155183489116) (lf 15637995717) (lf 15637995717)) (lf 16577650871) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 9150359763266782461976) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 1004411580903374904) (lf 56628540203047) (lf 56628540203047)) (lf 6107521035) (lf 141303956283577)) (node (node (lf 11476885643) (lf 95669054717996) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723179) (lf 97865662087176) (lf 59927477723179) (lf 59927477723179)) (lf 14564384921) (lf 2105591)) (node (node (lf 5838675991) (lf 122607492390962) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023607) (lf 12616957988) (lf 66524816023607) (lf 66524816023607)) (lf 6912794663) (lf 3260711)) (node (node (lf 1286173) (lf 108864469516324) (lf 1286173) (lf 1286173)) (node (lf 139101174472877) (lf 107764488110136) (lf 139101174472877) (lf 139101174472877)) (lf 1990771) (lf 3318163))) (node (node (node (lf 4630814725) (lf 119856968712216) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 909834889686761540) (lf 1384489) (lf 1384489)) (lf 1810573) (lf 8389615675)) (node (node (lf 774704907278172292) (lf 117659287601196) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 166030416928806) (lf 846753699786424332) (lf 166030416928806) (lf 166030416928806)) (lf 68725718605853) (lf 17249050817)) (node (node (lf 31337759301641) (lf 891817738707189768) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288604825) (lf 1044942872669356068) (lf 106115288604825) (lf 106115288604825)) (lf 13282196222757368004648) (lf 3359031)) (node (node (lf 88521223348365) (lf 1004413778718703654) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 134153036005436) (lf 1564847) (lf 1564847)) (lf 9224480056519836713138) (lf 3309929))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (node (lf 127555698237606) (lf 1004421477716131914) (lf 127555698237606) (lf 127555698237606)) (lf 120410953375891) (lf 68727732019293)) (node (node (lf 5570256915) (lf 1490998) (lf 5570256915) (lf 5570256915)) (node (lf 133602945163411) (lf 120955675049996) (lf 133602945163411) (lf 133602945163411)) (lf 942183) (lf 3293449)) (node (node (lf 101715631349909) (lf 1004403881369075724) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916399648939) (lf 118758396592166) (lf 103916399648939) (lf 103916399648939)) (lf 16040960235) (lf 3506497)) (node (node (lf 157234323734550) (lf 14966784056) (lf 157234323734550) (lf 157234323734550)) (node (lf 178127595151364) (lf 127556905664586) (lf 178127595151364) (lf 178127595151364)) (lf 8121147479) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 95668786282536) (lf 92919001325701) (lf 92919001325701)) (node (lf 102815948431499) (lf 630578717038575624) (lf 102815948431499) (lf 102815948431499)) (lf 119311441748119) (lf 141304224719037)) (node (node (lf 1243008891927830546) (lf 102266795671606) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 101717107957911) (lf 115458653700116) (lf 101717107957911) (lf 101717107957911)) (lf 7315693637) (lf 3473689)) (node (node (lf 1946378259) (lf 1004410478975811604) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311931) (lf 120957688315946) (lf 68723839311931) (lf 68723839311931)) (lf 13429788191944845590572) (lf 3359055)) (node (node (lf 10805813401) (lf 15839256684) (lf 10805813401) (lf 10805813401)) (node (lf 1630345) (lf 8117414170323392626744) (lf 1630345) (lf 1630345)) (lf 66528440295513) (lf 85772107743256)))) (node (node (node (node (lf 1204363) (lf 105563317338136) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 1004421476508172344) (lf 96218610196615) (lf 96218610196615)) (lf 128657491845258) (lf 141303956185305)) (node (node (lf 1155085) (lf 1409068) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 118756383326216) (lf 59926403915789) (lf 59926403915789)) (lf 1794139) (lf 2056439)) (node (node (lf 10268893331) (lf 134155384815679) (lf 10268893331) (lf 10268893331)) (node (lf 35737953443865) (lf 14093533220) (lf 35737953443865) (lf 35737953443865)) (lf 15638257831) (lf 3244331)) (node (node (lf 51129237020685) (lf 122609640030244) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730668) (lf 118759604551736) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 7852679219) (lf 3473761))) (node (node (node (lf 10000375941) (lf 92369446043676) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 1004421477313478724) (lf 31338833174537) (lf 31338833174537)) (lf 15906414733) (lf 16980599027)) (node (node (lf 18253709320) (lf 9150548925446248644652) (lf 18253709320) (lf 18253709320)) (node (lf 131403384938639) (lf 1062926485121433612) (lf 131403384938639) (lf 131403384938639)) (lf 14832853149) (lf 3187075)) (node (node (lf 48932092846089) (lf 1004418174752014344) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845495894168) (lf 1044953867785797668) (lf 864792845495894168) (lf 864792845495894168)) (lf 16712016101) (lf 3211577)) (node (node (lf 121506840682637) (lf 1062972118746890278) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557171361) (lf 118760409858116) (lf 106115557171361) (lf 106115557171361)) (lf 1675405039932162148) (lf 3244397))) (node (node (node (lf 11208417415) (lf 119857237147676) (lf 11208417415) (lf 11208417415)) (node (lf 127555698237576) (lf 1099000918181838922) (lf 127555698237576) (lf 127555698237576)) (lf 119861130453138) (lf 68726792364093)) (node (node (lf 12013707411) (lf 105565599039546) (lf 12013707411) (lf 12013707411)) (node (lf 133053122240658) (lf 8117414146134136815628) (lf 133053122240658) (lf 133053122240658)) (lf 1925349) (lf 3244301)) (node (node (lf 119309428007061) (lf 1004413776973873164) (lf 119309428007061) (lf 119309428007061)) (node (lf 138001394393259) (lf 134151559610406) (lf 138001394393259) (lf 138001394393259)) (lf 16040943819) (lf 3195205)) (node (node (lf 1564833) (lf 13289119814) (lf 1564833) (lf 1564833)) (node (lf 6912925767) (lf 127557442535506) (lf 6912925767) (lf 6912925767)) (lf 16712130803) (lf 3506553))) (node (node (node (lf 756688309476966532) (lf 1376296) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 129204361715851) (lf 81372987424776) (lf 129204361715851) (lf 129204361715851)) (lf 9076798002144061571270) (lf 139104664527069)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 129752305074196) (lf 100617327796375) (lf 100617327796375)) (lf 6778560549) (lf 3473695)) (node (node (lf 3959644179) (lf 1062972117538930708) (lf 3959644179) (lf 3959644179)) (node (lf 35738221912093) (lf 8117414162626811232298) (lf 35738221912093) (lf 35738221912093)) (lf 16980484325) (lf 3162451)) (node (node (lf 55528357437477) (lf 1004403883919212594) (lf 55528357437477) (lf 55528357437477)) (node (lf 1908933) (lf 8560262131081817030716) (lf 1908933) (lf 1908933)) (lf 66528305946681) (lf 92369177608216))))) (node (node (node (node (node (lf 90117) (lf 9150341748868272947224) (lf 90117) (lf 90117)) (node (lf 1315106069726666756) (lf 1004413779524010034) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1908953) (lf 8707908145663846449220) (lf 1908953) (lf 1908953)) (lf 136905775554777)) (node (node (lf 5033517067) (lf 102265856147496) (lf 5033517067) (lf 5033517067)) (node (lf 1053944578930204810) (lf 990866690986508296) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1777753) (lf 9445872513900345131196)) (node (node (lf 83572884127876) (lf 136353804124246) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653869361651925158) (lf 990883183660941348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906676933) (lf 3227941)) (node (node (lf 14698127515) (lf 105015306240036) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187757) (lf 115460666966066) (lf 106115557187757) (lf 106115557187757)) (lf 16040943791) (lf 3359063))) (node (node (node (lf 2483101701) (lf 138548666662936) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 1004411581171810364) (lf 127005875364007) (lf 127005875364007)) (lf 15906463941) (lf 9445854497302812360888)) (node (node (lf 95118293049483) (lf 7084369473998944649260) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812884109) (lf 8560117987306438590472) (lf 130304812884109) (lf 130304812884109)) (lf 8191345281055680184474) (lf 2023647)) (node (node (lf 14429642899) (lf 1004393985495842824) (lf 14429642899) (lf 14429642899)) (node (lf 11511308769138242289688) (lf 16375513124) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 15503777959) (lf 3408175)) (node (node (lf 10478164998020038606860) (lf 134155384815652) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 532543) (lf 107764756545596) (lf 532543) (lf 532543)) (lf 16443662547) (lf 3228003))) (node (node (node (lf 1543577607) (lf 9297933718055750565916) (lf 1543577607) (lf 1543577607)) (node (lf 57727112224777) (lf 1004413780866187334) (lf 57727112224777) (lf 57727112224777)) (lf 50033618214931) (lf 16846315707)) (node (node (lf 1204243) (lf 1425454) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 97865930522636) (lf 1466419) (lf 1466419)) (lf 1827031) (lf 3293443)) (node (node (lf 84122774184073) (lf 1099000913752653832) (lf 84122774184073) (lf 84122774184073)) (node (lf 1116998273120665752) (lf 93469628776486) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 1925227) (lf 3178813)) (node (node (lf 121508719730829) (lf 882810541734133802) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231151776) (lf 111063962566726) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1135043461982863588) (lf 3482023))) (node (node (node (lf 1677795335) (lf 6715389554328785485864) (lf 1677795335) (lf 1677795335)) (node (lf 58827831877675) (lf 1099000918718709842) (lf 58827831877675) (lf 58827831877675)) (lf 48934106587207) (lf 139105067245789)) (node (node (lf 14161240211) (lf 136352327729216) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796951) (lf 91269397528596) (lf 31339772796951) (lf 31339772796951)) (lf 133056612319460) (lf 3490065)) (node (node (lf 6789122479188201341064) (lf 122605478903828) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9224227824150620029098) (lf 97867943788586) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9224444023324234301610) (lf 3162439)) (node (node (lf 1826971) (lf 14966997074) (lf 1826971) (lf 1826971)) (node (lf 126458200121478) (lf 134154915053656) (lf 126458200121478) (lf 126458200121478)) (lf 16577880247) (lf 3506557)))) (node (node (node (node (lf 155659) (lf 7084324427007554584600) (lf 155659) (lf 155659)) (node (lf 30239321546759) (lf 1062954527366152242) (lf 30239321546759) (lf 30239321546759)) (lf 1044953874094915720) (lf 136905775325369)) (node (node (lf 13624254603) (lf 119858042454056) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 8117315064743311228936) (lf 24741897609229) (lf 24741897609229)) (lf 8120901657) (lf 9445872510601273245884)) (node (node (lf 1677910035) (lf 138555109113976) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 990885382684229668) (lf 1515577) (lf 1515577)) (lf 7986815079) (lf 3162407)) (node (node (lf 14698111115) (lf 122608163455012) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021037) (lf 129754318340146) (lf 139100906021037) (lf 139100906021037)) (lf 3014764) (lf 3277145))) (node (node (node (lf 4630618117) (lf 105563317338136) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583082487942) (lf 1004423675799896124) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1941701) (lf 9445854496202495295672)) (node (node (lf 10537246853) (lf 105564659515436) (lf 10537246853) (lf 10537246853)) (node (lf 129754989961356) (lf 81373255860236) (lf 129754989961356) (lf 129754989961356)) (lf 1810525) (lf 1827007)) (node (node (lf 7896026202252887867526) (lf 860285394489851912) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107875993) (lf 990895278289027108) (lf 101717107875993) (lf 101717107875993)) (lf 7047274537) (lf 3227955)) (node (node (lf 103914386186381) (lf 1004406082137194534) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581247) (lf 120958896275516) (lf 1581247) (lf 1581247)) (lf 16846315731) (lf 3178857))) (node (node (node (lf 4765048839) (lf 102265050841116) (lf 4765048839) (lf 4765048839)) (node (lf 128104447402121) (lf 1062972120894373958) (lf 128104447402121) (lf 128104447402121)) (lf 1522279351986053138) (lf 9298289549712696230074)) (node (node (lf 5570207763) (lf 105564793733166) (lf 5570207763) (lf 5570207763)) (node (lf 1378164162030886930) (lf 108861046964236) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 843877) (lf 3211529)) (node (node (lf 119307280507017) (lf 12818939916) (lf 119307280507017) (lf 119307280507017)) (node (lf 67624059232299) (lf 107763280150566) (lf 67624059232299) (lf 67624059232299)) (lf 8255266891) (lf 3408193)) (node (node (lf 8117414157133615939724) (lf 14966734898) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 21743837188) (lf 127556637229126) (lf 21743837188) (lf 21743837188)) (lf 138554908754148) (lf 3277173))) (node (node (node (lf 92919001325703) (lf 9150359772062875484200) (lf 92919001325703) (lf 92919001325703)) (node (lf 102816082665643) (lf 1099000919121363032) (lf 102816082665643) (lf 102816082665643)) (lf 12618104419557713788950) (lf 139105067049149)) (node (node (lf 15944596496389) (lf 2031736) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 103364025614356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047258181) (lf 3293461)) (node (node (lf 7969822190145161576584) (lf 860288693830090772) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548349) (lf 108863060230186) (lf 1548349) (lf 1548349)) (lf 8389501029) (lf 3244363)) (node (node (lf 1564815) (lf 14967079004) (lf 1564815) (lf 1564815)) (node (lf 13356277897) (lf 129757942218856) (lf 13356277897) (lf 13356277897)) (lf 9150697582724241866934) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 95667712540696) (lf 1204357) (lf 1204357)) (node (lf 10847144907794660253702) (lf 1004413779926663224) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1486246157188947978) (lf 136905641238745)) (node (node (lf 13624369291) (lf 100067101294636) (lf 13624369291) (lf 13624369291)) (node (lf 59926403964941) (lf 101164197019656) (lf 59926403964941) (lf 59926403964941)) (lf 136903762043033) (lf 2105583)) (node (node (lf 3691175955) (lf 122608834625599) (lf 3691175955) (lf 3691175955)) (node (lf 31339772715033) (lf 13153894436) (lf 31339772715033) (lf 31339772715033)) (lf 16040927463) (lf 3309863)) (node (node (lf 15944730714125) (lf 122608834625572) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472861) (lf 108863999754296) (lf 139101174472861) (lf 139101174472861)) (lf 7986913395) (lf 3375457))) (node (node (node (lf 9463472261) (lf 136349643374616) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 1004413780731969604) (lf 31338833174565) (lf 31338833174565)) (lf 1941645) (lf 8255332411)) (node (node (lf 11745222795) (lf 119858310889516) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 882782497342259212) (lf 96218744414351) (lf 96218744414351)) (lf 8389369885) (lf 17249018049)) (node (node (lf 31337759285257) (lf 1004411577682149384) (lf 31337759285257) (lf 31337759285257)) (node (lf 136902151184553) (lf 1062957271447273508) (lf 136902151184553) (lf 136902151184553)) (lf 16712016103) (lf 3424567)) (node (node (lf 103914654638229) (lf 1004418176765280294) (lf 103914654638229) (lf 103914654638229)) (node (lf 1441187619047702584) (lf 108864805060676) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 2007157) (lf 3342697))) (node (node (node (lf 13355786375) (lf 100066027552796) (lf 13355786375) (lf 13355786375)) (node (lf 127554691580040) (lf 1004423676739420234) (lf 127554691580040) (lf 127554691580040)) (lf 133605092909203) (lf 68727329366109)) (node (node (lf 5570453523) (lf 117659958689846) (lf 5570453523) (lf 5570453523)) (node (lf 133603213598867) (lf 127552744914956) (lf 133603213598867) (lf 133603213598867)) (lf 942187) (lf 3326217)) (node (node (lf 119307817394325) (lf 882810539720867852) (lf 119307817394325) (lf 119307817394325)) (node (lf 103916399648923) (lf 120957419880486) (lf 103916399648923) (lf 103916399648923)) (lf 16846266603) (lf 3522881)) (node (node (lf 1319067) (lf 12819333180) (lf 1319067) (lf 1319067)) (node (lf 1876165) (lf 129755928952906) (lf 1876165) (lf 1876165)) (lf 8121147447) (lf 3375481))) (node (node (node (lf 10268778629) (lf 100066832859176) (lf 10268778629) (lf 10268778629)) (node (lf 129205167038635) (lf 76974940848136) (lf 129205167038635) (lf 129205167038635)) (lf 135804250415255) (lf 141304224653533)) (node (node (lf 1243006692703223812) (lf 105565330604086) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135802102669491) (lf 118757188632596) (lf 135802102669491) (lf 135802102669491)) (lf 7315693605) (lf 3490073)) (node (node (lf 1946378251) (lf 1004411578487455764) (lf 1946378251) (lf 1946378251)) (node (lf 33539064438813) (lf 127554758180906) (lf 33539064438813) (lf 33539064438813)) (lf 16980484331) (lf 3457359)) (node (node (lf 12953329821) (lf 15839518828) (lf 12953329821) (lf 12953329821)) (node (lf 14564253833) (lf 7969876246530466807864) (lf 14564253833) (lf 14564253833)) (lf 66528440295481) (lf 8043483061248158040088)))) (node (node (node (node (lf 80273610948740) (lf 1245208) (lf 80273610948740) (lf 80273610948740)) (node (lf 127005338443943) (lf 1004423675531460664) (lf 127005338443943) (lf 127005338443943)) (lf 1663173) (lf 141303956185273)) (node (node (lf 1946263563) (lf 117659287601196) (lf 1946263563) (lf 1946263563)) (node (lf 59927477723149) (lf 120955406614536) (lf 59927477723149) (lf 59927477723149)) (lf 51133398278219) (lf 2056431)) (node (node (lf 10268893319) (lf 860264503768612872) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023593) (lf 14496235556) (lf 66524816023593) (lf 66524816023593)) (lf 16040911047) (lf 3260715)) (node (node (lf 51131384569877) (lf 118760074313764) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 120958627840056) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 8255332435) (lf 3490145))) (node (node (node (lf 13221601413) (lf 92369446043676) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999399) (lf 1004423676336767044) (lf 57728185999399) (lf 57728185999399)) (lf 1062970471896088716) (lf 16980599019)) (node (node (lf 18253709320) (lf 9298140892434703007788) (lf 18253709320) (lf 18253709320)) (node (lf 855780147877691534) (lf 91268860657676) (lf 855780147877691534) (lf 855780147877691534)) (lf 139103053766813) (lf 3195139)) (node (node (lf 10330428896601853558792) (lf 972882532000006152) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1116998273120780456) (lf 1044956066809085988) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 136904835899561) (lf 3277113)) (node (node (lf 121508719763613) (lf 1099000915765919782) (lf 121508719763613) (lf 121508719763613)) (node (lf 141300197728441) (lf 120959433146436) (lf 141300197728441) (lf 141300197728441)) (lf 1675407238955417700) (lf 3342701))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 1004421478253002834) (lf 1400875) (lf 1400875)) (lf 133055269986450) (lf 14020088513050675347516)) (node (node (lf 14161191059) (lf 1523770) (lf 14161191059) (lf 14161191059)) (node (lf 133053390676114) (lf 8707709956493916209164) (lf 133053390676114) (lf 133053390676114)) (lf 1990885) (lf 3293453)) (node (node (lf 101715631349897) (lf 1004418175020449804) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001394393243) (lf 8560118003799113007142) (lf 138001394393243) (lf 138001394393243)) (lf 16040943787) (lf 3227973)) (node (node (lf 1826977) (lf 14966898758) (lf 1826977) (lf 1826977)) (node (lf 5839052807) (lf 129756465823826) (lf 5839052807) (lf 5839052807)) (lf 16712130791) (lf 3187075))) (node (node (node (lf 1138699) (lf 119858042454056) (lf 1138699) (lf 1138699)) (node (lf 129205167022219) (lf 747672307484622856) (lf 129205167022219) (lf 129205167022219)) (lf 8191327264458147414166) (lf 139104664527037)) (node (node (lf 86321931657349) (lf 119859653066816) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418983) (lf 134150351650836) (lf 135801968418983) (lf 135801968418983)) (lf 15906709733) (lf 3490079)) (node (node (lf 6107389979) (lf 122606686879780) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311917) (lf 8707709972986590625834) (lf 68723839311917) (lf 68723839311917)) (lf 139104127590573) (lf 3227987)) (node (node (lf 1315075283132653572) (lf 1004406082942500914) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1613961) (lf 8707854098070271393852) (lf 1613961) (lf 1613961)) (lf 66527500640313) (lf 6715371531134182948888))))) (node (node (node (node (node (lf 155653) (lf 9297915701458217795608) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 1004418177570586674) (lf 1368103) (lf 1368103)) (node (lf 1777801) (lf 9003056050843736145988) (lf 1777801) (lf 1777801)) (lf 136905775554745)) (node (node (lf 9597722763) (lf 105564391079976) (lf 9597722763) (lf 9597722763)) (node (lf 1053944579064422538) (lf 1044909887320260616) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 8120901719) (lf 9445872513900345000124)) (node (node (lf 85771907383428) (lf 138552827412566) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 1044926379994693668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16443547845) (lf 3260709)) (node (node (lf 12550627475) (lf 122607492284452) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187741) (lf 118759201898546) (lf 106115557187741) (lf 106115557187741)) (lf 16040911023) (lf 3424599))) (node (node (node (lf 4630585349) (lf 7084369463003828371480) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298439) (lf 1004413780195098684) (lf 127005875298439) (lf 127005875298439)) (lf 13624713357) (lf 9445854497302812229816)) (node (node (lf 10537246859) (lf 100067101294636) (lf 10537246859) (lf 10537246859)) (node (lf 103365704237196) (lf 9002839845076273135624) (lf 103365704237196) (lf 103365704237196)) (lf 9224371956933029675162) (lf 2023615)) (node (node (lf 12282159239) (lf 860280996443275272) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719529) (lf 972878680487821348) (lf 106115288719529) (lf 106115288719529)) (lf 9076870068535266164902) (lf 3506479)) (node (node (lf 86322065875085) (lf 12819152934) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 108864268189756) (lf 516155) (lf 516155)) (lf 16443662515) (lf 3260771))) (node (node (node (lf 2617319431) (lf 95667980976156) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 1004418178912763974) (lf 57728185999369) (lf 57728185999369)) (lf 63228026183699) (lf 16846250203)) (node (node (lf 1543675923) (lf 138550143057966) (lf 1543675923) (lf 1543675923)) (node (lf 63225878470707) (lf 101164465455116) (lf 63225878470707) (lf 63225878470707)) (lf 23623073880) (lf 3318163)) (node (node (lf 101715094462613) (lf 122604942032908) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 97867675353126) (lf 1531963) (lf 1531963)) (lf 8255283307) (lf 3277117)) (node (node (lf 6936696433977169445004) (lf 1004410480452206634) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1153027620231119008) (lf 115462009143366) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1135043461982863588) (lf 3506545))) (node (node (node (lf 1677795333) (lf 7084324435803647606824) (lf 1677795333) (lf 1677795333)) (node (lf 58827831894059) (lf 1004423677678944344) (lf 58827831894059) (lf 58827831894059)) (lf 65426915254355) (lf 139105067245757)) (node (node (lf 14161436819) (lf 138551351017536) (lf 14161436819) (lf 14161436819)) (node (lf 31339772698647) (lf 93468420816916) (lf 31339772698647) (lf 31339772698647)) (lf 1876069) (lf 3522833)) (node (node (lf 7969714099905612644488) (lf 1004393986301149204) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9224227824150620029082) (lf 101166478721066) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1941613) (lf 3227975)) (node (node (lf 1237135) (lf 14497079384) (lf 1237135) (lf 1237135)) (node (lf 1630405) (lf 127558113624156) (lf 1630405) (lf 1630405)) (lf 16577781975) (lf 3359103)))) (node (node (node (node (lf 1161938600137375748) (lf 94568200896536) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 56628540153895) (lf 1062972119552196658) (lf 56628540153895) (lf 56628540153895)) (lf 1663051) (lf 141303956283625)) (node (node (lf 11476787339) (lf 136350717116456) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 8560036922513145774088) (lf 59926403964965) (lf 59926403964965)) (lf 1549304248486510616) (lf 210014909153342)) (node (node (lf 1677910023) (lf 122604673818632) (lf 1677910023) (lf 1677910023)) (node (lf 35737953558569) (lf 11945787428) (lf 35737953558569) (lf 35737953558569)) (lf 7047274567) (lf 3211559)) (node (node (lf 14698373275) (lf 107764957872164) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 134152364916786) (lf 139100906021021) (lf 139100906021021)) (lf 3014760) (lf 3244381))) (node (node (node (lf 2483200005) (lf 9150449835259330035736) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981128999046) (lf 891820491177246788) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1613965) (lf 2056315)) (node (node (lf 11610988677) (lf 7896071249239915102252) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 9395535884) (lf 1433647) (lf 1433647)) (lf 8389369947) (lf 9445859000902036996286)) (node (node (lf 1253401) (lf 860288693024784392) (lf 1253401) (lf 1253401)) (node (lf 136901614297257) (lf 1062952873400696868) (lf 136901614297257) (lf 136901614297257)) (lf 8121032805) (lf 3277107)) (node (node (lf 121506572230797) (lf 1004410480183771174) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 127555966140476) (lf 1564859) (lf 1564859)) (lf 16846315699) (lf 3211625))) (node (node (node (lf 9597689991) (lf 105563585773596) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 1099000917913403462) (lf 128105521160329) (lf 128105521160329)) (lf 1522279352254488594) (lf 2072701)) (node (node (lf 5570224147) (lf 102266795671606) (lf 5570224147) (lf 5570224147)) (node (lf 102816619585683) (lf 115458116829196) (lf 102816619585683) (lf 102816619585683)) (lf 942181) (lf 3227913)) (node (node (lf 119309428007063) (lf 14966423564) (lf 119309428007063) (lf 119309428007063)) (node (lf 94905178124558541550665754) (lf 108862791794726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7181262891) (lf 3440961)) (node (node (lf 8117414155484147122316) (lf 12348547128) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 178127595151364) (lf 129755660517446) (lf 178127595151364) (lf 178127595151364)) (lf 138555110105316) (lf 3309941))) (node (node (node (lf 10268778631) (lf 9297933724652820332584) (lf 10268778631) (lf 10268778631)) (node (lf 96218878664843) (lf 1099008066416705644) (lf 96218878664843) (lf 96218878664843)) (lf 12618104419557713690646) (lf 141304224719085)) (node (node (lf 10182728842672787832836) (lf 2064508) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407757334) (lf 107762072190996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047258149) (lf 3326229)) (node (node (lf 7969822190145161560200) (lf 1004403881905946644) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738222026797) (lf 115460130095146) (lf 35738222026797) (lf 35738222026797)) (lf 7315693613) (lf 3260747)) (node (node (lf 1826959) (lf 15570821224) (lf 1826959) (lf 1826959)) (node (lf 1777863) (lf 134155988795496) (lf 1777863) (lf 1777863)) (lf 2039929) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 100065759117336) (lf 1138823) (lf 1138823)) (node (lf 10847144912192706764806) (lf 1004418177973239864) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 15772377291) (lf 136905641238713)) (node (node (lf 13624500363) (lf 102266124582956) (lf 13624500363) (lf 13624500363)) (node (lf 33538124849165) (lf 103363220307976) (lf 33538124849165) (lf 33538124849165)) (lf 16711884953) (lf 2105567)) (node (node (lf 5838659603) (lf 122609103093823) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136297) (lf 13288128548) (lf 66524279136297) (lf 66524279136297)) (lf 16577798375) (lf 3162411)) (node (node (lf 51129237069845) (lf 122609103093796) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100905906333) (lf 111063023042616) (lf 139100905906333) (lf 139100905906333)) (lf 8255348851) (lf 3408225))) (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 1004418178778546244) (lf 22542605918217) (lf 22542605918217)) (lf 15906611397) (lf 8255266907)) (node (node (lf 11745222791) (lf 136350985551916) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971431) (lf 990868890009763852) (lf 131403384971431) (lf 131403384971431)) (lf 1567320846287716380) (lf 141304157634752)) (node (node (lf 48929945329673) (lf 909832137216704520) (lf 48929945329673) (lf 48929945329673)) (node (lf 136902151184537) (lf 1098986069003108388) (lf 136902151184537) (lf 136902151184537)) (lf 136904835915945) (lf 3506487)) (node (node (lf 121506840682645) (lf 1004421475300212774) (lf 121506840682645) (lf 121506840682645)) (node (lf 175926223028284) (lf 111063828348996) (lf 175926223028284) (lf 175926223028284)) (lf 13724936103172250681444) (lf 3506539))) (node (node (node (lf 11208351879) (lf 105563585773596) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 1062960575552520266) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 133605361344659) (lf 68727329366077)) (node (node (lf 10134659219) (lf 136351656640566) (lf 10134659219) (lf 10134659219)) (node (lf 102266796662930) (lf 129751768203276) (lf 102266796662930) (lf 102266796662930)) (lf 1594336947366314084) (lf 3178765)) (node (node (lf 101715094446217) (lf 1004410478438940684) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393267) (lf 127554489745446) (lf 138001394393267) (lf 138001394393267)) (lf 15906726091) (lf 3547567)) (node (node (lf 1319063) (lf 13154902084) (lf 1319063) (lf 1319063)) (node (lf 1613957) (lf 118761349382226) (lf 1613957) (lf 1613957)) (lf 7986896951) (lf 3424633))) (node (node (node (lf 11342520453) (lf 102265856147496) (lf 11342520453) (lf 11342520453)) (node (lf 102816082649227) (lf 7231754255613330292744) (lf 102816082649227) (lf 102816082649227)) (lf 135804116164807) (lf 141304224653501)) (node (node (lf 1243008891726479364) (lf 9150449851752004452406) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107859607) (lf 120956211920916) (lf 101717107859607) (lf 101717107859607)) (lf 7852564549) (lf 3391773)) (node (node (lf 3959660571) (lf 972882532805312532) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 129753781469226) (lf 68723570860077) (lf 68723570860077)) (lf 139104127639725) (lf 3490127)) (node (node (lf 12953329817) (lf 16376127604) (lf 12953329817) (lf 12953329817)) (node (lf 15637995657) (lf 7969876248729490063420) (lf 15637995657) (lf 15637995657)) (lf 66528306077785) (lf 9297861658262689251352)))) (node (node (node (node (lf 1089541) (lf 117657945423896) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 1062972119954849848) (lf 100616656707719) (lf 100616656707719)) (lf 1810635) (lf 141303956054201)) (node (node (lf 1946263557) (lf 119858310889516) (lf 1946263557) (lf 1946263557)) (node (lf 103915460059277) (lf 127552476479496) (lf 103915460059277) (lf 103915460059277)) (lf 50033349713947) (lf 2056415)) (node (node (lf 12282175639) (lf 860268901815189512) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023577) (lf 14764703780) (lf 66524816023577) (lf 66524816023577)) (lf 16040911015) (lf 3309867)) (node (node (lf 51131384569869) (lf 122610042732580) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135011022429847708) (lf 127555697705016) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 7718199347) (lf 3514795))) (node (node (node (lf 13221666949) (lf 94568469331996) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 1062972120760156228) (lf 57727112241161) (lf 57727112241161)) (lf 2736202) (lf 16980599003)) (node (node (lf 2228236) (lf 100067235512366) (lf 2228236) (lf 2228236)) (node (lf 1071961176664260774) (lf 93467883945996) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 16980353181) (lf 3219847)) (node (node (lf 10330573011789929414664) (lf 1004423672310235144) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1116998273120780440) (lf 1062977062656868388) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15638241449) (lf 3359035)) (node (node (lf 103914386137229) (lf 12819185706) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118368) (lf 127556503011396) (lf 869299194305118368) (lf 869299194305118368)) (lf 1675407239156768868) (lf 3285391))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (node (lf 32438747504683) (lf 1004423677276291154) (lf 32438747504683) (lf 32438747504683)) (lf 133055538421906) (lf 14020088513050675216444)) (node (node (lf 12013723795) (lf 138550948364346) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376620322962) (lf 7969876222341210996748) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1925351) (lf 3326221)) (node (node (lf 119307817394313) (lf 1004421473555382284) (lf 119307817394313) (lf 119307817394313)) (node (lf 102816351084699) (lf 7969840207837843128358) (lf 102816351084699) (lf 102816351084699)) (lf 16846250187) (lf 3260741)) (node (node (lf 1269911) (lf 13557555274) (lf 1269911) (lf 1269911)) (node (lf 1468229559387742214) (lf 120960775323736) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16712130775) (lf 3219847))) (node (node (node (lf 2885787659) (lf 138549740404776) (lf 2885787659) (lf 2885787659)) (node (lf 837765199746654346) (lf 9127100424) (lf 837765199746654346) (lf 837765199746654346)) (lf 9076798002144061571222) (lf 139104664395965)) (node (node (lf 702645114753925252) (lf 136352327729216) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135801968418967) (lf 11140382756) (lf 135801968418967) (lf 135801968418967)) (lf 16443580645) (lf 3522847)) (node (node (lf 10537361555) (lf 122606955348004) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 101167015591986) (lf 68723839311901) (lf 68723839311901)) (lf 15906676909) (lf 3277139)) (node (node (lf 1315106069726691365) (lf 882810542271004722) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 15638143173) (lf 7969885260326791331908) (lf 15638143173) (lf 15638143173)) (lf 13872496543863466033208) (lf 7084306412609045069848))))) (node (node (node (node (node (lf 90119) (lf 94568200896536) (lf 90119) (lf 90119)) (node (lf 30239724216359) (lf 1004421476105519154) (lf 30239724216359) (lf 30239724216359)) (node (lf 1908873) (lf 9003074065242245660740) (lf 1908873) (lf 1908873)) (lf 136905775456473)) (node (node (lf 10403029131) (lf 9150449844055423057960) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 91268592222216) (lf 1417261) (lf 1417261)) (lf 5973401625) (lf 9445872513899808129212)) (node (node (lf 85772108734596) (lf 136354072559706) (lf 85772108734596) (lf 85772108734596)) (node (lf 9076653869361651826838) (lf 11408850980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1099008067021611204) (lf 3309861)) (node (node (lf 14698111123) (lf 105015708942372) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472891) (lf 120958225186866) (lf 139101174472891) (lf 139101174472891)) (lf 131407344877742) (lf 3539287))) (node (node (node (lf 1409392645) (lf 100065759117336) (lf 1409392645) (lf 1409392645)) (node (lf 819750800968704134) (lf 1004418178241675324) (lf 819750800968704134) (lf 819750800968704134)) (lf 15906463885) (lf 9187586568371679461560)) (node (node (lf 11610988683) (lf 7896026213243641315372) (lf 11610988683) (lf 11610988683)) (node (lf 129754989961386) (lf 8560280116893024223240) (lf 129754989961386) (lf 129754989961386)) (lf 9224371956933029609626) (lf 1958111)) (node (node (lf 14429642887) (lf 12818907144) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719513) (lf 1044936275599491108) (lf 106115288719513) (lf 106115288719513)) (lf 1908841) (lf 3522863)) (node (node (lf 103914386186389) (lf 14966636582) (lf 103914386186389) (lf 103914386186389)) (node (lf 516151) (lf 115461338054716) (lf 516151) (lf 516151)) (lf 16577880275) (lf 3309923))) (node (node (node (lf 4764803079) (lf 95667980976156) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 1004421477447696454) (lf 101716168335497) (lf 101716168335497)) (lf 1522279352254513235) (lf 16846250171)) (node (node (lf 1812111379) (lf 100067235512366) (lf 1812111379) (lf 1812111379)) (node (lf 63225878437907) (lf 103363488743436) (lf 63225878437907) (lf 63225878437907)) (lf 2883676) (lf 3326211)) (node (node (lf 119307280507029) (lf 1004393985764278284) (lf 119307280507029) (lf 119307280507029)) (node (lf 33539064487979) (lf 101166210285606) (lf 33539064487979) (lf 33539064487979)) (lf 7315742795) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 1062972119015325738) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 118760544075846) (lf 1613893) (lf 1613893)) (lf 138555110105330) (lf 3539313))) (node (node (node (lf 2751668233) (lf 94569274638376) (lf 2751668233) (lf 2751668233)) (node (lf 10994736874783114616842) (lf 1062972122102333528) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 48934106587159) (lf 139105067180253)) (node (node (lf 7748434236364146507923) (lf 1753174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 97866467393556) (lf 65424767508519) (lf 65424767508519)) (lf 7315726437) (lf 3178773)) (node (node (lf 7969822190145161576596) (lf 12819005460) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150619963546) (lf 103365502009386) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8389501035) (lf 3260743)) (node (node (lf 1564823) (lf 14967046232) (lf 1564823) (lf 1564823)) (node (lf 14564253893) (lf 129757136912476) (lf 14564253893) (lf 14564253893)) (lf 16577781943) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 7895981166252251250712) (lf 1106053) (lf 1106053)) (node (lf 30239724199943) (lf 882810542673657912) (lf 30239724199943) (lf 30239724199943)) (lf 7181393995) (lf 141303956283609)) (node (node (lf 13624270987) (lf 138549740404776) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898317) (lf 93467615510536) (lf 33538124898317) (lf 33538124898317)) (lf 16711885015) (lf 2105595)) (node (node (lf 3691192343) (lf 14965792804) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 12348489764) (lf 35737953558553) (lf 35737953558553)) (lf 7047274535) (lf 3227943)) (node (node (lf 8043618171440365453450) (lf 122608700391460) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557073053) (lf 103366441533496) (lf 106115557073053) (lf 106115557073053)) (lf 24696946792) (lf 3277149))) (node (node (node (lf 4630683653) (lf 117657945423896) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 1004411581708681284) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1941725) (lf 8389615707)) (node (node (lf 11611119757) (lf 9298023798844391161900) (lf 11611119757) (lf 11611119757)) (node (lf 166030416928810) (lf 828739301008506892) (lf 166030416928810) (lf 166030416928810)) (lf 6241869853) (lf 17249050873)) (node (node (lf 31337759301653) (lf 882810539452432392) (lf 31337759301653) (lf 31337759301653)) (node (lf 136901614297241) (lf 972885277557686308) (lf 136901614297241) (lf 136901614297241)) (lf 8121032745) (lf 3309875)) (node (node (lf 121508719730843) (lf 1004411579695415334) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564855) (lf 129754989428796) (lf 1564855) (lf 1564855)) (lf 16309182643) (lf 3228009))) (node (node (node (lf 10134560903) (lf 1277980) (lf 10134560903) (lf 10134560903)) (node (lf 101166412513416) (lf 1004418179181199434) (lf 101166412513416) (lf 101166412513416)) (lf 133605361377491) (lf 68727732084845)) (node (node (lf 3422773267) (lf 105565330604086) (lf 3422773267) (lf 3422773267)) (node (lf 133603213631667) (lf 118756651761676) (lf 133603213631667) (lf 133603213631667)) (lf 876647) (lf 3260681)) (node (node (lf 88520954912905) (lf 1004400582834143244) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550600218) (lf 115459861659686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 13355992207901063725098) (lf 3473729)) (node (node (lf 8117414157133615890572) (lf 12819300408) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 178127595151364) (lf 118760812511306) (lf 178127595151364) (lf 178127595151364)) (lf 2023543) (lf 3342709))) (node (node (node (lf 11342520455) (lf 95668786282536) (lf 11342520455) (lf 11342520455)) (node (lf 129204361732267) (lf 5460866824533992112136) (lf 129204361732267) (lf 129204361732267)) (lf 135804250415315) (lf 141304224719069)) (node (node (lf 10182728842672787832836) (lf 138552827412566) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 108861583835156) (lf 101717107957927) (lf 101717107957927)) (lf 7852630117) (lf 3424537)) (node (node (lf 1269787) (lf 882810540257738772) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 118758665027626) (lf 35738222026781) (lf 35738222026781)) (lf 8389500973) (lf 3293515)) (node (node (lf 8191210140627507527822) (lf 15571083368) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1908935) (lf 134156257230956) (lf 1908935) (lf 1908935)) (lf 66528440393833) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 972882535221231672) (lf 100617059377319) (lf 100617059377319)) (lf 14698504331) (lf 136905641107641)) (node (node (lf 7453250302387237781643) (lf 105564659515436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 107761266884616) (lf 59927477723173) (lf 59927477723173)) (lf 136354006220952) (lf 2105535)) (node (node (lf 5838921751) (lf 122610042732607) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 13556596772) (lf 66524279136281) (lf 66524279136281)) (lf 15638257863) (lf 3195179)) (node (node (lf 33537050976269) (lf 115461539381284) (lf 33537050976269) (lf 33537050976269)) (node (lf 864795044787617948) (lf 115461069619256) (lf 864795044787617948) (lf 864795044787617948)) (lf 7852679251) (lf 3440993))) (node (node (node (lf 13221568645) (lf 9298140881439586730008) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 972885284470063172) (lf 57727112241189) (lf 57727112241189)) (lf 14832672909) (lf 8255135803)) (node (node (lf 95667109314694) (lf 138550008840236) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403384971407) (lf 1044912086343516172) (lf 131403384971407) (lf 131403384971407)) (lf 16980353243) (lf 3162371)) (node (node (lf 48932092846101) (lf 1004413776705437704) (lf 48932092846101) (lf 48932092846101)) (node (lf 136901614182553) (lf 990910671452045348) (lf 136901614182553) (lf 136901614182553)) (lf 15638257833) (lf 3178809)) (node (node (lf 103914654638221) (lf 1004423674323501094) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028280) (lf 115461874925636) (lf 175926223028280) (lf 175926223028280)) (lf 1675407239156768882) (lf 3178861))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468488) (lf 1062972121162809418) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 133055538446547) (lf 68727329235005)) (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (node (lf 133053390700723) (lf 134149814779916) (lf 133053390700723) (lf 133053390700723)) (lf 1892581) (lf 3195149)) (node (node (lf 119307280490633) (lf 1004411577950584844) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916399583387) (lf 129753513033766) (lf 103916399583387) (lf 103916399583387)) (lf 15906726059) (lf 3178821)) (node (node (lf 1319055) (lf 14966882372) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 120960372670546) (lf 1630279) (lf 1630279)) (lf 7986667575) (lf 3449251))) (node (node (node (lf 11342651529) (lf 105564391079976) (lf 11342651529) (lf 11342651529)) (node (lf 129205167055019) (lf 666607514057605128) (lf 129205167055019) (lf 129205167055019)) (lf 118211661586583) (lf 141304224522429)) (node (node (lf 1243008891927830532) (lf 117659958689846) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 135802102669479) (lf 127553281785876) (lf 135802102669479) (lf 135802102669479)) (lf 7852564517) (lf 3359007)) (node (node (lf 6107144219) (lf 1062954525352886292) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 134151828045866) (lf 68723570860061) (lf 68723570860061)) (lf 15906726061) (lf 3539279)) (node (node (lf 105563922071704) (lf 16376389748) (lf 105563922071704) (lf 105563922071704)) (node (lf 1777861) (lf 8117450201319434911804) (lf 1777861) (lf 1777861)) (lf 66528306077753) (lf 6346436649659320827928)))) (node (node (node (node (lf 872488965) (lf 119856968712216) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 1099000916973879352) (lf 127005875314855) (lf 127005875314855)) (lf 1941707) (lf 136904835801273)) (node (node (lf 3020136461) (lf 138550008840236) (lf 3020136461) (lf 3020136461)) (node (lf 130304812884139) (lf 129751499767816) (lf 130304812884139) (lf 130304812884139)) (lf 138003407855819) (lf 2056383)) (node (node (lf 14429659287) (lf 105012487553032) (lf 14429659287) (lf 14429659287)) (node (lf 66524279021593) (lf 15570108452) (lf 66524279021593) (lf 66524279021593)) (lf 16577781959) (lf 3326251)) (node (node (lf 10478164980977407000588) (lf 122610311200804) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1135012671898615964) (lf 129754720993336) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 16577896691) (lf 3539297))) (node (node (node (lf 882786900221427845) (lf 94568469331996) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 31338833158153) (lf 1098986074036666436) (lf 31338833158153) (lf 31338833158153)) (lf 2736198) (lf 16980598971)) (node (node (lf 2228232) (lf 102266258800686) (lf 2228232) (lf 2228232)) (node (lf 1071961176664260750) (lf 6936741460621285212172) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 138553297944732) (lf 3260675)) (node (node (lf 10330573028832560988180) (lf 1062954524547579912) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1116994424628641944) (lf 1099005860212703268) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 16712016041) (lf 3391803)) (node (node (lf 121506572181645) (lf 14966669354) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151800) (lf 129755526299716) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104933028083) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 6420241649148895789096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841543503883) (lf 1062972121699680338) (lf 25841543503883) (lf 25841543503883)) (lf 1089990970954113170) (lf 14020088513050138345532)) (node (node (lf 14161207443) (lf 1572928) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 8707908114877520871436) (lf 1499191) (lf 1499191)) (lf 1990887) (lf 3375377)) (node (node (lf 119309428072601) (lf 1062954524816015372) (lf 119309428072601) (lf 119309428072601)) (node (lf 138001260109995) (lf 7969876236634862157862) (lf 138001260109995) (lf 138001260109995)) (lf 16846250155) (lf 3293509)) (node (node (lf 1269903) (lf 14966931530) (lf 1269903) (lf 1269903)) (node (lf 15503909063) (lf 127557845188696) (lf 15503909063) (lf 15503909063)) (lf 16712130743) (lf 3391869))) (node (node (node (lf 5033271307) (lf 7084369471799921393704) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064430763) (lf 828737101985251336) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9076798002144061472918) (lf 139104127525053)) (node (node (lf 702645114753925252) (lf 138551351017536) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135801968320663) (lf 828753594659684388) (lf 135801968320663) (lf 135801968320663)) (lf 15638241477) (lf 3178789)) (node (node (lf 10537361547) (lf 1564708) (lf 10537361547) (lf 10537361547)) (node (lf 68723570745373) (lf 103366038880306) (lf 68723570745373) (lf 68723570745373)) (lf 16980484269) (lf 3293523)) (node (node (lf 10773348923201055662084) (lf 1004410480989077554) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 14564237449) (lf 7969903274725300846660) (lf 14564237449) (lf 14564237449)) (lf 13872496543862660726840) (lf 92369177608216))))))
set_option maxRecDepth 524288 in
private def p29913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x319a6b6c0c90592333c07a4d6b80aa08aa6b4c13f1acf1e5c377c7d70ddd359601a8103006a346215fc227045a147415f4d638c5a08b428c840a9ac3069c0f74d5f81b61eac6728cb89abb349c07a4d5b89fa15046acc4df0b891cce3eb87329aaf01540f74d55830207126a9c5b91aa30f3c6a7c75f0f9935360648d2c9a9707cc1e14d4983ea0f0a6a3c6eb0f99351602a8d3f045518ae028862a9a871ab415c81ee9a83017429183e29a7f02d4059801a9a7b0ebc2ef811d060934ee57a8bab032e2b4269cc11f1a5106860ba81a09a6f18fc1b1487f875e047418048258f2e1f563eb87d48ffb209443f87fd06221fea43fc31d062e21fa412c31f062a0c6c4124d358a321502699c0511a6300d403c4d2f8d221a643404d2d805e03cc693c70f079d22062d78d26900722044014d2b82fe028c0e24d29898617941ef847e9a4f039422d4d25898a348e64b8c2486cb0eb41b248f583a607740b1488780a201e238fc7470e3d22064438319061e2202443c887062623d2690c1db03d2058a401c82910060c344164d1f9a1a07c40ee81c89a3b036c22e4d1b9a22345268cc01700f1345e26184969a2b01441164d138982130c22b4d118a4214743564d0f84d60d8a686c1f102c5342e14d8aac9a13036c22d4d078c7e0d92682c6b10781340e28680470a6201a4680c7b10da31e443684cff8a3208a2622c3a7193a1634390cc450e410d9e1d6836699fb0eb431f836699f706040e54cf98ac2025414142c187620b0267bc3ab03e60ef267acabd158e0a4456a4cf389d614c2678c2bd19df16142c184e299db118c2464ceb80fa09a238ac2930e2933a61f1840a91c713ac1e748d595d22a4c09a8b989043208447188cf063a2352471c30f062e238a410c821102a0c4440c4ce78d321a3c3144ce5823e11f2671c3ad0b4216941b44ce180560f4266fc1d303ba059266ec3ad0b4216941b14cdb810609a21e8c4f107a11c56278854900fa00ac134871507a11d7e3c8875e99b3074c0ee816a99af032c0168c5b1913315407946eb8f221baa614c67d0b8d1e8e0cc871998c23224387c7610ddb1d1c37646e189ba137c325462d8a4630a22eac4fb0a3232920b7c6b10d0d044e1d483450f261e643f387c30dee1c843f286e10f820abc15880bd017e162c2c6825b0a1e011403e801f0a92139c134871d0e321e443e886c30f461c3c00684d5042a044c2ea81d10d1a05bc3168366855f0ea41574cd58726334e35883c2876b0e8c1bd83b499a315bc2c54c3f89de30fa667c7290dcd333665286af0d59332e26183e29993182430d86ac998f04d40794cc58106099a394c7db0e51330e57681351771330666084f709e6301a660cb3309de2cd20b6cb13046a2d2a0b4c16903aa05b265fc0e508bd0bae1d382ea997b1b2c3ac43b787460eda65dc025079932e602b83e2996f0bbc6144cb5803630bc1688304992b0e8c64a8c9d19671d24658c7e70e4132be09a8cad95c208d4571419f898e067c3ca86f58fc21bd2655c1f51953047c0b54ca7988a1dc2652c63b0c72138a651c5590b0d0f161d586b306520f12650c3ab0789327e27e86150a81327610382b099370edc64cc4c7192f1d443cdc79d0f3532561d3830d076d324e01c87ab0035324608e81f5064e05aa647c63702f60d32646c4c1075a19243564c8b8b5e039416c41cf8b3e138c2ed85c8839b07340e981ce9913032407a4c8789da0802642c51100960f72641c7010d971f743654c81852e080a63fc0d9007206f40824c7d8dfe0802315c05d0815189e31586910c4d31ee3dc870298f3090c0ff4c778ca615c263ac0290532080a639c1f102cd31c605881a5036207ba637c35703dd31b61e6857118d71d6c3dcc7d10f7131a60d580b098cb06dc058471598ca1c52360c6c10f9616ea633c5e902520c123b4c76918cb1f6c3ab4c63829e050c0f74c6189ea317e01783d098bb16b432482da98b713dc1014c598bd204a423e4c5781ea315638286e98f7a1ba2629c7690fb61b52628c6010c1a1ab23ecc6f30f3a1f62627c1d703aa0b0435083068fa70e9c08785d305da17fc39887e70fa5041e31e84a48203041c00981008c33022405846078c0e18643564c4d8a32092417a8c4b80b208b2624c5470ae1311e27185870b421ab23d5c0d701aa07ba385c5310f561c2a345c3b1057d1a26344868f0d1531163f387be8ec71f6c3b446b98d721d8a621c7630f571f6c3d54c418fb61c5261fc6550ae11eb608f81ee8efb1b043be46bd8d7a1eb261ec53109a216d2396c6c10e591ede1fc8ad28edf1da43ed87b68e1b1f7438642bb87620aea362c6c50edd30ee3ed870a8e6f1c2c3ed87368e571cac61cc7d10e3130de2878530986b036c08240c1818230ce3cc8c318f861b82093c123024e006a617c1250242006a616c11b0232006a1e1c3ab078530ae31e8183094930a602e822c984f0e140f983c2984b0e8c1da45cd81b20b622e3c5cd09b6171a611cabd05322dd2610caad16420a4c5834c1f856609f260ec29915ad306e06c8c198b4a0b6260bc1d503ba072a60ac1f1023a05aa609c1d703be072a608c6970d1e06041b24c0f8d2e1a54554c05500b207ba53bc039020929be6078a6f003e008c5544a6f981e29dc0148a6e981f0084013802d14e1303614d82911579302e1488297160d) (ReplayFast.packedGroup 6 0x18de1f583e904b10d3e12e836d0c6e05ec612834f0e7e1d2a735c0891cd1386670c83cc9cd3155c1404df7871a37da733c4bd0d0d39960c08d069cc716942e44e61855e32c43a483b69cbf027c55647238c6e1c8a3dfc7a50f7d39766d68dde9cb702d411082c09cb31df42264e579bf202f272ac033016135ce24381111ae61322726ce4d030e0b52729c045042939366458e4d05ad39462af82829c9f0b6c62e85af094939362d684a49c9710f43b987989c9302bc1c48cfa9c8f02bc0e24e4581b20b52721c12908fd390608f847e9c7f34fc160472384ba0abc391834e9c7b175c1754417882e062c2534e3b802e03f271cc09f19e138de37b87769c6b018405f4e33864a3284718c6910d263892391c73f0e4538be0ac81009c5b15bc627cc4f098d38ae01c86189c5300e40584e2784da1a2a711c217057a0aec3508e228d8b10fc21e850d0d8a104a712c2170582388e0f283069c4305e41a64dd78706375a70fc6dd0ec138763b083cc9c3709a402286c30e3938662988e178d7a1d6270ac0611c27081429382569c231a7c3434def875a37ba707c0351ade006a706cd6f00f1382e27e85c89c1304740b34e0789b213842e447858f0a1e5a702c63b0505380e6c583b69c03019c05f4ddb9b820f3a6ebcddb04d60f0c0e981d71bad369634d8da48f071e0c3c984c88d7f043408582c90e5a1afa6e9c1751ba537fe390858a9bfb05f40bf801a9ba70ddc6e94dfb8306072a6fccc310df11efe3df858a9bef060467e4df58a0a17226f5c7930f3232c461887c1055e37ac05e4df38d221a6434347bb8dba1eea6f8c5e10d5937be32183650b5316a43564ded83e633ea6f5c2930b1537a62988de78d7a1c026f2c7510df71e6c26446c58d8a1bea6f1c64706cd37862cf85c89bbf12cc2634ddd8d6235226edc26b0d1e1a4c1b381df1b4937663cc87c118621e4c658858d056208f405f4db786fa36da6ebcda51bab1a6c1b34dd38c620d3a6e8c55704fd1eb626187ac9b9f03ec07c801a8daf028429886bd0dad36166c2858a9b9b159421d4d678992359c0a04dcb881a10f26e4c2bb0582160c1414dc789f237160188dc3879208046e0c7090ec130ce61984c89b7f32c436f4dbd83ca058a6ddc26f0ac536e62598db09b6f12cc64c4db58c9212a26d9c1f5066232826d8c09f1b5f131c6d6c799186202f26d5c11d060936a66128da79b1602f26d2c26b0d15368e6128da18ea6162a6cfc285055136760eb81e502c9366e08e83069b3301441154b43851a2d0a6bdcd7b098d365e28c822a9b2b060c2534d9389e60a6463a8d9198f615c26c7c18d0c92129a6c6c6a108fd313e62787989b171b8c3a84d898f361c926c3c7c10b191f1e6a785bc8ea71d4c3e34d859b061322379c6f30ea1360e3cd87c49b0302fc372c6e50b1935fe3be875c9afb07940b54d7b8cbe1ef43ca4d79898e30cc05f4d77847a2c7a64ccc9918491c7e1e6875f0df51bf638f86fc9aeb2e7c5b28b910e2a2b126b9c6c70f2535c60f98ca09adf013402781ee9abf1b0c37d4d4389f61502687c1f51941030606084c69a1707443d34cf1817a331e2c586e58dca1f1a662c01500f132d627a8d5299371ed426a4c7789f634d2638cb1309ea2c8a632ca73153e0a4c5474c5b95a62fac1498b72989f1f042c547418e821e7a61ec0e50b5e0b6a401c00f002e04123fec65d09de197a089c3ad02251fb61d88d5e8fd70ec46a147e9807231c23f3c3af19691f962748c3c8fc30ec467847df8042331a3e9c3170fa51f762778c768fb70e8c64d47d7804a238a3e8c2971a151f2e1d88d0e8f871ff440147a3805e1e8a3cec54d19891e460ec8c4e8eeb00b462d475580663192176c3a705d90ac61d482b087670e8c1d946f78eaa1bda3a9c7550ea51d063aa87408e4f1d5439346e58eaa1b920e8c79d03a11d1e3ce87748dc71e7437146f38f3a1bca006c74700191c263a387088dbb1d1c36e46d38e8e1b4a361c7910d851b6e3c886da8eff1e443bf47c18f861f023b9c7c30ee51e163eb87848f7b1f843ef473f8fc21cfa3d2c7e70f491b1e3f386c68f071f9c3c147718fce1dc239ec7e70e791cc63f387308f6b1ef43e5478f8f7a1e3a3c5c7bd0f151d163de87448e771ef439d478d8fa21e323b5c7d10ed51b663e886d88f131f743c447398fba1ce23d0c7db0f411ade3ed86b68ef31f6c3bc468d8fd21a323d4c7ed0d191e9e3f5868c8f4b1f94346454f8f6a153a26ac7a509a91e863d084d48dfb1ea426a46fb8f4e13520e8c6fb03a11be637c81d08def1bf40e846c78dee0742006c6c700191b0e361800c8d7f1afc00646bb8d76003235bc6b7001932062778c80869b0e941a6434f874a0d3a69bc3ad1a6d041e26081069a0b0eac6824ce589863392683c3ad1a0d32de2918cb699b7153466d4cbf8b5e32fa63ac4f318e9323e1d28c8e985712ec61542bd87620af2250c4c109410c0e1d78302860f0ebc1834309875e0c221b4c3ad06d10d8e1d6836286c30eb41b04c1f811a307a240c4c3090111fe261847e88fb130c23e4301875e0c02182c3af0609309e1d68c2688f3130c23c447b898611ea1dfc3ab077d0f061d583c0877b0eac1de44a9898212a2252c4c10949128e26084a2894f13042534d3d865e34f269cc4911a7133560f98cd498b3130c62c4c67875e)) (q (ReplayFast.packedGroup 6 0x3adc118897f0d9e24d62768ee4924b07f44ea89a5050e3c444bf86cf09da0f3449a8925051a10cc49f49358ec21c240fe897f0d9e1a7e1218c8683fb25fc018802903fa246c34f89d4923726941438f1112fe252414689348d3f25fc01889a5084b10e4212869f126907f64d286cf12fe008c4988029006213b448d8eb71e5608c40fe87010d7a252c4b5893b13a9246e4bf8023005200c4497842d123525d64bf8023079925be1a38ef892d7275421c89f09277139c29889cf0bf60fdc4f2492b925e011c516491d8e3a1b6c77646cf93da26941d783b119fe09244c8891d130e0fe4367898c923b26444d283af07621464117804119fe08c4124824b133624ec27c84f3126a07ec383892b0da225bc48e896b07fa3c344ba4935934a0a1c78889d513e226f421c828b129524ae4d28991075e0ec467f893b09ee28c427984f90496266c28c822f002e010411886ff0e0e3a9c495892f127e1adc21c8423123601fc49a4ea78da23ca2530cc831d5924ee1d789a5076233fc1258991133608c449d8200933700b478f891c9277266c4c889a5075e0ec428c822f002e33fc124824b0e0e1bac3af8a61125a247401683cd125e24ac1fe893b18f704dc07949618b46116a495c0c9019625844954a61934a264451883af0762146411780411e6e259a518c3af076233fc12489ce933726441d789a5076233fc1188a611e3e080453087070ebe32ec1d789a5076233fc12489cf133629844c889a5075e0ec428c822f00823cdc4b7499b94c226444d283af07621464117804119fe092412585b307fa28c44cd4a61932226941d783b119fe08c4125891d005a0804383875f18c20fe44974a3182723a9a4cbc65918f526461d789a5076233fc12581d90492079c28c822f001e26441fe816b1e5926464ea89a5075e0ec467f823104962644774897e932300c4012891e9307168c2714961875a0ebc77d82dd0b4a2982367c3af076233fc125823114d2264448f8961004a04cc79d86cf0dd203cc06480cb13063bec4cb49c380fa01fc4e18f2514613d0e15582a50aae0a127a0c245004a1d843ac86d30d7a01a418b8cf29e7f058c4104f11875a0ebc1d8827f1e2209f23ecc6d11e7504fe0888e7d0fb204fa390c58b0e420ac279ec75d0b321ed42dc4eb99d7221ca79dc04700d13ce62fb88ea9e6f00b4099823f1d493cd627085c49e67168c6844f319c3e3bb2797c00f1e5b005c0814f2b848e3ada794c13300d13c9e1d683af076228fe16b82d509be005c11749fd875a0ebc51f8ef113f924c653483af07621424286822f00a224c234fc69f075a1aa41d783b1050e3c9c26e8563045e005413e4f27875a0ec4143828d04fe26f2792c3ad07623c8e2b0809505093c860118c869e3f008c010896098fb1adc63e47358df61cd2782c4e91e091df622587678efa1d9a6f4c4ed1bd2321a78ecc8303fd3c6e1d783ab06713b660648ed89e0b16647824f198efe1c1a78bc59d0f4129a61d783b1142f148c02e822e933729a449d8975142e266c78ac1331d4d3c4e01681331db13c4626e8015045d31ee279820318f6312273ac07f1cea0282787c4f900623c0a786c13900d13c2e03f8f009e13020c2a684129e0f01fc0504f058bea16e2781cddb04053c0638386db01413bfe0e2843703913bf61fe81648b87168c2e14efb875a0ebc07285af05b93be6001800504d21cac1654ef7875a0ec476d4ef5875a0ec46e84ef381e6351c2dc4ef18b4a0b5a777c36f11b93bb603e80a09dd70ebc1d581590c2e0cf2774c4f91b853b9e2d18e0a9dcb376c6434ee38ebe0f32770c1bf14ed3b7e426884b06e2214276ec5f511d53b6e044827c9db303cc62a8c869daf06644274ed58a1a3b4e02383dc9da300b40798c5504013b3e2868cf29d9b01dc0b54ecb8b3a034c2254ec981b6040a763c81f095a208a762c3ff0c513b0e10185b91d831ed43824ebf83220e6a75ec5990b713aee43c830d11bd34762d18d1c9d733ae4186831310313ae63fc830f10ed3ade1d783b11d6b0144113446b891211aa759c3a50c621e92723c1d703be391a398c7310e913ac601883c91d5f37040ff445388a612022d4c5ad0b51197e318865e9c4f006c69f8e269d5b00b40fd4e358a4e38d420544d58efa1352755c11f02c9392e72584c89d5307d41de4ea7804608fc27b8ea580d2320c1004ea3808a00940348cbd07953a860888e9f827e1bbc3cb84c89d3b063432484a4869b05d4318834c9d37179c1844e998f261e643638c31032602e274bc38f0785303e3498c0f0581175e2eb811705d93a3e1998e8e9d2b0b046e48693184d11ae08885d108d53a4e259888e9d2308fc58f4e8f8d663282746cb2104822faa745ca93173a090c58745898f321f042c44c938112324a744c4890fa539de18b8e769d0f0c5c08785d305d922ee5698299163d210e5628299161d210642088bb095e210a420c4ad09662102742c52f0b193a0e58d8be105322b3a740c24117bd39fe09484808feb12b43fa462f8c5e35ea73ec5d10bf9229e0878111114d39de0878e769cf705f40e240df81c6037c0f74e79839633ec0bf82829cef122c6b34e758962104a739c3ad030207ba738c18106cd39be0c18415094d353e27a83cd1a9e16d2736c28b12fd38f65888ac705162d9a3a5c3eb07d2094a39fc1171c79) (ReplayFast.packedGroup 6 0x130404c843b0a02159423385b303b6078c275802b079e1d5c3ae87630ef21e3c0fe8a2309a6152c22680cd01a2085442c84b5039619341b5865b0b961f8c2d2891103a10856233854d013210ec2b28d130322067451384b31eb619ec4c589c1042a120c6c244679a26293c5298a3309d600ac1e787570ef2119c52b85010d1a257c50185a50b9619ec234819d14491a363468a568a9f10f43a3854e8d1b294c25684af11da11a604c81db03c615fc33d81cb144a265414a883e88cf02646e644659a2627bc34e86950986130421583f707f60f942328a4f14a2294c52b89ab1486118c48088b1095a12bc78f8f0310ad119668989eb08ca297c52d8939148a139c00f80470a1a119c23487650d1a0f72234c76b08d11a3636687af00d2122429844698db22492233c2431331119603f84c30982126c48084691226292c523843f0a8e119c23287770ee607f437b868d0eda03442cd8e5888d3118c234891714ce132427385470f261dc43d2859b0d89289e26088b3096615fc4844a238936257a492c7b9124927ee06c82da93570a644ca492580fe151c0fe8413124a0a644cc492580fe249210ac02909da130c14a8ee5144228ac5148a27144a126c1e7875718761d8c3bc81fd12be133c26989fb089a111c60d800908c60b7c5118d41042a26aa772c2870aae140477249e98b4a27a270fc2931dda387c1e84f738916130c24389029ee3130c4734f6f897a07227b6c8250bfd3dae0e081009ed306440804f678222121c6b4cd6909893d9632989089ec71b043ae4f618132076c0f184c101d206640e3849b10b13d7e7a880f287430a4c1d04f5d819634b27adc4c110ba12bc4844f5989823d5e04a856108313d5606c8f538b4a0b6a7a8c6e90eba0f2a7a7c64d097d3d3600a80b09e970d441cc47f189821fc27a4c4c3098232fa7a3c351072d3d1601e81029e5b03640814f2b846a3a8a41bc0f31063351c2dd47f38fe612bc25988368fe320c425787f09e5312542e34f27993223e2792c4c3098212b44804f1f89862412387c70f01dd1e263c487589e070e543434d879b0e0eda77cc4c71b07360c2c64d879b0e1d3a774c38705053b9633d85809d5f036c22f4ead8aae16023d8cee30f613a9e26184c112ad344e2d18d1292af036c22c494792ae35044a34ea590ba12b442c4e7f8c9206341b347f583ea0cd465047f38fea1fca73ac32b060d333e064859901e6333c1654ddb89d635fe2fd823b0a611dfe375877f01e612242254c898a3225da10ac237042931f6269844c946f155c51b4c4986a233e253ac35105de0b52534c44b00120f7252ac295040528de1a88282946318f42504a2d9bce07fa507c12d092d282e1ca82aa93fb057c0a681ee93d30d4416d499b8a920a4c675497785de08b24a4c50f1ca524ee28685308e1b1c3435d48f185de0b62464cc8918e9231e2f48e7e914b00a40118a748eeb09c40c483608423034c1658211040510966bf83ce84c7059412681668417082c4ea426189ee166410082c904231ca437f420b929225fc212820b1295083e36387488417082c4de829d1ded082e4e489670416083c4fa420b819213e401880cf075a0ec42cc8ddb0eea080414388a50416083410388c904c2098c6af420f89f200c41d683ab13d2083c1e787610e122774143828d073219ec4bb420f8106033c1d8899b1276032410888a5118613e40188207041e31f2452c3ad075e0ec447888c704ba229249dc3ad075624ec50549e993fa13e40188a0f13d22952507c3ad075624ea4fec99b084e27c2108c4f900620a1c10849e9851a3c0a4afc0d312bd277627c80310405266e1468f0e8423080c10886fe92bf167422649499292274a4a9c5010b95084606783ad075e0ec446888db11860b14108494992fe266c4a9803109f23c0c1438289052e252477a895e938704d403449a589f200c41e6499b875a0eac46d88df06da0dbc44c80af109d26462a48570931b0dc444b49758c2e171a4b5ccf30f621d7c1e4493f89b23cd249dc67b05460e62497c2c91dc61cba212c97f0586109427c84f713f910964ea826512ce10942f68efb125e31843ae87b50b72165c4f0492f8fba27d2212c92f1b8a10940674931846a0802497c3af07560cec01882311b8524ae02282351d49246e1e78d7f08951f761d683af1de11b3e0618d2c84cb0eb41d78e448423084413287a0884b08cc4e743a18a921f72067c9a51e4e033a0fec07f0936104a067c9c9019e10b40fe86cf12fe26941188243127d07f636783a103fa25fc27681ff0dfe1c1c38187630db61ee421283a1019e07f44bf86cf09da252c20d842913ba246c4f44925814212c4624491b9892151c73a442593e210ac06743a1819e0f1c4bf89a50742109448d40cf924a033c4a583a1934a0a1c788897f051626f2067c92503fa25fc36784ed134a29a41d0892f00c2090c0ff86ff0e0e1c0435c86d10ebe1af44ba8a2d12a624ac2868f3b13860f7429881110d6e033c06986f70f0e11aa497c1fd12fe1b3c276820303fa25fc36784ed0e0e1d7c1e687010d7a2694367893112fe13b44978eb71e5608c45078405146e17ec298492593aa24940fe897f0d9e13b449d82431d5e25d249dc92503fa25fc36784ed134a24ec0ff8231127f3adc493493b92fe1b3c2768dda924b07f44d289d5124a))) (q (q (ReplayFast.packedGroup 6 0x4cc4a1420f8a1e143449e824109960804382873b0e0e1d7c37586ff0e5225044a3821509a2244c50080c905960b241718965126604cc0768d1702ea17b4191836f041e30924b2c4cb07fe0f342a5494783d21a8c182850d0a1e142469083f3135e01dc68a4943999601040344933898624cc6a089229283143c286893d0a4e03a42628241019a245c4a080310046152c1f383ff1265250626582010e0e1d7c4a0842d0a95250626583cc926f16cc286850f0d2a1a8c2938936927b130c5088d41135124de3108edd0d1924961218f20922f130c4a3490f848e3452486c2370486248a3bbc0390205131626184c48eb7022414047158c2e133a2b8c48509162072258c0cd086625321d0c2ef05ad022e260808b0831045616c8368819b033420f811512c61ddc08a80cd1eb227bc4be841d133e0e8420d898e87431524149807d09ce00ac1d089a31d4e266467087150eae1d843ad83450ef21b743dc8f55014215c44c284b112bd240e70b8cf287430e846358ce08eef04544d046fb8032041208ac0cd13de1ddc486811512f21bec4818ea714bd1bee261850f0a1a1bea481cf59120600a4276890f12821dac383875f197624da487c4c109da3d644818917121e150c20c8019002200a449281ff0e0e1d7c1e68937883628f2492c241143a24660aa8102922f3d64481802909da1bfc0ff876b0462090411b8941143a26e448ac1551a65243e62087a119d616742cb8345141a3d54536411592d224340668f590eee240c4f7811509da00a4261891513b635044d3850f046e07fc37f870708363b8c48749158a92143420d841d13ae27ac63683cd0ca61d5c38a89f70f420d147aa859d1395243e2a48c410f42266c2ce8597068a27fc7aa8a40921b0334483cf59137d240e14c828b138d1dde0668f590eee0a2c4df4777805227bc27689030ec20f343bb4903898203342aa8419003201ec008802913de13b436e8709014207fc3b581910482240c4b4892902aa03f2481c10512d91dde066842313ad03360668981085e00a44f784ed13be27cc14c877718e921660aa81008eef151c03f87768fc710a451e477789821c1c38186db0f7202842b8877383223d3a3b6c50f008a08f4109476b89da31e23b4c4ed03fd1bee5258d41137118d604f885a8a9f155c14144c58a1e14344bd8d411325119e1db8c97098911966fc80be819b03344b442158986143c28689651a8225ca066c21513d6033423283f70d2a1a8c310869d0d2a130448384ad121610ac340446593d6085406684651d4e0fdc26184c108ce1dac535446793de1a7434a84c10bea296c24d842b0d023d94533446593de296423384650bee17d45098a51099f056468b44678d2a1a8c1fb862088cb11941fb8a5088cb3a9c52784c307ca290c1edc463120503364f5821513de3a9c4eb84eb005603341ed8a4f14b2165c1e787570f42130c287850d1362350452143db93de13ac75389e3005607f43b483ce819b033408acea713c50336269846513ae00ac4f784eb079e1d5c3bc8115122a153c49b83db089a03340688e3708790f6e31a802b09d60f3c3ab87790d721d8423383db00fa133a233c46707da290a1edc4c308860f6c0068a43008a35044d844cf8132133a2a7c40508c9133e21d85650a9d119e26984cf14d10f6e22183db0d6d045610a846513ae00ac4f784eb079e04544d18467080a250a233c7610e1200ac34f411589a627ac23289d7005627bc27583cf0eae1de424d844d01a2111c08a80090eb21af4267848308ce101437d85ef09d6090c29846fb89d60f3c3b086d30bee120c750852f099201a43c9890d0d8d17be61980be88cf11944eb84d3005627bc2758d53090627bc2f7890f08cd152e261850f0a1a26b46a08a2e88cf152c37d87a688cb27ac10a89ef0d2a1a8c31084651466290451c85f508ce126c7538a3488cf130448344658d46085434a862113d627bc275802b079e1d84384846708ca17dc2fa8a190eda267411b8c868edb130c4da8d410fc51a3626189b51a82291a233c9ef08ce143c28686c488cf27bc535802b09d60f3c3ab876314b2119c35c86a30d2a188423285f10bf6287c3b6868d09be1dcc1eb877713761f8e20587af82aa091c6994777890a32123b9c919187627bc3628a4d0f4215342a587a90e4e332c1f88041128608f415782128edb29ac26184c10ed7298c24d848512011b1626189bb1a822932232c46514b23a9c2608a630936241a346c4c309823aba233c4c30982134c2c881fd1d5e298a232c02b09d61a7434a84c1079e1d743da8465120e12b425785b51216216c2c885990b2e1a141c689fb1409119627584c30982036c22f84458b2216e210ac09913de25a42328467042a28ec21d802b09d601fc26083cf0eae23a428089ef09d6344c52e86c5081e1a34069844514121e842d285090b961d962b984e28d1b1de46898a5d0d2a1a8c35b844b0d1a16745248a09008e012c60d8e63127a26dc20282ef0c511b1622186b70d1a2924231804714ca101449e468d898635044db83f1008a24f232dcd1313c511a601580a10dba387210ac4671a26085424d89e2842b344c4f180990876119c0ed81e30982085423481cb1442067442c44698982130c480850100fe19ec4c785cb0052137c2d289ff1446034c3c0800d00820f6c6658a2e842b) (ReplayFast.packedGroup 6 0x121440748119022121c45c49c180722702398ce870e620eca497c599019224ba500c357012237224ffc357050527e604482ba93e70e1c16d49c79bca0eca4e0c1bd01fa26fe00c80b082ef05dc44d49bb89b2135c2c349b99eda13224dbc217129d26d619985c6936732f465d4825904a13224d8c2b50b0d26be06e82d8935b00bc4d5c599196926a60888d66934f166406482ca934317b42e3499f82aa35924cac0f5001602820cfc0c9033d083e177820f12ed264e15a827e931705f407348c989d63862108c59d0421122601488c8827f122409f462f895a18ba4c4c4f91d6125f60168ed892f722ec5f549799d6e346a419c513106505de242817692e700b4100496d89d6317a4b2c50f1bb5257601583ce92b73c9478f4959816a303a4a8c3a91939099e1498266843b049410e476b80461daa4a4c23d1291253e08e8e74914b00c445244538bc2114a1a6c3770699251e25c8e6e92870a847354941898230aa49ec399073e06041b4426780fa1524133493989ea0f3a49bcdc904f924d63d58104926717a472149238a261454356491b83e63a5a48bc5d305d5245604480850d15244e09b881a9223060c252490f83ba07540e349018ab21062419c55109f6138a417c05703dd087610e83068feb3a2c3f8c2451d211e3608181c68f07032438a477b819e08d4493473b9a2208b408d8d568e3f16a416d46c58a463292346c4851cf9196e25a878d0ef51316044828289631a4c34d8680893b1abc310446b8d661fd222fc1f30781067e2cc82c882ef1e0c235408b8cb6022c6898177033e257452d84290a4e03345328f61083629420cfc08b1a26067c22f842914b9117e34684631ee1067e34681770116149c22f84630956130c0ed81e3093a215c0e380e9019a067c24d841b12b11276257819e88bf12ac0bb808b1a26196c0ed81e30a4e256c06680e9038e0fec07481e903b6059449c81350fe1067e26184c108c624020bbc42d0117196c097852713ae13ac0bb80cd12d212c4753819f08be25744ce8a6714b6281c018859d0e3e150c2a3808b14a1117e0cf852702ee25a475380cd13ae13ac346845f129e256c4a2859d01a6118c018891a88bf067c293817712d23a9c32d868d0962275c27589a707ae04bc205842108be00c41e687570ec21d6438486bd0f5e12744198241142a284c4fc8a1d0a8e3c5a24ec2310401117e4c2899913422654231859d01a6151c26244498ef2112a1edc4631d95067e293817712d2196c06689d7134e306c1778449033e13ac097894512a200c412085fb1c31067e346865b13ae149c0bb80cd096225a44d38c1b05de3a9c22484eb025e130c21083db1312285450e8a130062118c2a383cf0eae1ae43b183dd000e104c24d849d1436067c0df885687b71a34293865b13ae05dc4b48ea7134e306c17784490d461a5431484c30bf6117c1ed899888bf17ec275812f0062090470c444989d6267450c80310e7505de0bb890f13ae13ac32d84491a9a281a224c90f13ae196c2758f491eba296a0f6c32702cd05de32d80e903d2076c41781671a26269c4eb802f0d1a13ac1e787610dda243c22f86c50eba1e2c3ab87790d7204bc26189e308c6032c67683dd0892112c42b85ed0092167425781ed122205da419c12f098633cc3c3c4851111117e0c880ef0186032c064845f0f0e2812417c90f0d1a130c489845f106620ba22fc4c30982168c22f4913921e275c27586ce921f344c32d89e7121e1b140308d78921f04b44d386c500a2275c34684eb005e0f3c3ac86bd01d2130c0ed81e3098212ac2458ecf0462243c48084af10ae071c0558078921f1a34419c46313c51b1632d868d07ae1b123c3c5a511e117162d285c48e2b00b462b82008cb7196c1fb89d68d5700c449a465b8cb61aac38a896901961c544b4802f09d60f3c3b086ed0c2e130c50780f28d571aac4e8824113011aae34684eb1b8a1aac012840512411aae275812f079e1d843ac86d30d7a14c42f68d17080a04b479d892089ab3aec46841fd893631f40fe417781de05dc3638793098d131626a844a83db1a540ed8051048e0bbc4bb833b09be0b5c1e182ef0d5607b4262473b8482370a362c52708151a3626189db1a82269a2a5c42d081514ae1c686848a17036408244d1848613b478980091e6d13161a882be85c7032c63d420f802e0b62097c50d0a1e04bc346820f05c508567608200825f1434287812f0d8a120c49b412f8a1a143c0978d13042904be261812f0647121c473412f864604bc262850f0a1a24cc26585270046090c10087070dd61b4403480090a1603342168916825f04bc286850f09a214241f589af121e091c028897705be280426280d305921cbc375850b122a25a2285c02d01e50c8e2a5820f899613142958dc4825f143c286893d0a4e1314120812f0d1a17ec35186950c5207a40ed8f7310663b34446412f8a1e143449e812f1266083c07481331a42206a10ac4c313663504522420f928225a2097c20f0a1a250410a850f127a0ffc2a58f490a1a0fcc52283230196244c241850b099613441e78d2d0eae1d8409787790dda113422580f508da05dc37b8786864700bc1ff854a841f250410a820f005a1312107c20f09890b8e1fb854a841f250410a850f0a1a24f426585090986090410087070da2083c6a083f31246)) (q (ReplayFast.packedGroup 6 0x167c3564fb78c7e0da27dacde5076d3ece2ed85d909c515ee2ba857a9f630cbc6cd4faf80ce380e70180be9f5714cc7d54fad8c7a18e434c848f093a170452983df19493eae29c8ca49f531abc3404fa78a5e31127d2c31d076d3e8e2df849c9f43177423f481190222fd65fa824104762bf27cfc51f0d593e7666f81c69f3703ec07c83b11a7e07bc0bf8dce9f33006c69f8051058131b60358c6c9f2f0cac60a4f959c0602f27c9c11d02c5315662a80ec9e6b140479a85809f23168c22b4f8f91be22641b688da9f1b13842e640b98172362c1d94f8b89ae13742c04811973a2044587498d912a263444f4f89872a15fc3444f878aa6160250ec129126631645098a1c9e2b02bc0e640f7823a0d0a078c08b13dd001607b800501e13a066c388de9ccb13ec26e8553199215026e0c199033a2baa6c1c2b516b52dce569828b16e526c62ad89b0967b13e459e4c238aca3c5248bc317122d264e2ad89929843009449c44bb8c7a12ea51dc5e91475284e2918a1288a7048c22949478c8a251a606c38d1cc91dfe065877e8d7f043c35f4a1b80a6286a5fccd8309912fd65aa8233163d28a67408b1a902308dc5a3480f902228a44074b5d8a36138a557cb9f17222b1458784f1155e370463a4aaf879a26940158aae96132e745878bf9168d2a9e78985f90bf62fb2353caa70d4d2afe6108b0918460a2c56a4ab1846e2d5a458c80d090e22c2553cc0d154e2ac41468abe954f0a645534b2997ea2d746e38b289cef05240f74bf9846e1aaa5aecbf916ba08dc5944da196362f7c11b8b5096c3215425788fa8de7050437983b296b701447c147c789ea00bc3e34b3f95a608dc55d4a8d975a2a0e588823716911e765418a8d048608d45b046fd8a3a08a22a6c54d0dfa1e7259dcda1076d2c9e3ff848b111926c628e89b0961330841468c22960b2a2c5f54b0390c61fdc73b886a954f0a4c14d8b0895172a7c1218b20891303242444a8395162a0c11b8aa695ff2ab4570819916391f1e3e383cc9547012c6af4a8d967608f45814a8989ea2cfa543c23f150d2a161468b6294ff13dc5f74a7b95fe2a245428a7b047629fa544ca89048208cc5464a8995122a8a57fcaff048a08e411f8b0495ff2d6c57f823d164d2d6e121823516b52cf627884eb16793e1627684f309f2300a7c1c51d045526ae01889aa951308dc5444f818a1e3dfe11b8de89efb009465a4c7198e213dc27c8bc09ef716642dd4f77851a2b926bbcb6f051a2f8254ecd77153a3ddc53e4d779ef635dc57e4f7b848608d45aa4f79953a090453e4f77848608dc5434f758b2e16ea547ca9f14fa0a345474f7395322d4411a8b1a9ee32a6458d824317bd3db615a8e1c9ecb30b40b54f61805e32d27adc047008a2d3274bc5af1d2d3d3627982009e2b13c4660469f804a1f5c6e0869e96f72a645e38be316362e6457980471e292b6e5bd8ada9e4b2c7c5b9828d17d53c865b4828d1625302e58a828d16d52dee6058b7505122c82596c28f181a2dd256dcb67175e0a34588482b91fa122c41546a795b62dec1458b2c88b31aa435380df81be116278fcbb913122c6a78ecad30bee2b5a78bc0c904c13c4e5cc8bdf0bee2f8a691cd230991374e3a98c2499d734dc6758d06904b09ac1c582a68e83377c3a08dd28d771af435d468d890a20943464f0380ee095a772c1dd03ca025c6164e7d8d521a9c2ad82851cfa02340f74ee380ee093a76ccd2909c53b360ea83c29d83096417a82529d770d9c4fd4eb187223ac22bdc57b09c539d612c825100d608ba6abc6a90d4e39d46ab822e9d6315fc0b749b98ba212144dc4eaf836e07da74bc0e508b93a4678e80689d0f32840ea83069cfb02447374e7580b2376a737c55b05091f9e10e87e69cd733a428d840a9bb71aa434d86a70d26376a733c90108753966043808503dd390e01d80b094971aa435382b5056e292a637c6a90d4e37245338c6e9c6f003c00880b69c6703841a982d49c3b156c1404e19812207ba6fcc4911c81376e688822e995312446544dcd85b60c2207fc01901fd37262ad827e9b87005405a8dc89ad312446724d5389be13842c34d21907a0dbc44a4d1b860a0c0c092822a99d706241404ccb83a60f0a65ec3ed0901327634d86931ccd31f62a8858098f7156c3ad4c798a261502636c21900bd31ae2d784e298d30c9471982170f212916522880c98af049c23f4c338b461722615c183038d303e03b825894db02dc0f74a6b896e129a534c38d0d05294e23f8a5308f1299e046828094cb043c6b44a63840a094252fc897063a201a25dc4bb1b2929761a8827e94b704a41844a5993f2372252bc21704a1294e091845c8f1b00640bf878c94a3043c6b34917821e245a527c4a70942061c22d4a4d842e0cf239ace8709161cd2525ca0103dd29263d5812a948f1aa435386a106120d740f745ff8ba60c5c2ff4a45891622d2521c64f0f4928ee0948306946b1c240ff4a2f8d361a4c515c38d0d0d28a62458810944f03845064a078c3e281a512ca0f094d288623585c6943f021c6344a1d987a0c2250dc04f0901286625b8680942b06341b44a1380ba08aa508c617068527e605989f89403077c50082ba941f06340c1839c941b0d4c16d4a098ba6043c6854a078c2e141a502c051009e0c22501c48b099122e60078f4c901f) (ReplayFast.packedGroup 6 0x188a857c03d1d91270e01089c29f3f146c7cf45718ae223aa82fc11120bd42860168c6f8b3216aa1e5c02b079530ee11c8c3a98db02d463647f580c21fd2525ca4b18dd42260c290a08ef71dec4bf4a6b8c7a29aa52ac02914a93e8e27a895c951313e454445d98bb23e8a6ffc089211128261d38a08954f0c2c5534c6f8ab631ba3f3c5e30fcd355e28e8d568e630c3c3984723950e2bf4587823914f905ee0bd8722957b2af41448aac9967309465982b092df37fc15742118b3a25bc10850ad86660efa6fdc1f31bf542ae11a8a948f0b047c3c246e58dca02f2854cfb7072d429e18d852f1b0d429618c8fae8277019c09d505d86c2074c82e8362a1470cd42e350a1859a0da284fc5190496345284ec36506c21d6e2af875aa13715bc41146038c06183c35650998a1e13b411b8530a12f13e42758b1e8e1f00bc3875095846e25f2849c6a10d261882848c5db0a49370601780cb0e1f1c3c1e74aa38a222a8a69dcdc11a75423e1bb88e4a11b23b41be884ea11704cc09b8a98a1130a74728508788620712842c53f04ad2d1e29f8258950f2d1c54347398e721c026afc69b0d09310e2ef8306936700944d9493b8d321a12221cc4312750f661ec84431abd420e5b28b0f051a2e7a840c31f11d541fe5b28b0f05162b126f2cde5076906861bb81a0a0031ac4800507d845a0b0283dcb0f13122e42395c59d0e5541e60f881c503ba059a3c4c7890795402e19b900aa0ef0aac1548383050941d63598d4aa0e7019c6df5071846a2a42511ca23163535de6bb8b1a94472dbc1458ace884b00c427c842514452d4658d823316a10c0e2ef830299b7189c475472b81a60d1c165872b19b5412e7b183c89b5b36b42644eefa0963bba089cdd902250efe35983bea0df1434481506d82f21d5a7b3c4ad1ecd26ce4d98068a0d71a643478624a0d31a643414c11870a3042833c52f1b01419617b822ca0c702640d150618d420af282fc4871acd34160f983931a09417634783c2a0b718c46bd4b6396c62b0c1458b0c99971ac41c38ccb1a0d416635b86c900d1415e08f847aa0ab0a6c05e465f86ee197a829c1dd03aa0722608cc111a9541467a98c3d01c2041a1e2c3290bbe0c140ea83c49c130cbc704504f8972071a826c1f11ce5412e1be8ede9ddf3bbc76f4c2b83e230aa24fc6ad093e169a370c6730cce1ab22d3c5a708b90d6e507835b0dc14126791843aa08f0e246aa4f43838a06047a1504598c6071a6bdc4b31af5410e52d83389307024c20c43df87be260c80f50418aa2154c35641418916043c18b814094db39645365019a0320f0a802c501200940fe2be857709c540f667784e30aae1a2a81dc68f0b6140e63578628a06f39441dd86aca06b296c819c0e518b140c625b8106a05f0064081502d8246407a815c6290d5e172a7c2c5a308b92cf635086930c512cce7c28b3d1666139c59850298b7e17042715027871e33da7f5c6b31fd540960f88f9b02cd147e28f85dd07c5408e1c88ddca043036c48cc0351231407e2ee847ca027155c809501d853e39a280dc4f51a9940660eb82c0a02f16641655015805e032409b8f5ea027153c13f808d058135760178d5ca02330f46334493823e1774249847ca01f155c15084c4862b0c544674d27823a312a67acd2700092cb61b58b2d19e91f463e88b21052a2b5252dc5e914b5240e48187d6923b24744cd4fdd8c8e0da26bfc50f1afd3c3609c8f3a8f0301143c04cff9fba35023c0c2391e19112e1168cff00aa1a2a006c04708c600343c0844aa01b14142e547d98fb21c1a805c4950e193ec62ef8fb09b17362c05d500986623aa20d1c17506ee068a1e0c6b30781401e26c84e10b9540162d185caa0070a54787500187220f0a6f8c4c31be10b762d482dc9fff04a42f48c670612085c1a14ef38b2e032c7794d618f56040c08281471ac1295627b8a549ffb30341b286430b953b6601a8ed89ff70e9c08786f69ff307640f381649fef0d0c1834ff5882a293a0b7c63f02dd3fce1c88e529fe33e2c6a14fe984fa09fc00c8fe89fdf135c26f85ca9fdb16242634e1984fa023470c4dbf840e0ac46df80be968f08cc11a8a92950f2a1c5a34feb8652177c3144deb9bd613227f4c4dd09c20b6c68d4fe79d2e231a7f2c5350a76138a524ca4903dd3f8e0e082aa9fc313c427584f518112a262758a889fbf137426c85409fbb31643164fdb9266284c51d4fd98bbe0c127ebcdfd03891c3603b816884271c341094ed58f5600d449a81030352318a6e0cdc11556066c5634de788c63b5210ac4f7042a3dd23b5c4ed04861dac6f3893a9fab30340c08cfb039200e47964fd38bba11e27e8c3b10b0a1ab27e7c5a319c93f1e01a81048317062c7e34fcd823e3f2e0f881649f9316842d18910831b0634324836487830cd40fa83c09f8f061c00d4db5831a36d27e2c6410c8a138a07fc01101fd3e2628a85e109c5277614389dc9db3036c00d43d387a63b620bcc6b91da90206620808104d205e435b4f41897a3e22729c6b1077d104e2a384129877143c02287571e8230ec729478589263e82236c4c90f0a11b27e1c3af0bbe1ab2554caa9045d3f062f2847e9ca30d647284fbd9f7a0af2761c5a905ad16ae27b8ec28b4f16ac2d386ac9f7f178435685ab09013ef605982829f7714641164fb98b42)))) (q (q (q (ReplayFast.packedGroup 6 0x14e429f90290d3e160c8684cc984ea06246ea868a99270d4461e4c7580b201540f447d381ca16bc47842c9805a24e43ab87290192166463187d3059130de2748c3698c713e46a64c51925206940f44c4788fe3e846f04c3f88fa33940918102987702440f44aa983e606041c281c494db2c8c5f682431541292615a8e6e948317742478628947b0fc4202847e947330c43e08e350b1928ce43988eb062221da045c08b1ad520be045882e93fb022c70649f781163e7a4f7c08b1ced180e045860293d7022c76149e7811629b24edc08b2089275e0459040893f022c24f45a78116169a4e8c08b20991b8604586e09397022c81b49c5811640924d1c08b149126760458d608c0f022c3034999811627f24c7c08b1c310b7604582dc930b022c7e8498181163b5206fc08b01bd25e60458fbe8e3f022c38f497181163e6a4b4c08b1cb1258e0458fb892ab022c55449458116399249ac08b1f8524a604589349247022c631473b81161cea490c08b124516a604585a8921b022c73949038116324a3ffc08b1c1d1fc60458dee8fdb022c6b747eb81161fb23f4c08b0fd51f8e04587e88f57022c6884773811625e2356c08b19911a7e0458ccc899f022c62844c38116311a260c08b0f5507be04586ac83d3022c0f741e38fe23de20edc1f1121e059a0b1c7ff090e2222097cfb30c4903c604586610cda15cc68884e281db00ac65a40cd80a2092c6cb408b811601840f18d78811724a404580ed047e371c066802303c627ac26090df148213dc10087070db610c4217841d12aa28f45198299133201fc3b980a0819b022c076823f025e437c0668dc7147103360f189eb0862022c07890df01d2100c61d80cd12a903c60f189eb0852022c076823f1b8e04bc076808b061628e44b889db026603c2097c483011604e418581e903b605ac40d40ed81160c2c0f481db124203b40b590f1133903b6490808b025e03b409983f70bda263c48689ef0c26268c61f8f6081db04bc2f6892112c603b44f7861307fa268c4c78c3f1ef904be879808b061607a426181db01da058c24b40ed9242022c122812f0a4e078c4f580e9019a251421b898f120630ec2fb89a281172604045892901da100c34f40ed9252008c04589d101da133c4f78969025e090c0ac89851a2d133e30f83fd099e25c2076d0ed0116274449490ef03c627ac076842912a903b60f189eb0fc6008c2618c7505321c1c37586db138a0644050800b01da04b403384970bda187c4f7812f1bd127160f189eb0852078c4f584c11e9e266663a87030f7213cc7658d93138a151c7ac8a32930b17b46f4490d931e13ac7ae89991a263d244d1901b13091a7e34f89ee8117279c49489d1011623ac26186a3890a239a34ac4db0a81022e2f6808b0c2a1a541fc802313951a564d18c3f1efa437c4c7408b8bda07a434a81db0d4627bc310812f011624344eb90e101d204d40b2881a93af008c6f449cb898613044fb89d70b32165c4e54c83890a23aa495c023125503c64f780f119062492879c40313dd43c609c881aa1df078c21789eaa1db078c21889eaa1d7137c2e449d793ae32d44fb50e9838238ba873c2991311320e64190e4a1af140486b50e58046011411a80689913092464450e380320a0a870c1e313d627bc4b480cd01e2251421b81bf131e04040968155124224347514e3b801e38ea86fc1e3085227aa86ec62b0459436e06480f283fb1d8c3bc81fc9d970a344c8476788c632143b38eca84230d1c1084d5d8332357267ac02f19e93d460178f5101e932162318c84a1af155c33d829f0b0116ae01485aa9b8b13dc6e250d5913a12b444f50d389ee3dea61fc5970b32434c4cc44d38b76134c61f50d39e9226124e5d0d513953dfe29b84e29d4f215c242885a921b0814486823d124130ee4f780f118761f5a483c43d194e162a0f1c1e309821a7647484af109d078e75384ab03c6076c48381c701321a747bf88df072623b27bfc36b1b513a9e26089e3895a23a24efc02d1efd276e0f481db0c26345c204816292b701b400d49078d3a06f486990d70d3a06f44ef890712b63a9c20183ef13ce278c23189da93bf12ac55f8f5907f210ea483c69d0726435c75381bd06d613042b28907129b368c47d490793c626044a6849b0516241c4ef50d38956434a86bc4c111d212b486b88eca1b3121448550d78d3a0e5444c469d8d3a435c25688eca1af1304474469d8956076c0f181cb0d3a1a542198686a1ab32fc4f150d383b6078c0e3894d01d20332868c32f0bbe3ec431485191b3208ac0b48c151005433e22e85a30c721a12866c5730af23eca73bc011002a024403c815b1ced38360198e0ca19713d43298f6307a142ce859812308f543262fa83c90fcb1d743ac87b50d7a1f9236bc74f0f8236dc2c586d70b1903de07b8308943318f450c46d58daa3bb2863c07706793c2652d833c8edf26443b78f088daf15ac2b783a90ea21d243cd86e31962132426380bf017a0abc1588651003e08f403e850f0f4a17c436b50c5985a0592861c4fd0b9543064a98621217f13ec2c0482f80b620ba85ec5390a66138a85dc09f1b5142e66fe81c68ac302542b08280a16f07c447a81c49ad70da40f782b31ad542d627e85a30c2a1722859c4791266178416c400180020024079444d81961132858c6a10d26) (ReplayFast.packedGroup 6 0x2ee458d8b51131142865e08b811626428457651c3985e0c128e0c2a9050a46fe1548351055538367cf90291c1946f61c582849f4b3e941b351bb81c207a2413c0cf046625fa0c4c319061a209a08ac019031204528dcc9c710ed46de08f8e410d4a25e27d2c2731f4a0d92847d08f11b146d6093847ca36702441424e7d95362d4c11a8b1c97e739f41544a5f94be23aa592cbf313122c922f2c5e503dd42a644f90a9112d2a1e5438b0ea1572c448558b48a3633ecc8a7866103dd46be1aa82d6a35b31d411551ab95c208dc571417791d605dc40351a996223c3c5d14b5196a22e628d3cb1b1e1e2ee28d2c2071125202618c830d1011468e4b18e0a86370c6c47550a986fa20f24c3c63d03dd24b634d8686923f42a41cf4863819e218c11c8233123d218e067892d046a261a3fbc8650fee0c3c4314e939d3a22043244c83840a08a43d5c0cf0f55229e641889a8de7229c3794b0b859e0ce255ac1cb039a00d46fe418b8316128a147cab5051e2c2a560c29505122b02426ce9310750dce1b9884c90970db41bc884aa3430d9c0c28de906c52de65bc8ad905162caa7b3c3af185e006c0f480e1061123ee47c881b11fe3d9c47d519f85b224f27dcc7ed1f713a2e0f18e8a92f325e47e084e2863f23ac18f831b1031115622a8106a0972a24825519d97222e545cd8b7d172e1094587519b95ae4666591828b16ed2cfe59f8aaca32f0eb40f4416d82da2a5a5b4cac916260a2c5b4519589e60324768405b80b6047c1f14b4396862bf26acc4d71ab145768ae8f648107020c20951938abe09fa596c55f03dd28ce5c78b0f052e2e7a4f8c94b13e20a644bf4315946623ac18d83148d4f2cb43534f219e422efa8c8cb11175a090c54a518f8a2a17aa8c6cbe1052e2c6a4efc50f13bd462e5888dc7174538f64de828912fd2af671e8abd052a0a3c5834995932a2b82736c2871dea39b28c4cb8f158a0a545874ac78fa22c445638299175d04ae2ee812aa30f2c6c6e38bb8a30b371c5c851839f8208ba736c9bd1cda252a8c0cb6915920a4c5df517f89d6139c5df517d805e2b8253fc4f314fd45ee10a90d3170545e688c8304a2ef44646d5517583ca075c689840902cd45260198cc5229145ce0f28c4d058127fe04889fea2e3005474a8e3aa2931d548a4516f86a20b5c27084c4a2db122c475516ba2320c228b4d15b049d459e0488282a2cb191c32190bca2c73eac7d4516189f6452a8afc921193d457601c8168a083146463a9040968313d427c8c231681448e1b486432245456e28c8954a2b30ad412751578d421a4c31251558c86191c7f25033a066319a8a9c4b10d3d45463218368942b1a6450a514f9f6618828a6c67b0a02452e4eb8580a283157c8a04a158ac64462324c649142945260198a1f13f9451e3598a40a28b15e42b99118a20300548805143905e0f8a8a0c35904fd40468088c58a27f006405b488d92c6172426b85ea8f0f1e1c446513d98ea089a89dc2f303dd44e63d58954a23719ac88d51379e22075c53384dd12a944d688c81eea2670ec415e868b00aa44aa898c055045937c600a8df0a25f022472a449189223f32896c6af126944ae3d5822ca167322c85950378aa6190c2714df1801e40da2f2cdf10bca138a894c4e10505449e40d848711f144961ac8398a247191c2715121820207d4494511f99f210ea65cc3b113ee32e288ec6af1431446e33b81ee9217242c259885aa233179c2f184e2a22f0ec413a8357185a07a288acfc52227062c25351118d5e18144c290288abb15740f7510f92c61722886c50709c5442e40d873511a14426302861103dd276e0f889da9f370acc13a8f9aa20f15e487f5105a0260af2881c55709c5385e70b8ecea203006409550ff8762155c15a904ca1fb039c69f50fb86ae0e5a87cc35721ef02442a750f58cd219d40f750f38c1618740f750f1811a02da877c1f1038920c641880f4a1db051c0a981e8a1c31494652509d8112427413e50df8d1e0d92832c52120c9434624a8626a09b3e7c2c050458d5e1a0a820c22d1bfa30bc0f45037802e3e62812c1df03ae07220dcc6990d1e188a0d6c1b9035a07a27e8cfd106f60de442e4fd191fe0dfc42a4fc3849234d27dfc0891c5202243f181b100b2240a7dcc12b03d13e9616984e29f3f3ecc34f4f9b985a27423f2c5f50fca30827bcc96309c53d660ad814912d13d3e0ad814903d13d2673489ef811a27ba780cd531065052e0a5815d03d13b5607f8e289d9737f40f44adf81b2006a55cc6530cb22ec255bcadf1572139c55b4adf89da13cc56f4ec38d5e39de652868098e730b4639427b859a09ec00d4c1d964630745f74d6b9126225c18888ea932b2c5c58e8b191ad62ab2224c4490e0d1b9e0c584a48db73f142504449804e1bac36d899485c7032c171846308921b9a739c18f03d1399678081fa9817302c5e64e59963a2dc41468be69c6b13dc4b94e1990862e7a6f7c287157e37bc67c4e0f824e11ea706c6a50d2e1892049c093011e248a6f7ce9d1ead37a62d482d89bab164416c4dbd8aba10624cbc02d132d364e7e284a69adf18f40c74d6b8196066401381fd0dce03d265fcc3d1b1e32fa6b0c1891a9b061400d4d1786da348a689c1d71b7934461d7811d03d1325e5018c971f49333619785df092a1abc81c86250a66)) (q (ReplayFast.packedGroup 6 0x424c6f4441d91a236fc46143dd84c217b48eb43db80c215941e5ccc7017d098619f91f4806f001c1f8840507f6101c7f58933006e15c475c419387560ee41c18e7280932c5458c83db161900de20283f11266001c2038feb07f624bc01b8501083e10bc2e386b10cf60f0c0e98a6b219e398c2b88bd5170a2ee458d8bdd084a2f3a01bc40507e224cc00384071fd60b7c1fd8571234e47341308287146e1cba003cd65006e0fc420283fb080e001c0248189155d01264998049050e473c8ec8eb902c609044898ae0809324cc02481930fee28a443041939d06244c8e34049973238644584041957e0d445634007806e001c19c85df080a0fc449983fb23c6101c4978eb900921074020828705523d5c0c991f70891064e15585ed23de12748eb91bf110224441cd40418672177c02088b112c237ba024c3fb080a0fc401b83391d7224cc21d830b09561f6c89340418bda3ae424e91d7116248347a58ac6800f0fc420283fb080e01841a1831f139a2e445628b93173e0f74670802b000e0104024876100f21b7401a8ae91c3202840c98464806f359401b83cb0bda0fc420283fb080e478c5ce8e170c4e058c5208fd30d5e401270bc40707f610141f883cb0bda00dc8f18b9d067224cc0b14b9d97be2ee45e390971c2e0f3201bc3cb080a101c01b8ce7167a209c408805124061abc90483fb080a0fc420f842f080e0f2c01b8b3d0c4e20446998ce7104e014490186af0a9a0a1c348850112663adc802895304461b6c2d291cf060a4764487824123622c6a2a6c50123e500de6b28405080e00dc6d08339080a0fc4499830b0aca488a01bc3fb23c610141f8833912660ebc18583cb0bda10bc20f8565080e01441778037050e15f42bf91d91b1a184475b85cb200a0ab42c885a1173a15349118bd5179e2ee45ee84251709488e59d9126806f0ce417783af080a101c01b85010c223cf42c085d901e100de19c840507e224cc16f830b080e018401b8d5d9c06449a1e5c42f083e10141fd840706860c7c5cc8b9517222b141e5807f0ec21b746ae8d3310222c9a6aecb9111462b145cd8ae903320284143907f1aba153a910cb1113122e8a767c6af0c451ec62758ecf00561ec290fc67b1ca5487684088069e4715fc15482ab07163c8a75bceb71b32137c0788952a4371a547055219a05212fa4c3c6b1130d483655f920ca42f354c4b1455d91922c7a2acc5590ab948561c78dfa993f327c35886611241484e228901e85a30b4418452119b7a240449a520f883218f42e5520d855222c2233c46711bd478e8f1802f00562aaa516d09909da28b2905c23716b11fe68698b7c863f0c7c3fc8877063a23aa904cd150672137c4a98626a40f19948f752058cc647ba901c93522554806135839a98df31bc5a251ff8d66246a743c6b30bbe3a1a8fed1bf05b547ee3b38b18a3f3157c2ad9108a3ef46fc7a951f5954e23aa8f9d0070b013cf61d785df13ad36366388f3c92f336344bc51f1957e22c28f6c6af0d0944d61d791348fef1fdc49988b0a3bf294c2b84b9da0ca360c0f7480983d20acc62147f790121fda451c03123bd20b62f38d9887bb2e7c5628b9917222e745c9802b09e20f3428687570d720f74593852f1c06121c41648099012228c189880a9e7b428478783cf16463cf458651d7a3da428478791d701d9277e5f58af91642277c5ab51ef8d321a3c3104ab195622c828f6d1c7239200bc8e38c1d239232d43e385990ade2e2a75cce83234d1a5626f869483133ae40c488f30626206a8f5c883110a0dc444751b182c6449c18c87f317ca090458e45ab8d5e46c2076c5ab155a2c8c0768b128b573c3c56485ab178147a673690f515792d4e5a98be5046e2c728f3c4db0b0147768ee8bbc9e2730047878b36954f2a9c7898b9d0bea2e828f2ccef0581478e564802715d947865698b1f052a2eb28efc02b155911268ec91df1e1e13b45648aed1776066422451df955a2b845898b1d03323d422a6cb07162a2c4c58b850d212e15328eecb4b046e2c4a8edc719161947665de8f0f163d34665918aad0f462c32497c0131a31098663882608e5f2c6c56782951751098658d8be3170a2bcc5dc802d125d00de58d8be3170a2bcc27b802d0192067c130872f1b421d7c02883cd00f200dc5dc51d79646166458651d58ef2257a85dcb4b21762c4a8e9c9331162368443050bb93be2bb2743c3291d0d400e41e889f06ee22526aecb9b161e2b145c88b9d15d213b4801835116fa03246ae4fbf83aa0712788cf111f7d24c60118930999b0ebc66640f18af203c2750c4871d4137361bc90ba9a4304746e6497183e225c2425c84b1a4145be14e916ea26f0acc89b4719805e1c627d6cfab1f59387e0158e1e904f209c4e751af8b5a46ba664c0b3199131b608d8c6ca1f30a7c87c51d180ea01bc00d47ab840a1eaa1efc3df1f41272e1d589ca9ffb06047fe4fd5871a3f5248ec293123928762f48a1c9f3b07c47ce49458aa225128e7cb911e1e2c3a224cf5116262b2422482029ea33c3c7a880c916190a2e5708ae505162aaa8e6ca23234d21ae245886a98d7319c1118c6aa0072e3c5878ac520062e42662c011198946368c68ba8a39702dc0f451c996262efc14c8ac8a38f2b8457c829915553e960c28fa49ebf00bc7af51c596ae2f346428bda96a3) (ReplayFast.packedGroup 6 0x365c7dd81170a32349c0b581d719b205a434a8c7711c21a2c3508dab150e2afc51d4a878d3631fc75d48e18e4614642a084fd11a6045c63b8fbb1a4e05ac0eb81691e22238451dc3ef1266229a470ce19183a17e418d88fc91a73a2c08b81f502d6046c6488fbb0e451a8e35188ea919f2e648458af2903b378c271444b8a32112a3c4c1b318e91d3600a818f18e912363c4848c8dcb04e409b8a788b7b2a7c53e829914e516de5748b911742406c5be454389fa1502189c88718950bb6033906685d716f426685b6841b162c653843e822f206c43c811721022e648b6811790f2045c0fccb99153208fc58d41e38b4a33ba08bce8b022e07e40f18b09100d07e62998117041a078e0f18863022e07e20f1c1e30d66045c31285dd1161078e0f18117032a14cc106c20d1161078e08b886303c607e60fc88b083c7218c29c85330bbe455c34f811711623f6c51d8c6718b231ac61e8e9704ee39fc4a3839e822f045c0f1811705d6206c18988d085d7206c17682eb075607e419143b58a72302218ccc751b2d0bb617586b3022e41ac8ab8625126a177440d8313090e234a175c11703c6045c43182eb10360c6418988cf090e07e447042eb8a4e045c835915705d620641868815225a208c5a883b485d70c6446f411790363a2c243811710c614cc47381f9041b312c54341f98a7228ec7ed8c67206631646358f530b06459426741178c4e149c29c81170d6618940fc8fb3041a34143f7809f0dc90836411909b1b723fb43f784ad128e207a0fcc6b305d5045e58781f90c4e14cc29c915720d617b4663864d0d5e44b431285cf0bba0bb440c8815103a38341db811704190bb635782eb8c4a1774191420d8a861d3439982ed05d608d41068aa50b7a166464d4cc78c4e149c66d8819198e208a66dc0671525312e3168c4b1f41331e1db8b518e9e1f045a84cbf81861c3a604c60d0c021a7c4b190c2973b3164316847908f614846254b518ade163a5a1d21d10c12c26189889294a328e416d445f8d66117a50ac36306ca09d46a649dfa11a237a1eec5df19de0f724cbc4e123cd24be777908f1dbd23de08788f6922712c48704887891e24ca3fbc48f1f411d8e3ed88aa8dbb13dc604448189f614cc82643dd8dba1a7a1e4c66d0cc244d21a9c1dd1f7d06be0dd81af03d1064e8508d8d1e1e45f2003c407000d020e5a18b5680a7177c7b34007880a2854003803300f212041a986b3123638ec50a8007006601e41a984810d66221c1d58053009e3e8414380830c4e2cf47f98963201a2942041c3fb000e00cc03c8353142a1204359891b084210cc21888871d0e013c026892f198a17b41ee8c19050e4764041829d0fee277c489899681070a1c15380830932064a041d1d91666277c85d83c91e1e1d5c58b8b070ec6020a1eec007006601e41a98481110e3a1c03090931be20f721a9c3fb09020d4c0038033142a221c03c8053009e3e841438a51902229421a9ca15000e00cc03c80af1c76001c21084330862285405783fb0902221c0fb8007006601e4029804f1f4201344978cc50132082c0f483390bbe0c2465f835296072c5457e91fb16190d4e1a982a706ba3d4c0c791ef09410d4e1a98a270bb20e6a557c1b7035607a250ac481155e101450a4aaf998a001c72a83ab0d6607cc8a483c2942b001c019807900a612040278fa1110e28547578aaf102210b42198163231a2d42557c3390616001c6628e55142a12040198eaf036201e44438053009e3e842f6843323a646348938163076e2a343a886e320aa277a50ac007006601e4026888700a612040278fa1198a39544868937142a1be48a48811085a10cc56d8a5182c62d4250ac007006601e4027804d198a39544868339000e00cc03c804d110e331449b8481009e014c49783af0bbe0c248a482db1ea6137c27084db2126413456d91d2910f001c019888689030fec24049cd8d422852240c007006601e45288481067e2abc1438051080a2732557c3ab198a001c8a48cf71ca9294618f8481067e2e44003803300f201445844a1b9fce125a502c2db1aa61c7a060c19b018112062408007006601e40298287080a24cc2b891a689032814003803300f21204028831f16122e42502c3430903001c1d78033198a24bc03c91491caa30bc0268d4b03e633544868691140a30f416d8a1b09c2136c2b884970b0246348d343f3824e11f41f98480947303748dd4a378ae235da514cc5907e6231a4e6c811164e2d424cbcb1315da2ed44cb8bba92273c3c5708b1d03363d423e1c3af0f86273a3fbca8324411be635286970c51188e35286970c451bc628089d70cc2160236ec2232121119615492010555001e662800688932a9c66d44258982040a20ecfb510ed0f6e40d8a5111a1098618c881a832b225c403831910c104ee60c85a5006f038406e919705ad001e6b28007080e00dc1ed8261125e306420e86b307f610140ca8eb902760c2c5fa8a4102c5065668a8773032a135c26e84df241e10ea0cacd150ee6135c26f92050b9504ee20283f107f6018475c881b10f223441d3810f090e28e46bc88e70de21be42558fa102760654487884e883b018419f85c70d62332c7f98e53194219940eb8773126e204455f8b0284c30f6c01b8007080a0fec203892f04c10f7620e887884c30eac13083dd0d66))) (q (q (ReplayFast.packedGroup 6 0x145c1ed8405212516c628b8007048e15f493283db19de114c28b800704620a1c202925887b7145c20283da89d713ac4b543db8a2e15f42d89265086610bc2bb857f07b6056c036807321722cec2358f1324b646dc55a4f1388d6145c036807302b642e493283c30d2237e455ac28721161a8c78943db8a2e0184185800716760ccc19283da923334ec7d345b1a4ca145c1438155000e08c41238ab5212240fc2d8861122d916c628b926502aa001c1238ab5212240fc2be85771f6647bc0aa803512323b2406c85b0956b2ad428b8155000e091c14f82bd006a49dc1d583b9071e44fa55ac517085e10cc0aa800700de2ad2464c50d11912ad628b815524ee04040f98ab4a4ef145c0aa8007048e00d42bb857d067a44648d8435585e60d540f75275875a0b52939ccdd130149ae93591a6a4e301d48e8826d24a549be8458b371b8e3002936c4c1123149ae93488eb0bea4902934cbbd15ee2fb480d8b88a2db493c4b143db903645b41ed5267977a262458f526587e2145a4c0c92f23511f864c081c488a701d43f0845304da4742863d0c70675496e1dd86b4a0bb41741b3864305b1330e6618a96a44f2c8c5ac823515413e267c48e408a2f10cc91384031676145c91383ab24ca251492d4517a44e2cec9328c771a86145c1439267064e24cc2b89254a4cf0a1c19f8d3924ce1a8c7b952678f0e3c7a932d22708062cec1998331050e08c49288f1ea4c70fbc23f5261811a015c05b525fa2ca0d9292ec4ab2101496e85e85910c2a03b62f6828701d949662b88f1ea49f493c4ea52559ee63c7a927c98912fd489e59d9227071e495282dc83910fa416c43a522788662cec9279009064e489c2419257881618b48f15255a11610bc1439208a49f493c2178f151a76213a3f0c7e108a6494e69f82baa49f10bc2bf8b3b050e493c4f19208a4a345b440d524f9bf6040222cc4590b6144fe4018929227e04125e3cbc717be1dac54c524d839633ec8d945898b121322925ca9d10e149268f59220a48f094c1968a16a48b2c4c5de8243152d490e12d830b10e321c47308884a4832c8c7878bc08147028c91fc0a9003548ee05180a9247548f61778a3ea47707c46e790c4a473485c2e4523784a60cac50b523595c6065c55d523385ee0cf2918d11901ed48be684895709be364a916c9c711bd48ae5918989178148a624192278aca36128e5cc7505ea472a912c1591e593c267848496a43b2ab44c48ac8a41f0d0c906c21704a548268dd91cca40310bc0e650fd8576077c0f290fca3f7077c0eb81c485a3418416851f58c5608ba4a6d08d0c5e25328f9d03f0b2203b259dc56506162cea8f3ca4d04a5478e54e8878a3b3368c5b051d7911e22146db883a8abb228c4c4855ca3a734fc34551cd963a26245dd51bb963a2f941218a9aa36340bc0818c2f01b20c22168c7e1057607941688d3e900b1dd400d4801900a12b440050e1a1c207ba6afc6931abd24ee348893a81ef03dc19d5197828a07a28a4c1b5035207a287fcd87110940be008902ea1c31eac2c350d9812e049a867c5f51f0142ee4908d4296772cec46f4e459036325c46f45ad9c8a17342d68e70a16f368c42a50a1985e0c22847ca8909ee13b4602508d9b4623fa62ec9eb1aa60b5a488cc5d1221278e4f188eca117213c259857f11d91d4e3a983b69f9f07c47e750878926316419d4fe7823e11f43488fe6a1031f6c46f50678682415662c857097ef2cac7878bf6a067205c41183711031128e0c184a28b1314bc2c44fed8c7e27aa7f3c6990d4217927edc62b044d3f4e2e682d9023205927e7c1cd19f627ea7e0c8d1118621e410387209f7f0f6c40d806710f11d4e3a9858e9f4f380c42a4f678afe171a798c02b1e613d4634c86a10d4a179201bc03705b1211e42d8853108e3e9c41d4905a1b224120f1c1e310c13c466e78d0c9adf08a43d5863f1add3bbe26b84dd09be27ec8bb4d6f840a033c1148227227a1eac00a80171add3b7e69188769ca7394c85b42dd8abe0d7c87182dc89533f142544ebb838234ba75cc0150a9d3ade6cd831491ab23ac46f831111a120763f888d510393abe5cf8b91161e439c5624e97994a1a0a73fc82f03d2023400d4e7393aa371c4bf4e538152028c70bcc2d1a1930ee0468c3a903b1fc440e49bf802626fa706c0ab014a30b26f8c9691c51379606c871e9b7f2e4458790831311365e00b80b7147136363328602994f329c4304d7da10e0722457cfb5115d35367da88649a0b158421d4cf797622ebc3298baa95572be4572829315552cb677b8b2d0989329e653887c99b718fc1cb4cc790ce223c6f28884994f0dec43b4c9b9a46219263fc3030311235613984e2919f21f441c874110e902b6056803e8e9b005c3a646e591aa1b944674c6b8f5646b25aeca3905b125e608f85e512f21a847e78b5c96a300f44944117822e21e2584cadb10cd2a9608f89331f8208b2543c41f1dc928ee714801914ed23860ec81e702d51f8e01c80891dee30b43f148d383ae35f21f0c3e100bd045e745811703f1078e18d8896822f045c39185191a4e05ac0f881e3002e003c082816883c7045c39185191a4e05ac0f881d710c605a44698fbb1b2e238469e853903c61a2c87f8a3a83c7078c8ab4a3b8bbe1464345869f1e220e7c563889f107a36dc44b48e18e46) (ReplayFast.packedGroup 6 0x1f2c3b385c7077e401c28081cf054a09b48e18189240224bc5c746db8ece1ad42808cdd0b8e1254803900512a63fbc2d085a5103a108c21a843907aa1b6c1528f49100a3bd408248059d5235644ec806d1009207635a8fef12a616943b38be5045216841438cdd1d52171c80384950a023d0c03680731ce620740a18fa5054202bc9394fa5854a3d24082801b1dea02348a44e73904e39ca7a4c0191f4a0a1240ecea9050e2f2440e4f439d5233643918365249133763b386b5000e171c4a98fef077e16945f2822903121c8c5c791eb10e2096c66e4d599e5205a25e3c5370436094254dc251080e093a4eccf151a7624bc7528baa8b872f1c58d44a99ab2170c25446b58afe10ac35a8f491e86012c754842f08662a6c83c89d895373aa477a89d9850e20764ef91a88d6b012c35a840521f91ad67a48f430ece01dc12c83f91e923d0c03b90090ece2a6c82582a119b205a412782590a6e15f41438565085e3bd44d886b5103a2762825c43305492a6e7a48f430ece01dc54d4f498ece15fc864904b0c4e101c7a4504ba096125400390fd880643667458878a193432431385330bda0a1c1fc843323e5432624a81012096001c21785ed050e0fb420181b9083e36544f18584a0972b7472e4f4982d22de25fbc2b321e1276649789d917ed3bd60f880fb182e3cc4036816a9acb06242418d6514f61072736cff906790026368800900d1397629f8626851337f4073421185120842498c4f7126111560c384548f6701543d94ded870a37b26fdc123242527c673689f09a53077c89b4c5d8ab63172684c5b320952236348888c98a302d48b8408b875a022a4c3cef51e91242e01c8c5087bf123c1ef486b8756448241fcea5095e027c72e8908900310cc215886b075648a421788011e86242c2bc86b11276357c4c383c303de07546528d290ae21cbc459883f095e2f72485d2291a12001c21788011e863fc46fd8a45164e33f48f091bb0bea242a6fdc72f234d21ae9148d09000e3d0c86c48019e863424003922921fa07cc6a58cd50d263fc4205842f182637ec8648abd0d16284c9049255153a21ac40050fd800e43661a181169e8710ac9148d09000e15f40258b31050e2c9c78f4b299fe23d0c59450c99bda072c0bf854ea16f29145925091947a4242684c433085648a46845091a4c60962684c23124a23422847d02f0a9d34263978f1e9237246c26d8d08a11b49445924b798dca206a560c62d15390a3e560828f16f1422e0ee81e521b13e8e6af8c7c9ecf0b0488281df1a0d39960148e649ea33e2c4cb903c990b32144754f439132213c1bf88ec9e6337f40e54f17913e12cc41e48c19c8a23aa390c72111813c4e14391ce9ca70c7c8e74d679ff2359a71cc4e9219133ae2ab8ceb1ba1202e7da880a9c1f38e441d42dd85ba07ba6b3ccdf08163aac8a14cfd96462ec414a8ad6990b21e4425c2ed1035038616c82d701c233f21b9c84b11b20dcc44b4a47948e294262ec2b714cd2ffe4fd85cd023a2742560cac116f12ff64038c97112d2f9626f85e31a352f56677868a979307c45e48d2b015231ca460c8c111d52f3e6958f42979307c47298d2b1cf62d7e039895a96030c7c580882096b71a447a84b4996ca2b145d08b911e623e8a59cc0071d152cd618f8b2708392cc67458d350e452c065808e2314ae38c434c86a10aae14f489a4b2f87fa0ffc12c485390a6216c18888549603388c10b826d049e0c1c03a8c2e9183230418e881295bb101454dc40304b12a2651c82d4949f019c6b34a35a0460cfa39fc7330e7d276685b84b3211926d621a804a92d72b3c09a8a7292af008478b45858b0a2f9248dc957030648ba3d9c2b3044d1d9e215804a8e57086471345b18bc230fa2c2ca9b163a1dac5e4455d974a2d245d3876716fd145e5b78ba9179e2e143958bd48a23036c7074509819e276464289e08097145c203804a88b348c419d43db91e2137c4bb42138366069c3f64185a11e2a2459a84e91661012e28b804b030a084c00383351ecd084e2bf8185136a012a0c2c3db0d26012c3548517050e06141098007025a05540b083351a920c9c1c18c5d24d5084e28b818504260f6a0c2c3db00961a8428b926508b2001c0b083351bf21a4c48d818488b30f6c28b9265048e012c03a833324e2101400c869312361a8462b8185885e2ad2025c18507b6012c2bf8d5312a5061628b83db0096061434d86a124ca15fc03082870aca0c2c2178459000e05540ad806d00e637e4219841f2172354c52791d71f4e34ec1b591d923ba3c3c58e44598a2e0f6c0258213850e101411885510866161c6388f1f2456142490e92670bea15742988b130f6600a451a4185848e2d6a025c57d07b61aa428b857f0b0a33bc02581550292056c036807700e610bc21990b90426168c2d28459045a114c87e80e7030a0a7c49784eb951a475a22cc32f0b8d084e1ed857d0a2e33bc025815b00da01dc93286a11bf216140b0842f00e6107c88a81550426424c21990b900c20c2c7d38d3b053e0b4419d4453803627bc92942138b0a1a6c35082b912ee1162025c57d07b6145c67782ad24ca15fc14385650616001c118824708a649c406185b10b8e17b430b8433083e488c0258b01165e2ce428784ea809726245fe8add16be2ffc288804b005201fc10945b18b62)) (q (ReplayFast.packedGroup 6 0x24c6067897f1392259c84a89ec923307741cf839b06d209c46164905977e23be6e38b209183326443b48b393e2263a434c869095a21b2443ca4b157d212e039801a908f425c58984ed177920fe5b98b1e903b2c7c6e38bbc8fcf2f046e38b228f1324cc859478399d62af23b2c81b20be239a390ce3d13a517962b985e48db715c48c3405b9676016c2b28333066249446c2428980360a240584685875639b2275d2751bd1087e10f8b1315da112e3c18b80843f371c10f8b2280b70c4c20383130616149c740805b06261854304861b08963eac29984fb0756251427185910c360cd432686150c3e17b4219842f0d0a0e4c080881b14de330c6a78aa117c604d457d444b89f601bc8a580cf13aa27d44938c210ec21c24498897e8627112c275831300b61b6c003807300da056c0aa80610cf219ec18584331fae246236dc335000d112e225805b092a13ac2d8c5d9093a176c2bc876489d701bc02d844b065e0cd4189815502b601b40398f8b0866345421790b9073e277c275431380b6112c24a83128b130c2c7df444b8aca48a4003844a81fb069c07e457d99720b0228acf7314463c7a1bfc9e31cf903b604280b680b7016c18580ed06fe130e2938e8081db016c19d92290aca0fc449980ec8897102c1eb820c86ff48a4189c40b07ae159410642a38bce2612076c8eb0d4603b202dc06f0626016c053c67b1e69016e914831307760ee41d58c85064e130c66a83870cd242ec02d815506fe01bc2b280a680b748a403790bb08660a8c350805b02921dcc51e8a4b0895016e205816513ee016a261c06f06263214193922907723fc4261815524ad130e914806f1fe23e2c86e841f086610bc0968d67029201b403990b9073a363c43c8da109861a8451e8b3f1d4e027c45344c3873a130c15e835124d620fc5a944c3908e2d4c257883f1165112e36d878714462182189c06f0626112c6ee8f34889701bc189844b0a020eac9148565000e102c19f8f350cc215cc8a286b113ee0f0c2718e6303aa36142d18309173a15c2225c3ab193e3fc21bfcac108150c4e219842f245201bc40083271a9207d46ee86911fe23e2c86e831302aa478a189cf8b1fe207346b38b29029228f43c38ea7114e2a341bf8904854715947e083b12266441487c873a843f371c8ed8ae083f3278c8dd40ed8b1221e2056c84b11d5029e707886680df15fc215806e812f121c477406f81da025c29f804b04b201d40378231050e07e4217841f19ce444c10f40978b8e029c056876701da0c4c03b825907de13ec0fc88d319b20a7c54d8205019e10ac1518577083e10bc7c48097156a1e246e74313814e02b40808191053e03b40fc876715360c4c102842b04620a8c143856508962c04846444b8e422d22189c205019e0e3c080807719b2234c6d981f519220964349868b22b502b605681f901da1d9c38688c0815b07e405380ed0ece10ac386823105460a7c1c785770afa107c217926f0ae22d6c848908b00ea02b20fcc5b101db15fc3f3840701d905ae9298f0081db1f9c28a853307f2207427d8767014e0a8c14f8577083e40fc7d9859112a605ac0b48cd911a6238404b80ed0c1a338c261839b057607c407d904082d705ac4a987e70a2a0fbc1fc881d0a4e0a1c78f8163110e062487f416b92a61f9c28a8533207e0fbc40e8767014e0a7c39181f906262604693816919b205ac0d9839b19c645448ab82cf08952606053836b0aca368c89349538a2a20743b380a7071e11ac402c10116f114563f383f9103a13ec3b382871a8631dc598851512a6366c4028315239d254e5988287164e495240ec4030fcf15fc43c8953014e2074003806d0ece12546738b3d1022189c235807305460a7c20f8ee50fce3fbc11547e7938a474c1cd90890fcd254e43c80a7103a001c036840507e21d9c4088aa507f601cc151829f083e10bc7728ab5071227140ed8d991dde3ad240ec76721b120162b280a7071e1d9c1b58ff30706416a3f3c3ad057e08b40ef81d703ca137c1b485cd02cd1dd603690c48db71a8c6d046b58c2a356a053c57f014d15768148fb3130908be3d5822e87bf15745d440a78d6a1d9c1ef80a700ee2d1c2e340a788560f7c36d853f0ece029c11886b5050e2f1c12c806f00ea40fc2d185a1085e1b9c10fc9e32399029e05383df0ece1ad436d853f04b2094403a8775043e40fc81787e68eeb14fc12c806f04a23fbc11746db8b8e1ad2053c42b07be1d9c35a8501050e401c2e389531fde0efc29f85a50db60964128807523ea45e43f381d5014e1dd45e789808db70f7c2d8c76715b90f7e21583df0db60ec43b386b50b62171c24a8805015e03e407d82a51dea34fc1368c2d2291201635a87670db60f7c2d889530b4216943e590070a0245dc2e384951fde3aa41438565100624bc1168f43080e204482d45b18ece0f7c75486db0d6a0a1c6ac806d00e6171c4a984950b4216945e48a1513010f7e21586b512a61b6c2d28fef0b8e401400383b10ece14041438805020202bc152881d07be0c0c1108c59056a302467443df8b8e04044a983bf1fde401480380070a0206242d8800f045a1c8c592816307be10bc60b45b1800e16c40818017045a1c8c0b18b24903b171c4a985a50b420efc1d886030c260ad41818d64900b10cc00386b5015a254c2d086db0b4a) (ReplayFast.packedGroup 6 0x16a407d80f91a7e0eb42d683890c8606fc3b3c7670555190e1d68093028a274407d80f91a7e16a42d681f11c9116b60468c5d1aca1ab22d4c1f101260cdc19783ad030203ec07c814513a234fc89e833502aa12542f68df70b5a0e240de81c10b52373c02b8fa11d26190c2e6919f1fba1a6434790c1157e24f454e88688c8716b40e08e93071206f46fb8181075a17b426f84e109b6338c8a88643153a424c434904d1f49190e32183ad1aa61ab22d4c093065e16b40e080fb01f205144e88d3f066e0cd41c481bd1bee07c41d68181227a055404787e10c3624f48a88d530b5124f68b2919e8fc32a743f0842b105b2afc43347e1862610ea049c0fb01f212540c083ad03e21f847388015182a248c8158093010a20b47d88d3d0bbe0b3c0668c850c4e1414280843a905b0eb40c08c1512461f840f8849501f203ec738808518260e246f68093002a40ac4ed8df71fca100449e906b22aa20b249ec3ad022a24f426f84e109b616948ab904d087530564ed81f1075a060424a80f901f639c460a85ad0712045c29f8fe58c4e339c671811493b707c41d68181092a03e407d8e710fc20224046827504e234444ed8fe49ce31ffc7b247e1892a070473885ad207e06fc0e080fb01f206041d681f11a7e09d43f08f64a07f07042d681bf01f606041d681f11eea24343f08c2d04e23f965e781169eeb234c046804c8b5b06042d683609ce303ec07c849503020eb40f88fb1182a344463a8d3f21e203346738e709eb304ec1b4486990d21612723c0ab051103f61c48e4681af035c07e4f5789ea16ea103c8c3040e2342516c029046e28b2068c8eb01a2226a6d2d10118751f2e6d287ca9e17165c2dc4eed93c62f7275fc1d703ca059a75ac247000d3a7e0cd80049d2f13dc011823f040139de2808f8718fa442479a4973846625ca662c29d0d1530e61a28ebe933703e44df4991826a33d236ccf591989028603e8c390db21ee44cd80a106ee2642737c9c1037a05440a28df09bc330f452d4dbb98ea3eea6bdc63106ee35ea6dac1ef0c0637826c5cf570875362670385c9039e168c8da4b439b160eda59cc63b1b752a8e6c482ae863b206c475831d11bd28ae6778e6e94171abc29a853b1d2d262e07c898a93531a44834489d80de0aaa2bfc57f015e282a44ac045046a3a423e4c63f14551eee26e84d91c0e39da2e8c4c50ba11a3610280cf0cca381c870444d8d02113431d86391fc917464ff81c68b37226446188e902f705ec46d454594be41ea23fc251000d11b6141827d09ba156c1d8869e889b06e4340444180fe11a2208c0291e163ad2207ce5118ba07ba1ecc231167105de77687bb13210346403848b0bda11842e8811101a2280c0bb846d0d1a26a44dc8e9f0f2613a42cb804700421dc422687c91eea11047258eb3081a22546da889d0822103c1ec444d8a1a1de43d0844d081e10f2068c5ed1686297c4038317112631a444883a902221744230848b140605dc23687930f3232c43d28c310f82166c1d4858b17f20abc05f80bd056215146b984e700fa01940688aa288f711fc23d86910d32129c2d3496f8a06016c4b7503b83e23e7465c8e7892df13ec280844880f300d4815807884bb09744b7502b828625c2107c4db09ae083a74ec259022d39366458e9d1c9940163448e511f513fc6586907116893fb66e78570978b2bbc6e08bc48f472e6c5748ac517222df43d18ba0825724d40954fe184924192418c599019220c27ebc5c70cca22327e8ce5d1f83001c08b4d9f8712367a7d2cabf0082438c16a4f8985aa0b5c00c91289ef322448d288609ec73eac8224f498a9209a24a2c945217d31fe63f831e9e87374c2c6492d8d2624b2791ca6b1b1e0e7277ac9bb24713b960f782f313d53ad601481fe9d23008c7484ea7985a0a0c1408d3f13a13a3625e81cc9cfb0fe402d4d199b8e346458e404d809a02da548cb891522090c5864e7387ee016a736cae115ee090c53c4e11955a29cc1218ad29c1f10ac02d4de998ea419265eccbd092d36f625e86889acf1a4481d4d658abe0a0267dcc1719f6263a6accc2f0679349624e91ef219a4112341c6af0d063fb4822451b8a36363a2f2c6750cd2179268bcf8b0a063ab4891451b8a36328a675c353131e0d4c4864cdd85e22d240f44bfd97fa23aa55cc4310d11195e32b8ab917dd2fa65f3865517d1336e7ab836092271a046978912998728646de86809983184c90d4cb9834e465a416cd5b2186183490b46838d261a6c3414301860220b46d54091812247e41414c9f8a0e453a642d02b0c4d31de282861123f23de2604cac721ee2af2603c4ab0ec5301652d8e9b07c5300e2bf8f2308752f9639c8c8697c7221468b8882979f45a412c4bc986e6462a5a0cb411981223644681ee978f106427089fa96ff1a0466d868896f3135c8754b73994a47b25aecd2311552d6e55a8f171a4a225a5a4c09106ba44a45284b3b8b4a038250aca3914292ca67f08b29180a13bc6014b2989ce13a46034b2786ba2a22592c6971c211cfe39f879696032bac5888ba318c62dfa52cca591db52b0678c895e956b3f448544a1596ba354c27549d99d1a2e7a4c2c4f51ec51bc634c868f0de1254e2748952930329fc59084e7163d08462a4821089433a7467c82830c8a128236ec2011e9a1b724a9c5f50b69))))) (q (q (q (q (ReplayFast.packedGroup 6 0x285e2598ddf1af61d043ca856504b61bd483182a893b730ec14049d383e23cc24e3c2ab156926f613f828322e630ea4cdc03d186914f629e8f7e931b483c19e47a38a061e8a4adcb8f175a0904588493d83e242e2498c01d016229ba472c2ab237a0aa2005c027079a1d843768469001603ba3b5cd7f1a021e020bcc2450bf604e4681413f8486011c0118e9103fe1dac37f813f02f1237630386ad022d236644b8d6b138d22b60e6883c90db195c43648a1942e460a32bccf70cae2fa2438c0a5003521a62128f2f016d209e0df86888fc3160c59c47c39be624b434f473b8d221a643508db48e17093400341e1885a27540f086f912fe37144fa46f984621dec4cf88268d770ffc12941e1819e078435d870b025a1be43e1897f13da273c493873b0bda426468090e48f871be43858155139d1be638586bb03c20ebc1d5830b0f86055c37c83148f871c2c0f0830b11c20ebc1d5849506291c2e0f083af075606240f08f1b139d1aee35d89e503c20ebc60d80cf0e161854203886311c2273c4e4892705c204e43fd470b8d76101c0f0870b0e770ebc60d80cf040a1a941d580f68e170eac47087c28d7733040f0c70b0d763bdc1d78c1b019e0eb40f089cf137a27244e9834705c238f4450470b8e161aec1d78c1b075618540f0833d13363b8439d85c68e17033c102870b04a51cee59287218872016a385c6bb0e163bac4f286a5007201dc390902f1d920fcc45847218d763bdc1d78c1b0e42078677b81e1075606f448f470b94c6033a35dc42d04620a1c92746a9963a2b4414c8be68c6708f43858948858f18cc1638e208b5b0cb443c40a98152398a261c6a90d261a848b0436d8f1222020e2c0051a8e3af208dc4c522ce0712049c0fd012607c424a8e09201618441b684c3072a1cec3f08d9d1f963f3408d81190b5a0aec160826d1cd60f5400d45ad8b5a12543f08ff9009e402c0f88e09012603f430884c306da0e5439d806f1de204b414385ed153a0aa48fc8d9f00f61aec5a28afd15c625f45aa46bb94de21a458f8ae1161a2c8453e850f0192139c02286bb0a6121a643484ed145a2254539486995ee2e248ca8bea8fc316b41b68287012617b43f080cf12fe252c51689ec8fc301cc03685ad03e242e407e814906da130c1ca806f009e17643f0910917e6219615b82a88fc3168480384b90c951cee39d8fef1a291cee10280cf0c5a07c466f840b0e76168480645d983e201cc0368149035e42e22d6c0af06d9130e1b681f1092a34ac057837583e243bc73d8b5f19bd0c4e58082bf857e0c4a1b6c0fd066a013c0f884951c123bc40968f8f06da021c58088991dfe10dc604436d825a03f480583350126013c0f884951c123bc44988399240e17642e0910919de237c43c88d1192a230a043c1f10392073466f808702fa00cc4ad431391ca227c1b688dc857f19344c6837506f6236207ec49502d2402c0f8816702360fec039811901262cf4704846b01fa0a1c7138fdb1022135483d40fd81261254313804f03e2059c15f846b1c1a03f215fc1f102ce07746be40fd921e19f41cc4093892a101c0b4833502d20c2c261404f83e21254049804f01fa0a26203816481fb024c24a80fd02d20cd40b4830b1c1a497448740fd880e013a054c04f0126125430a840702d1013e0f88093092a03f40b3804f03e20e248238d2b015230b2027c1f1092a024c70480fd0c4e339c0b381e5051205a40278b3d03020eb47068aa920f2243c1b5838d0956401c7f782bf222e255473a881111810afe008807120fa0a02144c1811eb103f607e8337092a0a240c087e123de0da415f814913a207c40498e090f660f6c0c8831313020fec096821f24d2477467a91aa8627060468b8312851303f404982bf029227440c083ad0c0a184414490ef0b5a217e046840e8b5b060419a80fd075a07c404983db1cee0a2455f81c709560c2c3b142898c22181415f80fd0fc207c4049814913a206041d687ed0066021414485ad081e192451e8f9081fb024c15f814901fa27423f0c1f1092a024c70482bf07b606041d687ed066a0cdc3f082d310be0e248238d2b247d217e26d84e10b0213840f880730fda0c2c00d86d9038e3e9460347e1866e0afc24a81f10126382416c83351916421c3f0838906a20fec02d8b3307e2030c030830b032204b442f886910ca2b843878b1290d32bc43878bb690cb21945dc8f2108c6380c4564865825a37045798ae515f2118c70f828d168622b242fcbc517651f860f880930b5b06046be43db83020e347b742bf87b612540498fcb0236367419b81f11c1206041d68a9d057e44f47cd83d51ac50f6e24a809310d23f2c08c811b1b3a0cd419b830b03e238241d68871212616b47e983db09be138426d85d9209a329c16087e110ca21b442f86d707651f867068fa48b5b21c42d687e090e3125404981f11c123f2c08c8c190b5a12540498869066e2182434cfcb023607c491d90468fc30cdc24a818123de0d941c488608b5b12540498fcb0fc216b413a8c2d10d20f5401f4869892a024c7068fca8fc30a1c606849501263f2c0c0836922a23f7434c868f2182383455f45ad866a0cdc92145a984b621c2049c181075a07c407c80fb01260c2c0aa8337066a0cbc0a289d11a7e44f42d4825b0b5a492a321c0af0ecd16b6049814513a2) (ReplayFast.packedGroup 6 0x9342078a8d04622a74003881113de14240b08afd16aa00b4276845304061c1c37583a3018603240658b45169e169416d835d06da49847a74453850e0a5c7348b568747142457e802d04622a74003812d01e50936014840f151a08c454e80071022056c4cf83a31f620cd48fc84530d360adc8888f4f164e024c12644538746103c22982c0849b24bc1268ab488a708c454e800710220cd45fa925d102208c454e8007066a2a34284899f17ea01845a9902503363e9a1d1c40f0a1208c454e8007102204b422c91dd108e0e8c4758d2d019214bc5c443a38c1a136c1188a9d000e2044284840f08a611648ee8847151a269c003814902b604b419d82f30c460b04319866f07460b340398d3e87473d4c49780c3074518ce01481ef0cc6171a311c029056e291a306c02908a6103c4088231153a001c30685a50b8a33bc6ee866f0cc644ec19d460d881e20441188a09153a08c400389a7102111662828e070b8e398c6ee845888a72a741fd840f0c1a08c454e8007102214245a98a8d033604b48ee8847197e00cc003806d08a518361188a9d000e14245a98a8d033604b459f83ad23ba211c4ae86018ec21bb4002440f881e183414e8601081e30a4014860d053a2cfc14f82871022103c1188a9d000e27bc284812d16a6188c49f907723821164272850500164772311c0290c1a0a741188a9d102227bc14f840f1c0e2392306c029081e20441188a9d13de183470382808c1b103c703840f0b8e00a41188a9d102227bc141840f071a3954300440f805208c454e8007102227bc0a4815b0c2218148fc860d05c2292c20782c08c1b00a454e8231000e20448fc8335133e18347a7835723660b0434d911101260e6a306c029153a08c440889ef009a00a40ef800713de1844302860d23f20cd40ad899f04d60adc4b191090cca192c827839a8c1b00a4019829d143e103c7a74601894e2cfc2848a9d046220444cf8007185201b40398b53127a3b5a253ca9d0462001c408806d00e6114c06183fb030a129c284ca9d046220444cf91ab15ed129e1188a9d000e04b4231cd2d23b9039e07384a71f21114e0148452875f04b403686cf00350eb61fd8a9c875724346e143a383221c3a005c19900150e060ac8ec880070d1c27986590a920e043a1874518821c14134800304050d8601484fb0c1a180429a89d72052452a1a0c50b1f9e3cb2170c02913b50a961d183a9119509961d487a6849b09ac1b081df0f9508ee2878632841701ac0388d6083cf09ac15241e189e613b45f541d983e207cc19c40cf88c61df2014c1d9139e0ebc1d581e10bda431c4bf81e1005227b427685ed03b2273c0678205075e0eac4938253068204b449540298bda00a40ec89cf03ce0ebc1d5833b049a1a120f0c1d9139e07844fa820b0c2a23aa105c02912ce25fc01680cf1f0227b20f0c97f0052259c01680cf09ee08ec4f68237190e1c143da82e113c23bec4e485990b72033c4bf81e113ca13dc0ec89cf041604b40b0892b124d082e2f681e113ca082c067823b03b2273c10283af07560992170c0cf12fe08ec4f682370052259c0168c870e0a1ed40f089e509ee07644e7820b040a0ebc1d580cb1e163b442f6812d04c908ee0f089e503cf0ff410541e192fe00a44b384f703b2273c1d783ab03c227b40f38e350e0e1c143bf86eb0f6a278477d89c901923af476887df0bda04b4493824d0681079e10584010ef507864bf802912ce13dc01680cf046e321c382877f0f6a27847828efb139100a601482e113e900a64bf86f903c227c411d894b0052079c4f687690dfe1ae40ec89cf0416033c10283af075614147758c33067627943a5850885c325fc0f089f10476079c4f6894b005207644e780cf05c2433c4f242e18416033c10283af07560564132c6bb068108ee06781e713da07844a585ed1459079e1fc820a83b3079c0ec896683cf082c11d89ed0802249c31183ad13ea0c2c06783af07fa09944f288e1139217e409c82e11051076611d89ed0c4603a41d783ab03ce082c20081d906163cfa311c3ad047627b4185820b0d2e1a941fe8624875b08ec4f683ad0c262794105830b019e08141d784010fba218c49388e1139204e417090850ff50eb611d89ed0616082c1d783ab08020ff4470882084770eb41d7823b13923bc4293830b0c4508ee06782e10476149c1858205075e0944439462393ea188c79c420b994e082c04c89d512fe27c47874ca78df207844f8924e8efb1df47694c9587ee2f8238cc045138617d438c4c378fde019c41c47199a021c62504ce0708b1269e6ee90a2930b019c6a64719847a30da327c599004226146308f610c9e1d5c38c901b0e52269c0ba8a09033d30d609a8021106d30562cc8d6c91ef044447b44d38caa13bc2694985930a24e2603d1fb19d508462798210801300b471a8ed100121c1a41bc0c90b3220da485d02d18b20b623bfc7050f6a1c1c01685970efe3c2a42fc1e1121507ae0f5885e97ef07847374bf38d4a37a2481c1e11205262e08c898a97d30cb4003416f870e05ba5eac05517ed2f1611684df09ae2f541134b5f875e472a59cc48323bd0f761d783dc966308c45984b25a48e0962578c3ad23412026282910e87630ec44044ae3a3d22afa554c1e11be10f2628083c8897312e4057921494c71abc15190291f51)) (q (ReplayFast.packedGroup 6 0x1f7e01491f88fbb00a45574559805215623e8c0292405120601484808f9f00a487a45ab805216aa3e6c0291f711f2e014911a8f7300a48ad47ad805243b20a5c02902951e9e01491388eff00a4895477d805244223bdc02921e51d2e014913c8e8b00a47cf4743805231d239cc029105d1cae01489fc8e3f00a44fb4703805227ba301c0290c051bee01489ea8df300a44f346e18052275a24fc029093d169e01485a68d9f00a437046bb8052268a356c02913391a9601489988d3f00a44c740df8052037a34bc0290e3d1a1601489688cdf00a44b146638052255232ac0291251192e01487ac8c6700a4491462380522482306c0290ffd181e01487ec8b5300a4356459780521a7a267c029099d130601484c083df00a40f741e9805207a22a9c3fb07ee045a281c72310f1134e75284af09662422261c0471365129e76d8d0488ab006470385c908aa106213dc029140a00646cb417b82f6230a070c4c5223d0246048849509390246357820b0b8216fc13d830b066e0cd4048869b19de320c00585a9005209ec19b820b0d5e024434d85c10b7e33bc641800b0c2e129c027811501c245342618fb710ce2afc5fb8e5519bd130e60c89bf105903860708d36894f09ec19b820b0d5e024434d85c10b7e33bc641800b1c1e0cd419b8b09072e218455f8bf701250246014827b0c2e4424330863f240e02448c98462812300a413d861722124814903863b0c7e19842df85c10d5e0f04048846395b62262048c0290c2e082c6948091165a0a0c7a7903b04ae114e00886fa87833ef48f2427b892a40e2078c02901e1082e6668d3d04f61694861827b1a7a082c23183c1057e3d54575832f05be04b42f68b8f175a2c444ad845284f70cbc86884630782082c15f8d3d187a0cbc2f68b8f17622c445d384f70b2e16e43e687cf0ebe1c2474b8a9508022e8c01889388417118c1e08fb1009e2ad410584a704f60b3c06684011992395456391a8859f0cbc868427b894e0cbc8688d3d059e42f401484a70416118c1e0804f156a34f419785df05be04b42f686470986181c2078cd90462087413d8baf171e2c4400e83210e723d32261d1570ab6120c56d8b5a894f34f416784a70b9509ee13d8de2894f118c1e0804f156a0cbc28284fd094d122601a850a84170cbc24484630782013c55a820b0b02140c253cb111746256c6e3420b9a7a0b3c2318fb1065e137426c85530aae0d9c0ef903d0416125466c420b84163662244c0291a7a0b3c2318fb1065e146427d84c309c6440c81b86071bc633640ef903d0199118e2358463009e33341cf4463999a0e6222cc04f0731114e190802d17c910de0148868881f00a446e43af8052457c33286b4875b00a40f88eca87471cac71f435d823a2712175c3251fe5095e5638d3b1159093601489210f56095a11bc0290ab619946c684cf23f23a72013c66d153e19c454a8237004e226421682aa846f0a5c53e41c5863a36ac46a402794fa3c3c54b400b875a08c454e8007102201840968509004e071459f91dd108e016c55f800b1af107160148231153a001c40881c5046e477428488470db200cc1d74237887200a454e8231000e204436c802702c2267c1538e55086e021a0e2c02904622a7400388110db200cc284815b025a10b48ee88471a5a3d7467a80c30192064400d8e550fda0a1c7878b19161a16bc5064027805214241188a9d000e204409689ef049a103c01381c509d208dc541829d1caa064467a842d23b908de126840f038a13a41188a9d000e20440b08da10bea009c0198509025a08dc8ee87c719ea19540c88ab10542186211bc24d081e08c454e8007102205846d081c50bea009c284812d08722ac432a82eb0f9a1bac74f843716a507160138811046e2a340e2872117d508de014824d081e2c7c27b8a9d004e08c400388110a1227bc096829d1caa064467a842d177907162848b1f005a0934207829719021c1438187b50f72134a013c029167e08c454e8811049a27bc1ae83a3004e129c80e402784622a74003881102c23684284824d081e04b44c08027163e2fac2448b88804f009c0968ab10bea23ac19a8237161a20dc0e28ccf0c9a30e211bc237053231ba207cb2324162fb21d1c029167e08c454e8007102227bc284815b133e2a340cb83a305562b1c41e91fb1aaa24da1d1c42b167e14245468197049a08c454e8007025a47740c28cf486bb2cfc126850904622a74003881102c236842298a8d06ba103c1d1435d8052001c4f7815b01ca30f41ae87ed1095103e0cb8027000e056c4cf812d08b23554037883d052a478467e84e9081d116601489ef00de153a229c02904622a7440889ef19260d441d1829f0a9d0e8e2848b3f004e09341188a9d000e20440b08da1025a260420783a317da2f644bd8cd6874708dc5ac83a3169d103e58f8b2316320e8e2fa8ef2849b1424126802d07450936014824d081e2a341188a9d000e20444f7850902b6267c58f845308c639a422c8b3f180e065c3e8883c88c700a454e8811049a2c7c229840f046227bc03782ab08b32a7401985090462001c096806d0036030c1d6846288a708c4273860d16410e8e01483a3049a103c5468231153a20444f7823708b2114c0f0860d80de261a22cc287052e39a45f54453953a080c383875f07f626948ee43a38052) (ReplayFast.packedGroup 6 0x89411189d31bfa1be20ecc0cd0f9e33540ec90cd067507668a287ce819b15fc0268cd5104e03346de838d03660704258830d157e07644aa80f901f6051469f88b283b30ce41a1912d0d5e273c17a8b48819b36f42bf8899009a070469781a703660e34413857f19aa2afc70c8cf9019a1abc767862507fa10ea066c31f062a04746888fe9016a25c2026c57f19aa2a341c6830d03b2013406684bd1a5e0c043578fdf0d2a0b3c0db84c505150b3e55f8e19059e1742180c0cd097a12c4026857f061a2a341c68cd50d020d744878abf1c320c044e7900503e2006434b89f086bb15fc546830d03b2013406684bd0d0218ec31c8d2f071a33540db84c51f560a2e841828b063e45d43fd4301921e2afc70c89cf059f07c418f40cd83b2013454686750cd213ec31180cd0a8203f40038502819b076454686690cea15fc026836b19aa03342418d2311bd033608b8007019a01441ae8772809b076473e804c85131a040f781c3110d01360ec8cd5009a0d0c3578fab15f9013625e804d03e215fc0ec830d151a0e3448781c7059e05fc02d8abf200a3f7c2e8404d83e207645468cd5038606ac390804d1a22458c19d404d83b20a240f881e5010a0134201816485132a340e181f103b21c84258917308060a22167c4011df90766546836b19aa2cb40ec428ba1060c7c6d5831484bb120c8dc41d9951a076433a830d19aa15fc1c686910d261abc33b89810c9a06444878ae3183a471c4bd8f391c320cec1a182df03e2071c45981df1296396c1d6801d04ba20c42ec8a9083b32cfc0ec8a8d071a15fc66a828b059e12f448783010cfe1a844c983071fee39cc24e467f8a9e006400a85570cd21f3c8969013226a1a5c832831f0f450c0659f82cf000e29bc18081d905be0c3460e825d238d0b3e14581d9151a0e342bf81f1023a273c4c7854f15f90a2e1808b3f03b20c345468abf233620fc33f828b000e0b3c0f88f39038e41fc0ef85d885170c34145919b05be29bc12eca8d071a0dac66a864d032221dc43a8c250e921cf412e8c150d810c0659f81d905be0c34546838d0afe0644005830113262afc8cd828b0cfe1c0c5378c151d160bbc5484703800e0144039893c86030c340ec800b167e2a341c6857f168a1c0c34c85df05ee0bfc47583d91d1607c41808a15071a263c159854f035e1a02381c57f151a0e3418681d9167e002c5a2864d03221f2c3e781ef15c6243c4c08c1d238e18ec14183050e0629bc4e44b4585f61a5c0f78ae30032381243dc09906d62712360cb8d15ce2c3427b8e350e2a1c1416386c084bb0e3443a836b058630f4647894110f50766546836b19aa097434d81d9013206dc0d589e5164f002c4de41d98afe2c9c546867f04ba1a6c186838d0c9a06440ec87730efe264c5378017233620fc14582d509d220c45b141d9861a2a341c6857f19aa193400581d9038e060c5008b4c83b307c40ec800703120852593c9eb04bb0c34546838d0afe0974593866b0c762d125a6c87710ea21ec1a7886e96931a648a081eb05812d161868a8d071a15fc66a8b3f157e17440f881d90312386259fca8d16630dac66a8b2d81322712593c57f151a0e34186825d15fb12f43404ab18e8608b212ec5650cd21f3c557800b220a21d412e886e955f320c290822d1d7244ca186c57f113106564308897032a078c186820b11252a366de84331d190eb608e83ac951300b44184a83822e14fc74e4a51887633e455f4827837a209a523c1f11a1a344c08f80de947311dc0f44a15a0fe20fc2fb91991e3928362868b4c941305140a8885e940b13f433784e293fb066c67a49f783ea3aaa1a0cf550b4a142c1a08f2d071a013c2e349f598a63c1a4f8c1891fb20c7a35ac6b50ce20eba4f7c65321a527b61fc8eae8eeb03ec07c8c0d1bee2ffc0468ea686e3237c46d837111d91b9e00780150ee9080e0168c55040509b669f826d0dcd0dd6877817f06e901c6038806b07591b9e61681e8886b10d402d44518a4e002a1f0c01b08a21b9a110c22107c1279e4f3881a93d712f4258437b91320dec47649e7861e2342398c81b11d61cc446849e58e861dfa4f0ca451bf2229a4edc35112cd275e2798d9103fd275612781168dbb321c36e491384a60fac48947f9966221e210aca93161e2e8401184f7042a08045cb870519161ed43fc47d9924a008c3ec49cf931e39424e4c831152127166d488de937b36a444249a7a3ce096236cc5b30d1100a601486d8934700a44de499f80523d3a39dc0290e7510960148424933b00a47384999805236922ecc0290bb11f0e01487c2842700a4109498f805230ea4c3c0291fad25fe0148db488f700a423d4945805225124bcc0291b75179601485e492d300a467d468380521a0a4b3c0291dc9258e0148cdc92bb00a477a495b805248e24aac02919712236014888c929700a45a4492f80522d42495c029142924a60149152924f00a45e74923805231da490c02915110d560148354921300a48d642dd80520b72472c02921752386014926c91bb00a487048cb80523f9a456c029227d21ce014915e90d300a46f2486380523632425c029234506b601481ac905f00a473f480980522022414c02918d50c6601483188fff00a44bc43b580520ed23fdc02914a11d36014874c8fdb00a451c41af805206ba378c0290de1))) (q (q (ReplayFast.packedGroup 6 0x3ec9298a870fd1097625e8d5f06d601e4029804d19aa2cb4126c1f1038e243c0ef807111e9037e03c8053009a4414059c68b0432079405980771e2102360ec807903e212f4029804d19aa155c67c900f011a39e44ff84bb038e18cc49086690cea192c06f8259049a456427d87450856089646a919c83b301e40f884bd00a6013408e8e23136e38c42f185e7131e34bc0dd857b0a9d01e6029804d00f202d610b8a9a80f3014c0268a9b00a601e402680b50a7e42c205ac079056a12f4258805319aa06444108ba116ca10ac2198b91158a13d403e907f08d101e62bf80b500f106ee31f852a816b12f4029804d1c4a085c697893b071a441203cc4bd00a6013405a8079024b1abc2264079816a01e466a8821024a06f425e8d2f00a615fc02681bb0462386456e90b683772cbc31b90af1c3211e4068412599aa208405a8053009a08c40928b2f24a22e62092cb9f17422ba45c884ef18be1d843848e35161d02d603c805319aa02d441085790bca125c2b88b98816b01e486687ce80f3014c25e804d0d1224ec400853f1d9d014e0dd8e0f024a0e5405a807900a6013466a84bd0962076410fc1d703e2293416041d986d60c2c0e38a01048e09244d381b5090648b20ddce0f024a0e341ca80b500f2014c0268cd503760cac25e81f106d6243c0da869f09062afc46c41bb824a01e466a83951c1e0e3405a8bfd157e06ec25e83f7094d06ee03c8e0f016a494474141b5921e07c40b281c703be01c2092c0b500a63a3205acb31016903765a0821e816b1c846de407b814a38346ac407980f239cc03d85b100f101ee29f804c80f3013403c853b0a6a182425e892880f3013403c860b01ba06ec03d84bd0d5e06d4489407b93d6013419686af016a136c16b8dbd06d613640dd857f00f2182c029823119aa06443bd863d0f960494123807b0d16077c0eb8b2d038d01ee357864d098a33e48028a6f00f600642d389950dba1c143da917b15ae307473241bb93d6335406e857f0d5e02d403c877b2326120c6de836b085a2afc5ae40dd9e8201e4503860b009a037425e8125036b086c49440dd80f2182c24186af016a01341968337061633540da82d50df61a0c8d7923d187a004c00c80dd09620dac0dd8253051201841f9880d0de622aa0dacb29009a014c095c2310322087a092c4b1057a0b040599004816b18fc5344079893a12f46974053809a383c03c80b5024a014c24e4125816a383c6de81b3071a0dac7a08079104e013466a8125065603e407d814512aa055469f869f02562afc1fc92371c82229c46c412b9e8204940a28e0f1b7a0e340d980f901f6255469f869f016a069c25e8079104e0134118843b011e373c39c8abf13c23c7a092c0b51c1e36f40d381b3071a12f47a08079104e013466a833d024a10ec67c8abf0256033401a8247236104ae19e8249234e203c1f7878914b50336066874304a504967078cd5067a02d47a08827215e31642b88e8301a102d666a8159016a0cf409290af092e0f9c46341259c1e12f40ac8cd5016a0cf46de81a703660e3403c88270876049400780150e860e048508941178d04967078dbd097a209c202843b02b2335405a833d034e06cc0268403019b269c76081e9011e02da05ace0f097a056441383f708761abc8178cc280f33aec4d44053941614ec29a8609038224a2026c30d019a15fc0268cd500a601e405a838d037a06cc0d386750cd21f3c4348125025607a408b84730f5a06d42a7901305fe26620dad07f0d1620a463f4125816a0e3403c804d019a19d443481bd00a615fc66a81e5011a41fc4f880f902490236046854e824b079405a838d00f20134066867510d21f3c33481a70366014c66a89f101f634fc414887f219a0c5205ac07900a603342bf804d02d6049421981e519aa2af460991890aae023453386730a9e0acc05a8c0d1b9e03642758c43063d05ae0d2818118110496029804d0afe04ac08b87ad024a00e40d88424824b15fc029804d0256045c03c80cd19aa04948c4412b8c66001a092c7ad024a07540da893b03120c7c6218ecf0baa44b2092c7ad039613040f486670ce61b3c2398f2f0256125a03cc125019a1a84029857f009a33541b5838d037a06cc0d3816b03d201e408e8007022e423c83f831f08063b3a03cc69b0d2627940ec907f0a9e374400a8079022e1c8c12e41d98d261a840c483150f5a18920b5c04d034e06cc0de869b0d261a8402980cd0afe33540f28c5d051641fc1838189062a03e407d816b1d9d014e066857f009a335402986a10d261a6c0ec838d037a06cc0d3822503ca317414582cf01f203ec0ac925314463c0424e800b067628743c342cf98ba0794350833906860c2406c89fb0b2217b48cd864d1e8a2da44518d4e85171fa44144225809a06cc066895509823d1402d41d980a6049625e8d5e80a733540ec83430d5e013419c912d0c7e21a406685df0f9e15fc02981d503620c2455e87830446441a029c0cd0af233540ec83430d5e013419c912d0c7e21a406685df0d9e1f3c2bf8b73044a3d9c184878303ca049401c80a500a5089611187210f05076602680cd0afe05640ec8573044a120469242258afe013406681f1028a07642b9857919aa0cec1128673051639e455e428b8e420332112c0fb01f207c489a9119097a18e431f8ca51a42) (ReplayFast.packedGroup 6 0x134035823119aa02cc129807523a23cb406a811b0b8218142cb83f10a49046e7038a45067a3c248b585051e3d02ce25e806b00ae013466a84fd0a6e0ed42e48e631c0e212c19e859f0ce245ac8d88039182d02ae18680571e5e15fc25e80ab158e2b6c0d889031faa307c54d40ab80ae40bc2bf804d00d633541c686710cca06f40d981ef011a2afc03c8251183e13048e8407ba31a06f4741407984b2094c3be923280d701ac289804d09fa15fc34986a100ae064425e8a2f00f20fe41f784030a7e10ec2ac8cf909c6168c23c857117c22b3c5dc8e1f16dd01e62bf804d097a28bc496806b09fa015c03d853f080602940558d8900f228da03dc4bd125a0dac035857f00ae335429f807a811f0d4c33e890e80f729145ae406b80d61a4c35080570afe013466a825901663b14047807a816702cc02b806b0afe08c466a85450166023e047806b04b200cc12886930d42015c66a89b11bee420c56d8821036e295c052827b238502ce03586a115ba40e2047c06b0afe1a6c3498057009a3354326819104a209643d584bd145e264c55f807b1666023c52f85bf0b8233bc651843a811f2afc5c88b9f16ca2b14451817680f71a4c35085051d8a0fac1ff8c3314be2e6423c880e80d712f4517806b0afe0c3455f8cf9132610ec1fd825280f31a4c35081eb132624da035c4bd0afe1a6c35080570462013466a892d145e06f40db806b0b061744888833d134e085c01989f905a242842828c3d1452125c2b880de80d724b40db81ab00f2094c0358d5680f3354c49681b70356013418586a100ae335403080330c0e1be403c833d0c2e10841f884bb14a61d9203cc32d00f501ae1298ec10d0a2d7a02bc11b01661a8402b804d00f2023c0d586650ce207c4035807704a638343f4406b8656355c129806b02921be208dc08f00ae06f420181f11c1a098a06fcd771e3d02ce02b804d0cca19c404681f1011e015c0d5804d0afe01e4338866f0cca07bc05981e90d0a0e341958ef1037a037c03b8d9d04a611bc3a18e4681bf0134338832b066e261a059c3370656052408f918f0bd614841294085810a45f45894085806200b45764079811e015c0de807900ee344a03cc08f00ae38343ee40578afe12f404781f1125a37cc06f81a500ae01e43f18d110c661a2c4934079834a03ec07c81f1010a34fc6e7860d0165015e02684bd011e37cc06f807909fa03ec07c857f03e20cdc0ac8145141242d47318e070d0a03744a08dcf15b6106402b89e10a2d01e60d280fb01f201342bf81f101222de408d832b141201e469f86628237046c4ce825902861a1208dc15902ae096206fc4bd009a15fc0f881c9204a414c0c080711a3e0cdc703811b08c5023e25e81f10afe0134047824d039a0cdc1c68e0701be174455f40df897a023c2bf81cd036a120c1b58cd516b9023e25e81f1009a03e407d808f066e381c5bc80df125a255469f858681bf15fc07c80fb011e051402683371c0e037455f815902aa0cac25e834103e206448e980df0d2219c40e581831a3a33944538b1b17522dbc5f08b8500062f7206fcb79109620248fa825281bb07c44c78ea6811f03ec25e804d068230340f8857f01ba19c433281a7011e2afc06f808d1b92292c0a1915881bf094412c8c1f0c65023e06e804d0cca19c404786a1011a303a047c0dd034e0134332867101f612f41a081f10afe33546d581ef00ee08c412c892709fa160c2ae808e81bb03ec25e804d068207c4118857f19aa37cc4e98ac71b5600540358f6504b2184c047cd6b13d90236267884a80f3094c0a48155204a01c4129404d9e8212f402640539bee39a42ab8775205d0136046805300f2335406e808f009a037c21184bb0c6e2cbc38684491cba10045bd86e5148a206440b8813069e207a06fc08d00f2335406e808f01be30f44a0889911d23e3c0bd40df811a31c4095804c81bb023403c8053009a08c40c886891a5e04941c680df042630f46338dab060a03442b8890f1db635dc59780dc842701e4344838d06d625042cd40df80f233540268689071a014c092823101be28fc16a824f04a2006413e840100ee20846df40df811a014c03c8cd5009a1a24092864d0322037c4108ba1161e2ba45be84f71511037e0f8824d035601dc493408f9bee0e344a181cc811b0234344838d104e01340298125096234bc03c8cd50462076475784a715c635ac66a808d009a014c0928079104e1a241c681d904623abc69784b1094e2b8c52f843b0366069c06f808f1a2107661fc83fb04b1037e026805300f202343448d2f01be0e34413812509623354118827d1b9e06ec571803d0a8906ee56f91c281bf06cc0d3821301670874493408d80f2023431f8df7071a47b44a18557249a07c4400408d80f2374466a8053009a08c4219842b15363e3c0468abd244102362b98675034e06cc33488dd228a1e9a03cc57f01be01e425e8053009a023425881bb01660af20ddc04d00a612f406f808d0d1201e467c84bb0376076403b8a4683b301340298079097a037c0468689024a33e40dd824d03e2174413c81d922de097466a822484bb00ec03b8e16837706f40d380f901f634fc319843b07f2096206fc07903e212f40c08df7071a09d40dd81c912b2373a046c08d01be023403c81f1097a1a84349869b1abe09740de81a701f2)) (q (ReplayFast.packedGroup 6 0x443c6400399aa01342bf805700a6000c003803b022e0ce41a186050c2a1abc2e085bf0152023c05981ef0b2e18ec0a18125143a088c1e04143822e0c2c7b8918d1a9904960b188b100162b6c56382231db5023e66a8057000615fc003803b022e0d0c02986af011d02ce0548053193902a602b8cd50afe000c003803b022e0d0c026861500a616fc2e0860506720e340358cef1b92287400380a902c622c40058abf1426152a054c11706163dc46bb8d4c807733542bf805700a6000c241804d142200ec1b5838d0806001c74583ed07ee326c05485ed0b8216fc4318cef1b923c845478f2520de302a054c00714223a2c59a403b99aa013402b80031422120c00380530afe00ec18f8a3301662a4a01dc0530d5e00ec047c4bd0f9100ee02b8003000e33540268a110c263a2c241857f0249000e0478099015207c402b857f009a335400185a5007637dc7a98ef10ff605f408c820b097a382c81286710cca050c350828b1b36002c1858f951109050e054857f009a000c01d8df71ea612f42d28ef1041607c43fd90250cca19c470580190026015c66a806b12ce0bec6398811090604965f188668077023c05481f10afe0134044803b1c0e0f6c262403b809a16942bf86af0b82082c0278a2b0df5000e606808f03e2014c02b857f009a335400185a3028600ec092833b1c16047423186710cca06ac0bb85e905ee002c433878717c505de14580f6828701342d1857f19f2131425d84dd09b2156c70384570bba165a01dc05300ae15fc66a803b09aa420c44c403b815207c408e8f93080a059a001c57f19aa30347c7808f015207c40298057009a25044c58003007613541058dab1f2621fc2f38e070d4200cc6cc84c523a500ee5c78b97038622644748b9b2106126c67c8b94800715fc0268125131615fc66a8c0d1f1e023c04c80a903e204b40298057009a0cec703811d098a000c0ef803b17e61a4434c86a1011a2c9a01dc1df16f203dc6a2890900760ae40358b00800706440d687dd0005023e2bf805303e20134054808f02863a340358a4b038d050e0548e8d03e20134054808f0286274402b857f00a607a40bf867d02ee003c0db81c7957e22620dbc6a10d321a442e889370fa2381a0bbc04d0cfa1a84054808f03e2050c0f4817f02fa2744029857f061a2afc2e8869f1c0e3e6411b414383be47ec33e81c6815312f42bf8057025603ec07c81f100a601340548341028605dc0bdcac7113105de02980570afe013466a86710cca01ac0d3828b1496494c1848abf032a218444b83b70e9232c444889511125050e07d804d01520d04606857f00ae04ac07c81f100a61a4434c86a11be602340d381e91a7e20a434f800b105902a62bf80570256014c0de8df3015104ae0a28142815306940de80fb01f207c402980570afe013466a868510be373c3068d3f0e8602a46fb804f1c0e0372054cedb1ea62c24391800b0c2a03da029c12b0e42014c026850102ee02a46064177825610e402981f1009a140433d867900ae33540bb90531a3e07240b386850066060c0be873b084e3e147a991c309aa46720bbc12b00a607c402680570afe069407c81770287050c0a3811682ef00e4280866d0d0a217c2b9860d22ba34fc0e78cc10122256a095c05303e2013433d86790afe07340e5816b1131049630286150121014e026867b0cc219b433c80570afe335421981cd182e049419c8343225a3cf42df911120523cbc0298f831eaa3a6a092c04d0cf619e421981cd00ae001c28086610cda15fc08b897f205e154409286130aba0f647348abd10c10496026867b0866015c2bf8cd5024a0c7c1ec918910c10496330866d11c9039e5708af9052e2baa059c9851015000e56d80b301ce2c645d38bdb1706000c5b640e795b604ac0738b11160e0494586412b975e2e2c5ba8125868e22a2073c4f301ce2b9c575800315c9039e065820281672c745eb8be716e22eac1088b8680a3094412c8051045d015e2bf8899009a015c280867b0cf215fc05981cd182e2af4609816b0aae07a40f880e70b4a306c06c9103079244647a2851d00b60c1a073c0570aae15fc606902f050502ce219805680e3347c829902500e102ae0a2897080eb362c55f406b8ce219940f74057861a01d425e806b00ae15fc0268cd5015602cc008801501ce02240e690b90ce21994337808d03de04ac3028603126a2904092412b8462381c2e4827f0a0a087c52b88211d5d039e0528abe816702ac0358057009a33540598abf15b619c4332808d03de01e407381cf0b820c74841833d12ce091c2f48f09146d039e2108562816702ac03a84bd00d6015c118857f009a33540c8828319f2137426c863b1c0e1f7c2cb86af076a180c49a87c304b209442ee86fb183e02cc09281ab0f9a030c0738ae9173e04ac58740e78462039c5798be1163604ae2b68714824b3a0c70c80e793ce449a059c25903a6075407391d0815712f403580570afe013466a8c0d1bee0e343e48fd5008202243578e070502087c7188821146501d625e806b00ae15fc0268cd5205e02ac03a80b31c0e046c1418281043e3f5208dcabf037a2b6a059c57f009a1abc2e086050efa1f24236866515b501d6055857f009a01ac02b8cd500ea2ff412382490bda17043be86171f5a1b1445885c280eb02ac02b902f0afe) (ReplayFast.packedGroup 6 0x7347d241ed907a3de491a41e3877e00c430f86b3078607540e9869b06ca322c80f823108d6001c00b8f730c2a352c66481cd03c6390c56388b083c708c400392270bda05b485e859105a6006c00e8cb4839b13ec21a8fa280bf005c1df85270d660f0c0eb81d51a9611ac003805f1c7622e41f4805b04ae12ac77c41c988d6001c359840f2032359200bc3bf0c121acc1e181d31f76005400b905d1eda0b7492f40318d660f0c0e98231001600c4114822709ba005400b828120b900c6118800b0d660f0c0e98d4b08d6001c66481c9045a005c82e8f6d04ee1fc427584e3031a341c01891bb243210a421785068393002c35985db0a3a1eac646863f0d66352c118846b000e00c425f91ba806308c400387f31082019c54a8a7d052a0a5c5398433153d00ae114874b06b6320a012c02b004a00c4538414b96462a8444a8b58807f00fc0a58100836f036453a41ad83ea04740f6400989d2090c00440cf8a1a033a0d5c23d0e3105f625281071fde3f120bbc03d0b4a142c25e900c82cf2f1400540ed80aa03b207bc25301ed04961cd91bf073d02ce0598e8282432fbc1468b76822b180467040e5808e26cc8e48e9081bf08644b840b3850e01ec7158d76811f258c09d40578b4a039433e86710cf61eec7058177036e023c001805701be02cc08a82d91c9a05f208ac4890d42045409082f9024a0f640038a5714ba2afc5228f1e824b1c340b38d8303ea2afc1cb81e3068a35d2090cd9b08fd0456177800b022a0c9c1928006822b0e5c0208f1f148a0cac43340df836e015c35080030b4a03947058177011e19ec2058e9d01be002c12981151e8e02cc41641158b4a0394705808f036e3a7402b86a102ee102c06f8253022a0bc44f98c91077206b481a85711496145208acef1070e0cea06fc2ef0fa635044d7847c80af16940728e0b02ee06dc04786710cca01ac02b840b1d3a0bcc4ed896718360e1c19e833b246e367434540578cf616940728e0b0ce201ac001867d0f762de40bb81b7011e199424480b300ae001c06f8ef1191622347d290dd06a20e1c84381e3001636fa06fc2f30bd20bf417d816700161e443c38a5d01bd015e03585a501ca382c08a82f300ad045633d80b301ca19f433887bb036e3e9444c40e5836e19c433d866501ca24d40928ef081cb19ec33885c10b4a199433e808f036e05dc0e685ed19de06ac072890b022a102c0e48d4105be04840058867108e2a3c792823b010504562d28a270cfa023c33d85c10cca06dc0bb81cd19de03940838b3d0d4202440d58be901663bc408a8e66839b18542038a8283930b6400b8c8b135e407c205871f19d105de33d8176824317242ef832d024232120dbc67b02ee0e2c33e90510cf602cc6c582a8835b19ec05940e581ca30f41b6851b08b906ae2d2835113d20064515417f9802262459b417d8032399a047c67b011e004c4f480b302ee05fc2d28a270ce219940d5811d0296075c71b81ad02fa05640b0803e835b0bec3f4414b8f5a052c01f41ab8cf602cc047817700060404202803e82ff19ec2d282d90026023e0bb80b30b4a19f421d81ab09b2023c16c8e4d00321062047c1ab09fa05dc059867d0876120c338836b011e0e2c1c3817f06aa01ac17d840504aa29ec0208c9a82ff19f40598177087606ac04782cd06a20e2c2e084fd0b4a289c33286a1080a0fb44dd8d3f02fe041c20b8e9307c211c4110417f943626dc3528e8b02fd023e33e86710b4a0b6c828808e835719f4059817708761694338866503560b647268019120225fa0d5c177016619f41f68405080610ec2d285c901661694513867d0ce219942ef8617091e0f742ac888111ba041c0478f530716095453d817f8082219a0bbc3f70ce216940bb82d70cca14140bf89350b9105fe1fc85a502ee0b5c2828671000633bc13d85c91fd633340fb4177871604961a880b3038d048629f8e0a8177002c43c40b38166170427e800302420e2c4df85a505b20e1c1a880990cfa19c41b5812505de0bec34682f91c4602ec51e8e8b137902ee74980ba824b13f41c589bf0b4a0b641c38351013219c41b5800b024a0d5412889bc824b13f400589bf01320dac4dd92530066094c4de40b38b4a000c090838b137e0b6445c8387144e19c4332836b0b92082c2d282d90b9224d46778a77024a050c17c80b30df1049604c8125000e2fa454d4125824a26f454e88730e450496196824e8243049400185a505b610844df8391053a0b5c0908017013219c4332836b02ee05fc0a183070d42179c2b18a05102226f20bfc1770006169416d89bf084204941c882d70cfa414404c86710cca0dac3f082a314c6150c05dc9bd0fea02ec61887990e9e05fc18d83b282ff2d84263417da0c20c1a0bbc0030b4a0b6c4df8421024a0e4416b8121002e30f451386710cca0dac18583a105e6259c35a800b02ee1f8488883431ad21e1c8dc41778df207dc7d8895c82871eac11541258006169416d89bf07220b5c0908a27024a050c177821704b201dc00b81f70df1050e04c825104a60c2c0308b4311bd049600185a505b610844df8391053a0b5c09080171eaa289c338866509fa188c4e684e30fc21be4059894f03ed02ce17781f715ba1c32054c9891641023e00c84192422136422a405785f60942029c48320a9013639c851e8077)))) (q (q (q (ReplayFast.packedGroup 6 0x19dc25b818f006a00f40098011001e049408f8bd50f59049612787231181047e8e78a490b4e049408f8626824b469c47586a30bf22e74118922a823f14fc3e8403f80de00e4154825b113a0a1c01a803d001e040409682750b8e31c4475816d239e098c1cd8465024a0d5c878803f234e1a8c2fc811f18ce22840a54263850e0e0c0fa8ca90d46469c56e84031d16233a0b6c03d04ea171c08080390552096c44e8287006a0074009800f1c5e05140a8827704f6098c1988383119e358c54e922702da3fc42938f0f0b322c848658ef884c70aa4131839a84f70aa4648839b08ca0d5c8788d1084ef46fc092832705a909d60808039055222741b58035007a003c235849507361194092835721e234f41148b471ac61c8c42688c084c711941ab90f103d1097617a82b303d1095e16082f503d109564888d8a84570aa4270826f23fa08ac1818fde849b0c540c480fb073608f635786650b82157211dcbc5057508de11b8089007238a460880d91e5a0c9c7c68ea6846f00e405788030202142c6b090df1a9108be1b589c6845305140a881e8804b00944528a81003e2aca113c6af219a07ba112c1010006401a111c4d709be176c642422196fe0e7a00ac015001e1d5450f8606843f2fec595829915b105de0bb8340843b01bc2d585808433194c47642158b4a015c2e54213826e3b42004c135001108462828c32841f083c69a420182b20404001897483bb19e41b08f3483a704744d7419b80da01cc6b0412382b2074a084c1b90c8a190485e40a3971e066c5cd405982120804111820500b2048c47585271036239c74488d080b301640848fbb046207740ea87b9213e08041108223043a31340f282050426028c108884f11be1cc41be8214842701640848fbb044231341094109843a313410c8ae905be0be408482310496087a111c53f0a32016411681098252080408488e7103621e42438a4e843f2a4c5be8b0f12ae2e8210ec3f9189a080427e8219043a184c40d821f0dc908766268d3504620872110c3f9044208c4626821c8443313420182011f81087e12580068433313410080d504323d1469984031e26045a10ccc4d04620fe410e4201989a14640968d270462092c10c8a93161e2e8401184f704021c1c368875f18422e441f48f3b1725086662685191a4e092c10c85191a4e14fc6268231043a07940ea85c7000624ba10ed185161d08662018168842708c403789ec842332841de86931989081e0d381b303d1080e20d840a83f307d474741ed8556095a016c02d14c201a20f1c97d1585074e06c8f44839b188c38f840a839341fc83d41af89f609620c9c499096903fe344886c81af11ac003405589e60a6420840318886379a015c459073d005e118846b000e00ac54e80551cfa00ac118846b000e2a7400b80550c3e3dcc01881e507de3e84359860903d6035c4e0881b116232bc54740d7846211ac003802b153a005c02a861f006207941f78fa10d6618240f591f11ee500c6015823108d6001c54e801700aa185491383b90d6617b406b80ff02da00c40c982bb0462001c0b683b9125608c400392271fe216644d58f7d14f9064e23585ed0ab642f42c88425010a32d2018c02b046211ac0038a9d002e015430480310f9e2512018c01700560b04118846b000e2a7420791410a4e14e42998fab1f8a00c4118800708620dfa07fc23108d6001c01583f91539035e00e802b046211ac0038a9d00aa185491385ed0a720fe40b68c71079e1d743da80d7088a479206bc017005608c42358007153a015430a83f91cfa004430483b90d6617b449580d701fe00e40c98207010503fe00b802b00aa08c42358007153a182400880d70a4e00c655f803081af38744e54055846211ac0038722805708c43598017039a0ee40e9802b08d6001c06b80ff035e005402a80590e86078c50781f9128a16a448083f908761f7445c41af84621acc0e9877f1f7608b47f791ee81ff1acc1dc802b0392332c02f80ff0efe3eec90340ff80061d3450c8e7d01fd035e11886b3002e07341dc81c901ae000c665866b096e07b206bc231002e07340e986b307720724316846b000e17b421784310852102c6b18615189a25e40078055035e035c1ce8357157e064a0f6c74d0efd00ae01580031add078e0ef81dd0d36273c34541d38462073423584830b110736118846b000e045c2018e8a839346bc71989e480bf181403585bf0b8233ba00bc3bf0462017c00586b3002e18140e486e1039a1bc43be41cd8a021a6c37e911118f9072635983c303aa08c402f800b0c5a0efc00b86171f4211ac0038f71081622c42168ac6802f0efc118805f001618b43598d4b08d6001c00b81c90c42102c8328429085a38ec12b41c989060c2c118846b1f7d005e118805f0016005c35980ff1ce60efa07fc621212647bc557405f802e0efc35983c303ae352c235861f0c12185402f86e1039a120202fc231000e017c28c8fbb189622e456388071136019c2438a9880bf08c400390ab00be2b6c52c8ac680bf3d8c80140319126311444840178d660f0c0e98031002e45941b34017846211ac0038031002e42ac3598d4b00be103c80c81c90c8e18fc3ad80ff217e2b1c0f6405f846200c402f846b000e0efc00b90ab0c2a1acc1e181d31a961a6c2ad836503c6387463d80ff03da) (ReplayFast.packedGroup 6 0x34a456d8657115d02ae01c80ab00f606c40528436815700e4912807b091e02ac24781bd036201ec01c83c30d221a4c48a81271d9232f2055cfff0679025600c851080970e3c025407b815601ec04a80f901f607c406e80e501da01bc06f40ed83be34fc6a28eef0e95037e072807b01ba02bc04a80f901f607c415482ab034e1ab406f899c81cb01ec037807b01ba02bc0728bd501d9039607282aa81bb037403d806f01db0a9c0de82a881bb01ec07c80fb03e2037413681a5034e227206ec0dd01da06f403d829f012a046c1fc80ba823702ac82440ed80f602bc0f8807b01ba0aac15085572499037603d806f01b9037e136898f023a1d2a06ec07b01f23b847f140ab830202ac03d838903e203740e589b505550376057807a815701ec037807b07120a9c03d8181012a03e40f882711b9e18343a1850280f7025407c80fb03e204ac055807b000603740c089d11a7e037c44c811b131e2f547ba860d09061c8c66340df870a3aa206ec0ab012a04ac07c80fb03e203740f48d3f0d3e037a06ec07b034e3aa40c181a70352000c03d8095057e03740ca90d517e103760c181a7034a06a400180ab13c6087a03dc0f900f63b8405581c102f501ee00180ab012a04ac07c80fb03e201ec85180dd1a7e08a4072816b031d037606e80df8236226206ec69f070a08dc6f6407b82b202ac04a812b01f203ec0f880df03d234fc44c811b00f603744178c5d0d3e15845ea84dd09b2013c23d854100161e1a06fc1a702d6037a055c1c701da02ac04a80f901f604ac0f881a703d234fc0018f8b217e242405d41ffa3363ce441f41c7812a03b405581c101f203ec09581f1034e07a469f84dd0aaa13646c9836b038e0e142cd41c781da02ac0d381c109ba155426c8d9300060dac2b2894c81db025409580f901f6155c06e40df800606a40c08183057e43545d540ab913210cc55e409583fe02ac21a80ab085207fc06f80f901f6051405581a91dc2071c0aa8159012a07c4205882f045502ae0e381ff02aa02540f880df0156085c1268a0901da094a126c96904571a9c44c42179c1e07fa055c0ab01bf07fc0e38642815707fc0a280f901f607c469f80ab01be0eaa0e3c1ff01ca06f40aa809504a62f5470782a9038d07fe03b809504b1066e6c388f8812b01dc2018f970a7e03e407d81f10006171c0cd8331201232846558cd9133a07041c2869305aa249c8e98279012a14f448d8d668337149c0cd830b1d01066e0cd807708063e5c0f88cd9124d066e1f7853f00ee100c7cb81ff03363b8c46a805883ff03e407d8d3f03e202ac0a2824901ca2824486889d1b85066e636897082430484591418f8cae227a0b6c98319b5052e2ba87e082530a1c7d241258906419a08fc2c91359028614880a081ef0c2c63f40e582a22552046c4df045a13842d2917680bf066c66c404b815e227201fc0891c8500761cc8003072d004636f86e319621f141588e130b19003e0378039007a00fc007801d113a0e3c07d801104620c747574011871e0a1c729400f807a00e444e803f03820aa400e81a707120e3c07d803506d60a1c007804b0a7e00440c48fbb0e4641ea008c287007222741b5803f071e0e240d381c1003a0aa4025853f0a6600f40d980130022003c1158285076204a48e7853f01f6100c046816304c2449a025c03d007203ec01a801304b23a2c75781891b16393c63381631dbd007601c889d007e06cc0e081a7071e03ec01e80e9003a012c15480e500be123c30f80f70672097428485ac81ef00d4007832d04a60acc35d405f807200f4025889d007e00d407d81c101ca00741c7840313190076037830b0072227401f81b30382069c1c78003001e00d401e836b050e007400982a901ca047c07b8fef0b8e18443028615081610ec674805f093e11dc43281e880bf017c205411f9926095207bc03d0006237c92088ed2102194c6d140e585520e2482440b78ab6157c2d4408d807a469a02fcd8b0932017c1188cff1539017e4239267023e2c4c5c08bb715821da201fc039050e00d401e801d00260044007803f020201bc154808d1c5e051405b91a71806362c137863d00be34bc7d486a31a7237e423e83ef089e443202fc06f0552362c31e8499180609bc096889d07160e4414391f70ce2017c0e680f719d225841f183af046209240728989160503965898a97177e2ecc27980e481ef19c423087ff09ca13f420580f708ea421c118811f16262edc5c081ff0b3a3c64223411f879a26243ab8b0d23aa2c6207bc06b149203da05bc03d0072227401f808d1c5e00d433586770cfa04041c582870026004400784b7234e063c114811f024a0cdc44e806f055202dc5ea826f10ca094c29e87cb0bc21a8a092c06f055222741c8833b016e09bc43285a9193d047e44e806f065e02dc43287cb0bd21a8a046c039113a00fc080806f05520e2c1c8836b006a00f4008800f023e300c6c5826f0c7a0494524814b047a19c4046806b16f20964745822d0bd21e1c76f414b824a00e4037889d07220a1c01a80131a5e3ea40a582171b5647f426d87f8829700f446a91ce824b01bc01c889d07160e4401a803d049e1c8c75781251a5e3ea475b4125806a093c01c82a904de004c8fb887f0499047e01c889d007e040403782a907160e441b5828700260044255867d0cd6)) (q (ReplayFast.packedGroup 6 0x404112902f1ffa0a120bdc1890d42346c28e80f682ef374c2c74173807a05da0b5c4010c4d04f632d895e821f00f403d850a81ab11941cf4097812e208a05bc0b7050502ce0e887250561014e27e861500a6383c20180d5216a486c11883f9021e02cc78f410f9c0e232c35140d58c2a014c18584030a4e101c0878eab24360cc406a410f80a607d40ea83ef0c2a13f418584030a4e311c06a405380a6043c30a8e0f080613f48c68fc307f21c2c92a4053821e185420184fd1c16171c70381cf0b46014c2b8833d08fa075466941119eee2b82087c61508061ad411884fd0b92168c2cf83f907de11e436d4109a38e16f409a8e82818312646c5403b8076213c235803b10360304080810911ce121c26487970f261ccc658810f066604f4468811100c204cc2eb820521090446235803b10360304080810911ce121c26487931962043c09e88d1074e044474c413d98d23a1c46182050561043e235881b0182239c243810e8213206c084830b06663a840b588888213206c19181091036043e26487991862380443c4109903617b41188109118631a447b88e7090e13243cb86ef027a0194579840307da0fdc57b8aef11922bb2084c23115d2206c2f683a902121c943e282b1055e162c2c6854909ce143c47384871ae637ac0b9817504d214c435e871682131e6c37184c9027202fa060c46b103600ec3598109018242b441d8067017e1b7c3b8843f07ae3b343fb40c1821200ec2358101103642b443c80d700ce05ac54a819701810426235881b007604241c38383021e05fc78b88b7098e1e646188e01025e05ea0bfc03b08d604241c38383021e36e4476410f90ba20f4716856f095606042694109909e042440d817f11b6206c0ba83a511da23441c8810f1132027c72b417f9bbe1e7c08488db02ea3fec46841098652123c808403b8d66352c235881b23fe00ec1c988ed021215bc44c410980ce0f2a01dc1f3030a0dac1c283931d1e219c447803b0ade38b43178e0f0a9a12ac445810902fe365201dc8671106223c1d286310ade38b425589071b0a33c410687bf081a120c0b1809907ae173c01d843b07aa315a0c2c45f066621e20c0cd8f02ff1034483417b9b72219a0b5c06701ae29e20b3c5d3062e17f2097c53f0666451a095d0af00f6266a093d19123150366042818505be29b4005924505de0f3c54887570e52067c73640d180f63e72039c20508a1017e707812b00de049c6508f8b0d663cd402f80731f8204bc06840738e1a350c224405f824e3284095806f132e3e2c3478691077a059c03d839d00be01cc1b4896f1d5901ce2e681d301b20c1c6488d1100ee01cc6a24167824e3284359812b00de3f04068806f1f823cd454d824b0891049e03781f51f82075c09581270146140479a86f11ea21acc7f58050824f01bc093412f9f8208c4224840124a2461a095c06f243e1ac4650812783ea3f040688125880e1122068c12500de10ac068842f0866107c09381af03ea234c66c8c911ea2249a093c06f1e6a265c40081af1d5a3e1c1188a25100a35c4348825907de2ce451190d502fd049600186b11b662012068c1af01a215dc54140d181a2028c09240d18d660342092c6b3025d047603d81b4814714fc0378f350006029c0ee8e7d243e047409286a1106616940e28ae90146213a092c53f00de3cd4336884a823b14fc0378f350cda212c037853f014e3cd473e921f0856000c37882310d4220cc2d2810110063b8c6d58ddb056a0d8c5e4411b80f63f1a07ec07b03b503ee03d80fc8023004405e40f98a1601ec79640ed82a207da072c07b06e9037e03d8fca812701ec04940dd8b5e2a9422d40d5833626e46c388fc81a33ecc31440cd8562386c15740ab82a2051455440a58462059a02dc7ef0966208a026c0d1009a016c12481b1034a1d0c12380ab00f600e4052801b1d92033419e902d01aa086c1f1854a81ab2c942a540cd80f606c40d2805b00723b24068804d0006092412380ab037e0cb406a80cd09463bb2068c0ab037a06c41e1869100f600e47648c3f01b9016e05780a500b6034400181a50362181c01c807b07e2108405581bd037e03a4185860d15be3b6404a84a311f60dec1ef40d1834a06c4303803900f606f418583c30d22029476c83f301a1016e02680ab00b6037c1928333037a06c403d803904a60f0c219869301ca02240768c511c7e0fbc04a8fec81db02240de81a5213a3e3414040e595b6291206fc05b009a094c026853f007201ec19e80d59d92014a02dc0ab086610b405991a6809b02ac0d881a500f61cac02d804d085a029401c8f2d08161ce419f8ec9185e33fc602404d80b606c40d2807b0e5602ac2a580ab034a06c403d80390e723cb43bb8ec901aa40b41f18cff009a3a6c19c86b30c42000c7f7405b814a02ac01c805b0c12037c1f78c5681bf01ec06ec30b01a303a44738ea11035016e216805b00f60cfc01c80a5037a02ac06f83ef1a961a4462b80dd034a06c403d91b101a20c6412e82a681bf01ec1a140dd850e10cc0de8adb01ba3f7c2628039086602ac0de807b01663b2411b812481bb06f40d281b100f6186c05b84c5078642f4585925e815702ac03d8497015e01ec3908617104e187c30e8483037a06fc0d88039080a0f0c06e865711fe223c852883481bb0c2c1968253084a) (ReplayFast.packedGroup 6 0x4d464a402d805e2a7c5cf802d17c201b4122840317d501b60168be115f200bc54f8b9f026600841fb81b90ec21b4c79d83ed179900b65cf8af9005e2a7c0108483005a2d5c11c87810d961c0459089d5050e07ea016c02d179a2e7c03683ef15f22efc0178a9f0a460174241813300422fac2fd814f091901b6016804787ca2f32016c48315f200bc54f8b9f026600840238b211e6e08fc26684cb09ca078453f802d13860b8c14386c917b6275435c85a30a323b4c271846112c23e44071841514d62a0c254402f87f600bc0de8bbe805f0fec482806d00ee0fec0968af9037e03740ad840700162c845df802f17c22fac471875d0f1645fc6318b8b196e0bbc4bb8bcd09ae071c5f78c190fa61fb45ed87b319da04942f685c4838f17d47878cf51b721f1a06ecaf907f62efc0df8be100da01dc0968b9f13b20fd480a8b8b164213e41198f5f1eba2d5c06180dd17b506fe0b0840913b106f6003823111dd06ee6e38bbe83732efc57c802f08062fac8bf83cc836b00a41cf41b19bc23162033c82300ce21f20bac50f141905c609c81b081ab251c1e940818efa24fa03ec10103660352031c3a9099217bc6f58d8517f236b43c9879f00c6019465882af0562152403e810b0102028436a410b9ff61b1c4a4810b0e2503360228068814305d40b880cc80d3152403e801f00d2416436486cd18821e8405082c71e9106c602f80e51f523eac90341af871206320d3c38b03cd05f625984c70f2a1ef437a87930e7a0e941a68175034618c404d865d0b321afc363417782724472072c13901ca017c82281b906161a242558177090600ec23341778272017c8228fab23dd05b60ad803682970ccc06b4139827200ec2df85c100061abc42788df02960dac1bc836f1132236c0bb805f0d0e12ac0b64177926a07bc57882731f6505b667788c30227044c263414b8076237c001884f027216fc2e086af0c9a326461284ab095e1d443a4874f11d21d1c65887c1029607bc67789c51b461634461843d013e139c3b782ae829717747fa8fb2827300ec46f8003109e18fc46d836f0c7a23a42578c9881ff213c07f88da824b015c59d4117831a05b2038c07b00e1021e03d808681cb017c7b140ab80f631ca04ac0ab0295004e0098094815701ec05540d184861f6205bc07b000608942e3828316ce41d415f404f958627bc568402980be07c403d8003022e0cbc19b8495009e00dc37380d101ca00a405780b700560afc56d91a881cb013c00181f100f604b46ce923b124200ac18940d1822e01ec24a81f10dce000c18580e50056101c92e80d0822f0c2c03d88df1f6a101c24886a281bf383406f40fd80f605a2059c3a905ce0ba405940f1807622aa051c8ed1b72213a046caad163e2c4c3d88b1480df1ac4687405fa45203f4215806f0866383c2b2808d014608c472e80f10a4e0fbc203858f0f8a1e6c08b805f024a22ac41e8177033a131a092c58f0f8a1e6c31a84c9090a027c42a88570ea624cc429411795922b145678ad7159629cc27a8139098503c6553885b116a36e404f8ac9159e2b4c71c8ad68147383c0928116811b01bc4b78e0f0de2069c79a866d014608c47e0811711ca01b4005808d01e1028e03781a700be03f421584331c1e06bc05181b1063a05f20d8c0771d3906be44288671b9a20ea0d3c06f0de203f4215896f1c1e00ec0d38fc1022e082c2038b3d043a137486e800b044e475a0d3c6f11c1e028c59e82270a9903f603780030a9a383c217806f086603f402f85651fa220041b58da3105636120d2c00f01f1067e0078102833711ac015419782a204020cac07f095a33444fa8412831f0ea437b418b801e389c00c81ba83130a1c52840a981522efa0c2cf5b00d106061d2818082fb2e4458781c91d5e262486b918882d700bc07786e90eba25b41e88bea82cb195c476411b81b600d408d8ec882ab13b41208212829f1184674414b809a3b5209dc5f70f8d04662b788ec821f354475e40c58086031435b410d8ade1f92083c5fb11d503fe1b78c2481f71ea4685872705ca0ac206ad02f086d024e03d8c2a812300f401b81f10a1634f40a7815302a20fe4111880303b208b453d8878806f10a407d8e0f066e0cd4049815907f200dc8f78fa900f610b40aa803d1c1e22b406a80fe806f03ec049807b085a0f941fc812b02b2055401e8337066a383c01b8d3d0852141430886551006080c0c588ad01223fbc2e584d3226219bc3ce8865056e0e7c1478866812318147078091029608f415540ff9c1e1a24155822f158e464407f4093821a125437380fb066a383c01b842907f20fec0b2809323de3ea4068842d0ece0f5448c40d1a4760342049c10d092a0fec0b283e50f0a04644b08093092a0fec66f83f9050e10a42f68585021e041c34e410f8a0a05f4269410d81f60cd409683e507f20fec08680930c0a024455a839f16222e945d68a9523221f62086c0fb066e0fec1fc8429092a383c8f78fa910f223b444c856f160903ee24a80fb07f605a207dc10d007a03ec32a410d892a0fec4694037821e0b0c214810d092a382409d816b0616383c19a80371242393464584df09b6013c2498ec313be134c64c84c71e4e1cfc479416b82d605a209dce090275043624a83fb1b39042e085810d0d850476057811c830305d40e8417f8a0a))) (q (q (ReplayFast.packedGroup 6 0x348a017c05f027200bc928803181323a0a017c405080604e470380030202009c02f849708c2120c00082870ada0a6c149809907da0fdc69188df02de0384555918118ca2dac62d906d18bd009e25580031b62213a012c4a100e9005e3a4873d0ea21b8c05f80bd00d2368a007c0990002001c1fd83f1080e091c118800f23922ef45898a2d1695003e04c90e70119003600783e5002e04040a8800f007a08040298859115a14141018105018600dc2e3864d0b92167c2d08591125e04ac01280e90b66383c1858001005e009c00f803117be2f2c5ec8bd100fe0032018c031162a2c6c0678b18804f2a6401389e110ca07ba018c4e7048604fc4eb8547178500be02985b31c1e0c2c5698aad156e29cc09f8aca801f003c029801710b200ba007c031004a003c44c4031802e04040a8880308a600941008e0f0caa041407c81df01b622b401a85c716f20f8c3f58c590d221a64018867d1a920aac1b2833b06e608c4910403582a204e43028fef0fd500c621d85c71c0e40c420c402f8402102a00bc0030b8e01341008053005e47fc7f58333002e0094430402f809a009401881b30006171c03d804d1c1e0c2c01782a9003a03c44068763214a43544338649065a306a018c04d004a000c2e38e0f00f60134100830b055603c440687631f6a0dec85284ab21aa22c49108c171f920352017c0030b8e184403d902f04b6383c01781c1055602dc0188c1b011e0d7c62e8934806300bc0e0825b00f640bc70782ab016e00c400185c7035208947f780250402014c0c68d1d06ca1a6c7078b3300f640bc15582810002064401a82c104ae2ac4118811700722ab45898441162d00e64c48ac900aa2ed201ace0f0556079480f88b1234d00c628281731ff900be00185c71fde01ec0178505007a248c2e58425056e354a017c2010006171c70786050c2201ec7f7902f004a014c18591a7005e018401a811b02960fcc6ae402f80f6362c0c181cb1e5e40bc2058d8b19d237ec0cf81eb14721282012c20100a6383c1438059157e2b1c012800300f606cc8178f2f0b8e089472886110c0a1df414081eb1eda3a5426088e104a63d148218e6a804b383c01288590b7900967078ac7157e014c4bd828700c200e401786910d321a843028031101230a44c7802523921f5c3b086d3020204b4703828113fe10ec0f482b31bde002c0c284750af900be01c8197005d00e60a2810080631814350869900a605441dc8079068500be7078287157e2b1c4c78a4b00d6272c1cf4009959e2b4c5398009157600bc0d586d315ae1d843eb8023159100265698a7312d600245668aad1c2213444be8ac50fa62b0a004c0cb159e2b4c539896b155a38440aa800912fa2b1456b805f1586008c2d2806d243900be0058abb008a270a011c7b707ee10a41fd896b0a0a03a4215852703da2ab4708821503c500861fb8448800b2ae4218816480032c840028a9f000200840ab800704620ffc0dd402197c200845df800507f62a7a010c005153e101c0108b2117d6276435540219642001454f800120421ebc4d287570d720fc48e2400580422c840308b05037632540308021000a09645cf8b2103c2008c5f5800109061dac2fd81791d3a2d5c4758bcd00ba18b45098b3d0bbe062a002c00517c200845f5802f17de17d40008039164207840308b0502562f6c0188046805f00e40028be1005e00840308b0500020244143807d157d02462d980390616008459081e117d60004074813f008d01f603e809104a634a40548fef0b8e248c15a8094815300f4001886b01da1952048c5050122171c19f8df50676381c3c386b10c721ffa048c0910fbe1844080902f0672309c141407d8256316403e87870122058a04ac0910fbe40bc140407d82e600f4906832b00fa05fa02cc0411ea900e65908bbf004201845828dc6800b00840308b05164206ec000815904022fbc01c8287005e2b1c55f805917a643a45f38ad5164200845f5812302562e2c0028bda80b300840308b0516422fac0008cf918920d145c589251b8e1bfc5df87291e8a030c80b40398042018458280a90072106c5e94039964200840008061160a05640178ad503c23da4208402f80420184582842d120900b60168ac7157e0a1c020801d1f1227ec19283290d2900861fc8bbf120a00bc5cf8b21134a1d84384802107f22efc482802f173e2c8411a8b5700b214644d2875d0f6a1d84384805317de2d04118800115aa29545d78039050e2afc0db8b8b13563dec2f6864d1fbe27fc04a82070566299a04ac39d073e0d641dc808a80730fe45df8f0f164100be11f8b20805b013401c828717ee186456d4021964200044ee8094800b249406981fd0dfd0006016802117d62c84000805317de2efc0178a9f15f2371c7878231046a2d5c06e8ad5000a04d40688108800b31843b086ed1e1e027c00240dd805a00845f58b21005e2a7c57c8001177e014c5f78dc7046a2d5c78782871682037409a8991203606445c588b9191103760178a9f000200b40108beb00a62fbc5df8af91642371c11a8b5704622f84068c11f0c3e083c5c5406d80820e82010c001177e2c840178a8b1b8d0006036802f16420fe45828beb15f22a7c0108c870e0e1bac36880d117c200044e140d1805e2c841fc8a9f17d601b406883e7179901b657c802f153e) (ReplayFast.packedGroup 6 0x26fc66f812d065e0cac6488695123e23c415d8083054a230c79580451d4608245838ae10f42097c2c98595018a1adc0638d0a8047149c08680d90149004e0038005001a037c143805f000204b4044803f1262004c61180250046149c01a80310b32003c2b78d0915d9008e096800d000a001c0b480df050e00fc0098023001a0a1c002800702d2009406f8dff011222e466f8d9d00520eec1dc8055126e332c0514029800a21ec003402581be45bc6488f468047207493480d922dd004e0068169000a001c06f82870026428c1cf4013800e001406f8287007e00340b48053081637fc45c809906d619c40e683e313ee2712002c01300be2b1c56d8089050e001472a8431010d0016009805f158e10b4002800d02d2014c0738001025a10c4011400580be00145634013801a017c0738adb158e00040968287085a004c001912f0862100c011c847024e0a5c58989fd1639004e02f8ac70862017c7948164801b01ec006805f050e2b1c7158ada801b0a1c006807b1475003602f80070806001c0ab814702a62afc4c781591c3200340008287117623ac2fb8ca9183a3ccc61483f70049003e2b78836801b001c0068617001e11ac09c840300020f6400982590ade223a009cabf000e003430b800f077e183c6b8846b0272100c14380d708fe0e741a88359078a180c15a8050801f003409c80070806185c1438ac7157e386401591251e96180c00789b104a1003e07b82b502f50036003800d092a009a006c03b183a2afc56385ed00020a1c7a5802b008e004c8e488a309de043a004c495000f0a1c006800f00be001c0cd88eb000e00a401680232392228c0048c1d1d0604b4000800f0bf2210c19883271fbe04a449c80470eba406c3da91c700f615bc0348e5f10b900a60168009183a3a0c0038001001e003414380290bf206d44214029804647244518009183a00042778abf001e003414383cf0eba1ed475e8f4b008d008e0048c1d1d0600040118007005207d40048c1d157e3a0c000800d050e13fc47585f910860cc41dd8c791fbe15044d183590c4500a6003800f001a0a1c0168401073e00a407e402d80123074741800100473b7445d400f804e0a1c004800d00be003c8e48039183a3a0c47585f512f60004277864d080216f40118047186a471c1f4812b20ae1a8a011c023005900e602f800308d61abc2148220805b017c00780392391003e006802700be00040048c1d09de2afc001864d050e228c1e7875d0f6a003c2da8599008e3d1c0378023801a009c02f8abf00060a1c0208f47064e3e22007c05f0002002460e8e830bf2210c2f688a309de0f3c3ae87b5157e19341438f571ef61644023804107423e240d886a280130024006c05f158d00260078009050e017c0168053001a008c0cd800f00be00b4029800d0046171a01ec2b305c1008e8e38001001204b432681390cfa015c35480470192008c8e4816b18c62bfa011c21100460a640cc8b19027a126c20d8b16805b0a1c0078009005a01ec026839f02720124282803d08a636243514049850e003c004805f157e00b4026801d06b201ec87d839f0cfa04e4024811b1dce3a72026c00900de2882024c4a51b1500b6007800900be38640008169009222ec2fd802d050e23ac09c802a8093471c0008009025a0a1c20091c9010a13c41e787610dda012400e804121b6011a024c06f08d601dc6ad402d801211ac0008e19020e22ea007c72f1d06435c51140098906017c003cac7002600048e48e83000e38640048aad001e471c09b809f0229003e0048aad002647240008e8319c21d743da80071c3213c455f8027050e003c60e85f91d7a2c3402089fb073a13840e080e0801f00245568013239200047418ce10ec21b4c3ab8779000e0164007811b07e20122007d1c9050e3f041188e1911463a0c2de8e9d1e1a0fbc58a4009800e004c1438fc10462371c8e4400780264724000802d001a014c8e3800f0532002400382311b8d003e5568027005a003402788350b8e04242f6800e805b3a0c00991c9183a013c000805d0b7a30843ae87b5005a0134034c29921a62b0a026c02d009a2c32016c013009e30748e48e8300ba01a401681091035013600991c900023074741804f00ba16f4026864f1ed6471a034d1c91d0616f4610875d0f6a25ec20587e512a608c400582430b3232dc586405d983a001c38582311c7225ea02ac249189a3f843f48142809f15bc000404d800215bc013800100264724026805312f600348e388a30d520f443ac86bd0eba1e3c02780090332064c03a404f800e3ad411883f102ea2684679404d802647243548001004e3074329804d238e20d40c481090082001c1188d18809b00043548c1d0ca6004c8e488a31d060f443ae87b5157e01344bd8e3912a608c400585990c5634c40db8a90809b00043548c1d0ca6472445183d10eba1e3c3da8abf005a013404f80c1096901360278aac808f2c3414c8ac280270fdc1fd8001004e3a0c1f2856f07aa025c00981092135004e009810280730a1c0ec8552806300c45c0403796320a345b6403594da1f9a018cb0d1522371a017ca851619009e017802700be000c14392510d5e04e401d8b7e805f36b4001805f00020a6c013802f006a00ec02f80270132494401883f7087610347254035850e237c5bf86af24a2)) (q (ReplayFast.packedGroup 6 0x7600988eb066600648ff80250e4a1f14158858d040a149c12840138032004c025900906620e0c00e80250e4a1f14158858d040a149c78140258f36377c427401d802a00644228a17117d004e0138a030f2632c401280190916409c00e84b3002600a600a88c2804f006401290270c9a005402f881300b600042638ef90f2632c401385f10025009600c864d00be0c9401288150002174c0138793098e016c25c8ec6804f005440983a90032001475987a5102e19441c18112804b005424580631185006e00a801b1179007600a80631089005600c801d002a012c00fc4ab0032213c25784b311d223b431e8eb0802b0064012805f002a02644128da7003d0056012801500061a7400e401f804a000c07f88de802b0064012801f034e000c46f805f02ee23ac0138751076e30941858311002a0dbc05a88cc804f009400f801d09561d1c6e5805f02ee00645358a310876061c10884b107aa0e8a012c025109e009c2418019003e0074255811d11be017c000801d004a23b432c8c250e9e1f043a887470dc6206c4e2843d017e01940ca4027804a017c46f8019003e000400e84ab1f6a348c185836b0cb202d4153885111ae09ac038830f2065009646f8db711d9007e46f801f003a12ac00c88790042213c2bf89e3015e024c1308faf1035008602f8db7095e23b40bb88e8803f237c47588790a5e0c6c740401d80be006400e88df19320dac010801e803b007426387990f8221e401d8e8511d5008600e801910f2003400590230159003646f90811932003418d401d803a31a446f87db061602d200ec8d1003a237c64c87db06d60c4447580e506d6006402f801f854e09ac1b8401d8032007400f8021001628d47f94021898e1e643e08c3110fa3a1405f88eb08d6019a00fc019003a012c2638799003e20e43e08c311d0a02fc475846b186d007e00e80191bae131c3cc87c118620ab400f88751d0a3804475846b102d007e26387950f7a1bd43c9873d0c62068c32f81a10e820d341bb87fd0cba02740648267058a1c7438d86eb0f6a03cc2dc801b80361cd200ec01d0042442c00f4023898e1e5437a817d01d60682010c0191bae131c3c9902303f223ac2e988ed1d66236a00fc03b11d5007601d8205055a23ac00d881b06623b8a00dc5d3074e131c3ca87bd0f2e1f5439986ef0f26122c18b8917028229940b385ff0b320324032852d0eda1c4c38886eb0f6a1cb407a85bb0596290c32f4019800a226200ac30b11d60c6c1888839016a2122004c4c70f2632c43cd879f189e3be46d78d791bb20abc158801f123a0d241a5818f04ca002409885f306421cdc4a440139af22fe470a82b0801f208c04b848b148223aa006c36b01c9002e1c880e480130ea405980fa800f12cc77c400580be000400280270231001600280150011001602f8001000a001c0098018800f002c002806f0b8d0016000856d001a00548e38abf001607d40038005025a0a1c0a681610776292c4c789cf14de276c023800f183a381c77485c68033008400a800d0aca15bc45d8843238e307409d91c88017001c2018015000a0a1c0058abf1c1e029c0ff907e8017002c0028287003a0d44006812d0032303c00d8b790a4200840e285b680370014143801d06a200641ac8357000e349c045815d21b1006612880ba80170014143801d06ae0d4400a800709060034096830b1c1e057c0a681610d4a00048e38a6f0ada011c0078c1d1c0e00f4129800b083900560038483013236b2009c403000f001c216800d050e001c02f8001002600cc00280150046006400d80890222420c6bb812d010a3c8427883cf0ec21bb486d80250c9a00a40908057005d00a62fc87c6804b0a1c003805f0002004c0198005002a008c00c801b01123c84278800d010a35dc08883cf0eb21af43b0870921063afc012802900ee00042788287002a2f14041897312ca101c58f4029835a0e7a012c007002600cc1438005002a008c4388019803202ac4df4023800a001c00982870066287c0a4815b0d0a02c4001842d004637fc0e18191133e017c000802516262eec279802904322f02014c00d15da2c4c00282871496014c3be808124b600f44ed800b0895009600282870026056c0a480231496001c6ff8033002a1a1400d80c30162070c001819100c2017c000800d025a0f1c2788085079e1d843ae86ed0f6a03bc57080250efa171a012caf5061602641b58afb0ca627bc57380b922de0c9c47f4023800e004c0198287000a00540a4815b0d0a006c06180b10322017c000800d025a04440118121085a13bc3878f2080470a1c003805f000a004c019814902b61a14058800d0002044400a801b0186000c0c8812d00a605ac790816d0b8d004e143800700be0004009800d02d2008c0298f2509ce35dc5478005004a3c8465d87570d72037c66f842108623c8c72c88b9137e3e1401b8de71816337c269817100ae2de41f189f7123d009621680068047001c2168013050e001c02f800d000205a46ce80df117235dc54781211e42008c79284ef010a0f3c3ab89bf025a00940148ea301061464124822c805300042b484ef001a04b41188bc50476020c65688c31e56193c1048b0d1baa1e82012c287000e017c000800d0ad2004c0b48d9d000a037c45c8d77151e048479080231e4a13bc04283cf0eae) (q (ReplayFast.packedGroup 4 0x64461800311da36dc36b884f184a0edc1b58371001212ac4f18f15034a06ba001c019000615fc42740038006000400388eb1c8a005446180770462237c002800b001a0dbc46d800f033a044a007c0771f2a0c2c008400d992e348c6128a951e8632cc02285fb0a5214b400b8e60801700544618001000e23ac46f8c97000608c400c800506d60e2c6918c251e86236c3a885fb0a5214b40c08e611c06010c00b40078002237c00c80e50afe0dac42780211931000e00088df10f2000c853800d109e00844754001803200048118006800300044764007800e000400c800b0722208c0078063012e122c09788ea8017001c000801900be002c411800f215a0a9c475825b1546280a007c0011046001c43e806705da41cc6c085ef11d6235c29386b30652003a005c019000e017c80081f3054e096c15787250f36007c26340078002005400c805f118a002c1c888eb000e204c1768a03091621bc3cb82eb0faa22f400d816709561b62003c019002a000481188c48003001402f80010ad6159c01483a9003a004c2598ddf000e36bc6bc87930f3e376404e809b19621cf405082af0562042c28780cc802700a40098839004a1c943e282b100e6163200ec04b0031004e00a8019002623ac23591ff215a0dac1c1801d1026211445f84b30045) (ReplayFast.packedGroup 0 0xa800111be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29913 : (runProg 6 (evenMask 217) (s29913,get4 s29913 0) p29913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h82 h88 h90 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R (R (R Z4393 u26 26) u42 42) u90 90) u106 106)
  have u81 := (R (R (R (R Z4394 u26 26) u42 42) u90 90) u106 106)
  have u33 := (R (R (R (R Z4395 u26 26) u42 42) u90 90) u106 106)
  have u97 := (R (R (R (R Z4396 u26 26) u42 42) u90 90) u106 106)
  have u8 := (R (R (R (R (R Z4819 u26 26) u42 42) u72 72) u90 90) u106 106)
  have u39 := (R (R (R (R (R Z5559 u26 26) u42 42) u90 90) u103 103) u106 106)
  have u48 := (R (R (R (R (R Z5568 u26 26) u42 42) u90 90) u106 106) u112 112)
  have u56 := (R (R (R (R (R Z5569 u26 26) u42 42) u90 90) u106 106) u120 120)
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u16 := (R u48 (R u15 (R u8 Z767 8) 15) 48)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u55 := (R u63 (R u56 (R u39 Z2814 39) 56) 63)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have good : Claims4 f s29913 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4932,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z888 u17 17) u26 26),Z6416,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u100 Z1860 100),Z7759,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z3099⟩,⟨⟨(R u1 Z211 1),Z5245,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1072 u81 81),(R Z6754 u82 82),(R Z1072 u81 81),(R Z1072 u81 81)⟩,Z2241,Z3224⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5838 u42 42) u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1388,(R Z7183 u82 82),Z1388,Z1388⟩,(R u113 Z2572 113),Z3489⟩,⟨⟨(R u79 Z647 79),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1525 u26 26),(R (R Z7491 u24 24) u88 88),(R Z1525 u26 26),(R Z1525 u26 26)⟩,(R Z2801 u120 120),Z3706⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4977 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,Z6496,Z960,Z960⟩,(R u104 (R u102 Z1954 102) 104),Z3118⟩,⟨⟨(R Z272 u38 38),Z5340,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1112,(R (R Z6805 u24 24) u88 88),Z1112,Z1112⟩,Z2342,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z550 79),(R Z5964 u82 82),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1418 u26 26),(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u113 Z2635 113),Z3536⟩,⟨⟨(R Z694 u16 16),(R Z6228 u82 82),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,(R (R Z7511 u24 24) u88 88),Z1553,Z1553⟩,(R u113 Z2943 113),Z3765⟩⟩,⟨⟨⟨Z88,Z5083,Z88,Z88⟩,⟨Z985,Z6568,Z985,Z985⟩,Z2083,(R u127 Z3162 127)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R Z5420 u26 26) u90 90),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1180 u88 88),Z6942,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3324⟩,⟨⟨(R Z590 u16 16),Z6024,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1445,(R Z7292 u82 82),Z1445,Z1445⟩,(R Z2695 u120 120),Z3596⟩,⟨⟨Z716,Z6308,Z716,Z716⟩,⟨Z1655,(R (R Z7530 u24 24) u88 88),Z1655,Z1655⟩,Z3002,Z3829⟩⟩,⟨⟨⟨Z141,(R (R Z5194 u26 26) u90 90),Z141,Z141⟩,⟨Z1031,Z6670,Z1031,Z1031⟩,Z2189,Z3208⟩,⟨⟨(R u65 Z449 65),(R (R Z5536 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,(R (R (R Z7039 u24 24) u82 82) u88 88),Z1343,Z1343⟩,(R u113 Z2534 113),Z3395⟩,⟨⟨Z611,(R Z6102 u82 82),Z611,Z611⟩,⟨Z1494,Z7392,Z1494,Z1494⟩,(R u113 Z2745 113),Z3641⟩,⟨⟨(R u79 Z749 79),(R (R Z6378 u24 24) u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1800 100),(R (R Z7559 u24 24) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z3056 127),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4939,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z6436,Z924,Z924⟩,⟨(R u100 Z1864 100),Z7852,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z3106⟩,⟨⟨(R u65 Z226 65),(R (R Z5292 u42 42) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1081,Z6767,Z1081,Z1081⟩,Z2252,Z3228⟩,⟨⟨Z512,(R (R Z5846 u42 42) u106 106),Z512,Z512⟩,⟨Z1393,(R Z7191 u82 82),Z1393,Z1393⟩,Z2594,Z3496⟩,⟨⟨(R u79 Z658 79),(R Z6188 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1534,(R (R Z7498 u24 24) u88 88),Z1534,Z1534⟩,(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),Z3726⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4989,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z965 u81 81),Z6516,(R Z965 u81 81),(R Z965 u81 81)⟩,(R u104 (R u102 Z1961 102) 104),Z3122⟩,⟨⟨Z290,(R (R Z5356 u42 42) u106 106),Z290,Z290⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z6884 u82 82),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,Z2347,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5976 u24 24) u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1427,(R Z7243 u82 82),Z1427,Z1427⟩,(R u56 Z2652 56),Z3553⟩,⟨⟨Z704,Z6248,Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7517 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2953 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5102 u26 26) u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1005,Z6588,Z1005,Z1005⟩,(R (R Z2105 u33 33) u42 42),(R u127 Z3166 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5447 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z6949 u24 24) u88 88),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R (R u48 (R (R (R Z2479 u16 16) u40 40) u47 47) 48) u64 64),Z3351⟩,⟨⟨Z599,Z6042,Z599,Z599⟩,⟨Z1455,(R (R Z7309 u24 24) u88 88),Z1455,Z1455⟩,(R u49 Z2707 49),Z3614⟩,⟨⟨Z720,(R (R Z6350 u24 24) u88 88),Z720,Z720⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R Z7535 u24 24) u88 88),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42)⟩,(R (R Z3015 u90 90) u106 106),Z3842⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5203,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1048 u17 17),Z6686,(R Z1048 u17 17),(R Z1048 u17 17)⟩,Z2203,Z3212⟩,⟨⟨Z459,(R (R (R (R Z5567 u26 26) u42 42) u90 90) u106 106),Z459,Z459⟩,⟨Z1351,(R (R Z7083 u24 24) u88 88),Z1351,Z1351⟩,(R u49 Z2543 49),Z3417⟩,⟨⟨Z615,(R (R Z6116 u24 24) u88 88),Z615,Z615⟩,⟨Z1499,(R (R Z7401 u24 24) u88 88),Z1499,Z1499⟩,(R u56 Z2757 56),Z3661⟩,⟨⟨(R u79 Z753 79),(R (R Z6386 u24 24) u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1847 100),(R (R Z7563 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u127 Z3063 127),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4950,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,Z6460,Z935,Z935⟩,(R u39 Z1886 39),Z3110⟩,⟨⟨(R u65 Z237 65),(R (R Z5313 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1085,(R (R Z6793 u24 24) u88 88),Z1085,Z1085⟩,(R u100 Z2277 100),(R u127 Z3249 127)⟩,⟨⟨(R u15 Z519 15),Z5902,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1401,(R (R (R Z7204 u24 24) u82 82) u88 88),Z1401,Z1401⟩,(R u49 Z2610 49),Z3503⟩,⟨⟨Z671,(R Z6198 u82 82),Z671,Z671⟩,⟨Z1541,(R (R Z7502 u24 24) u88 88),Z1541,Z1541⟩,Z2912,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5037 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,Z6538,Z970,Z970⟩,(R u104 (R u102 Z1965 102) 104),(R u63 Z3128 63)⟩,⟨⟨(R Z294 u72 72),(R (R Z5397 u42 42) u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),(R Z6906 u82 82),(R (R (R Z1154 u7 7) u24 24) u55 55),(R (R (R Z1154 u7 7) u24 24) u55 55)⟩,Z2358,(R u127 Z3294 127)⟩,⟨⟨Z573,Z5994,Z573,Z573⟩,⟨Z1437,(R Z7254 u82 82),Z1437,Z1437⟩,(R Z2671 u36 36),Z3572⟩,⟨⟨Z708,Z6264,Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7521 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2961,Z3799⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5114 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z6612,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,Z2122,Z3185⟩,⟨⟨(R u1 Z424 1),(R (R (R (R Z5514 u26 26) u42 42) u90 90) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1277,(R (R Z6955 u24 24) u88 88),Z1277,Z1277⟩,(R u49 Z2515 49),Z3357⟩,⟨⟨Z603,Z6056,Z603,Z603⟩,⟨Z1478,(R (R Z7315 u24 24) u88 88),Z1478,Z1478⟩,(R u113 Z2727 113),Z3618⟩,⟨⟨(R (R (R u15 (R Z741 u7 7) 15) u16 16) u47 47),(R (R Z6356 u24 24) u88 88),(R (R (R u15 (R Z741 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z741 u7 7) 15) u16 16) u47 47)⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R Z7543 u24 24) u88 88),(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,(R u63 Z3024 63),Z3854⟩⟩,⟨⟨⟨Z181,(R (R Z5215 u42 42) u106 106),Z181,Z181⟩,⟨Z1057,(R Z6714 u82 82),Z1057,Z1057⟩,Z2219,Z3216⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z5591 u42 42) u106 106),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1370,(R (R Z7089 u24 24) u88 88),Z1370,Z1370⟩,(R u49 Z2547 49),Z3436⟩,⟨⟨(R u15 Z619 15),Z6132,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1504,(R (R Z7407 u24 24) u88 88),Z1504,Z1504⟩,(R Z2778 u38 38),Z3680⟩,⟨⟨(R u79 Z785 79),(R (R Z6394 u24 24) u88 88),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z7639,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z3079,(R (R Z4914 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4968 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z949,Z6476,Z949,Z949⟩,(R (R Z1923 u97 97) u103 103),Z3114⟩,⟨⟨Z247,(R (R (R (R Z5333 u26 26) u42 42) u90 90) u106 106),Z247,Z247⟩,⟨Z1095,(R (R Z6801 u24 24) u88 88),Z1095,Z1095⟩,Z2295,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z539 79),Z5950,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1411,(R (R (R Z7209 u24 24) u82 82) u88 88),Z1411,Z1411⟩,(R u113 Z2624 113),Z3521⟩,⟨⟨Z689,(R Z6212 u82 82),Z689,Z689⟩,⟨(R Z1548 u90 90),(R (R Z7507 u24 24) u88 88),(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R u49 Z2921 49),Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5059 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z978,Z6552,Z978,Z978⟩,(R u102 Z1969 102),(R u127 Z3151 127)⟩,⟨⟨(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),Z5406,(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40)⟩,⟨Z1174,(R Z6915 u82 82),Z1174,Z1174⟩,(R u102 Z2383 102),Z3318⟩,⟨⟨Z585,Z6008,Z585,Z585⟩,⟨(R Z1441 u90 90),(R Z7284 u82 82),(R Z1441 u90 90),(R Z1441 u90 90)⟩,(R u100 Z2687 100),Z3582⟩,⟨⟨Z712,Z6288,Z712,Z712⟩,⟨Z1644,(R (R Z7526 u24 24) u88 88),Z1644,Z1644⟩,(R (R Z2989 u26 26) u42 42),Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5173 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z6628,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,(R (R Z2131 u97 97) u106 106),Z3197⟩,⟨⟨(R u65 Z440 65),(R (R Z5521 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6988,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u113 Z2526 113),Z3375⟩,⟨⟨Z607,Z6072,Z607,Z607⟩,⟨Z1482,(R (R Z7319 u24 24) u88 88),Z1482,Z1482⟩,(R u113 Z2738 113),Z3633⟩,⟨⟨(R u79 Z745 79),(R (R Z6366 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u39 Z1782 39),(R (R Z7554 u24 24) u88 88),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u127 Z3045 127),Z3863⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R (R Z5228 u26 26) u42 42) u90 90) u106 106),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1065,(R (R Z6734 u24 24) u88 88),Z1065,Z1065⟩,Z2236,Z3220⟩,⟨⟨Z486,(R (R Z5732 u42 42) u106 106),Z486,Z486⟩,⟨Z1381,(R (R Z7093 u24 24) u88 88),Z1381,Z1381⟩,(R u49 Z2551 49),Z3464⟩,⟨⟨(R u15 Z630 15),Z6164,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1514,Z7440,Z1514,Z1514⟩,(R u102 Z2796 102),Z3697⟩,⟨⟨Z877,Z6404,Z877,Z877⟩,⟨(R u104 (R u100 Z1856 100) 104),Z7724,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,Z3087,(R (R Z4923 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4935,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z889 u17 17) u26 26),Z6420,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z7766,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,Z3100⟩,⟨⟨(R u1 Z213 1),(R (R Z5251 u42 42) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1074 u81 81),(R Z6760 u82 82),(R Z1074 u81 81),(R Z1074 u81 81)⟩,Z2242,Z3225⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5841 u42 42) u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1389,(R Z7184 u82 82),Z1389,Z1389⟩,(R u113 Z2573 113),Z3491⟩,⟨⟨(R u79 Z648 79),(R Z6182 u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1528,(R (R Z7495 u24 24) u88 88),Z1528,Z1528⟩,(R u127 Z2847 127),Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4978 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,Z6500,Z961,Z961⟩,(R u102 Z1956 102),Z3119⟩,⟨⟨Z281,Z5341,Z281,Z281⟩,⟨Z1122,Z6826,Z1122,Z1122⟩,Z2343,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z551 79),Z5968,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1420 u26 26),(R (R (R Z7214 u24 24) u82 82) u88 88),(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R u113 Z2636 113),Z3538⟩,⟨⟨(R Z695 u16 16),(R Z6232 u82 82),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7512 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2946 113),Z3769⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5087,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z986,Z6572,Z986,Z986⟩,Z2096,(R u127 Z3163 127)⟩,⟨⟨Z406,(R (R (R (R Z5424 u26 26) u42 42) u90 90) u106 106),Z406,Z406⟩,⟨Z1235,(R (R Z6946 u24 24) u88 88),Z1235,Z1235⟩,(R u127 (R u79 Z2446 79) 127),Z3325⟩,⟨⟨Z593,Z6028,Z593,Z593⟩,⟨(R Z1446 u90 90),(R (R Z7293 u24 24) u88 88),(R Z1446 u90 90),(R Z1446 u90 90)⟩,Z2700,Z3598⟩,⟨⟨Z717,Z6310,Z717,Z717⟩,⟨(R Z1656 u88 88),(R (R Z7531 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R Z3012 u106 106),Z3830⟩⟩,⟨⟨⟨(R u8 Z146 8),Z5195,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1032,Z6672,Z1032,Z1032⟩,Z2191,Z3209⟩,⟨⟨(R u65 Z450 65),(R (R Z5540 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,(R (R Z7054 u24 24) u88 88),Z1344,Z1344⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3397⟩,⟨⟨Z612,(R Z6104 u82 82),Z612,Z612⟩,⟨Z1495,(R (R Z7398 u24 24) u88 88),Z1495,Z1495⟩,Z2750,Z3642⟩,⟨⟨(R u79 Z750 79),(R (R Z6380 u24 24) u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7560 u24 24) u88 88),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u127 Z3057 127),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4941,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z925,Z6442,Z925,Z925⟩,(R u100 Z1868 100),Z3107⟩,⟨⟨(R u65 Z227 65),(R (R Z5293 u42 42) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1082,Z6775,Z1082,Z1082⟩,(R u48 Z2261 48),Z3229⟩,⟨⟨(R u15 Z513 15),(R (R Z5852 u42 42) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1394,(R Z7198 u82 82),Z1394,Z1394⟩,(R u49 Z2596 49),Z3498⟩,⟨⟨(R u79 Z659 79),(R Z6192 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1535,(R (R Z7499 u24 24) u88 88),Z1535,Z1535⟩,(R (R u56 (R (R (R Z2883 u24 24) u40 40) u55 55) 56) u64 64),Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5005 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u81 81),Z6520,(R Z966 u81 81),(R Z966 u81 81)⟩,(R u104 (R u102 Z1962 102) 104),Z3123⟩,⟨⟨(R u102 Z291 102),(R (R Z5366 u42 42) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z6887 u24 24) u88 88),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,Z2348,(R u127 Z3262 127)⟩,⟨⟨Z562,Z5978,Z562,Z562⟩,⟨Z1428,(R Z7244 u82 82),Z1428,Z1428⟩,(R u56 Z2654 56),Z3557⟩,⟨⟨Z705,Z6252,Z705,Z705⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7518 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2955 113),Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5103 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1006,Z6596,Z1006,Z1006⟩,(R (R Z2107 u33 33) u42 42),Z3175⟩,⟨⟨(R u1 Z415 1),(R (R Z5457 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z6950 u24 24) u88 88),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u49 Z2509 49),Z3352⟩,⟨⟨Z600,(R (R Z6046 u24 24) u88 88),Z600,Z600⟩,⟨Z1456,(R (R Z7310 u24 24) u88 88),Z1456,Z1456⟩,(R u49 Z2717 49),Z3615⟩,⟨⟨Z721,(R (R Z6352 u24 24) u88 88),Z721,Z721⟩,⟨(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R Z7536 u24 24) u88 88),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42)⟩,(R (R Z3016 u90 90) u106 106),Z3847⟩⟩,⟨⟨⟨Z175,Z5206,Z175,Z175⟩,⟨Z1051,Z6688,Z1051,Z1051⟩,(R Z2212 u47 47),Z3213⟩,⟨⟨Z470,(R (R (R (R Z5570 u26 26) u42 42) u90 90) u106 106),Z470,Z470⟩,⟨Z1364,(R (R Z7084 u24 24) u88 88),Z1364,Z1364⟩,(R u49 Z2544 49),Z3418⟩,⟨⟨Z616,Z6122,Z616,Z616⟩,⟨Z1500,(R (R Z7402 u24 24) u88 88),Z1500,Z1500⟩,(R u56 Z2764 56),Z3665⟩,⟨⟨(R u79 Z754 79),(R (R Z6388 u24 24) u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1848 100),(R (R Z7564 u24 24) u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3068,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4952 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u17 17),Z6464,(R Z940 u17 17),(R Z940 u17 17)⟩,(R (R Z1896 u33 33) u38 38),Z3111⟩,⟨⟨(R u65 Z238 65),(R (R Z5327 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1086,(R (R Z6794 u24 24) u88 88),Z1086,Z1086⟩,Z2278,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z524 15),Z5918,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1402,(R (R (R Z7205 u24 24) u82 82) u88 88),Z1402,Z1402⟩,(R u113 Z2621 113),Z3505⟩,⟨⟨Z676,(R Z6200 u82 82),Z676,Z676⟩,⟨Z1542,(R (R Z7503 u24 24) u88 88),Z1542,Z1542⟩,(R u49 Z2914 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5040 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z972,Z6540,Z972,Z972⟩,(R u104 (R u102 Z1966 102) 104),(R u63 Z3137 63)⟩,⟨⟨(R u79 Z340 79),(R (R Z5398 u42 42) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1167,(R Z6907 u82 82),Z1167,Z1167⟩,(R u48 Z2364 48),(R u127 Z3297 127)⟩,⟨⟨Z579,Z5996,Z579,Z579⟩,⟨Z1438,(R Z7255 u82 82),Z1438,Z1438⟩,(R u100 Z2681 100),Z3575⟩,⟨⟨Z709,Z6272,Z709,Z709⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7522 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2965,Z3800⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5120 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z6616,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,Z2125,Z3194⟩,⟨⟨(R u1 Z426 1),(R (R Z5515 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1280,(R (R Z6956 u24 24) u88 88),Z1280,Z1280⟩,(R u49 Z2518 49),Z3359⟩,⟨⟨Z604,Z6062,Z604,Z604⟩,⟨Z1479,(R (R Z7316 u24 24) u88 88),Z1479,Z1479⟩,(R u113 Z2731 113),Z3619⟩,⟨⟨(R u79 Z742 79),(R (R Z6358 u24 24) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z7544 u24 24) u88 88),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u63 Z3025 63),Z3858⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5222 u26 26) u90 90),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1058,(R (R Z6717 u24 24) u88 88),Z1058,Z1058⟩,Z2225,Z3217⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z5601 u42 42) u106 106),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1371,(R (R Z7090 u24 24) u88 88),Z1371,Z1371⟩,(R u49 Z2548 49),Z3437⟩,⟨⟨(R u15 Z620 15),Z6136,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1508,(R (R Z7408 u24 24) u88 88),Z1508,Z1508⟩,(R u102 Z2787 102),Z3684⟩,⟨⟨(R u79 Z787 79),(R (R Z6396 u24 24) u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1853 100),Z7647,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3080,Z4916⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R (R Z4972 u26 26) u42 42) u90 90) u106 106),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z950,Z6480,Z950,Z950⟩,(R u104 (R u102 Z1951 102) 104),Z3115⟩,⟨⟨(R u8 Z249 8),(R (R Z5334 u26 26) u90 90),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1096,(R (R Z6802 u24 24) u88 88),Z1096,Z1096⟩,Z2300,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z543 79),Z5954,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1412,(R (R (R Z7210 u24 24) u82 82) u88 88),Z1412,Z1412⟩,(R u113 Z2632 113),Z3522⟩,⟨⟨Z690,(R Z6214 u82 82),Z690,Z690⟩,⟨(R Z1549 u90 90),(R (R Z7508 u24 24) u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u49 Z2929 49),Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5066 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,Z6556,Z979,Z979⟩,(R u102 Z1975 102),(R u127 Z3152 127)⟩,⟨⟨(R (R (R u8 (R Z376 u7 7) 8) u24 24) u40 40),Z5411,(R (R (R u8 (R Z376 u7 7) 8) u24 24) u40 40),(R (R (R u8 (R Z376 u7 7) 8) u24 24) u40 40)⟩,⟨(R Z1176 u88 88),(R (R Z6918 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2384,Z3319⟩,⟨⟨(R Z586 u16 16),Z6010,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1442 u90 90),(R Z7287 u82 82),(R Z1442 u90 90),(R Z1442 u90 90)⟩,Z2688,Z3585⟩,⟨⟨Z713,Z6292,Z713,Z713⟩,⟨Z1645,(R (R Z7527 u24 24) u88 88),Z1645,Z1645⟩,(R (R Z2990 u26 26) u42 42),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5176 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,Z6656,Z1023,Z1023⟩,(R (R Z2133 u97 97) u106 106),(R Z3199 u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5525 u26 26) u42 42) u90 90) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6990,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u113 Z2527 113),Z3378⟩,⟨⟨Z608,Z6080,Z608,Z608⟩,⟨Z1483,Z7340,Z1483,Z1483⟩,(R u113 Z2739 113),Z3635⟩,⟨⟨(R u79 Z746 79),(R (R Z6368 u24 24) u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u39 Z1783 39),(R (R Z7555 u24 24) u88 88),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u127 Z3049 127),Z3866⟩⟩,⟨⟨⟨Z194,(R (R Z5230 u26 26) u90 90),Z194,Z194⟩,⟨Z1069,(R Z6748 u82 82),Z1069,Z1069⟩,Z2237,Z3221⟩,⟨⟨Z496,(R (R Z5733 u42 42) u106 106),Z496,Z496⟩,⟨Z1382,(R (R Z7094 u24 24) u88 88),Z1382,Z1382⟩,(R u113 Z2568 113),Z3465⟩,⟨⟨(R u15 Z634 15),(R Z6172 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1515,Z7442,Z1515,Z1515⟩,Z2797,Z3701⟩,⟨⟨(R (R Z885 u17 17) u26 26),Z6408,(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z7728,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z3091,Z4924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4936,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,Z6428,Z917,Z917⟩,⟨(R u104 (R u100 Z1862 100) 104),Z7767,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z3101⟩,⟨⟨(R u65 Z221 65),(R (R Z5261 u42 42) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1075 u81 81),(R Z6761 u82 82),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u48 Z2248 48),Z3226⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5842 u42 42) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1390,(R Z7185 u82 82),Z1390,Z1390⟩,(R u113 Z2575 113),Z3493⟩,⟨⟨(R u79 Z656 79),(R Z6184 u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1529,(R (R Z7496 u24 24) u88 88),Z1529,Z1529⟩,(R u127 Z2850 127),Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4980,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z963,Z6504,Z963,Z963⟩,(R u102 Z1957 102),Z3120⟩,⟨⟨(R u102 Z282 102),(R (R Z5345 u42 42) u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1123 u82 82) u88 88),Z6828,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,Z2344,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z555 79),Z5970,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1425,(R Z7233 u82 82),Z1425,Z1425⟩,Z2645,Z3542⟩,⟨⟨Z702,(R (R Z6238 u24 24) u88 88),Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7513 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2947 113),Z3771⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5088 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,Z6580,Z990,Z990⟩,Z2102,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z5430 u26 26) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1248,(R (R Z6947 u24 24) u88 88),Z1248,Z1248⟩,(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),Z3326⟩,⟨⟨Z594,(R Z6036 u82 82),Z594,Z594⟩,⟨Z1447,(R (R Z7307 u24 24) u88 88),Z1447,Z1447⟩,(R u49 Z2705 49),Z3602⟩,⟨⟨Z718,Z6312,Z718,Z718⟩,⟨(R Z1657 u88 88),(R (R Z7533 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R Z3013 u90 90),Z3831⟩⟩,⟨⟨⟨(R u8 Z152 8),Z5197,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1038,Z6676,Z1038,Z1038⟩,Z2192,Z3210⟩,⟨⟨(R u65 Z452 65),(R (R Z5541 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1349,(R (R Z7068 u24 24) u88 88),Z1349,Z1349⟩,Z2541,Z3399⟩,⟨⟨Z613,Z6108,Z613,Z613⟩,⟨Z1496,(R (R Z7399 u24 24) u88 88),Z1496,Z1496⟩,Z2753,Z3645⟩,⟨⟨(R u79 Z751 79),(R (R Z6382 u24 24) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z7561 u24 24) u88 88),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u127 Z3061 127),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4945 u42 42) u106 106),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z926,Z6444,Z926,Z926⟩,Z1871,Z3108⟩,⟨⟨(R u65 Z232 65),(R (R Z5296 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1083,Z6776,Z1083,Z1083⟩,(R (R Z2266 u36 36) u42 42),(R (R u63 (R (R Z3247 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u15 Z517 15),Z5874,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1399,(R (R (R Z7202 u24 24) u82 82) u88 88),Z1399,Z1399⟩,(R u49 Z2597 49),Z3500⟩,⟨⟨(R u79 Z660 79),(R Z6194 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,(R (R Z7500 u24 24) u88 88),Z1536,Z1536⟩,(R (R u56 (R (R (R Z2884 u24 24) u40 40) u55 55) 56) u64 64),Z3745⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5010,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u81 81),Z6534,(R Z967 u81 81),(R Z967 u81 81)⟩,(R u104 (R u102 Z1963 102) 104),Z3124⟩,⟨⟨(R u102 Z292 102),Z5367,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1129,(R (R (R Z6903 u24 24) u82 82) u88 88),Z1129,Z1129⟩,(R u48 Z2351 48),(R u127 Z3263 127)⟩,⟨⟨Z565,Z5982,Z565,Z565⟩,⟨Z1429,(R Z7246 u82 82),Z1429,Z1429⟩,(R u56 Z2658 56),Z3559⟩,⟨⟨Z706,Z6256,Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7519 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2956 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5104 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1016,Z6600,Z1016,Z1016⟩,(R (R Z2108 u33 33) u42 42),Z3177⟩,⟨⟨(R u1 Z421 1),(R (R Z5509 u26 26) u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1273,(R (R Z6953 u24 24) u88 88),Z1273,Z1273⟩,(R u49 Z2511 49),Z3353⟩,⟨⟨Z601,(R (R Z6048 u24 24) u88 88),Z601,Z601⟩,⟨Z1470,(R (R Z7311 u24 24) u88 88),Z1470,Z1470⟩,(R u49 Z2719 49),Z3616⟩,⟨⟨Z722,(R (R Z6353 u24 24) u88 88),Z722,Z722⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R Z7537 u24 24) u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R (R Z3017 u90 90) u106 106),Z3848⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5207,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1052,Z6712,Z1052,Z1052⟩,(R Z2214 u47 47),Z3214⟩,⟨⟨(R Z480 u26 26),(R (R (R (R Z5571 u26 26) u42 42) u90 90) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1366,(R (R Z7085 u24 24) u88 88),Z1366,Z1366⟩,(R u49 Z2545 49),Z3420⟩,⟨⟨Z617,Z6124,Z617,Z617⟩,⟨Z1502,(R (R Z7405 u24 24) u88 88),Z1502,Z1502⟩,(R u56 Z2766 56),Z3666⟩,⟨⟨(R u79 Z755 79),(R (R Z6390 u24 24) u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z7565 u24 24) u88 88),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z3071,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4966 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u17 17),Z6472,(R Z941 u17 17),(R Z941 u17 17)⟩,(R u102 Z1905 102),Z3112⟩,⟨⟨(R u65 Z239 65),(R (R Z5328 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1093,(R (R Z6795 u24 24) u88 88),Z1093,Z1093⟩,(R u100 Z2288 100),(R u127 Z3251 127)⟩,⟨⟨(R u15 Z525 15),Z5922,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1403,(R (R (R Z7206 u24 24) u82 82) u88 88),Z1403,Z1403⟩,(R u113 Z2622 113),Z3517⟩,⟨⟨Z678,(R Z6204 u82 82),Z678,Z678⟩,⟨Z1546,(R (R Z7504 u24 24) u88 88),Z1546,Z1546⟩,(R u49 Z2917 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5041 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,Z6548,Z973,Z973⟩,(R u102 Z1967 102),(R u63 Z3138 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z5401 u42 42) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1168,(R Z6913 u82 82),Z1168,Z1168⟩,(R (R Z2373 u38 38) u42 42),(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z580,Z5998,Z580,Z580⟩,⟨Z1439,(R Z7256 u82 82),Z1439,Z1439⟩,Z2682,Z3578⟩,⟨⟨Z710,Z6276,Z710,Z710⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7523 u24 24) u88 88),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R Z2986 u42 42),Z3808⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5141 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1020 u82 82),Z6622,(R Z1020 u82 82),(R Z1020 u82 82)⟩,Z2128,Z3195⟩,⟨⟨(R u65 Z434 65),(R (R Z5519 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z6957 u24 24) u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3372⟩,⟨⟨Z605,Z6064,Z605,Z605⟩,⟨Z1480,(R (R Z7317 u24 24) u88 88),Z1480,Z1480⟩,(R u113 Z2732 113),Z3620⟩,⟨⟨(R u79 Z743 79),(R (R Z6362 u24 24) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z7552 u24 24) u88 88),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u63 Z3031 63),Z3860⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z5223 u26 26) u90 90),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1063,Z6721,Z1063,Z1063⟩,Z2229,Z3218⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5606,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1375,(R (R Z7091 u24 24) u88 88),Z1375,Z1375⟩,(R u49 Z2549 49),Z3452⟩,⟨⟨(R u15 Z621 15),Z6150,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1509,(R (R Z7409 u24 24) u88 88),Z1509,Z1509⟩,Z2788,Z3686⟩,⟨⟨(R u79 Z790 79),(R (R Z6398 u24 24) u88 88),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1854 100),Z7692,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z3085,Z4920⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4973 u26 26) u90 90),Z35,Z35⟩,⟨Z951,Z6488,Z951,Z951⟩,(R u104 (R u102 Z1952 102) 104),Z3116⟩,⟨⟨(R u8 Z258 8),(R (R Z5335 u26 26) u90 90),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1110,(R (R Z6803 u24 24) u88 88),Z1110,Z1110⟩,Z2313,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z544 79),Z5958,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1413,(R (R (R Z7211 u24 24) u82 82) u88 88),Z1413,Z1413⟩,(R u113 Z2633 113),Z3524⟩,⟨⟨Z691,(R Z6216 u82 82),Z691,Z691⟩,⟨(R Z1551 u90 90),(R (R Z7509 u24 24) u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u49 Z2932 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5074 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,Z6564,Z980,Z980⟩,(R (R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47) u55 55),(R u127 Z3153 127)⟩,⟨⟨(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40),(R (R Z5418 u26 26) u90 90),(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1177 u88 88),(R (R Z6932 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u102 Z2394 102),Z3320⟩,⟨⟨(R Z587 u16 16),Z6016,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1443 u90 90),(R Z7290 u82 82),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u100 Z2689 100),Z3589⟩,⟨⟨Z714,(R (R Z6294 u24 24) u88 88),Z714,Z714⟩,⟨(R Z1653 u88 88),(R (R Z7528 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R (R Z2991 u26 26) u42 42),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5177 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z6660,Z1025,Z1025⟩,(R (R Z2134 u97 97) u106 106),(R Z3200 u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z5531 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1287 u81 81),Z6996,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 Z2530 113),Z3380⟩,⟨⟨Z609,Z6084,Z609,Z609⟩,⟨Z1490,Z7348,Z1490,Z1490⟩,(R u113 Z2743 113),Z3637⟩,⟨⟨(R u79 Z747 79),(R (R Z6370 u24 24) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z7557 u24 24) u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u127 Z3050 127),Z3868⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5234 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1070 u81 81),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z1070 u81 81),(R Z1070 u81 81)⟩,Z2238,Z3222⟩,⟨⟨(R Z506 u90 90),(R (R Z5736 u42 42) u106 106),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1383,(R (R (R Z7174 u24 24) u82 82) u88 88),Z1383,Z1383⟩,(R u113 Z2569 113),Z3467⟩,⟨⟨(R u79 Z645 79),(R Z6176 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R (R Z7489 u24 24) u88 88),Z1516,Z1516⟩,(R u102 Z2798 102),Z3703⟩,⟨⟨(R (R Z886 u17 17) u26 26),Z6410,(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨(R u100 Z1858 100),Z7736,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R Z3094 u64 64),Z4926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4938 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,Z6432,Z922,Z922⟩,⟨(R u104 (R u100 Z1863 100) 104),Z7768,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,Z3105⟩,⟨⟨(R u65 Z225 65),Z5266,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1076,(R (R Z6765 u24 24) u88 88),Z1076,Z1076⟩,(R u48 Z2249 48),Z3227⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z5845 u42 42) u106 106),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1392,(R (R (R Z7188 u24 24) u82 82) u88 88),Z1392,Z1392⟩,(R Z2593 u82 82),Z3495⟩,⟨⟨(R u79 Z657 79),(R Z6186 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1530,(R (R Z7497 u24 24) u88 88),Z1530,Z1530⟩,(R (R Z2855 u103 103) u120 120),Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4984 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u81 81),Z6512,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u102 Z1960 102),Z3121⟩,⟨⟨(R u102 Z283 102),Z5346,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1124 u82 82) u88 88),Z6878,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,Z2345,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5974 u24 24) u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1426,(R Z7235 u82 82),Z1426,Z1426⟩,Z2647,Z3543⟩,⟨⟨Z703,(R (R Z6240 u24 24) u88 88),Z703,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7516 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2952 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5095 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,Z6584,Z1004,Z1004⟩,(R (R Z2104 u33 33) u42 42),(R u127 Z3165 127)⟩,⟨⟨(R u1 Z411 1),(R (R Z5436 u42 42) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1254,(R (R Z6948 u24 24) u88 88),Z1254,Z1254⟩,(R (R u48 (R (R (R Z2478 u16 16) u40 40) u47 47) 48) u64 64),Z3327⟩,⟨⟨Z595,Z6040,Z595,Z595⟩,⟨Z1452,(R (R Z7308 u24 24) u88 88),Z1452,Z1452⟩,(R u49 Z2706 49),Z3613⟩,⟨⟨Z719,Z6344,Z719,Z719⟩,⟨Z1712,(R (R Z7534 u24 24) u88 88),Z1712,Z1712⟩,(R (R Z3014 u90 90) u106 106),Z3832⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5201 u42 42) u106 106),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1046 u17 17),Z6684,(R Z1046 u17 17),(R Z1046 u17 17)⟩,Z2193,Z3211⟩,⟨⟨Z455,(R (R (R (R Z5566 u26 26) u42 42) u90 90) u106 106),Z455,Z455⟩,⟨Z1350,(R (R Z7082 u24 24) u88 88),Z1350,Z1350⟩,(R u49 Z2542 49),Z3412⟩,⟨⟨Z614,(R (R Z6114 u24 24) u88 88),Z614,Z614⟩,⟨Z1497,(R (R Z7400 u24 24) u88 88),Z1497,Z1497⟩,(R u56 Z2755 56),Z3647⟩,⟨⟨(R u79 Z752 79),(R (R Z6384 u24 24) u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1846 100),(R (R Z7562 u24 24) u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u127 Z3062 127),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4946,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,Z6454,Z934,Z934⟩,(R u39 Z1885 39),Z3109⟩,⟨⟨(R u65 Z233 65),(R (R Z5297 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1084,(R (R Z6779 u24 24) u88 88),Z1084,Z1084⟩,(R u100 Z2276 100),(R u127 Z3248 127)⟩,⟨⟨(R u15 Z518 15),(R Z5886 u82 82),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1400,(R (R (R Z7203 u24 24) u82 82) u88 88),Z1400,Z1400⟩,(R u49 Z2598 49),Z3501⟩,⟨⟨Z669,(R Z6196 u82 82),Z669,Z669⟩,⟨Z1540,(R (R Z7501 u24 24) u88 88),Z1540,Z1540⟩,(R (R u56 (R (R Z2885 u24 24) u40 40) 56) u64 64),Z3746⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5036 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u81 81),Z6536,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u104 (R u102 Z1964 102) 104),(R u63 Z3127 63)⟩,⟨⟨(R u102 Z293 102),Z5372,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),(R Z6905 u82 82),(R (R (R Z1153 u7 7) u24 24) u55 55),(R (R (R Z1153 u7 7) u24 24) u55 55)⟩,(R u48 Z2352 48),(R u127 Z3291 127)⟩,⟨⟨Z568,Z5990,Z568,Z568⟩,⟨Z1430,(R Z7252 u82 82),Z1430,Z1430⟩,(R u56 Z2665 56),Z3560⟩,⟨⟨Z707,Z6260,Z707,Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7520 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2958 113),Z3795⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5108 u26 26) u42 42) u90 90) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6608,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,Z2121,Z3182⟩,⟨⟨(R u1 Z423 1),(R (R Z5510 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1274,(R (R Z6954 u24 24) u88 88),Z1274,Z1274⟩,(R u49 Z2514 49),Z3355⟩,⟨⟨Z602,Z6052,Z602,Z602⟩,⟨Z1471,(R (R Z7314 u24 24) u88 88),Z1471,Z1471⟩,(R Z2724 u55 55),Z3617⟩,⟨⟨Z723,(R (R Z6354 u24 24) u88 88),Z723,Z723⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R Z7541 u24 24) u88 88),(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,Z3018,Z3849⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5208 u26 26) u90 90),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1053,Z6713,Z1053,Z1053⟩,Z2218,Z3215⟩,⟨⟨(R Z481 u42 42),(R (R Z5576 u26 26) u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1369,(R (R Z7086 u24 24) u88 88),Z1369,Z1369⟩,(R u49 Z2546 49),Z3434⟩,⟨⟨Z618,Z6130,Z618,Z618⟩,⟨Z1503,(R (R Z7406 u24 24) u88 88),Z1503,Z1503⟩,(R u56 Z2768 56),Z3668⟩,⟨⟨(R u79 Z757 79),(R (R Z6392 u24 24) u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z7566 u24 24) u88 88),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,Z3073,(R (R Z4907 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4967 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,Z6474,Z948,Z948⟩,(R u102 Z1906 102),Z3113⟩,⟨⟨Z244,(R (R Z5329 u26 26) u90 90),Z244,Z244⟩,⟨Z1094,(R (R Z6796 u24 24) u88 88),Z1094,Z1094⟩,(R (R Z2291 u106 106) u112 112),(R u127 Z3252 127)⟩,⟨⟨(R u15 Z531 15),Z5934,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,(R (R (R Z7207 u24 24) u82 82) u88 88),Z1404,Z1404⟩,(R u113 Z2623 113),Z3519⟩,⟨⟨Z688,(R Z6210 u82 82),Z688,Z688⟩,⟨(R Z1547 u90 90),(R (R Z7506 u24 24) u88 88),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u49 Z2920 49),Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5050,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z974,Z6550,Z974,Z974⟩,(R u102 Z1968 102),(R u63 Z3140 63)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5402 u42 42) u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1171,(R Z6914 u82 82),Z1171,Z1171⟩,(R u102 Z2382 102),Z3317⟩,⟨⟨Z581,Z6000,Z581,Z581⟩,⟨Z1440,(R Z7283 u82 82),Z1440,Z1440⟩,(R u100 Z2683 100),Z3581⟩,⟨⟨Z711,Z6280,Z711,Z711⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7525 u24 24) u88 88),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R (R Z2988 u26 26) u42 42),Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5172 u42 42) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1021 u88 88),Z6624,(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R (R Z2130 u97 97) u106 106),Z3196⟩,⟨⟨(R u65 Z437 65),(R (R Z5520 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z6958 u24 24) u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 Z2525 113),Z3373⟩,⟨⟨Z606,Z6068,Z606,Z606⟩,⟨Z1481,(R (R Z7318 u24 24) u88 88),Z1481,Z1481⟩,(R u113 Z2733 113),Z3632⟩,⟨⟨(R u79 Z744 79),(R (R Z6364 u24 24) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R (R Z7553 u24 24) u88 88),Z1765,Z1765⟩,(R u63 Z3037 63),Z3861⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z5224 u26 26) u90 90),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1064,(R Z6731 u82 82),Z1064,Z1064⟩,Z2230,Z3219⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z5632 u42 42) u106 106),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1376,(R (R Z7092 u24 24) u88 88),Z1376,Z1376⟩,(R u49 Z2550 49),Z3460⟩,⟨⟨(R u15 Z622 15),Z6162,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,(R (R Z7410 u24 24) u88 88),Z1510,Z1510⟩,(R u102 Z2789 102),Z3688⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R (R Z6400 u24 24) u88 88),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z7693,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,Z3086,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4974 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z952,Z6492,Z952,Z952⟩,(R u104 (R u102 Z1953 102) 104),Z3117⟩,⟨⟨(R u8 Z261 8),(R (R Z5339 u26 26) u90 90),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1111,(R (R Z6804 u24 24) u88 88),Z1111,Z1111⟩,Z2338,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z545 79),(R Z5962 u82 82),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1414,(R (R (R Z7212 u24 24) u82 82) u88 88),Z1414,Z1414⟩,(R u113 Z2634 113),Z3525⟩,⟨⟨(R Z693 u16 16),(R Z6220 u82 82),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1552 u90 90),(R (R Z7510 u24 24) u88 88),(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u113 Z2940 113),Z3764⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5081 u42 42) u106 106),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z984,Z6566,Z984,Z984⟩,(R (R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47) u55 55),(R u127 Z3154 127)⟩,⟨⟨(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40),(R (R Z5419 u26 26) u90 90),(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1179 u88 88),Z6935,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R (R Z2397 u106 106) u112 112),Z3323⟩,⟨⟨(R Z588 u16 16),Z6022,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1444 u90 90),(R Z7291 u82 82),(R Z1444 u90 90),(R Z1444 u90 90)⟩,(R u100 Z2693 100),Z3591⟩,⟨⟨Z715,(R (R Z6296 u24 24) u88 88),Z715,Z715⟩,⟨(R Z1654 u88 88),(R (R Z7529 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2992,Z3826⟩⟩,⟨⟨⟨Z139,Z5193,Z139,Z139⟩,⟨Z1026,Z6668,Z1026,Z1026⟩,(R Z2135 u97 97),(R Z3201 u64 64)⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5535 u26 26) u42 42) u90 90) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z7034,Z1341,Z1341⟩,(R u113 Z2531 113),Z3392⟩,⟨⟨Z610,Z6094,Z610,Z610⟩,⟨Z1491,Z7357,Z1491,Z1491⟩,(R u113 Z2744 113),Z3639⟩,⟨⟨(R u79 Z748 79),(R (R Z6372 u24 24) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1799 100),(R (R Z7558 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u127 Z3051 127),Z3874⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5236,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1071 u81 81),(R Z6752 u82 82),(R Z1071 u81 81),(R Z1071 u81 81)⟩,Z2240,Z3223⟩,⟨⟨(R Z507 u106 106),(R (R Z5737 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1387,(R Z7176 u82 82),Z1387,Z1387⟩,(R u113 Z2570 113),Z3488⟩,⟨⟨(R u79 Z646 79),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1520,(R (R Z7490 u24 24) u88 88),Z1520,Z1520⟩,(R u102 Z2799 102),Z3704⟩,⟨⟨(R Z887 u17 17),Z6412,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R u100 Z1859 100),Z7743,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z3096 u64 64),(R (R Z4930 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29913 ok29913)
