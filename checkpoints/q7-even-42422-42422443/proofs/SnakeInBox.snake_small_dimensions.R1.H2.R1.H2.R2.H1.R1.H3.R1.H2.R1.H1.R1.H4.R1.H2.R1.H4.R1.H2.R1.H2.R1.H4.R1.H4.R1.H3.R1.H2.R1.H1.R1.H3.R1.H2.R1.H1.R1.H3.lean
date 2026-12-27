import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s36577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034785) (lf 846770192460939306) (lf 57349)) (node (lf 270359) (lf 9150666003643397701648) (lf 270359) (lf 270359)) (node (lf 12617973920) (lf 116562057658446) (lf 12617973920) (lf 12617973920)) (node (lf 7047258181) (lf 1044946171204460618) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033385995) (lf 3162411) (lf 945870276460675120) (lf 5033385995)) (node (lf 1035923583082487942) (lf 113260167282716) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781650092566125297862) (lf 801717705861644300) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250187) (lf 828739301008605196) (lf 16846250187) (lf 16846250187))) (node (node (lf 936836693155233932) (lf 3195219) (lf 1098981670956924988) (lf 936836693155233932)) (node (lf 95119232770189) (lf 9150593959243499175976) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704470319301) (lf 990882084351082532) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867123) (lf 9002812830075578630164) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12416393367) (lf 3539325) (lf 12416393367) (lf 12416393367)) (node (lf 101717107859607) (lf 123156980039726) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 1004418177570586674) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 7674674287159932289060) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483134469) (lf 3227907) (lf 8117450191423830261802) (lf 2483134469)) (node (lf 1269911) (lf 95667712540696) (lf 1269911) (lf 1269911)) (node (lf 6912860231) (lf 136353804124246) (lf 6912860231) (lf 6912860231)) (node (lf 7449944167) (lf 1044950569250971730) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887580933094851559428) (lf 3309875) (lf 828760195219259442) (lf 9887580933094851559428)) (node (lf 128104447402149) (lf 138548935098396) (lf 128104447402149) (lf 128104447402149)) (node (lf 12396716473473078771728) (lf 1044912086343999500) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449927727) (lf 7674674273965792755724) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 3293533) (lf 8560226107782356140102) (lf 7748434236364146507923)) (node (lf 91277957943850287122169870) (lf 116559775957036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104422856248573974) (lf 1004417077253636134) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982863588) (lf 8117504222524730900500) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107389979) (lf 85771570872336) (lf 6107389979) (lf 6107389979)) (node (lf 12416639129) (lf 113262180548666) (lf 12416639129) (lf 12416639129)) (node (lf 139103322218709) (lf 101162318291000) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727732019293) (lf 9002893903664964468772) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 2617368583) (lf 3490065) (lf 97863783039024) (lf 2617368583)) (node (lf 1319069) (lf 7896044216647034552344) (lf 1319069) (lf 1319069)) (node (lf 7047094341) (lf 9150566958536455831630) (lf 7047094341) (lf 7047094341)) (node (lf 1908841) (lf 134155384815724) (lf 1908841) (lf 1908841))) (node (node (lf 774704907479523460) (lf 3547567) (lf 846777892263657528) (lf 774704907479523460)) (node (lf 102815948431499) (lf 9297933724652820332584) (lf 102815948431499) (lf 102815948431499)) (node (lf 12470512451469814947858) (lf 891794096455729172) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 62129722695761) (lf 8560280119092047478796) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108525670533) (lf 3178857) (lf 1044949470007853136) (lf 117108525670533)) (node (lf 62125695688721) (lf 119858310889516) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101239449) (lf 1004423674591936554) (lf 15101239449) (lf 15101239449)) (node (lf 16577781975) (lf 6936723459416915230756) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537319477269) (lf 9297933711458680799248) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648923) (lf 119860592590926) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 936856481008582724) (lf 1827031) (lf 1827031)) (node (lf 139104664395965) (lf 1098968476817391652) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11342651527) (lf 3408159) (lf 945863679390810160) (lf 11342651527)) (node (lf 1026915284316102788) (lf 7822176177757792567324) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128657491845258) (lf 9150666047623862812768) (lf 128657491845258) (lf 128657491845258)) (node (lf 136904835899561) (lf 7674584201973245181964) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13892968591) (lf 3490121) (lf 990893080339775544) (lf 13892968591)) (node (lf 24741897609229) (lf 116559507521576) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045651) (lf 747687704472633380) (lf 64327672045651) (lf 64327672045651)) (node (lf 1990771) (lf 9002758786880050085908) (lf 1990771) (lf 1990771))) (node (node (lf 12282175639) (lf 3178869) (lf 12282175639) (lf 12282175639)) (node (lf 133602945163411) (lf 9150666019036560490540) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439131) (lf 120952655151152) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456441) (lf 828752495148138532) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121508719730843) (lf 9297996761853464100880) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685107373) (lf 116560447045686) (lf 12685107373) (lf 12685107373)) (node (lf 876645) (lf 945864779774967878) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 9002839861568947552294) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 155655) (lf 17249050849) (lf 990885382684278826) (lf 155655)) (node (lf 221207) (lf 85772107743256) (lf 221207) (lf 221207)) (node (lf 17181376672) (lf 131955220676686) (lf 17181376672) (lf 17181376672)) (node (lf 7315693605) (lf 1099000918181838922) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3359023) (lf 1098992666072973360) (lf 11476770955)) (node (lf 26940786663461) (lf 123155772080156) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092016033906830) (lf 882782499154460684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930667) (lf 909804095509233676) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3422773267) (lf 3342675) (lf 8560226106682844512324) (lf 3422773267)) (node (lf 103365704237220) (lf 95669054717996) (lf 103365704237220) (lf 103365704237220)) (node (lf 16443482325) (lf 90167202013220) (lf 16443482325) (lf 16443482325)) (node (lf 13724936103172250681428) (lf 9002839851673342902292) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10805780629) (lf 3441023) (lf 10805780629) (lf 10805780629)) (node (lf 828762948696850582) (lf 8855446057362144362542) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057693) (lf 122607492759602) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599027) (lf 9002839860469435924516) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 8560199070791429079082) (lf 4630814725)) (node (lf 1826967) (lf 102264782405656) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854511622) (lf 136354072559706) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7986798631) (lf 1098993765584724050) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887652997286160605188) (lf 3506487) (lf 9002893911361545863218) (lf 9887652997286160605188)) (node (lf 12416524453) (lf 8043744272225569259548) (lf 12416524453) (lf 12416524453)) (node (lf 132506252353681) (lf 1099000914021089292) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194319) (lf 846753703007846412) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182728842672787832836) (lf 3408225) (lf 990900776921169990) (lf 10182728842672787832836)) (node (lf 131403384971431) (lf 131952938975276) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650887) (lf 1004423674323501094) (lf 16577650887) (lf 16577650887)) (node (lf 1135043461982748884) (lf 8117513229723985657876) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12550643867) (lf 92368640737296) (lf 12550643867) (lf 12550643867)) (node (lf 136901614297241) (lf 123157785346106) (lf 136901614297241) (lf 136901614297241)) (node (lf 1008927827197329564) (lf 1004410481660166204) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68727329366077) (lf 8560199067492894195748) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4765048839) (lf 3293461) (lf 891813885987192880) (lf 4765048839)) (node (lf 15100813465) (lf 123155503644696) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 8043744303011894837332) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 8559955859918876213260) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301723147) (lf 3260741) (lf 7748515317645549535288) (lf 5301723147)) (node (lf 129205167055019) (lf 8264925063722461151272) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092925651) (lf 936830092729516052) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129454063665) (lf 6125057704176870785044) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954846693886673028) (lf 3342697) (lf 9003002015344788996178) (lf 954846693886673028)) (node (lf 62125695639569) (lf 138550008840236) (lf 62125695639569) (lf 62125695639569)) (node (lf 123159665344664) (lf 122607492284464) (lf 123159665344664) (lf 123159665344664)) (node (lf 2039929) (lf 8560036937906308562980) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 100065222246416) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393243) (lf 123159530176596) (lf 138001394393243) (lf 138001394393243)) (node (lf 12986944728738600452128) (lf 990899676537126980) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1153060609606779068) (lf 882796790993518630) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 11342651537) (lf 3522847) (lf 1098986069003108400) (lf 11342651537)) (node (lf 30239724216359) (lf 94568469331996) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 127558314950719) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080992019110461608) (lf 9002749775282748817420) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 44531361898509) (lf 3260747) (lf 1098979471933669432) (lf 44531361898509)) (node (lf 59926403964941) (lf 7822347321140702724136) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158293) (lf 122606552743972) (lf 64327135158293) (lf 64327135158293)) (node (lf 7718199347) (lf 846758097833033748) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159239) (lf 3252619) (lf 12282159239) (lf 12282159239)) (node (lf 133053390676114) (lf 102266258800686) (lf 133053390676114) (lf 133053390676114)) (node (lf 120410684874907) (lf 7248535600) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283577) (lf 909817289648767012) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914654638221) (lf 119856431841296) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021037) (lf 8265069186607118663734) (lf 139100906021037) (lf 139100906021037)) (node (lf 942187) (lf 1044943972181205062) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 9002893904764476096550) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1138821) (lf 2105593) (lf 6789203553321033809962) (lf 1138821)) (node (lf 778263) (lf 92369177608216) (lf 778263) (lf 778263)) (node (lf 125908377182341) (lf 119860995244116) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443580645) (lf 1004423677142073424) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476885643) (lf 3178801) (lf 1044956066809086000) (lf 11476885643)) (node (lf 57727649128487) (lf 8855256896282189807644) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465169) (lf 909804096918732812) (lf 5436465169) (lf 5436465169)) (node (lf 110016824881924623630630956) (lf 1044912086343614476) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10403094675) (lf 3490135) (lf 8560235113882099269700) (lf 10403094675)) (node (lf 103365704188044) (lf 7822203208151649861676) (lf 103365704188044) (lf 103365704188044)) (node (lf 16443416725) (lf 1004403883113906214) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028083) (lf 8117450179329202356244) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416458905) (lf 5756068777307456864272) (lf 12416458905) (lf 12416458905)) (node (lf 1107986125593821334) (lf 113261912113206) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 105181121531399715726983196) (lf 882806688410271800) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16846315739) (lf 8560136017098110894116) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1613957) (lf 3195149) (lf 8560235099588448108586) (lf 1613957)) (node (lf 2214830105) (lf 117657945423896) (lf 2214830105) (lf 2214830105)) (node (lf 126458200178887) (lf 138553498501216) (lf 126458200178887) (lf 126458200178887)) (node (lf 15638257863) (lf 120953527591004) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720901) (lf 3309881) (lf 8560226096787239862322) (lf 86321394720901)) (node (lf 1044936279962468516) (lf 6715389554328785485864) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1080987069898670224) (lf 1004393986301149204) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911055) (lf 9002893890470824935436) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981046450943836164) (lf 3514795) (lf 8117504252211544850506) (lf 10182981046450943836164)) (node (lf 130853629149350) (lf 7896026213243641315372) (lf 130853629149350) (lf 130853629149350)) (node (lf 9076798001593970114710) (lf 1099000915765919782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 8560280123490093989908) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627467) (lf 94567664025616) (lf 12550627467) (lf 12550627467)) (node (lf 136901614182553) (lf 1736788) (lf 136901614182553) (lf 136901614182553)) (node (lf 1135030266232471708) (lf 990895278490615868) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672121417788) (lf 936838889694953508) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1630343) (lf 3424537) (lf 1044936275599491120) (lf 1630343)) (node (lf 1351717) (lf 8265069170114444247064) (lf 1351717) (lf 1351717)) (node (lf 1486246156383641610) (lf 8855446078252865290324) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7584161833) (lf 6272631652368769122316) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731956875) (lf 3211591) (lf 7674737348549831868472) (lf 9731956875)) (node (lf 1053944578930204810) (lf 1376296) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 133605092909203) (lf 990873288258060308) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192074449) (lf 7748371182666264117268) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677910035) (lf 3342701) (lf 1044956067077619804) (lf 1677910035)) (node (lf 11216124826914795094032) (lf 8855392013067104190508) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136354475966616) (lf 108858027065392) (lf 136354475966616) (lf 136354475966616)) (node (lf 70926621024313) (lf 6789167521225479897124) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 85837127663781805736280084) (lf 116557896908816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1126003273486450842) (lf 123159664394326) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101305041) (lf 107759388057668) (lf 15101305041) (lf 15101305041)) (node (lf 1056887) (lf 91266713255974) (lf 1056887) (lf 1056887)))) (node (node (node (lf 92369178378372) (lf 3260709) (lf 108858899480624) (lf 92369178378372)) (node (lf 10847144912192706764806) (lf 8264916049926136627228) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 114912858300559) (lf 738667311078342668) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925227) (lf 747674511205515276) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090458612408334) (lf 3440975) (lf 882808888305942588) (lf 10035389090458612408334)) (node (lf 33538393350157) (lf 8043735271623384268840) (lf 33538393350157) (lf 33538393350157)) (node (lf 64327135043605) (lf 891802892548751396) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 936830091722620948) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 31339772796951) (lf 117659421818926) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 134155384815664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018089) (lf 1044925280483147812) (lf 17249018089) (lf 17249018089))) (node (node (lf 121508719730837) (lf 138548129792016) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980091037) (lf 116560715481146) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 1098987168514957382) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 8560226090190170095654) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204363) (lf 3162371) (lf 8560118005998136262698) (lf 1204363)) (node (lf 1319067) (lf 6420241640352802766872) (lf 1319067) (lf 1319067)) (node (lf 125358554259588) (lf 138552693194836) (lf 125358554259588) (lf 125358554259588)) (node (lf 16443547813) (lf 122609506025552) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3326257) (lf 1099005860212703280) (lf 1155085)) (node (lf 57728185999397) (lf 119857237147676) (lf 57728185999397) (lf 57728185999397)) (node (lf 7584096337) (lf 945832893937762316) (lf 7584096337) (lf 7584096337)) (node (lf 13429788193594314358828) (lf 8560090967907697573900) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14161207443) (lf 3178845) (lf 9003002007648207601732) (lf 14161207443)) (node (lf 26941189316623) (lf 100067101294636) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470204565) (lf 1004411579695415334) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028053) (lf 9002902902068126203924) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269787) (lf 6715299469142098378768) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 123157516910646) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977949) (lf 936849883938816056) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846119099) (lf 7748515306650433257508) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074183301) (lf 3326221) (lf 882803388063301680) (lf 11074183301)) (node (lf 6509830169) (lf 6863008534118911098904) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575865442438) (lf 8043735292514105196622) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577781959) (lf 127558314983528) (lf 16577781959) (lf 16577781959))) (node (node (lf 702640716170477700) (lf 3506491) (lf 1044932977333436466) (lf 702640716170477700)) (node (lf 10994736881380184383498) (lf 7895981175048344272936) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 63228026216531) (lf 1004400583371014164) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 8560226075896518934540) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 3228003) (lf 945870278205522000) (lf 117108525670547)) (node (lf 26941189365777) (lf 9150422824656682041388) (lf 26941189365777) (lf 26941189365777)) (node (lf 16711950551) (lf 891806191083634730) (lf 16711950551) (lf 16711950551)) (node (lf 16712130775) (lf 9003056024455457079316) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 7600833256674315042832) (lf 1286173) (lf 1286173)) (node (lf 94902964506261946789871642) (lf 1966192) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 891820484734795844) (lf 778327) (lf 778327)) (node (lf 139105067049149) (lf 990882085223497764) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 990895278289027120) (lf 13355901063)) (node (lf 1315106069726666756) (lf 6346436651858344083484) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 120410416439435) (lf 8265123247394833252438) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789404841) (lf 6936714439023520940044) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745222795) (lf 3342663) (lf 8560226100085774745656) (lf 11745222795)) (node (lf 33538393350187) (lf 123156577386536) (lf 33538393350187) (lf 33538393350187)) (node (lf 1089990970819895442) (lf 81371108990996) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 132507124957392) (lf 747678905225494548) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5838659603) (lf 3457393) (lf 5838659603) (lf 5838659603)) (node (lf 1378164161762451474) (lf 9298140892434703007788) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 51133398278171) (lf 114355585286192) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775554793) (lf 8560054952304818077732) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914386186389) (lf 138548129792016) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860077) (lf 131956428636256) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821457) (lf 909835982755938374) (lf 17248821457) (lf 17248821457)) (node (lf 974959) (lf 7231952430489609371686) (lf 974959) (lf 974959)))) (node (node (node (lf 1006739467) (lf 3211559) (lf 990902974870536240) (lf 1006739467)) (node (lf 100616656707719) (lf 95667980976156) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532717255) (lf 765688908842614796) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315742763) (lf 7674611223571009454092) (lf 7315742763) (lf 7315742763))) (node (node (lf 10805715085) (lf 3211601) (lf 8560226102284798001212) (lf 10805715085)) (node (lf 59927477723173) (lf 9298113868637915480104) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916693) (lf 936838888822538276) (lf 14295916693) (lf 14295916693)) (node (lf 16846315699) (lf 81371108605972) (lf 16846315699) (lf 16846315699))) (node (node (lf 1261038684137005076) (lf 3219847) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 93696104730989123407757334) (lf 100067235512366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817045) (lf 891810589130145842) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302812360888) (lf 9002812838871671652388) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8117414157133615939732) (lf 9298140877041540218896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516151) (lf 131953878499386) (lf 516151) (lf 516151)) (node (lf 133056612319460) (lf 945866978798223434) (lf 133056612319460) (lf 133056612319460)) (node (lf 8658067577) (lf 8560280133385698639910) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 90117) (lf 8657969249) (lf 882798990016774186) (lf 90117)) (node (lf 270351) (lf 9298239956233342550032) (lf 270351) (lf 270351)) (node (lf 17181409464) (lf 117661569302606) (lf 17181409464) (lf 17181409464)) (node (lf 7047258149) (lf 1044957722653294666) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033517067) (lf 3195179) (lf 990906273405468720) (lf 5033517067)) (node (lf 1035927981128999046) (lf 116558702215196) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8191291231262545068174) (lf 1004400582834143244) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250155) (lf 846753699786522636) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 3227987) (lf 8560181070686570725444) (lf 1204243)) (node (lf 103915460059277) (lf 9298167911833444024360) (lf 103915460059277) (lf 103915460059277)) (node (lf 117112149942421) (lf 1004423674189283364) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867109) (lf 7231952420594004721684) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1253527) (lf 3359103) (lf 1253527) (lf 1253527)) (node (lf 135802102669479) (lf 131953073193006) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 1004423675128807474) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332411) (lf 8117396144929766834212) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 882798992701292586) (lf 4630618117)) (node (lf 1269903) (lf 6715398552731947221016) (lf 1269903) (lf 1269903)) (node (lf 5302181895) (lf 138552827412566) (lf 5302181895) (lf 5302181895)) (node (lf 7986815079) (lf 1044957723190165586) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887652990688889487364) (lf 3326259) (lf 9002839868166017318962) (lf 9887652990688889487364)) (node (lf 12416524455) (lf 8043708243428550230044) (lf 12416524455) (lf 12416524455)) (node (lf 132506252353743) (lf 1044957718492545036) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 8117396131735627300876) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 3342685) (lf 936857581392625734) (lf 1220629)) (node (lf 91277957943850287122137102) (lf 117659287601196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134471) (lf 945847187588923430) (lf 14430134471) (lf 14430134471)) (node (lf 1135043461982863572) (lf 8560226080294565445652) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 85232590957988797898440714) (lf 6346436645261274316816) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622839) (lf 116560715481146) (lf 16711622839) (lf 16711622839)) (node (lf 123709890928797) (lf 122607895412792) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889558109) (lf 7674737337554715590692) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 4764852231) (lf 3522833) (lf 1098976173398310960) (lf 4764852231)) (node (lf 15100813469) (lf 113259898847256) (lf 15100813469) (lf 15100813469)) (node (lf 180325276237892) (lf 9298140911126400680014) (lf 180325276237892) (lf 180325276237892)) (node (lf 66528037642343) (lf 6051198665889813790732) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171471) (lf 3178821) (lf 9002857885863061717048) (lf 1171471)) (node (lf 129205167038635) (lf 95668786282536) (lf 129205167038635) (lf 129205167038635)) (node (lf 12470512453668838203410) (lf 1004411578487455764) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 62129722695729) (lf 1044912086612508684) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 702645114753925252) (lf 3211625) (lf 9003056057440805912656) (lf 702645114753925252)) (node (lf 26941055115281) (lf 123156845821996) (lf 26941055115281) (lf 26941055115281)) (node (lf 16711852185) (lf 1044957720505810986) (lf 16711852185) (lf 16711852185)) (node (lf 16577781943) (lf 7231871364596804927524) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537319477261) (lf 95667175669776) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393267) (lf 123159127523406) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 1004417079266902084) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975708) (lf 765703203366191142) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10268844165) (lf 3440927) (lf 990899676335603760) (lf 10268844165)) (node (lf 125355601207428) (lf 8043537106642709839900) (lf 125355601207428) (lf 125355601207428)) (node (lf 1053962173398212746) (lf 9298240000213807661152) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 136905372803241) (lf 8117306059743079727116) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7600842263877932630150) (lf 3162443) (lf 9003002001051137835064) (lf 7600842263877932630150)) (node (lf 59926403964965) (lf 123156577386536) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995624981) (lf 1004393987374891044) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 765693303735009300) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429659287) (lf 3277173) (lf 14429659287) (lf 14429659287)) (node (lf 102266796662930) (lf 9298239971626505338924) (lf 102266796662930) (lf 102266796662930)) (node (lf 138003542139083) (lf 122610311200816) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130745) (lf 846766893926055972) (lf 16712130745) (lf 16712130745))) (node (node (lf 88521223348365) (lf 113259361976336) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107357) (lf 117659958689846) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 1004418178912763974) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 7748515307749944885286) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 155659) (lf 2105597) (lf 1044928579018031146) (lf 155659)) (node (lf 221199) (lf 6346436649659320827928) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 136353267253326) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 945870277333106768) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3408175) (lf 990907372917112880) (lf 13624254603)) (node (lf 31338833174565) (lf 131951865233436) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712209) (lf 1004410478438940684) (lf 1712209) (lf 1712209)) (node (lf 68727060930605) (lf 936825693676109836) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570256915) (lf 3359063) (lf 936856481880997956) (lf 5570256915)) (node (lf 95119165653132) (lf 6715398563727063498796) (lf 95119165653132) (lf 95119165653132)) (node (lf 14832803989) (lf 122606553235492) (lf 14832803989) (lf 14832803989)) (node (lf 13724918087124272316500) (lf 846758101054357524) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12416393365) (lf 3473791) (lf 12416393365) (lf 12416393365)) (node (lf 1107986675685277862) (lf 9150593962542034059310) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718556701) (lf 1098976173398417458) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 7305757420083579682852) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1155205) (lf 3326211) (lf 8560226092389193351210) (lf 1155205)) (node (lf 1826959) (lf 1245208) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 138553095848026) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 1099000918718709842) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 3522871) (lf 9002902918560800620594) (lf 86321394720907)) (node (lf 128105521160357) (lf 8855446047466539712540) (lf 128105521160357) (lf 128105521160357)) (node (lf 131956429430990) (lf 738671709124853780) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194287) (lf 7305793435686459179020) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980732527781374738436) (lf 3440993) (lf 9003002008747719229510) (lf 83418980732527781374738436)) (node (lf 131403384971407) (lf 138550008840236) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430036119) (lf 1044926379995160614) (lf 14430036119) (lf 14430036119)) (node (lf 8121147507) (lf 8560235087493820203028) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698127515) (lf 8264898028930557345808) (lf 14698127515) (lf 14698127515)) (node (lf 12416524441) (lf 131953878499386) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344028) (lf 891816086688284732) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727329235005) (lf 909817291930681380) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1171591) (lf 3326229) (lf 936849882931986480) (lf 1171591)) (node (lf 1319057) (lf 131951596797976) (lf 1319057) (lf 1319057)) (node (lf 58829979639883) (lf 8265123246295321624660) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032805) (lf 666609717912698892) (lf 8121032805) (lf 8121032805))) (node (node (lf 3154239495) (lf 3293509) (lf 8560172056890246201400) (lf 3154239495)) (node (lf 837765199746654346) (lf 8855220874082240544808) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 118211795902611) (lf 1004417076045676564) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991999184976) (lf 738671705970737172) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 954848892909928580) (lf 3178861) (lf 1044950569519480914) (lf 954848892909928580)) (node (lf 11215841098488869093392) (lf 8265069181109560524844) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1117015867253227672) (lf 122608163455024) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 66528440295481) (lf 747687705345048612) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 51131384569869) (lf 102264245534736) (lf 51131384569869) (lf 51131384569869)) (node (lf 102816351084699) (lf 131955623329876) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 1004423676336767044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1139548161054572732) (lf 936839987327270950) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 756688309946728580) (lf 3178789) (lf 936857579513495600) (lf 756688309946728580)) (node (lf 56628540203047) (lf 6715389547731715719196) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929432590) (lf 14966161471) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117020816129425576) (lf 747674507178983436) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 44532435656717) (lf 3293515) (lf 7305793462074738245692) (lf 44532435656717)) (node (lf 33538393350181) (lf 8265069178910537269288) (lf 33538393350181) (lf 33538393350181)) (node (lf 64327672045637) (lf 1004400584444756004) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577896691) (lf 882786895388868628) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642887) (lf 3375481) (lf 14429642887) (lf 14429642887)) (node (lf 1089973376620322962) (lf 1425454) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003407855771) (lf 14966161456) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712114409) (lf 936838887815643172) (lf 16712114409) (lf 16712114409))) (node (node (lf 121506840682637) (lf 123154966773776) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021021) (lf 8265105215404137693238) (lf 139100906021021) (lf 139100906021021)) (node (lf 1594336947366314084) (lf 1044957722384859206) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 2056431) (lf 8560181054193896308774) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1204357) (lf 17248952545) (lf 8560090984400371990570) (lf 1204357)) (node (lf 516111) (lf 7600815246673852039192) (lf 516111) (lf 516111)) (node (lf 15302557893) (lf 123159530176596) (lf 15302557893) (lf 15302557893)) (node (lf 15638241477) (lf 1044949469739343952) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624369291) (lf 3211569) (lf 120953527566384) (lf 13624369291)) (node (lf 57728185999399) (lf 113260167282716) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192783) (lf 1004413776973873164) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429734148749317144620) (lf 76973062094860) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12013707411) (lf 3539287) (lf 9002956971651933814852) (lf 12013707411)) (node (lf 1433647) (lf 8264925065921484406828) (lf 1433647) (lf 1433647)) (node (lf 134705007206597) (lf 882796792805621798) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641320661) (lf 8560172037099036901396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1319065) (lf 6198790635077291409424) (lf 1319065) (lf 1319065)) (node (lf 1515577) (lf 116560447045686) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441811996) (lf 1004410481391730744) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846315707) (lf 846766897147379748) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 1044928579286925354) (lf 10000375941)) (node (lf 2214830097) (lf 123155503644696) (lf 2214830097) (lf 2214830097)) (node (lf 117661570228358) (lf 136355548954736) (lf 117661570228358) (lf 117661570228358)) (node (lf 15638257831) (lf 122610311331932) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 3359035) (lf 9002947954557074407474) (lf 95117487743109)) (node (lf 1400875) (lf 94569274638376) (lf 1400875) (lf 1400875)) (node (lf 1080987069898670224) (lf 1004396185324437524) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911023) (lf 8560181039900245147660) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046451145187332) (lf 3539297) (lf 1044946171472969802) (lf 10182981046451145187332)) (node (lf 130853629149326) (lf 9150404810258172526636) (lf 130853629149326) (lf 130853629149326)) (node (lf 15101255893) (lf 122606955397162) (lf 15101255893) (lf 15101255893)) (node (lf 7986667575) (lf 990873289130475540) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111115) (lf 6715389541134645952528) (lf 14698111115) (lf 14698111115)) (node (lf 1116994424628641944) (lf 1753174) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1826911) (lf 1004423675799896124) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 8560235096289913225252) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 101162317971504) (lf 11208351879)) (node (lf 1315106069726691365) (lf 8855364980474223640600) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 1486246157188947978) (lf 9150593983432754987092) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 8121032745) (lf 738667307924226060) (lf 8121032745) (lf 8121032745))) (node (node (lf 9731956871) (lf 3227975) (lf 8560181064089500958776) (lf 9731956871)) (node (lf 1053944579064422538) (lf 113260972589096) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1089990970954121427) (lf 1004423673115541524) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 141303419314385) (lf 8560027921910960783380) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910023) (lf 3285391) (lf 9003056064037875679324) (lf 1677910023)) (node (lf 11216124826914660876304) (lf 9150539918246993887276) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1794139) (lf 122608834625584) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 6936741473815424745508) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85837127663781805736280076) (lf 119856431841296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1126003273486385306) (lf 123159932829786) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 17248821469) (lf 122608700719172) (lf 17248821469) (lf 17248821469)) (node (lf 1056863) (lf 1098969576328527910) (lf 1056863) (lf 1056863)))) (node (node (node (lf 92369178460294) (lf 3309861) (lf 1098987168514752560) (lf 92369178460294)) (node (lf 100617059377319) (lf 8855211860285916020764) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967751) (lf 1004392886252634124) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976939) (lf 765688905688498188) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956877) (lf 3457359) (lf 7674737350748855124028) (lf 9731956877)) (node (lf 59927477755949) (lf 8265096200508301541416) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832804051) (lf 1004411579561197604) (lf 14832804051) (lf 14832804051)) (node (lf 16577880275) (lf 945837291111579668) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261025489527685140) (lf 3506553) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 31339772698647) (lf 123156980039726) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 828760192199360562) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185273) (lf 90167201628196) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719730829) (lf 8265096187314162008080) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905906333) (lf 117660227125306) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925351) (lf 1099000917913403462) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 936839989206581286) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 80273610948740) (lf 3187075) (lf 828755797172748330) (lf 80273610948740)) (node (lf 1319063) (lf 94568200896536) (lf 1319063) (lf 1319063)) (node (lf 125358554259588) (lf 119861129461846) (lf 125358554259588) (lf 125358554259588)) (node (lf 15369543845) (lf 1099000918584492112) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559941) (lf 3162419) (lf 134148204101680) (lf 15944059559941)) (node (lf 57728186064937) (lf 123155772080156) (lf 57728186064937) (lf 57728186064937)) (node (lf 6510223377) (lf 1004418175020449804) (lf 6510223377) (lf 6510223377)) (node (lf 1957999) (lf 801717706734059532) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 3195229) (lf 1044942872938086468) (lf 12013756563)) (node (lf 61026184060967) (lf 102266124582956) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002017000365523092) (lf 909818390569893926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205973) (lf 8560199058696801173524) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1946378259) (lf 9150269686876188377104) (lf 1946378259) (lf 1946378259)) (node (lf 66524279021593) (lf 131953610063926) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053766869) (lf 1004417078461595704) (lf 139103053766869) (lf 139103053766869)) (node (lf 9298289549712696230074) (lf 8117450188125295378468) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13221666949) (lf 3375377) (lf 936846584397054000) (lf 13221666949)) (node (lf 6509830161) (lf 7600878297068635340824) (lf 6509830161) (lf 6509830161)) (node (lf 5436399685) (lf 8043744299713359953998) (lf 5436399685) (lf 5436399685)) (node (lf 16577781927) (lf 1099005860212703327) (lf 16577781927) (lf 16577781927))) (node (node (lf 774698310208405636) (lf 3522875) (lf 9003056040948131495986) (lf 774698310208405636)) (node (lf 102816082665643) (lf 8264916056523206393896) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033618214931) (lf 1004403881905946644) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856946281) (lf 936825695555420172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321931657349) (lf 3260771) (lf 8560280156475442823248) (lf 86321931657349)) (node (lf 62125695688749) (lf 113261241024556) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101255833) (lf 1004411579963850794) (lf 15101255833) (lf 15101255833)) (node (lf 16712130743) (lf 1098959680724369428) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 8264916043329066860560) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 2031736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1004411581708681284) (lf 778319) (lf 778319)) (node (lf 141304224719069) (lf 9003001990056021557284) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13356032135) (lf 3440925) (lf 103361341259824) (lf 13356032135)) (node (lf 125905692598437) (lf 6420223628153316507676) (lf 125905692598437) (lf 125905692598437)) (node (lf 128657491869899) (lf 8855446081551400173658) (lf 128657491869899) (lf 128657491869899)) (node (lf 136904835915945) (lf 7231862344203410636812) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13892706443) (lf 3375433) (lf 936849884811231288) (lf 13892706443)) (node (lf 26941055131661) (lf 131952670539816) (lf 26941055131661) (lf 26941055131661)) (node (lf 1089990970954113170) (lf 122605479493652) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140753663541456) (lf 7231871355800711905300) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5838921751) (lf 3482023) (lf 5838921751) (lf 5838921751)) (node (lf 1378164162030886930) (lf 8855446056262632734764) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 104576584825608357357961242) (lf 122609505796144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130805) (lf 765702103854563364) (lf 16712130805) (lf 16712130805))) (node (node (lf 121506572230805) (lf 100065222246416) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860061) (lf 138553498501216) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101206689) (lf 1004413780866187334) (lf 15101206689) (lf 15101206689)) (node (lf 974943) (lf 7305739406784581795878) (lf 974943) (lf 974943)))) (node (node (node (lf 2885787659) (lf 3227943) (lf 1044946171204288560) (lf 2885787659)) (node (lf 100617059360903) (lf 100066027552796) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 1004396184787566604) (lf 113813078204559) (lf 113813078204559)) (node (lf 7181262891) (lf 765688909715030028) (lf 7181262891) (lf 7181262891))) (node (node (lf 14026940557) (lf 3260753) (lf 936852083834486844) (lf 14026940557)) (node (lf 59926403915789) (lf 8265123222106065813544) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785989) (lf 1004417077119418404) (lf 121510330785989) (lf 121510330785989)) (node (lf 16309182643) (lf 1098959680723877908) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893333) (lf 3375485) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957927) (lf 9150404811357684154414) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 1004411580500721714) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615731) (lf 7231952429390097743908) (lf 8389615731) (lf 8389615731))) (node (node (lf 8117414157133615939724) (lf 8855446040869469945872) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516143) (lf 8265069188806141919290) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1004418179181199434) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 1044926380263669798) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 155653) (lf 17249050873) (lf 891806189405732906) (lf 155653)) (node (lf 516129) (lf 85772107743256) (lf 516129) (lf 516129)) (node (lf 140750106329248) (lf 119860592590926) (lf 140750106329248) (lf 140750106329248)) (node (lf 7852630117) (lf 111057922941002) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3309867) (lf 1044949469739221040) (lf 9597722763)) (node (lf 1035927981531652230) (lf 117658213859356) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092566125297806) (lf 846753702135431180) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 882782497342357516) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 3277139) (lf 9002902928456405270596) (lf 3422724115)) (node (lf 103915460010125) (lf 9150666016837537234984) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704470319253) (lf 1044925280483532836) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 7748461254658811691028) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416393367) (lf 3383707) (lf 12416393367) (lf 12416393367)) (node (lf 100617327796375) (lf 8855419035764380090414) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 1044932977064927282) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255266875) (lf 8560118002699601379364) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 8560181056392919564330) (lf 2483200005)) (node (lf 1826971) (lf 6862972505321892069400) (lf 1826971) (lf 1826971)) (node (lf 5839052807) (lf 123159932829786) (lf 5839052807) (lf 5839052807)) (node (lf 7047274567) (lf 115455969452114) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887652997286160605194) (lf 3359031) (lf 9002857882564526833714) (lf 9887652997286160605194)) (node (lf 128105521160359) (lf 8855364982673246896156) (lf 128105521160359) (lf 128105521160359)) (node (lf 123709085573265) (lf 76973062479884) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194347) (lf 828739304498331660) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944596496403) (lf 3318163) (lf 9002947965552190685254) (lf 15944596496403)) (node (lf 91277957943849737030778894) (lf 119858310889516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16577650899) (lf 1004418176765280294) (lf 16577650899) (lf 16577650899)) (node (lf 1117027414004498644) (lf 936830093601931284) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10537361555) (lf 6420223621556246741008) (lf 10537361555) (lf 10537361555)) (node (lf 101717107875993) (lf 117660227125306) (lf 101717107875993) (lf 101717107875993)) (node (lf 139103322218653) (lf 1099000916973879352) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492573) (lf 8560181053094384680996) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2617434119) (lf 3178773) (lf 846777889042399280) (lf 2617434119)) (node (lf 10805780625) (lf 117657945423896) (lf 10805780625) (lf 10805780625)) (node (lf 180326886932550) (lf 8855446074954330406990) (lf 180326886932550) (lf 180326886932550)) (node (lf 8121032807) (lf 666609713886167052) (lf 8121032807) (lf 8121032807))) (node (node (lf 3154255887) (lf 3195205) (lf 7305793459875714990136) (lf 3154255887)) (node (lf 129204227498123) (lf 95668786282536) (lf 129204227498123) (lf 129204227498123)) (node (lf 12470512453668972421138) (lf 909808494965243924) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 70926084186161) (lf 9003056020057410568204) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7822122132367603810436) (lf 3260777) (lf 8560280157574954451026) (lf 7822122132367603810436)) (node (lf 62125695672361) (lf 131952938975276) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711950489) (lf 93465736896554) (lf 16711950489) (lf 16711950489)) (node (lf 16577650871) (lf 7453232293481722200100) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 95667175669776) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399583387) (lf 131955220676686) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 945863680263340100) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975676) (lf 801731996492890150) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 11342585989) (lf 3473695) (lf 1044942872669356080) (lf 11342585989)) (node (lf 125355869642884) (lf 8855193845887406506012) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 122608700391487) (lf 1695823) (lf 1695823)) (node (lf 1117024664621465828) (lf 8560027917512914272268) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1187857) (lf 3195211) (lf 1044936275868319800) (lf 1187857)) (node (lf 33538124898317) (lf 131952670539816) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158341) (lf 1004396186398179364) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 9002776801278559600660) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 3309941) (lf 12282159251) (lf 12282159251)) (node (lf 133053390700723) (lf 9298276000423524368428) (lf 133053390700723) (lf 133053390700723)) (node (lf 121510733373595) (lf 127550328922160) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283625) (lf 882795691481890852) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 103914654638229) (lf 116557896908816) (lf 103914654638229) (lf 103914654638229)) (node (lf 16980091067) (lf 123157516910646) (lf 16980091067) (lf 16980091067)) (node (lf 876647) (lf 990900776048754758) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 8117450189224807006246) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1161938600137375748) (lf 17249018097) (lf 93465736511530) (lf 1161938600137375748)) (node (lf 778267) (lf 6420223625954293252120) (lf 778267) (lf 778267)) (node (lf 5704818693) (lf 138552290541646) (lf 5704818693) (lf 5704818693)) (node (lf 7852564517) (lf 1004418179583852624) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3457327) (lf 115455969345584) (lf 11476787339)) (node (lf 57727112241189) (lf 138548935098396) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510223439) (lf 891789698409218060) (lf 6510223439) (lf 6510223439)) (node (lf 68726792429613) (lf 945832893065068556) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5570453523) (lf 3424599) (lf 9002947964452679057476) (lf 5570453523)) (node (lf 103365704237196) (lf 95669054717996) (lf 103365704237196) (lf 103365704237196)) (node (lf 16443416773) (lf 1098968476817285156) (lf 16443416773) (lf 16443416773)) (node (lf 13724936101522781798484) (lf 9002857866071852417044) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1253525) (lf 3506559) (lf 1253525) (lf 1253525)) (node (lf 1107986675685277846) (lf 102266795671606) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12839492374438441861204) (lf 1098976173398679602) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599003) (lf 7453331372673524531236) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1220741) (lf 3350935) (lf 936842188229836842) (lf 1220741)) (node (lf 999887088542466190) (lf 113259898847256) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 118211393151111) (lf 131956428636256) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040927463) (lf 1044956066809110620) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 3178809) (lf 9002920932959310135346) (lf 95117487743115)) (node (lf 15637749925) (lf 6420241649148895789096) (lf 15637749925) (lf 15637749925)) (node (lf 123159329751184) (lf 1004392886789505044) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040943823) (lf 8560172032700990390284) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981046451145187346) (lf 3473761) (lf 1044943972449714246) (lf 10182981046451145187346)) (node (lf 131403384938639) (lf 100067101294636) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164807) (lf 91266713640998) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 945837292856688660) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 8855193839290336739344) (lf 12550627475) (lf 12550627475)) (node (lf 16711622825) (lf 138550948364346) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520860) (lf 1004411581171810364) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68726792364093) (lf 8117504231320823922724) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1237127) (lf 3375385) (lf 945857082320945200) (lf 1237127)) (node (lf 15100813457) (lf 138548666662936) (lf 15100813457) (lf 15100813457)) (node (lf 1486246157188972619) (lf 8855419056655101018196) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8121098345) (lf 9002677717688710758412) (lf 8121098345) (lf 8121098345))) (node (node (lf 5301723143) (lf 3342661) (lf 882806689282687032) (lf 5301723143)) (node (lf 1053944579064430763) (lf 9150368779262130241576) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 133605361361107) (lf 945837291984273428) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991998988336) (lf 7231862348601457147924) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 954848893111279748) (lf 3244397) (lf 9003056058540317540434) (lf 954848893111279748)) (node (lf 11216124826914795126824) (lf 8855364991469339918380) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136353804877976) (lf 107758515421232) (lf 136353804877976) (lf 136353804877976)) (node (lf 70926621122665) (lf 9002758795676143108132) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85835946946058649289785356) (lf 1179664) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 846779546229620890) (lf 138552693194836) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 106390194929471084095471648) (lf 1044942872669577284) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609204125884) (lf 990883183661023270) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 83572548485252) (lf 3195173) (lf 990900775847247920) (lf 83572548485252)) (node (lf 10847144912193109426215) (lf 94568469331996) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 114912858300615) (lf 666609717040283660) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117024664621465768) (lf 7231871351402665394188) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 44533509398541) (lf 3342667) (lf 7674728343549600366652) (lf 44533509398541)) (node (lf 26941055082509) (lf 8855364989270316662824) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995510293) (lf 882795693293994020) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846332147) (lf 891794094777827348) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429905047) (lf 3408249) (lf 14429905047) (lf 14429905047)) (node (lf 1499191) (lf 113261375242286) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 134148203733040) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 945846087204601892) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 103914386137229) (lf 131951059927056) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 8265123229802647207990) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 108858899685446) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 8560199068592405823526) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1138823) (lf 2105585) (lf 9002812842170206535722) (lf 1138823)) (node (lf 778255) (lf 7895963151853741735960) (lf 778255) (lf 778255)) (node (lf 14228693124) (lf 131955623329876) (lf 14228693124) (lf 14228693124)) (node (lf 15638241445) (lf 1044957723055947856) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624500363) (lf 3244337) (lf 1098999263142838320) (lf 13624500363)) (node (lf 31339370061861) (lf 116558702215196) (lf 31339370061861) (lf 31339370061861)) (node (lf 53331750412305) (lf 936825694683004940) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429788193594314407980) (lf 1098955282677366796) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161191059) (lf 3440987) (lf 8560280149878373056580) (lf 14161191059)) (node (lf 26941189349415) (lf 8855220876281263800364) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330671253) (lf 1004410480183771174) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576213) (lf 9002893894868871446548) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416458905) (lf 6346364587667236257808) (lf 12416458905) (lf 12416458905)) (node (lf 31339772715033) (lf 117659958689846) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709890978005) (lf 891813887665029176) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846250203) (lf 7305793448880598712356) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11074117765) (lf 3260685) (lf 9003056036550084984874) (lf 11074117765)) (node (lf 6509830173) (lf 131951596797976) (lf 6509830173) (lf 6509830173)) (node (lf 126457663250566) (lf 138554572243056) (lf 126457663250566) (lf 126457663250566)) (node (lf 16040911047) (lf 1099000919389798492) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 3391803) (lf 8560235103986494619698) (lf 95118293082253)) (node (lf 32438747504683) (lf 7600833269868454576168) (lf 32438747504683) (lf 32438747504683)) (node (lf 131956429430928) (lf 81370236190740) (lf 131956429430928) (lf 131956429430928)) (node (lf 16040714415) (lf 891789699281633292) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321931657363) (lf 3162467) (lf 8117513262709334491216) (lf 86321931657363)) (node (lf 130853629116558) (lf 9297978762848117375020) (lf 130853629116558) (lf 130853629116558)) (node (lf 16711868629) (lf 882798991828877354) (lf 16711868629) (lf 16711868629)) (node (lf 16712130803) (lf 9003001981259928535060) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698373275) (lf 6862963493724590800912) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 1785946) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1044957721713770556) (lf 794719) (lf 794719)) (node (lf 139105067245789) (lf 945846088949710884) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 1098979471933243440) (lf 13355835527)) (node (lf 10773348923201055662084) (lf 8043735262827291246616) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12175328519692063694858) (lf 9298167936022699835476) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 108807751488355205487820840) (lf 6567779557548658819084) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11745239183) (lf 3260743) (lf 9002902921859335503928) (lf 11745239183)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (node (lf 981902380739747986) (lf 1044916484390510612) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1153054011731804368) (lf 738671709997269012) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3691192343) (lf 3375473) (lf 1098999263142969436) (lf 3691192343)) (node (lf 1466419) (lf 8855401020266358947884) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 122609103093808) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515448) (lf 7305676355290286866468) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736230924) (lf 123154966773776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126002723126591642) (lf 131956025983066) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101304993) (lf 1098986069003329604) (lf 15101304993) (lf 15101304993)) (node (lf 1007735) (lf 8560090982201348735014) (lf 1007735) (lf 1007735)))) (node (node (node (lf 92369178460292) (lf 3326245) (lf 936859778536783920) (lf 92369178460292)) (node (lf 96218610196615) (lf 9297933718055750565916) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858267791) (lf 747674510333100044) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255283307) (lf 6789167508031340363788) (lf 8255283307) (lf 8255283307))) (node (node (lf 114908697059469) (lf 3490127) (lf 8560181066288524214332) (lf 114908697059469)) (node (lf 59926672416781) (lf 8855392010868080934952) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916741) (lf 909817291058266148) (lf 14295916741) (lf 14295916741)) (node (lf 16577880243) (lf 990873288056373268) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330428900450345598996) (lf 3539321) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 65424767508519) (lf 131953073193006) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 882803389875388466) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018041) (lf 1098968476816900132) (lf 17249018041) (lf 17249018041))) (node (node (lf 6936696433977169445004) (lf 8855391997673941401616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1135011022429847708) (lf 119859250413626) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990887) (lf 936859779543466058) (lf 1990887) (lf 1990887)) (node (lf 1153058960071049438) (lf 9002947947960004640806) (lf 1153058960071049438) (lf 1153058960071049438))))) (node (node (node (node (lf 1089541) (lf 3195139) (lf 9002839863767970807850) (lf 1089541)) (node (lf 1319055) (lf 94568200896536) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 1099005867796758692) (lf 990907373118521426) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 24740957921293) (lf 3195187) (lf 7231952437086679138354) (lf 24740957921293)) (node (lf 101716168335525) (lf 131951865233436) (lf 101716168335525) (lf 101716168335525)) (node (lf 7583965201) (lf 990868890211549196) (lf 7583965201) (lf 7583965201)) (node (lf 7584211023) (lf 9002812825677532119052) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 3244381) (lf 9003056050843736145988) (lf 14161240211)) (node (lf 25841409253391) (lf 1409068) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 1004413778718703654) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 909808495837659156) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959660571) (lf 9297843639466133225488) (lf 3959660571) (lf 3959660571)) (node (lf 11511308765289750265880) (lf 138550679928886) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 121510733455517) (lf 990893079467360312) (lf 121510733455517) (lf 121510733455517)) (node (lf 2072701) (lf 8560172045895129923620) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221798021) (lf 3440913) (lf 990889780730806320) (lf 13221798021)) (node (lf 10805813401) (lf 7896026202248525037592) (lf 10805813401) (lf 10805813401)) (node (lf 7047012421) (lf 8265105228598277226574) (lf 7047012421) (lf 7047012421)) (node (lf 15503777959) (lf 1099005867393450088) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907479523466) (lf 3326269) (lf 1098976173398786098) (lf 774704907479523466)) (node (lf 96218878664843) (lf 8855211866882985787432) (lf 96218878664843) (lf 96218878664843)) (node (lf 12470512453668972429395) (lf 882786897200971796) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 62129856946225) (lf 8560235083095773691916) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108525703317) (lf 3309923) (lf 990906274479308880) (lf 117108525703317)) (node (lf 26941189333009) (lf 116559775957036) (lf 26941189333009) (lf 26941189333009)) (node (lf 16711868569) (lf 909820589593149482) (lf 16711868569) (lf 16711868569)) (node (lf 16577880279) (lf 747687701318516772) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129237069845) (lf 8855211853688846254096) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550600218) (lf 2064508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 909834883244310596) (lf 1843423) (lf 1843423)) (node (lf 141304224719037) (lf 1044925280752042020) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10268844167) (lf 3522845) (lf 891820483057057840) (lf 10268844167)) (node (lf 94569275629700) (lf 92369446043676) (lf 94569275629700) (lf 94569275629700)) (node (lf 119860593516682) (lf 9150666044325327929434) (lf 119860593516682) (lf 119860593516682)) (node (lf 136905372803301) (lf 7305649320498383061004) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11745222791) (lf 3424585) (lf 8560235107285029503032) (lf 11745222791)) (node (lf 59926672416811) (lf 138549740404776) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 1098959680724262932) (lf 1744981) (lf 1744981)) (node (lf 1153054011731804368) (lf 7748380189865518874644) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10268893331) (lf 3506545) (lf 10268893331) (lf 10268893331)) (node (lf 102816619585683) (lf 9150593961442522431532) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 115455096930352) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554745) (lf 9002776810074652622884) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914386186381) (lf 7822257235954015617040) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570745373) (lf 138554572243056) (lf 68723570745373) (lf 68723570745373)) (node (lf 9445746397716005126304) (lf 936857580520210502) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 909407) (lf 7674674288259443916838) (lf 909407) (lf 909407)))) (node (node (node (lf 5033271307) (lf 3309863) (lf 111057922768944) (lf 5033271307)) (node (lf 819750800968704134) (lf 102265050841116) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131405532717199) (lf 76972189679628) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 9002776796880513089548) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817677) (lf 3293521) (lf 945859283089244220) (lf 114909770817677)) (node (lf 59927477723149) (lf 8855419032465845207080) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206611) (lf 945846088077295652) (lf 134705007206611) (lf 134705007206611)) (node (lf 9224480056519836713138) (lf 7748434233061047418900) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094462613) (lf 3391869) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 113261375242286) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 936846585403932722) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615723) (lf 7305739405685070168100) (lf 8389615723) (lf 8389615723))) (node (node (lf 8117414155484147122316) (lf 9150593946049359642640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685090977) (lf 8265123232001670463546) (lf 12685090977) (lf 12685090977)) (node (lf 7315726437) (lf 990902975072010314) (lf 7315726437) (lf 7315726437)) (node (lf 8658067553) (lf 9003056034351061729318) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 90119) (lf 17249050865) (lf 936842186350526506) (lf 90119)) (node (lf 778273) (lf 6715317487938654404632) (lf 778273) (lf 778273)) (node (lf 17181409440) (lf 123159127523406) (lf 17181409440) (lf 17181409440)) (node (lf 7315693637) (lf 122609103372362) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403029131) (lf 3326251) (lf 114356457701424) (lf 10403029131)) (node (lf 1384489) (lf 119857237147676) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125265038) (lf 1004406080392364044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1126030764498567338) (lf 891789696731316236) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5570207763) (lf 3293523) (lf 8560199085085080240196) (lf 5570207763)) (node (lf 846771849111306380) (lf 9298275998224501112872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832804037) (lf 1044957720103157796) (lf 14832804037) (lf 14832804037)) (node (lf 112434676557187077582389332) (lf 8560117993903508357140) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10805780629) (lf 3408255) (lf 10805780629) (lf 10805780629)) (node (lf 135801968320663) (lf 9298140893534214635566) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555767837) (lf 1044957721042681906) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255135803) (lf 828752498637864996) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 891806191956049962) (lf 4630683653)) (node (lf 1237135) (lf 100065759117336) (lf 1237135) (lf 1237135)) (node (lf 47834057990151) (lf 131956025983066) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 122609640243282) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887652997285959254020) (lf 3424567) (lf 8560172053591711318066) (lf 9887652997285959254020)) (node (lf 15637749927) (lf 8043735265026314502172) (lf 15637749927) (lf 15637749927)) (node (lf 132505178595473) (lf 122604942622732) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194343) (lf 9002839847275296391180) (lf 16175194343) (lf 16175194343))) (node (node (lf 46731190542357) (lf 3375457) (lf 8560235114981610897478) (lf 46731190542357)) (node (lf 96218744414351) (lf 123156845821996) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134423) (lf 990883183862710310) (lf 14430134423) (lf 14430134423)) (node (lf 1135041812513980628) (lf 9002947938064399990804) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10537361547) (lf 92368640737296) (lf 10537361547) (lf 10537361547)) (node (lf 136901614297257) (lf 119859250413626) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135030266232520916) (lf 882808887433527356) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68727329366109) (lf 891802893421166628) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4764917767) (lf 3277077) (lf 882806686598234160) (lf 4764917767)) (node (lf 1319065) (lf 119856968712216) (lf 1319065) (lf 1319065)) (node (lf 180326886932548) (lf 9298239990318203011150) (lf 180326886932548) (lf 180326886932548)) (node (lf 7047274537) (lf 7231790286609372577804) (lf 7047274537) (lf 7047274537))) (node (node (lf 5301739535) (lf 3227973) (lf 7674728341350577111096) (lf 5301739535)) (node (lf 102816082649227) (lf 7822203205952626606120) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953392339) (lf 1004413777510744084) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722499121) (lf 1098955282677858316) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 954848893111279762) (lf 3309929) (lf 990907373990936658) (lf 954848893111279762)) (node (lf 62125695672337) (lf 136350985551916) (lf 62125695672337) (lf 62125695672337)) (node (lf 136354475983060) (lf 122606955888682) (lf 136354475983060) (lf 136354475983060)) (node (lf 9150697582724241866934) (lf 7674593222366639472676) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129237020685) (lf 8855220860888101011472) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001394393259) (lf 138552290541646) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695248) (lf 1004418178778546244) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9445872513900345000124) (lf 828753594659766310) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11342651525) (lf 3490079) (lf 107759387836464) (lf 11342651525)) (node (lf 1368103) (lf 9150341751067296202780) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 122610311200831) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052579048063144) (lf 738667311950757900) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 26939175854093) (lf 3244363) (lf 9003056044246666379320) (lf 26939175854093)) (node (lf 59927477723179) (lf 136350717116456) (lf 59927477723179) (lf 59927477723179)) (node (lf 46734814781461) (lf 90166329212964) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332403) (lf 828743699055116308) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429642899) (lf 3342709) (lf 14429642899) (lf 14429642899)) (node (lf 133053122240658) (lf 100067235512366) (lf 133053122240658) (lf 133053122240658)) (node (lf 138003407855819) (lf 127558314950704) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018101) (lf 891802890870849572) (lf 17249018101) (lf 17249018101))) (node (node (lf 121506840682645) (lf 117657408552976) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916399599773) (lf 138550679928886) (lf 103916399599773) (lf 103916399599773)) (node (lf 942183) (lf 1004423676470984774) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 8560172046994641551398) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1106053) (lf 17249018081) (lf 1098971775351783466) (lf 1106053)) (node (lf 188431) (lf 92369177608216) (lf 188431) (lf 188431)) (node (lf 1459221260487139332) (lf 117661971955796) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 6778560549) (lf 990906273606893648) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3506479) (lf 1098993765584617520) (lf 13624270987)) (node (lf 31339370061863) (lf 100066027552796) (lf 31339370061863) (lf 31339370061863)) (node (lf 7583965263) (lf 1004411577950584844) (lf 7583965263) (lf 7583965263)) (node (lf 13429788193594314408036) (lf 990868890009862156) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10134659219) (lf 3473751) (lf 8117513256112264724548) (lf 10134659219)) (node (lf 846771849111306380) (lf 7600842279266732589100) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295802005) (lf 1099000915631702052) (lf 14295802005) (lf 14295802005)) (node (lf 13724936103172250566740) (lf 7748515297854340235284) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12416393365) (lf 3539327) (lf 12416393365) (lf 12416393365)) (node (lf 1107986675685179542) (lf 1490998) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12839366271999406669852) (lf 1099000916571226162) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980598971) (lf 7674692301558441803812) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1351813) (lf 3178765) (lf 9002947950159027896362) (lf 1351813)) (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (node (lf 127007486173319) (lf 136354475212896) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577798375) (lf 1044957723861254236) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 3277113) (lf 8117504239017405317170) (lf 95118293049483)) (node (lf 15637881001) (lf 94569274638376) (lf 15637881001) (lf 15637881001)) (node (lf 131955422773392) (lf 747678908379611156) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040943791) (lf 882782500026875916) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981044251920580612) (lf 3490145) (lf 9003056051943247773766) (lf 10182981044251920580612)) (node (lf 96218677297294) (lf 7822239236948668891180) (lf 96218677297294) (lf 96218677297294)) (node (lf 118211661586583) (lf 122606687453222) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 9002956945263654748180) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 6420241635954756255760) (lf 14698111123) (lf 14698111123)) (node (lf 16711622809) (lf 1687630) (lf 16711622809) (lf 16711622809)) (node (lf 1135028616763703452) (lf 936852082962071612) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658288700) (lf 8560226089090658467876) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1368199) (lf 3408153) (lf 990893079265738800) (lf 1368199)) (node (lf 1843361) (lf 8043708241229526974488) (lf 1843361) (lf 1843361)) (node (lf 1486237360290619402) (lf 9298140914424935563348) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 66528037642281) (lf 6125057699778824273932) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301985295) (lf 3162439) (lf 9002893914660080746552) (lf 5301985295)) (node (lf 1053937981860438154) (lf 100066832859176) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410819158163) (lf 1004418175557320724) (lf 120410819158163) (lf 120410819158163)) (node (lf 111225898279995991730552880) (lf 7305649324896429572116) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1237015) (lf 3260781) (lf 1098993765584830546) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 8265096202707324796972) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136354475983000) (lf 122608700391472) (lf 136354475983000) (lf 136354475983000)) (node (lf 66528306077753) (lf 765702099828031524) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127537679366701088780) (lf 113259361976336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1126003273486450858) (lf 119861129461846) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 12987084341976450596896) (lf 1044957722250641476) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056891) (lf 1044926379994775590) (lf 1056891) (lf 1056891)))) (node (node (node (lf 92368641507460) (lf 3227941) (lf 1044943972181000240) (lf 92368641507460)) (node (lf 10847144907794660253702) (lf 8043555121041219354652) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 131405666967755) (lf 1004384090159480844) (lf 131405666967755) (lf 131405666967755)) (node (lf 1117024664621449384) (lf 8560036924712169029644) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10035389081661512728588) (lf 3359055) (lf 8560172059089269456956) (lf 10035389081661512728588)) (node (lf 59926672416805) (lf 9150512894450206359592) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327672045589) (lf 1004410480049553444) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662547) (lf 909808493555744788) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026202252887867526) (lf 3424633) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772796967) (lf 116559910174766) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 134148203995184) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712114361) (lf 990882084149395492) (lf 16712114361) (lf 16712114361))) (node (node (lf 121506572181645) (lf 136349106503696) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091053) (lf 9150593966940080570422) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 122608834936902) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 8117504232420335550502) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1204359) (lf 2105569) (lf 7231952432688632627242) (lf 1204359)) (node (lf 86441664369572614215221262) (lf 9150341748868272947224) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15302434948) (lf 136353669906516) (lf 15302434948) (lf 15302434948)) (node (lf 16443547845) (lf 114356457824336) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3309873) (lf 127550597431344) (lf 7453250302387237781643)) (node (lf 57727649128485) (lf 117658213859356) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434513) (lf 1004417075508805644) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788191944845590572) (lf 6789203536828359393292) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12013723795) (lf 3539291) (lf 990899677409542212) (lf 12013723795)) (node (lf 26941189349391) (lf 9150368781461153497132) (lf 26941189349391) (lf 26941189349391)) (node (lf 134705007206549) (lf 891803992060379174) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028069) (lf 8560181044298291658772) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1515673) (lf 83572547584016) (lf 1515673) (lf 1515673)) (node (lf 66524279136297) (lf 119858981978166) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218715) (lf 1004411580903374904) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 7674728330355460833316) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221601413) (lf 3293453) (lf 828760191729549360) (lf 13221601413)) (node (lf 2214797329) (lf 138548666662936) (lf 2214797329) (lf 2214797329)) (node (lf 126458200121478) (lf 138555109113976) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040911015) (lf 127550597431391) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 3440955) (lf 9002956961756329164850) (lf 6346382602072256233604)) (node (lf 10994736874783114616842) (lf 7822194198753371848744) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1728595) (lf 122605479002132) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 8117504218126684389388) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108257235091) (lf 3195235) (lf 8560235120479169036368) (lf 117108257235091)) (node (lf 26941189365801) (lf 8855274919476792344620) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150809) (lf 1004410480452206634) (lf 14430150809) (lf 14430150809)) (node (lf 16712130791) (lf 1044916484659019796) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618171440365453450) (lf 94567664025616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 1835104) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 122608163848252) (lf 778331) (lf 778331)) (node (lf 139105067245757) (lf 8560280132286187012132) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 11208417415) (lf 3326235) (lf 936852081955274800) (lf 11208417415)) (node (lf 1315106069458231300) (lf 9150666008041444212760) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 129207314800843) (lf 9150666041026793046100) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803303) (lf 6789140486433576091660) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892722831) (lf 3293511) (lf 8117504242315940200504) (lf 13892722831)) (node (lf 26941055131685) (lf 117659019165736) (lf 26941055131685) (lf 26941055131685)) (node (lf 1089988771796639890) (lf 1044957719029415956) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140753663541480) (lf 9002749779680795328532) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5838675991) (lf 3441009) (lf 1099005860212736104) (lf 5838675991)) (node (lf 1378133375436873746) (lf 8265123224305089069100) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 67626206978131) (lf 114354578513968) (lf 67626206978131) (lf 67626206978131)) (node (lf 13872528070710259417144) (lf 7674611236765148987428) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86322065875085) (lf 131951059927056) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 1099000917779185732) (lf 141302345474257) (lf 141302345474257)) (node (lf 1007711) (lf 9002812839971183280166) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1138699) (lf 3162407) (lf 945866977925742640) (lf 1138699)) (node (lf 127005338443943) (lf 95667980976156) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967695) (lf 1004393985764278284) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742795) (lf 6936741460621285212172) (lf 7315742795) (lf 7315742795))) (node (node (lf 14026940559) (lf 3178833) (lf 891816087560699964) (lf 14026940559)) (node (lf 33538124849165) (lf 9150539916047970631720) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443416787) (lf 1004413778584485924) (lf 16443416787) (lf 16443416787)) (node (lf 16846315731) (lf 1044916484390125588) (lf 16846315731) (lf 16846315731))) (node (node (lf 1261038684137005078) (lf 3187075) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 93696104730989123407855638) (lf 138550143057966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1004410480989077554) (lf 1810525) (lf 1810525)) (node (lf 16712016057) (lf 801730900873592868) (lf 16712016057) (lf 16712016057))) (node (node (lf 8117288054694580748428) (lf 8265123208911926280208) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516155) (lf 123157785346106) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 1004417079669555274) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 9002956955159259398182) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1409392645) (lf 3219847) (lf 846770195682263082) (lf 1409392645)) (node (lf 1826977) (lf 8855211858086892765208) (lf 1826977) (lf 1826977)) (node (lf 5839118407) (lf 131955757547606) (lf 5839118407) (lf 5839118407)) (node (lf 1892455) (lf 1004423677276291154) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 3277107) (lf 8560118010396182773810) (lf 80999653353768227677749252)) (node (lf 11342766245) (lf 136349911810076) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192721) (lf 1004423672578670604) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 6936804511016068513804) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161436819) (lf 3277149) (lf 1098986069003436100) (lf 14161436819)) (node (lf 61026049810471) (lf 113261241024556) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 936839988334166054) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618513108) (lf 9002920916466635718676) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6107144219) (lf 6346382602065745772560) (lf 6107144219) (lf 6107144219)) (node (lf 12416639145) (lf 1523770) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766813) (lf 1044957721445335096) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732084829) (lf 882795694166409252) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1105927) (lf 3457297) (lf 1044932977064558640) (lf 1105927)) (node (lf 10805813393) (lf 7600896311467144855576) (lf 10805813393) (lf 10805813393)) (node (lf 7047094343) (lf 8265123242996786741326) (lf 7047094343) (lf 7047094343)) (node (lf 9076870068535266164902) (lf 134148204101727) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907278172292) (lf 3350935) (lf 8117414170323392626744) (lf 774704907278172292)) (node (lf 129204361732267) (lf 9150359772062875484200) (lf 129204361732267) (lf 129204361732267)) (node (lf 12470404365078758055954) (lf 1004410478975811604) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 62129856716849) (lf 945832894810177548) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108257235077) (lf 3342691) (lf 9003002014245277368400) (lf 117108257235077)) (node (lf 62125695688745) (lf 117659287601196) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711950549) (lf 936842187357421610) (lf 16711950549) (lf 16711950549)) (node (lf 16577880247) (lf 6789149506826970382372) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537051025421) (lf 9150359758868735950864) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399648939) (lf 116562057658446) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 1004413780731969604) (lf 1827035) (lf 1827035)) (node (lf 141304224522429) (lf 9003056033251550101540) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11342585991) (lf 3359007) (lf 936856480001851440) (lf 11342585991)) (node (lf 125355869667493) (lf 92369446043676) (lf 125355869667493) (lf 125355869667493)) (node (lf 128656686538890) (lf 9298239996915272777818) (lf 128656686538890) (lf 128656686538890)) (node (lf 132506789388457) (lf 7453223273088327909388) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892706439) (lf 3457353) (lf 9002956965054864048184) (lf 13892706439)) (node (lf 33538124898341) (lf 113260972589096) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132995625029) (lf 1099000914557960212) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663492304) (lf 8560036929110215540756) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10268893319) (lf 3539313) (lf 10268893319) (lf 10268893319)) (node (lf 133603213631667) (lf 9298167914032467279916) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 122609640030256) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130793) (lf 801730896981262372) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506572230797) (lf 8855274904083629555728) (lf 121506572230797) (lf 121506572230797)) (node (lf 1423205656064000028) (lf 7896044233139708969014) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 843877) (lf 1004417079401119814) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 8560118003799113007142) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2885804043) (lf 3326247) (lf 1098989367538040880) (lf 2885804043)) (node (lf 1035927981531660455) (lf 1277980) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131405532684431) (lf 122604942131212) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943787) (lf 801717702841729036) (lf 16040943787) (lf 16040943787))) (node (node (lf 14027071633) (lf 3162451) (lf 1044938474891575356) (lf 14027071633)) (node (lf 103915460059301) (lf 8855446054063609479208) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330785941) (lf 1004418176631062564) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 8560090972305744085012) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 3416479) (lf 10268893333) (lf 10268893333)) (node (lf 135802102669491) (lf 116559910174766) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 1004417078058942514) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 7453313358275015016484) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414157133615890572) (lf 9298167898639304491024) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17248526521) (lf 9150666026733141884986) (lf 17248526521) (lf 17248526521)) (node (lf 7852597349) (lf 1004423676739420234) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 828755793683021866) (lf 8658034801) (lf 8658034801)))))))
set_option maxRecDepth 524288 in
private def p36577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b747f452db8a16051a96cc247080d4b5e4248964865b1fd4196822ca5ab016c31e8438a5a7037406c801aa5a31cec967c16107193f8e77a9059038a3a3a160c1b105813b769678edd09e23f8a967c4e909ca3b6a966c0d523714b2e0ce81d0a21f13a4887511189e213a488852c983664b1e068822ca58b20042c392b9046a24cc0e8885d918221722e7c5b50b9d4b0e2e085bd0a8d4b06319866aa57f1a9c35285f8a57b16d440085cb0ea64aee495896f92e225ba95cc5b5046a161c2e552b7809e00b403552618c3649828a4cf352232139c8a452b58fc61fa43e152af8df64aba7fbc8070f893fa67708ff709ce3fa2959ccdf1c56139c6eb52b1a0d23bec273908ea55f047c26b52ad8d0a17e2955c02f009e01aa443c8bf110d4aa608a84d8a54f4a7c95152a58b8216f42a552a3809e0a0a950c5bf0b82134a94fc63b0c6e1fd294ec2f305fa394a94dc11509ad4a663c783d0a433201c90c52979016101294ac02d031a01c28cfc631086922268cf8888a52706a40fd52918d0a0254168528f847e02d4080528d8482100273bc61904c939ce739928b1cee0b74754528ba2b60b6473d4e739ce63a0c1738e92a2eb0bc48ba528986624a1e35986af0bf14a1603d82b891030ba44405283902e1022940c29d071a0a1293fc039028549f66138c350af630b293dc02324e949e604182b8a4ef0c1493452758c0e103a440c6070cf201ec01182b91102103a465c925119549ce30d803d04c549c630c8720a4df041c01284e923a647240974849924a2122936c03504b949ae1cd870aa4d300d413252678f8249962848722a4c72334425c8bf1095498601e82608f3717cc2fa879aa30b18f48c244858b7a129406b8484a4bf205c1278404a4bb202c3e4525b902e093c20352598d3e0fec1a080c50641495e06a8100a4ab0fc4929c80b080d1b3634f868b0d9949462da8803093e1732927c24b080d1f3605a80af0f9a014c00d524d8c0a1ea434b524b91362112924d229100a1fd2923c5c30b8210e23b9c7610ee61fd2922c083056d226e4bb889aa4872d0c3458c30a48300e4131523f823e136a1bbc3f906ed48f630a8260a4770154070843886c3006c8c48361071948e601a8260a46f022c22e52358356069c22e52338b8205ac918c01b034a08b2917c49f0926278a916c985111148ae494885992fe2162914c78b0f1217e2060c57d168102f605e80110181489e045845ea44b20441d18408a4471a7c19f86ce86471a7c1348322a34b170c07091a4a443022c230521f8f2213342b8492f926224ba90ec033243746ac00d47978f2e486635287f4a42f00ec20b52158e321f1a909c24f0811484637d811f06cd07fe37585f90e6e1c920fec1fd043207fa8fbc5eb23ee1a5a907c4f1020a04c2906c60304ad482e04885f305a648260d6801aa40f1aac36d520585f20962901c0fb0171480640387c2a3ff253443751fd9216261442651fb8f4e1a5a8fcc5ed086947de4a58977126947d63d384ef0e1947ce01082fb04b147c633b8692a3df0f1411651ed90ee252a8f5c69723d3231c4a6c9691299479e0f480f9016d478e3d4870c9103478c44051e58e8a05b41c648e391c6478e4bb88c2a3c31ae425751df91c625dc43551dd8022105a8edc18702f608b28ecc60b004e13c420751d78df21e641b451d589d2041c09851d38c1a09628e8c235042e172c42f8985124d473e37191cd820e130a8e5c131239321c4423c953108d1d964718977105d1d663ac87650fe9471e0e380a8a38b055c396817723871d5c8e0c853126225ca8dfc511028d46f635486daa377087410d83350fde0e3a8dcc6ab066946de1fc81550e5e0de43ab88a5130a25aa0a6c61504bd051e0a68013028d01d604480b680e701d40078072a36b1d7c3b8c7710fe946ce31982a50dbf0e0434cc05705051a5634c85e10d2905f68d5822d02fa050a36cc6d90fca1b7a8d8c6770d2d46be342809508bd46b62fc86b70dda1fd28d5c111021e08b28d4c29d04b9469e44d897712c1469635a8484a2bf170c35a84888f9b075c0f180af045a043c8af47cb8f961f843e6515f8172006c0eb81e322bd468e001919890ff170c242482d905a21fa8d0c87d11af249446b519f930a2552467c97711c5206e40d88ce928725dc440490582c608b2412c8251209207e40f8942913f209444f48d1903e23428cec50f0829466e30d8416a33319dc228519791ce25a448151958d2e464e4718977129521e64bc887891d7185c47551918c26105a475c519083120a641488eaa31f21e44bc8882a31b1ffc3aa487792ee21da8c5c11509f2052a41fc92d12b620fa0b5c16702d6006a8c4c16902ca006a0afc15f02ba006a8c3c78d035615c28c2c05b0505460e1f191818482101a109c21304161e041de87b122ff22cc4c2897aa2fb044c1b3472980be019400d47238e5217c4391517ba2f239cc17d900ca2f30bbc17682d71cf53d3e7298f7305d23d3a7e0cfc11eea0bd4734517785f60bbc74a517585ea0b6c80f51738d921b1c8725171822645be3788366a2db069c0d58460a2d717fc3a7870685831f8416083d2a2d31f840d483d0a2cb45948b3c499091e301a8b2cc2d093627b28b1c7e722c3014c8afc0570459106e01b841aa2bb00cc0a5515b85fa0bcc1738e72a2b30b9c17982f91e9d) (ReplayFast.packedGroup 6 0x28c9e9c83911994f46016930100354f3e98892f8a79b00c420a53cb8d0a21fa9e4c0590a5618e421b41798462049c0bc884f039d4f1e0688100a78b06d41e853c38bde17dc39253c182be4efe8c483b2a71b421c17c8f6a8b4b20242d2535da6ba0aec2038219043a4e329dec9270b9d4eee40a924ea77306940d38728913f02c49194823913e208a9c4c19d27114ede0d281a700354ed60d6822ca7130f6c9c453b382aa05da929c24b24a54c663289318a763069409c81f8a75f173c9768178a75b029c34b883912a14eae39e87f4a7531a8c23446f58dea1fd29d3c241274b205420353a38d460c829d0c24125254e7e01c8264a73b1f9419a539b905221929ccc05100d94e5e3c685970f914e5646e8444a72708cc9c886a187b61a829c8c5890ffa17329c7c80b25b14d7615d87e10fca0f4c111935ca71b4d743f583d2a71706749c4c78107794e1e7ab90071cf30bb473c49058b8224129c2c8150db94e0e46f892ca70304ec09a801aa6ff0384256537d902e090c2ee81f324ad4dee49d9379921a14829bbc81726c94dd62e792ed02ed4dce489885502ed4dc619783350d5e0b429b7c85110794db643a88cc907f20fc2e7536ba3120e3a9b4c0cf08d54d9e3cc8574a6cb091c1d58408a6c702cc056801aa36f15d42b984c70b611cc60ad85208d431e040ce83f70b121ff411a85b5124e24a4459885912c60ef41dd81d103a61ec43d791b700f619e437281050d26252c4a1889b10d20adc1ac87310d4224e29b0c4a9055e1b629afc03301714d7615d833290b7216c4c0c85102e9217642e8980a6b70bec73c5359829e08b29abc2d306154d5606a928ea6a705841c75351809e0a029a7c2cf07a94c4e98985cca69b00ac20a534b8c660a029a4c19700e5169612185a50bb948b60d5857292ab18f421b46cda3fe1a5a105c7810d9a1a7c15a8955245a22cc105832084271e043d8821312f648b41905347836a1e642b95345824e07429a1c0d506654d060178262a67f071c77b533da456074a99dc0d525cd4ce6308866aa66f00ac04580bea66b1e342b953338d3a107c2355331805e4c2a427c859109d4cbe1c98408a65b4c9c2e7420b84160ef2995d30100dd4ca60cb8408a64f24bc4ae52c9a59203c2992c0d505764b9a991c24b00e54c8635a8332a63f18cc951531d860a49b298dc61308254c6607892c90d9d4c5e41288c8a62b031c41553138f624c464b18928a4a34944987c83f01e14c364658864910f221c433530b8c2a098a984d0531ffe411c4408e80a60f24e449353059056249a981c24108114c06025804d04594bfe4138864a5fb091c20452fb842e24f2964c84312bd4a764a985eaa517031c07852818d521b72922c02f04b948667b2860b1ee948563fe920f8b124be28fdc4e51dd547d6748909705d2402a8f3c0d9065d474e45d8932a3a3047c37d8368a38f21440bb51b78f5e18143d847cd80661f324c7d281050126362da91d093170bc494545cb9002172a366c7fb0d99262600f91c6930f18148fa49858c0a47ea191c33f064525fe1cc91b692fb16fc96449798f1648624bbc2f9253925c633d924492d3205436d495b9026484a498c02523a5249601591e691eb009c90748c1900a4852190c3fb064117362da85cc86f30fe41bc432587f60c92234c5bb08d1217e460885e9177230445d48ab918222aa42ac8c110a9210e4608842842f24c410b48e1926223d2420c931108122fe49888e090a724c442941a3917e068a006c8bf001922f645f88bc913322fc44c4875917e21d241cc8bf1071228e45f88a2904f24944134921924a248247ec92511f920de4928836920f2494483495992b62562479c95b11e5237e4ad88de911b256c446490d92e2243246ec97111b9258e4bf897c916b25fc45a4939930a24e2415c9851055242e4c2890a91df261447748b3930a22ca452c9851149254e4a98962923f254c48f48af92a622ba48ec9691239239e4b488e6912b25a444a483392d220ca47cc97911f1224e4bc889290d325dc434481992ee206247fc97711fd1f7e4c587de9307263c3ef493f930e1f7a49ec98d0fbd24ee4c487de9273260c3ef45eb927617aa49bc9390bd524d649b85ea90d324d42f54867927e17aa432c93d0bd5085e433821690c7219410b485f90d2085a42bc863042d20ae42f82168347215c0d1400d90560032413c8270019208e411800c90432084006481d903a003240cc81900190ee61fb83b887770fdc1dd43bd87ee0ef22adc5b70ab5147e2dc851e8a4316e4290446b8b7611aa97cc5b50b95171e2da85c68b9316d42e452ab853e4aaa97bc24f2505494611d9250a4f319ec93c52578496495a91fc6fb247d47ce30491f2a3f301448fc521f8b7e487a97ac037082d461e2cf9186a35300e48d4519d80764672244c5c3091115b62df856c8907170c24144818b861202243c5c3090d14c62e085308aeb16fc2ba45718b7e15c22b7c5bf0add15ce2df85728bbb16f42ee52d187524b42979c619248149561209254a5e300dc8c848eb807623aa977c17525db24ac428c97110a14bae13e82830c6e0cca974c11502954b9e3558332a5cb0cbc06e80d500d521864308216a5c7144439146678c22199c970c5f50e4124464988910914f25c445352df80a608b296ec6ab0dad3fa60d481f49dbb)) (q (ReplayFast.packedGroup 6 0x20343fa4195832a061411654918d2a1a4c3829490aadb169c0d585b0aad7169c2d89569835615d2ab3c5510e721522ab2c36d06cd558e33b95618d821a4a8ccc07d2331557e33c82e9250955761bd8282903b09c443c881caaaf04bc38584c102e2555aaadc9092ab3212c09755578a3a1d242a655558e8a50b2aa9c5ef0bda11b421a9551802a117aaa7c02904b1465603e8677232a1142aa6c89510f5552e00c80beaa934c5c207554785120952aa2c55d2551550e49c954192d61d5aa9fc019017554f630686e504ae0d6444d886aa4cf1dbc933553b805602faa9cc10d0dd2130aa9bd4cb127954d6005835a80ff1dbc391404186b6228c433400d80fe01040065533820a009c097924b06b154c631894b8aa5f009c098552d90ee09baa95c6790d2554a600a80baa98700aca6155278026006405c5525881e47a434951e38dc6478a1a6c3150699548e272870aaa431d3c385551f832e01b2a8ec8752419546e17d8254aa3319e44c255178aaa114aa8ac2532a2747fc3495511814e160c8d8550f809e53daa86c3410d25542e37784d6aa1318442868418aa0f041c09755058db61992a81c5f705a554063b58664a9ff1d2438554fd89ee135a443c67b110e49e2a7dc81f0ca953e607d94f7805a53d60c6806ca9e7055ca1494f1a38205d2a77c8c90dca53b64a9870aa9d7157426954e98e9e2eeaa73c5f70e41539637781150a0a135aa71c00f002e0522a70c07b0145537e07d94dd8ba212d2a6dc7490e495366342809505a5535ea6384c0a9ab51e44c354d38cf61142a68c29d2481533e0098418a99b17cc22f54cb8b76033c10b54c991a22072a49c1052925478623280e523c1531e4838872a98b18f402d8284a98701b4a60c0150171145601d85150829125e435887310de233c41b894d08a2028c24b8692a97f01f44398837014d52f623691aea977157491054b98a4652de0288436a96b020c33d8452a96701f405354b18d861a42a57c5d10a9152ae30b94aaa95b1bbc38f54ab8a26106aa54c11f0df60daaa53c61328e952964a68690a947525c051526b807a186c20c43958dca04141ca83591142226c424896124d604ba1cac395072e528609792d70e15527e2fe949d8d861a4aa4dc6f106c9526603d80a6a92f20cc437547ba8f6095aa4ac6110e4945760f7915ca92704bc8e4920ca923179432a548f8c2e104aa46c025291704bc8e48256a913148c94d54878a4652163188436a9071ba408684c0a90304540a4547f8c2e1434209547d84b251ee385947992a621c2a3bc5f10026098aa3ac031082d51ce372870aa8e31bbc954546f805e1864131546d809e09f21fbc3f70f0224e2a35d36d04a913462fa843509a214c2a34c81526c9519e40694658cc61b5a37ac6f90de91ec63c087b0a8c7204c12684a90bb9518638a871d250d517e1998335057e09dc2fc53a9819e4ea22f5c8250bd551763f187ef0dad516e39681570a414fd611d80c727ea173aa2cc2470801515e0da87990ae14c463fe931081a70344069801aa8ab069c0d2945380c6017400d43bb833a1e041dd53df849e4f7aa28c7430721513e1f68406a89b08ec24d85cea897092ca20c3ad2881512619a93710fca460a1eec3dd056a4e2aa23c3dd07b62cdaa22c58903a5147e0ab872d0a3d510e45a893ea8832044204543f8af630a2a1ed43d05360a547de543d9ee60a6484b49338b9e50dc455c8ab12654876044921ca877022405f4aa5893212345525439846a067c2be933da67a4be2a13c399284d50de1cc81550e5e0de2a1ad43505f60bd47b854359d220bbc7325433a8663a041778e56a8670bec17a8f60a8633a941768f86a57b3ef484b82ed1d85490e9218c2c96b31c1495e49118e5a50a44b9892f1222173c100851e94df29bc5ac857d14e929be2bd858914dd50be1fb87810d3a24e2a16c16d0a6150ae11c8176a8531cb43aa4b3182aa055c598542782aa5052a12c11d023208b2a11c65108895086263854ea83f00c4038541d85ea3ee2a0dca4d0b122822a0cc02d02892f8e0ab8be2a82f004400a8070a82b20049bac23926e9504e3f28408a823003c00a80bea81f0e7c4ad540d835208b2a05c5990bb950260d483d2a7d3150420c53cb859e1ab49e553058d6a0384243525982b64fa24f7c2cf011a0224080498193de30bc24f8c328cdf1bc4392466d8f0e496209fc66d0bda19ba09bc137027e006a41fc23b107e03c242dc02b016d07362da8157260a173a073c19d07ee08cc42d81cd01ce260442b53fda7fa06bc1b154078fd615c29f5c6b527d54ff690893fd06c9501634182d0a80712bc2ee540182ee214c45441d590b607529ffcc2f0b122a7a8ebc36923ae1bec2b853fd8df215c29fdc02d00d94fe60b28388a7ef4c0403653f588d24fce479892ca7e3161411c9310a7df044c1b15311a5f24c443d749839156260a109c2b504254c4e3fe931284f70cd413a827b07654fb69698334a7d7038419a5259856a496444583bca62b055498a53e98e660dda9f3c06d27cb005c0a153dd82aa05dc0ce93dc909f213c0e65379a6f223c29f1c15b0e664bea9f0c1af04594f7e40b85dca7af0e7c20487e30fca4f5a445c8b511154f764288856a7b721743d753d9806602da9ebc273066a089c1c74885909222129aec3e126b94c860709320a7ab) (q (ReplayFast.packedGroup 6 0x141c27a850f1c5e388c66b81f7038e23d470185551546107c55448f58b7e170c45dc45b0bde51d2410c82111ce466242fc12b02e203262de85c10a91003671e800d09ba4eb2006c00d10be03246cf485f825605c43f385bd0b821fc41c9855b8ef2153a064c0291a0e008c65187e7043e0aa498e8406801b38f4305840f1192254c00686e30e1604ac71e800d0192048c25b840b02e21d24952855b0a35215e11c880125f21b9e95d87568ab716f4371860b081e23244a988cd109616fc8ea870d03725762064ce3d001a1b8c305840f1192254c095817119ae156c3a4870d019247ac717455b9c7a0034371860b081e23244a987070192335c3ce8e2f0b7a16fc28585a681931e9c71c400d819238f4305840f1192254c461889b119a04ac63485c10b6616fc711923f1b0e0034ad98cd6801b1b94425860b11ea0414386870b0462067c373835b06b2160c2ad83db02aa245448b88a71176217ca1b800d2715032671e860b081e23244a988cd1096230c44d812b18d217042df8db51c4648fc6c386e52baa38bcad98cd711ea04143858231037a0d6406485890e1903262de85c10b6616fc2e18c59187e056c28f80c9121a215aaeace3d1192254c466884b0c1657543ce84f30b8216fc91f8d870b7a56a42d58cd7037223d2aeace3d0b8216fc91f8d870dca1c328f5c50b254936d66da8e3ca38b0e6c8e24db58c16103c37188c912a604ac627c1710b7a1704aea412ba3d6380c71c8677189e373c0958e2f2bea388c2aa84df2bfa36d471e86e30986002c002845325e7238c93a4db5abea388c0958e2f23d6380c2aa8c4f1b9e137c71c95fd2a72361caf68cd722e24bcc6da8d06abfb19dc481882511ce2324229800324e94bceaf68cd725e628ac11487f1053e564a6dad5ed19ae313c6e7812b1c5e57d471184df23d6380c2aa8e390c0e19dc01492751186231c46788ff129a114ca9c80831b0e350c378811306d20efc6da87ad05f21a5aaf6cc4f1b9e04ac71795f51c46137c71c8027020e57b2afac12b1c5e38e46278dcf0b8216fc91f8d872b66335c01384ed020a57b6aac9274abaf0c14ae755b389f256a2095d5b3119a212c6278dcf2bae335c013812b09ba57b2aebc50b025556de0289246ab6704ac26e8e39189e373c93a80270a16335a9d6c4f109ca575c66b412b9c72313c6e795b30fda1f9c2de85bf0b4e16a40dc93ad194607bc0f98cd70f8a009cadb95a524ea304471188cd0976212c09553ad8b7e16f42d485a71c72313c6e7860723d6380c33b807d00464eb417e83f11b69313e3f687e70b7a16fca3f95f5189e169c2d483f10f8957ee3f687e70b7a16fc2d385a903e61f12afcc18f2bef1de49614c4fabea533c711947f1c7a38e48f58e030fda1f9c2df8e2f0f8613842aa87a7189d57d6a678e2328fe38f48f58e031c721fb43f385bf0a0e38bc3e195f38aaa1e9c61554cf89ea16fc2e084d5254217c4a6755f18b82170cace55ef976e29fc2be8bb4abbb1424aee55ed89e6541c71155eb8a0e104aaf4c5032b51359e6b38d06abcf00f413255e589ea104aaf1c40f26da553a8f5d1eb2bc2388aa8cc2e92a3157862e085bf0b86117422d80192bbf17dc26d5559aab223328f5c5bf0b8647ac91b8ca2a75b1e7471c81b9275957762de85bf0b4d576e0e58a74a3d728ac8f5818d19ad57462df85c324c702543428462a3d738e409191eb24c6373cae895db0a0e292aaedce3d01321fb43f3821f044a38bc0fb87c30f4e2a82ae8c50d1495498e00f810709ce498c93d51eb8b7a16fc0dc81c7038a38bc6da91eb1c7a1f042d651eb838e38bc0dc84e92bb6071c71781b90b7a16fc2d491eb2ba1576e2de85bf2bb31e742d655d7ab52388aaead4ff0a9d466e01e919a949716fc2e1845d08b600442f78418819b124c52540c98192033440c55d392de1d5aae8c5071b9d573e30c9268ab9b1554ae5d2371c0557262de85c12b8f1d242a755c58b8216fc91f55c38b8216fc2e18431086617cc00a8462a8d700a4a35840eab831fb43f387c307de56e2adfc03b0a1e05226b3c2ed1acd4b5e96b870cab7b1f9c10f8408a3d716fc2e1923708b646bc65186711a8638e4174860723d649ea9d1c0cf274556ee2e085bf183615ec6114bcf8b8216fc5e7857d150956e601c8e76a4c7498c09555b3ab6656d63f987e70dad56ce2de85c1183a56d424c85bd0b8656caadbc4f109ce38f4ad28e22ab6b170460f55b389563852993d3270d9d56c62198431001e17b420b55af862a09baad6c11509b556ae3f3821f080d320e2e085bf0206041c0828c9b19061bec26d55a98b8216fcad055a7822649faad2c6ef2541568e0fa85a8ab43045426a559f991e4b5463b559d80a210caacdc799036a0f4aaccc6772a4b181ca9246e78dce1e041ad5597848e0ebc204495580b62552acac5b50b0a1c142e592bb0ea9564e1d2838ea4970414372812f24960d6aac8c5db01fe12caa7ed42529f9563e024826eaa2f01f4a8b558d85f624c2ac5c5e90985125e03e8677092d55e617b9578ab1323fc4225587920e2282ac2c7ef0da955fe25b85772afd560e1df82d0ab031e342b6557f8ada1554608557d90d60952abdc7410bf155e60e291cb04b155de3428460aaeb1ae4ab9c5d10955478633b91992ae24784349557180fa028aab7c5512ace) (ReplayFast.packedGroup 6 0x4a1633c82e90bfa371c3cf8dcb0f4e386637191f69b4713aca8c91e924f50fceadc87ed0fce1f241f9818d028d1466006810b0a32336a6b3c50f149512e6085800d293a12e466d8cf31ace57847134cf38b82170c313862519e5359e6d195d11c32180c2df85c31ace19c422d4da380f6574470c80210c0616fc2e1882f10d609541438299051a368c697802d03164adc072809f0372117400c81429acf250c43492850dd21b8c1da8d8918d2390228cd5c31bde10f46e9850f1acd12eeaf8843d198512e6a4e867900f6042cae88e190a320084006860304a2026418585bf0b86578422e845b1abe00542f992471aa618942e085bf0b862d0459d8b3f0976109c25c92fea96319e44a188692abe1ba437183b51aee31a46eb549d8216574428c8d329c330bec1708d468a3300349c5886f129a0bb4301810b2ba21fcc3f385bd0b861b5c28c8cb319b619e4ab08d298956332a28cc00d1a521464ad4938b10de253443988cb05da008430185bf0b86292c22d8671293a38cc7138dd309be103a28cd38b10de253417686030b7e170caf0845d08b6005433885f3248e527426e8873119621d401086031c4e37bc20786251ba6219c28c86e31c81361e6e98d370cf25272694c7f30fce1b5c006850b271621bc4a68873106e0bb401086030b7a16fc2e1845d0b52169c22d807703721e74338809f01ca03b425894b11c31042e08588650a16361c694538b8042180c176829704a94dee2558dc2a3d7142c6b34df7895637da6fdc40f27a6029a6f5c1f10b51361e28b8d669a3b180c12a4cf39bde4b546974ce3887a1104af88dde91d7189c3128ce325aa33ca432c8eb10c9341e17a8cb698d716f42e08c65832e153a475c91718c9144e2de85bf0a26341c4754c65801a10fc665412b8d1e1b0c65b410b801a042c6698cc702561e8e3d18865abe2330a3d1c43d197d18862e085c30c4e189465892d5198504ae2e085bf0b86533c66785550256330c8f58c1a825717042e195b0821704ac085850f1a51042e6c3812b001a56cc31086010046042c3d18dfb1c12137c371840f118621a42e085c30c4e189468e92d51bb51e8e00686010f46008c26f951711c6103a3d1c00d2b6657c421e8de2821756cc0858dfb0cee389a383c84d02ed042e095810b1c12361c310800d0bd2008c30084df081e23244a9818d0b7a1704ae387070f4e381a085c12b0cee042c720415980220b42085c5e90256361c31084df00460034300840f118623fc2aa84c3021612f40ac8103119e01f422786771192247c4a988cd107216cc016818d10ca1c1c3d18143037202842c78495018e08ec2e7892718d620aa432c18d2b91188600685bd0b8236fc6eb86210e921d3c6f58d928f3f17042e186270c4a345496a8dba8c43375cad98dc70c420032311c2971a9d188603e85ff09c215543718c650b6653fc25e84c302b24e2ca8b88e91052254c43287070c42188c312879f0f464deaa7fc90311ce114c9c5c6771ba538e61518e2f809e01c2711c5c10b8634c496a8df29c2b17042df95ac9b0f361c6e7d5b31c3d361e0958d67001a38d46c3850f1b9617fc26e840f1192254c37194ff1b9d37ae0c7854e9b9f16f42e0818d0a9d361e011850f1b9534a63f387f12bf20322553c5c10b86189c3128d2925aa379a095c12b1ace2a9a66bc5bd0b7e160466b4d678b7a17046a1c18d0a912a9ead28099043e08942df8cd3198e07dc66785551a862a9c26f948f197d350e6638cd32b4a333c2aa87ed2afe16f42df8cd78b0e3092095c51119a6331c0958cda995b180c01082588a031554a9c412b80fa137400685c10b7e17f433b8cd7199e14043778cbf09b6008c20780131186233446388cf10722534229812b05aa0bec73b8cac99af19dc26e800d2a2e233c461894b24f632fc30b8cd705aa0becaf38cac99af19dc2fe8ca3a93a32da634c6f110bf044c1b4412b80fa5442006c00d0256328c9c582d510be335cadc8d6690bf37ac6c38dcf0256328c011885f09ba0034aa78e2f09ee388c0838e39081e230c46688cf11fe20e42618e150bd2350ca8b8c689c73361c6e786071c71553e42f850900194e2e42f800d0a124e2c6c38dcf0256328c42f84dd2a9e49ec71c554f8256553c7178cd71b0e373c6518023119a20e470a80a71a8601f4634554f90be1444006538b90be00349c5851119ad4e2e0958ca310be00340e3938aa75b183caa7538b8a1238ba70ac12b1946361c6e78023038e52641748e389c0700bc1324deb9b0e373c0958ca30046217c26e800d09ee14242888e231c5e335c2aa81c71c0657446a18e391b3f0ba4a4c93d324e904ae42f800d0b7e170c27b85091c4638bc09595cd1b3d04ae09585c102e200ac6c38dcf0b8610cc0368deb01f610ec70a4d9f9b3e16fc2e180511bd647ae20f8bc09c7b16fc2e192369b3f16fc2e18d9f2b9536d64b7893a9b3f003442f85091c5e13dc71185c10b7e155460d4d8790be143400648eba95616f410f82250b7e23acad14d078f82169a634d5d11c05245637192d723a923d607d84ac801b00346e788f5155238bc42f84f51c46245c70a85bf0b8648dc701855512292aa628395fa922f1fcc3f385bd0b861b5c25549158b7e170c60285bd091a309247ac00d1b9e57c46f58ca3025605c42de85c1043e08942df85c30a92)))) (q (q (ReplayFast.packedGroup 6 0x345600882649a1f1554ac595169973321c65c843f1a4133ce0b8806c970b0aa4038454b990e10f426e8d0f170a00943018d19190e16f42e0854b1b260a6412b8cf310da207c301812b0b7a170c32a843f0d724dea2a5c5bd0b821dbc0cb854a9a1f2e140128d1909ba17042df8cff1a2a375c2748dc7247e13549508d77020617d4687888706da188ca9e4d0f9bae1f9c3f886410ef253a46c94cff887a321a5c2cd191a6633fc5c28cef09e2343a5c2c4dd024617042df8b851a7613c49598d251a6134ee26e85c10b7e34546e38d25853a1354a3b92a0970b137411485c10fe216fc6928d15170a371a692c4dd024608a42e087f10b7e13c49598d31170b48fc950838d0bea2e1267fcd3309ba569467f855b1a4934ce68c84e709d233bc68a855b1bad346626e93cc9a2313742094cf38e92151a675c1130295106e30b841a990f57c46438ddf1973190448b4cb7a9c234ea651c55517a9321eaf887e7091619043f986dd1aa61b242de85c315532f142468bd8949707b49ec498f8ca61c2a49bc02b0112480a3d1c4e90e151e7e273840e8c8f0a8c027819700e1188657f848d15d9156e14f946e82571894313861f0ab604ac3cf95b71a3212ee0cb80311c7104ae3128627025612ec26e84f109ce388cad286208977156c31286270976388c3b78c6b0ab512ee09580270c4a189c2ad861f0b82170c32387a3086234640cb82a9005e38ba095c6250c4e156c320812b10ca1e8cad984bb0052188471184e50c8f177c2f386450c8e51ea475d47904ad18862e085c31a4a4b546f1455b8fce16f42e087f10c8224dc2ad89371496571431295f11bc6263c3108c871552177c3208ca30f3e23ac4398aa79196103a475d5c50c4a57c46f18c871552041c31386252be2346402785df0b7a17042a785490e3614245538cb7026207240e38dad11d600ac93b80710f460a1c12b4cb78bbe32ce42388c9081d24de52595c50c4a57c46f1898f0c42321c55481070c4e24dc2ef85bd0b8619040b8812f108e212443889651966388c651879f0c8e338c12b84ad0f4601a4a374ca38a1a328a659c5df0bce5482651c7e70fe2523cafb4c878c4a189c26e84e709d21e7ca478e2295532aa401287a29553189c31286410256007c01388eb0f3e186c97a4a4b8c4e189430f82290fe20e344c78621155234645258025190d292e31386251552346411487f1071a187c5258c878f462e1614f92a29553187cadb4a4b8c4e189449b82990bbe095c43988cb131e292c2ef87e70b7a17043f886410a9e15243bc84dd0a1a103c3cf4a4b8c4208a43f8838d0c4a189c30f87e70c8205c4af88d191af64a8c143829f0f46524c26e92c30ef25694a478de309ce1e7a4c7c18d0b7a17044c785110a91263e32087e70b7a17043f8855a926f17042e18d9725aa3442475c5c10b86567a443c2a325451e8e2e085c311d5146604482ce89771dbc0c78511254904ae25d812b0c321f9c10f9277080d04ae28c800d0f4612ec554812a9067333c91f8cb88a3304ac25d81ef0b7a16fc2d4850b025512ee095810b23d631ba095c7ed0fce04ac25d95c10f9112ee095810b097656f428c95ab0fe61fb411587e7044a0c140f69277263a46a419a83f50bde17c49b2839f24fe45f400c934e8a3300343f9822b0fce16f42df8c9f194e1e9c3d68ca9190e1864adc82ff29a20ccc63d86d718fe31dc18a86c3170a15ec5c444fd86ce0f5225dc12b021600343f987e7043e1b5c27e8519110e12ec4198c9e910f1f9c10f85bf18be1b0c6538833860a101a25dc51905aa17042df88330d86329c6798305060238f46db8d471c0e12ec91f95e91c2a36246e986e1076e180444348338b7a16fc93e451985aa16fc2e18c7f1ad6358c18283010bfa352c6998519246e355228cc6792362020c4a58943119e49e422983b70aaa3524ae28d5e89fb56f401c82a904b912ee70385551c4d04ae085800d0fda1f9c2e085bf0b8631bc3108cdb19a617f425d8cdf0f861e9c91b8cc70cee30ac2aa8ccf247e32e43728937129a04aa25dccd319b6042c637800d0fe61fb43f385bd0b7e573c18287c9196e1b5c361927c87e713dcad2410b8216574400685190bfa0fcc3108cb30cf213f425d84dd09e614242838ccf19be4adc65f44fd801a14641f9810b2ba232cc27e84bb8976292c65f44fd99a619e417486210bfa137427e8cdf0a1a32fc93d88c7129a328a27ec67905d2368c3d38cbf09ea386466744b989fa56921f9c5190972042c1f9800d2ba233948f58d031066359c67748338cf20ba403d85fd0046368c68795b319fe137c93d88811186233446383b511fe20e44a68c69014e1a5c67585832a710fce28c810b23d6359cae883f31a6e5744006843d2b8634ea1f9c2e91ace00342fe95d12b664a144c783f31b8e52c44a58d871a9d0fce0068d672b664a144c7867905d217f4011949d10661b841f98e2b09be1ba44408d8f076a217a1f9c6190a220fcc393498faba200343f9822b04521fc42df85c30c3e189c3128e230c3214441f987270bee1bc42318015248e3464199898e9067008c33c82e9126e21a48fb8833118652642c5927aa93b00e400685bf0b862a9c71a86190a220fcc39386e10bee24dc231883300325264986c1b902954a1633c85fd250a368c5538e1f09ca4ade371930d24f5) (q (ReplayFast.packedGroup 6 0x26541a48a0aabb71fcc1b383650782045c11655d983e2051aaeac2350dcd574e044832eab9b4bbc2e755cb883e1482ae3c3e506d13d0623791af1e81570e5dd8a1b07322c62ae0c241017956de8d58142ab67035c35b55958b421f0a983c24b08111e1e3c39306a64726fc1a08b169f6f2c241a089b0966b0eb44da49c18bde56ac6d1808907c602fa4dac64d1775075611881d4933f1f944da9595133e100a373c6e70b9d267e59a86110c323e441798b29166a18643088f9105e61f94991899f075a0eac2039181049602f473289c124ca1c740a38ed3038a29a24e0cf910fd61f943e495db1f6d267e59a93230c2218647c882f30fca270438e9253080e460412380bd028e399476981c514b20d244cf53238c2218647c8879d0f5a3edc99183ad24c92d8e2848550966b1fac3f287c52b6256cc1799323166a56dc5b14b358fd61f943e295b12b664c8c17983930d8e1b141d6925b080e0e7c11795b716ca2d7c59a80a5814a173aadbc7a9055e3efa054c72f0ead0296495872f2ba5000e054800301494c8e3f28407048e4c8aad9d5b12b6655843f284072302092c05e519f80a2467aad9cb290fca1b1c7c7925b080e092c25a49c1a49e270295dd2bb0b9d56c6154924493832b041a489c0ab2b1f94aca84028d971ffc36555438e5e550aacac9b52b2a0aa41578fbc8d971cbc36587572b5b25bc4ab55ab81aa0cbaacac9b5248a52747de4959925a2564365549d8eee04fa4dac7e5136a100a7c6cabd0c9a2afa4dac5ef2b561b0caca82f305ba26d4ab08f5301120b3c35a91af1f1a568ca4e8f8f08ce3e2a4dac2a9136956ae2f78b1d2b56185c30c8f932ac20b647ad8089059e1ad4ad1949d1f2a3ec2ad5cb1d136a19042f787eb0fe60aa47c995610c3a0b6401b8f5b1b46022405d80bf01e61ca407c81a9281a045c1e855a9811202ea8f3c01500d93d0635b91e708bd26d692289b50d862b941488b2905e60b747a08b391ea526d692289b52b521b2457249b59f261fac3f282911e962ce47ad82d9136956a69228fb11f262abcab082d91eb60224ad1c0fb2b3f00ac05d5597847e07d2acac6c3165155e62379226966f014421a49b5936a2cdc38b87c4aac3558417982f11ccd558672c82f51f25557623991f8967317bc2f69578966f17bc2f6804f26a2557419495611eee3d6c1db8b370c9e2ce24dac5ef0bda1f94027955d2ac226d2ac9c1310016029aac5c1051a6555fe4b58754aaf30ca41409563802a0b3aab0c7eb079e0f44194944781220b3a539c329059926d6203918114e60d24125899f136a0f6c4e04a7394e6511c5b141a5834a0482a8ac6092a2953f61f994fca8bf4a1ca2f53af84724eba0e6c239039909ee06e827aaa4317fca90479f804e1e7aaafc0212af1553e3fc9594a9270094a4953f5892a4fd295ed4352579511611a9444a7e31ff49f853b3846e4eca105c3d9041546c608d91b09c3308d470c4da98c1e36a2a8dc0212a35545e0128256aa23008c20754ff8bfa558aa65c3fb29954cce2479332a6fb4df492d45cb8b6a172a191c3fb06455346400897ea9330ba4a4c542d854e50b213cc815081105a60b482789c471d14711548982c2564a1ddc3db077551c627c9488a817090ca055391846a4e4291ec02f247914162829470a30f16fc8c354cfa0560c547f854b18432088c0804f95887e11047ca491589d22452a4ec5ed0056014405f80bb087203e40799232a93301ec33c82b6a9171574230547ba6e20b2a0a5c03903e2052aa3cd1ab029551de016818d0291513e0289294a85b18443b592c0a7c318b431787f4a7b30904a2743778e5e0dda9bdc089010a0cca2e6c5cd27e611aa91ec2ad24794d3e0d58570a663088410d81f689a3005c0b384d0a5ab0abc03952b78c6a10d2952c05504594a1694289eb0922301a942c49b091a278a93bd277093612644f6527793d61274616427984f20e3a798c4eb09e23cc2923c2a900e53e8e21e84411f454496892843d0876450a892d12f08824492901c105190d47de313826ea3970ab499851b1844a46a637a83689c73170c06b822c9c4713dca164e198afa4be270ac91d1205377e1f792529b6f1ab42fc4dad812615942304da98052578a6d1c08905a136263f287eb0f8525f6122897d28a6361e2df93e09acf2044acb4d5f849a12a40804d55848210126a7c23503a1350e400942888cf119c6044915804a2452699c6e506b133fe2e08a9699e715ec526412b99fe51fc0958dd299731bc43904c87804a472c12b46238b7a170c47a412b99fe34cca3f8cef0c060fcc6e38623197204ac6438dc31a86152c08380251a9e09544358d551a6e357c6458e3d1b7e020c40c803f005603ec679948a9abf33fca3f86231a6633bc3018d430a9600941f98dc71a9e09544398849020e16f42e0948b026205c40e385490a12372a6aac02507e6371c6a7825510de2534439884910d623fc46781072ba236fc33b88690dc21ba46bb8d551916343c34b8dcb0f3a57726aac02507e6371c08385bd0b7e35546d48131037207246e585090b51355604483bf06060d941658273155d321e21f8c869a9f0bbc6a74d4b95d22bcc2498af48c4732e42ad8cff28fe188c6774d438c8216f42e088650a22350a6a4c3bf071934ee2558e0c98d71dbc6354d338ab632e2692c29f00dd) (ReplayFast.packedGroup 6 0x45e459c8e7105122b6a9e0cb1d05da0bbc8bc8b391ce20a241258f552aba3ad4024862b01ee1f94203930704a217ec19d826f10ee21acaa6813f257a595c9e09604aa9b2ce43f2824b080e4c1c2f785fb075e4f0403895f52ac54f0600e825686f322941bc53b582365892925c0211f8653828efc02100063f0ea4b8254958b271c225924b05de0b5c562828923be17bc2f6851926a23f0a562cac515b50cb63f2824b080e02ac0ee832c958b492c4e3833b23be2b12998c7772c01492e5948aaf067e271c58691df8fca092c2039649260d3dde00d93c127690cb612587e5260e0354196944888a7477c2294e75804a09524dec9bd1345352672486c31c952c5610481d094e70bac36fc2ef05da3aa2196c7eb0fe61f943f786df0659271e4d189bd13460d141a489b09347268c56d49bd96520d0c4eb49a3955e0d1c4d3499f89e236a249ac9a513462af44de833d1629241e21a80dd065d235eb20805b0d6a4ada225c7e50fde267c58e844b138e102498393650436241c46b84bb126a29cc158838f0cc23d42539c5ef0bda1fbc027832914e6352414249078fca102410d9365260e4bdc2f787ef0c32185414f8779071e235c7a889071cea479c7bb84b29ceb241c2f78e7522e7479c8b28f778d6a0b3a7a8c941068e20a27a4c5510a9e13cc2984e759d420bd486d4e5f85ba3d4272ac1ad0e51271e225961493830a6c1478f4892832eec4cb83991391241e4838ea505b6406a49ad4331f0d241e17a82dd1ce9235e3f28409260e5702414cbbb17360e6451a474da2e6436c36190d8897758ccb1d444ba93a267cad88393163a17c42f785fb0bda1fbc25d82870546581c072805f00d201944e092bd138e189c1fe839f075a3d54245955d01ee5944aed8049089620a418986b708ca129423796170c2e4f347e084dd0a0e143c27a854f1b1214742988429029e4cc446a88d310360fd441288e712820ed432a874d11ae0bd49218e431caa397c9ba91a32495235e7bb8fab1f7214047da4829a3ee55341a8444b963a271c02492bd0c4e267c2f785ed0fe60cecb1e86c323ee3ddc43e887911ae241c414844b0d6e0b3c2328019012210a4116851d02dd112e73387f30d6a57a411685fb2b6614740b58527085202547da8fab021a1ba4262844b126956ce3f9854f0a9a05bc2e884dd020650948d78fb91f6a343c7d54f558bde17b492b95b30201270625d960700ca0a8c4cf95b1163a17bc2f680f901f6270435b85ef0a3258e4b1885ed1ea958de933861d2c37141c20a4f55887e3d54b16961aac0f12ec4cf8b1d2c0e58da7aacf5505ba3e9ab03d5b10bde1f94b2f936523ce581c167963d26e156463f986b52bd25644980565f8fe600ac9fb8191030212bc23b822d2c27021cb0956378976267cb1b8b1cacbb022c05d565b9b460f8c03a5655a3a20e42b1bd5b10bde1f949b2963727ee4af421f84412ca2014403680312ca7594c7cf564d806201b29fbd1e70056584c8f387f3005624949fb44bb933e2c74b2684bb2691388e0d381b107e912ee25d955d2b6217bc2f687ef032e595435b84a50aa2153c711861d283e13d4b2cc04d0a61595e19d83450c9a2b32b2ac0fb2aba56c4b0280312c2f594495e843d2c2e594e17a8e5a89770ebcad880fb01ee03fc2f7876f0c3a12eca0f8015059e58f45728b83866e2e0ab28ce5d05ea3e9a25dd5b10c3a00c425d95f4938f3d2c17a8e4e934b271c1a3833b068a2692b26c5ef133e4d24b2583fd0bda1adc06b810100560ff43f981972c99593e2a78e239c460ecab26c0712bee4c02b25d2572c9300acb025647805657dab02c0d507fa5814afa5637ac6258dcb22808907c6216ab22cfb105ea3982b21c1b507a958e6b1c8fbcac83016c140563f9da61b0c76a51c38e5e470c9d9563da57a1b0cb1dcf5b05b6399ab1cc2dd1eb158de7d8963105ea368c73055d381b2574ab1ac9ed09222f12b19c2f505ba3942b18cfb105ba3d5aacac7eb0fca5652b17c72f2a9d57a611195e9065d2b2e0da81ab07e9271e56589ad066e271a565c33906862b2ab16c0590a5610dab12c3c106d158260b5854ea6e3275c19c8b74a4774dc435a87f3087248ec00a96089e4b5894792562b8d6a12aa9b8c6b50fe614ac95b801501ba4dc2b14c9c9132e27545dd872f0472200c32686e6ac4f3c4c7988f38ac4b1b243638f369e4b3c943618f22ac471cbc0aa92faac433b4c1488ec8a36746cc116561f809e01341c8561d8472173ab0dd5f71c71586635a8fb6ac2f3ef47d3843d1f3d58563f28409260e091c03955fb809257eab09c1dd016d268e4d1833f069226baa4ec2af2939584650c833f1415583e0aa9374ac1b26544dd82390dcd582e2dd83f712d5582602c9371a6e247bc197518fa31e09baafdd5fb04dd581e35a84aeabeb1fccad5960700e2060411680912be9581e3f980152bea4c02b02c7eb0fe61f94953804f074201c2b01d3d324f557d6afa95aaac031dbc30e49a393460d0455655edac021b1caf656019f7a1b247d855ff89ba051aafdc87b112a0d2aafcc507269957de04381dd017d57d61e29370abdb1b0c7d749b396160d044d951e78022479a9cac315143123c69ca88f09573153c2a884f52aa92ad655c8ab4a7074e0c2e755e9878a02449b855e7878a0b4255cc41f1571578e40086e6abbb))) (q (ReplayFast.packedGroup 6 0x3e72a10c49928414de6ae984ab24ad4a760aa87ff284e50ac364885312e602a2487c499121d40a60aa8e6ca0474de423547d18fa2572a7d1cec31f5d3e5e11f8e3892b3055c9b98ac49227065c3bc490f84722562479c155083e1ccc290890f122623cc42a9333040605da7aad12522193b0e7d18f96958b055c5624eb582aa0dda74dc35506ed35262b9856d035e135a5bdc80112652b1620f872d0a4124ce11c893294a7200c2e749959006171a427c231109e05d2362d29d0e19112e2cb85728843083c23543518c9a58ca0bec6c504961fcc0be80d50fca101c5629307054657a411685ed0d6a2cdc1898069132a112c6a482ed05de03941438b7b14a60d444488877299210825bdc7e5260e0abca2582512afa1f9498382a3055e512c032806929a505f656286c500ca26542258d4905da0bbc14385f10bde17b43f987e50d6e035c983824b073e101c15795db16f63b0c8bc8f551d360b34167955d230606c40be95f51c964f3426e949296f71b146a48ac50fca4c1c22582d705de0bac5bd4e71abd208b24cac44b1a920bb417786c501ca2b1414385ed132a40a481183130d6a0d44448887705462cdca648e7127823ad2a64c2a300ca0354819d5d3289202fa813c029081d408e81481710896352417682d705de0bac3628ac50be217bc2f687f30fca1adc23280d700be019415782a304960e7c20395db16f639c476191791eaa3a6c31382cd059e55748c181b100ee006475a8143045a05bc0248e4b0a3a009408294c908512dee2f785ed0d6e0944157806500be035c2f785ed0fd61f9407d80f90a32547c80f9033088210fc81190270c2e58dc86d84372c5a1f0c39492331c7206b41fa4995958a40a41d68b7b2052352422582ed05de1b1456282510fe61f941258407055e265406a82a32bd208b4aa6957d936a3b0aab1d1ab02dd5536151806502e2534e07d95d3264658224cacd490676112c17682d705de1b142f785ed0d6e534ca8f8ec3132a12943268b8aaa3f03ec28c902ca7ef0f2c1164b7ba0522b141d6902907261b1456287f30fca092c2038b7b01aa0a8caf4822d029e39b25bdd029158a112c6a493f7073e0e4c19d82ed05ae0bbc2f7869b16f6534e24586c9132a14648194b7b8472200c9ba942102aa2deaa10c64d12b14fde81482af15894e5639783990ead256640189590b9d35266a48b28a383046c11650db81ae436a89cd1c102ed35265629029075a3522736c80309324dd26a4cac520520a8c15786c500ca0394143844b04a217bc2fd85ed22724c8c07d955d094a1adc189834b1122224c43b886d04aa00a401280211cda46746a453238fca092c203963727bd44e68148ac5073e2b1481483930d8a01a450e913909322c9a89cd13916662d748b9c15510064dd289ccb272267509c58c50e3a99e1b1c7fd83152065436e043808b1c7258b4241502b8f5a1ea48714eaba8421542736ce6d27823aaa814c6c51fe71f949834f258c5610a2750c1b5035a136259cc801166b05dc8e087548d8b112c56293f70d8a2ce435a937116692ce62258ac527ee09442f785ed0d6e2ce4177917905da29cc1948ea11e4a12bc75d4f25a2ca3ace15792f69d4317bc2f686b7257a0ac459b8eb5087e57d475d80312b22547a73dc16d071d2ce62258ac527ee2cd63628b28936713d420a46c58d8a0d1c4e649959d861b2475d479fa4aa1c8a362c7e526ca0a1c3f7879f0c82198459a86c70d8a0abc15392f70812086c1c78b390d6a4c8c4d9872f2b1e0d044ca83992c192ce63f787e50812086c1c792f70bde17ec2f686b7166e12cc1898b392a3621ac43b95c32a992ce6ae18ea0966b1e7c33087e526ca0abc1538eb90fde1f94204821b071e4bdc8f385ef166a2ce435a9323059e26cc73d80ed093226ea73dd0db1fe640b41cc939496731fbc3f2840904360e3c59c95c321b52cd67388ebb167245cc35a8e7b062a12744d7479f8fca4d9414385ef0bf6479c3cf86c3166a0084a8d886b10e6250c43b88cf106e3acc25784650d6a11bc8cc82cf2052526418a8fed05463ae697b84b49d671b0c36391e70bde3acc35a82cf205601eca4c834101453ace2f785ed0d6e2cdc1899121293240ac19493c11fe12cd636186c71d725864aae8eb30fca4d9414385ef0bf617b43f986b709660c4c92d92f7049e0a8c73795e9009218ac980826f00da21dc00e957c8f3f1f949b291e7050e17bc2fd879f1d86008412a886b10e6250c43b88cf106e2cd48a0955d1e4a119435a846f059e44cc89c9033006225c40368315009e3fea89cc07d29a65802792d55d225a0a1c2f785ed0d6e12cc18992f705464f047fd4b35967203b435a94e1059e40ca3cfc7e526ca0944b03938b10e6232c59a864d0fca4d943cf84b525ee0eb45dd479f8d9217ec2f695632b82014421b806d0a4600b489c879f1e49581e36487e526ca0944b038b35806201b40278b35056158ce3ff897eac2b00a412b44219ce2108475a552daa5a21aa211c01700d91086211842104dd581e75d955d2be958068199023087a409aafacec31d5e10f475a55c1aac6450421e9122ab67576c1ea53f7958a1f949b287e527ee479c8c0885aab1f2864a138b12aac7442c364911aa94b5294437554d9fba43449e0c62b2b1d2ce624e848f13712b1622589c7158a4f0458e82ed05de) (q (ReplayFast.packedGroup 6 0x27244e789d91337123c34586ca93332c7435593331345264658e834713a9080e5528203163a1aac52b8345142e26442e2817d0a9e4ccc3f293070d66221c35586b50b8a4de4aca4203954a1aac1018a349327166c26693fd0df9080e24c817d154a264412587e5260e101c58e834513260e4c35596870d36193410195db05de0aa4a1a80fb1f5d080e3f2930707264ccc32686ab2d0e1acc35a8a3b040628f444382a92b2a574c95e49938726171435986b50fde284c1d9923b09264a1c3268203142a05b49ac4991954a1aac58e899114ae0d1c4cd49918d562a9451a88010d6a1aac2e29165154a05f435786b3163a1f9434d87ef068e264c999864d13321cbc2a796510726576c373868b046a26429acd6310a612a965528bba9d3701c40158100988f055474d4aa5ac96508406a880104721aac35786b50fe61f941259307080e0e4cb159257005658149ac82a32b5657a4ae982d1045a51241f2814f154a50ac428892b25f216242468c46ac97508406a87e504964c1c203964b09324d661c987f305465054af49358ac971f94a10824b080e4c1cb25962b8b8a1aacb155629806a01d2a10c6b50d565084a1893330b8a4594aa654318d56271aa10c6b50d5617142599165047205f4b438b1d068e508499985c5128258a2a10cb1d02fa1a6ca1082ef04be57b2962c2dd1ea545d68ba8e72a3770ca48dd49bda86650c24ced2ef041226722cec59d2cf1267609392c49323267492a89909347268c1a289bcacff1c4c2fc53f38eee1b62882c48d083e44142e74d4f8c5a19a22e4c587024e08dc24d85c92cfe24a41048d4ea20b4fcc9b4415b819e12340ad4f55a20a3d52b4ec2af0cd55a6e39296998bea17dc35b56978eaa17fc0cd56678ff22b120cdc72f02aa0fec3fc8231114a20ac49c943706ee066cb33569582aa1cbcb31544786be0f3ca2383d0ad2705b426483912c825552b48c2270201595625b9654ad1f086420341d18b160742aaec24d0d62035c252810100ca5572b46c1272cc55a2e0198142ad1319fc28c4b1584624be4495892910a2216458a817492f70fdc3c083db12f61ebab43c62d0cc95a161cf93069b6f1ac46db4959846e2562b41c7f90e0a1d52b40c39325ed59fe2c381270b9259f69768172acef05b4b3b9554acf7093ca205679899a4d3a918c15f2461565635a87ef250e13443945541a8c25652562d541158959de37d8390aceb15842d45673899a1bf2b37c0330289595637f86fcaca34d94204821b166e14c42a884c90bf14f5e1b186fca6670e7c9eb82732375080e39688030dce1d5c101897311c24ccab24c02b00e14bbe11c812725de4ae2aa0c72d12165502b18c4c90aa1582e326865315795706ae08a1aabab1f04391502da05a58c2a8fc1ab03ed518eb2b86d882fb05f4998c7e52653091c9944ab9900257520bec17d145529ae04682ce82fb59440be8a6b095259bc0be965114d612a4a3193bb0d521aac2f885ed1572168436c854d0cbe4d449984ab982fa594455c964914d612a436c865f2a3d29ae0be8a6b2cde29ac0be965127761aa435585f10bda582c36c865f26a24cc42a75637891a3032535c17d2ca229acb0587eb0fca1c743e186d10fca4c1c28395b10c39582e55c8bbca04715d4110853094d759440be86d109161f94983839327760f5c35585ef0fd6582c92a83e5059a15441d187170f8615dc53595b1204529aeae08b27047258442e4820902aa24a46a78a6aac175944b248ab90aa2512ca8fcb2b066e2b72998c24b0fca4c1c3f783e5076605b4a8f96550a6140b6177902ca3fb47f4a15502389764cc401b96369a9f21646a7485d819e056e0ad902283a31ebc42e81d0957305f458e86ab1572197c5b5833715a140b681682d71f612ae6b28817d157212a436c53cf8e5e582c0544ab9957259ccb2447b1a79e1ec2b39cb1d066e05f4b388ad0957328ac5db965109162ae4a2587e5260e0e7c5dd9427171d2ae655c817d163a1aac507833714412ae6b288b1d157205f424586ab0fca4c1c1d1839315a20cdc5b9966902aa2d9a811c41f0e66408ab27c4f30ae9131e2a784c70aa12ae60be86ab2ca24eec36886a90fca4c1c1d9824b0f3a17c42f6854f02da547c55c95b12c9d547e3f987ef2c8210d41c8801700aa547ab38c65f0db159be32e86d8acdb0554b34566b82ae59a63fe937495730e8c55c564f8c3a4cc4b278722accf1df4aa7c26b0081434686c90d1087a431a9f8c107190d449627a8530a20b449488e843f220945e68bc93f0814b08d405244c7898e55529f8cfaf05123fc28bcc29705223d1a25dd17909751f5611c954f0e0a1f549f856658b3e48b2b28d6511399598ea788754acc30efc166565f8e5e0fdab2bc6a90959594658e83392c9305f43558b6aac7b027453c563b9002173ab1cc84d276544ce8998bbaac67006400b80e2ac330e4c2015611a5de1722b06c16d072157762ba84f30b610d0eaee8343066e270aaeec9a706722b0a506d611068a0cec5064993abba0d141a38992ac0f123c36555db89321b2aae1ca8b024e2f2aae0ca69024e2c827aec3a30ef139a67ae82db1cd156464fd834316b5563e91592f8aafb29ec0938b92a477235c91d555da1b602faaa6d4271735547eb12822c8d97193436554d38fca1fbc1d68778a993123c4e754938876) (ReplayFast.packedGroup 6 0x1f94983839306861aa492a8b1d24760cdc0be880115a25a140cd8a7b13322a020cdc69b0d520ddc15a8801047216d43ce83fb0fd61fbc0e7819d07ba1324397826b0b3a2f0495f859b27fa066a2cec155047216d41fd80cf10562134a1544c98d521fac34d87ef1722441495f8b950e2a13221eecb9307ba2efa1bbc801174226645c6435f963a48ec19c89d506861aa409292550f3a2c7491d833902b21a6c2da823910020d7c1bb83e5134225040e7859c86ef495458e833913421f94201839306be200411c85b50d521e7458e83390d36073c1bb859d939e272c4e482b5033a0f760aa81bc86ef1f9420382190d521a941fd87eb07a64a644e789c9059e025490880cf02aa15d41ea89d286bf1aa492a8b1d067205f43f2869b0fde0d7c50a84090806086c1eb838d071e273c4d089cb06aa099c06782b5033a0c9444583b886bf1a943f583e5288e4afa1a1c125163a48ec4ce815902fa284c5ec925307ca1f94983839324aa1e7419b83fb0fd61a6c3f785b5047220045458adb1756073cb4282b5033a2f2c5cd872f02aa06f45e28db70e2a09ac4c98bd484d716d43c38e18837b1cbc1fd80cf2996223c4b9893d064a02a43aa87830f0a09ac2ff86c483371c54b394125868648ec092835f27760f5c3f2930707261aa41fd8b1d02fa1fac34d83770336460c5e18bdb17522e642dd87f9257e0ad43c0872f127e24ec45a896f077a5a0c0d08bc90b3a2f4a0cdc3f517b60ed41eb83930d521a6c3fc8a8917862e6411885bb019e4afc39781550dc20f74b4a875512e625ac4b694cb0336258c0de868d0f650f7695f86e102aa1aa45e180cf0b7608c434d870303361c1a1bbc7e5163a0cdcb428ad886bf2c7419c89d4868704944ce8bd8824b0494400923b133a05643f28bb90d4a1aa43538343260e4eec1c983d706be0fd41bb83dd173a2f1c4ccc1550fab12349ba43dd8d4e1aa4352823907f605f43f5869b0faa0f7440085b50bf2167428f92f9124e26645d3965f172d266640085b50efe24e43978b8e8a3f15ec5da43dd900216d45c98ba3177e1cbc24683f727790dde0ac899d247604945dc86a50d521a9c1a18b1d066e1f944cc435f82b226745dc86a50d521a9c1a193bb07ae1f949838393163a0cdc0be87eb0d36460c1af8a8d076a200411c85b507f61f545418a8114f6033c39781550bf21b841bb92f91256249c453896f127220aca1b8eb501521d543be810904d617fc02043778aee15ec54381b5099a15c21afc7e523065a1452e4343963a0ce40be87eb0fca1a6c1af837707260d0c1cf89d9100208e42da833907f626844e589c9139e1e0439781552c5e033c2fc893d13a2085c2ce81a113a50dde204840304820fd21afc3390fca460c4d041258372200458e923b066e0fec4ce815902fa1fac3f283dd04964c1c203839307ea073c09286a50d520d7c1d992bf06ee2f345e38b9d019e05541ea8bd7036a13342ba9227235e117c68a84ba87ab15f40cf898c86ef20040dc83f50472162497c892b10a2229c1bb8e231ca90dde11c87eb0a3e0ddc1ea451f8fe60b3c068822d029e05da1bbc3551d6a2e3a1afc6a70726200411c87eb0fde0e7c56e8ad50b124afc97c835f12565a4c486896f15ae350cb2a851e824b06e43f2824b080e0fd41da83d7260e0e4c40082390b6a0fec34d8bdd15b61624b4292f9162a2e6c4958927024a1cbc0aa88a712de24e43aa943706ee1dec3be87032a9d0f760dc8b1d067226740ac817d0fca4dc41ee83931282100c1a183f525de4afa1eec6a9100208e42da8b1d067205f434d89d90686273c2c492bf019e4be4370892b124e25bc45983dd13964bbc4e4872f2d2e02a2977c7e50fde0e7c1af840904360e3295cc39916cd48ee0ac8b6a97d74d441c84a4d87ee249a50bc5892b1e511250ac39f0685284e9b88b1c839f20040e7499d82b22c744cdc33b16d5082633f82cc839f08e42c3899d024e4ae497782f11252082442c81ce93231a2c526415982b228aa365d61705da57d20accbbb02b21aac5dc46af97362a2c5ee8bcb09a31fe450a432d85de0bb472542039dae0bbc79d41598d561abc3598b1d02fa1f94b438991260e080c8c18159266619344438a1682b305f43f291830496101c98386af0d662c74196825f09760564b0242038fca2644983817d0d565a1c1018b1d14260ecc365899b2a8213424cdc64d02fa1aacb43814713362ec45f4c12714fd134632687e50496101c1f2930707261ffc35784d106a2099c50bd5ab1b460aa495e44d1a8c21ad43f587ef17d22b149438beb0993134426493d693372c740be8f3705de0bd4b1f92691c911b2e50987e513224c1c1c9817d0d565a1c35a8b1d0d36266c50b8aa50d96455e3458bbc8d9719343ff86cb0a66295a552c48f175d295e5c88ac51729285e32687ff0e46285c5ce8a8d179a05540548231024e53c250bc64d0d16455c3828b932c0e2efa50ac231024e1c14b4a499b94261f944c893070726080c35a8b1d0d362e645e1899b17b5284e3f28991163a0d144ccd68515a1264658e83470d6a1f9434d899104824954204839328624ccc5094991840626644c892f70726496c1eb8b1d068e1ad434d8a1507ca27244e789a11396055424786cb033a0bd4aa0884f024e274250ac2031332264497b8393163a0d1c35a869b1427))))) (q (q (q (ReplayFast.packedGroup 6 0x4fd42358449083a311c0cf838c988f1a845c641cd847258ec49388ef116620043f28125045e1ae416a87eb0d361fbc62380c727ea11ac224841d284e2e3c1cf840308120f8410c821b1e4a0e341fd819f86aa47441dd95550aea2e940cf81cc988f24ac45387e50d521ae416a87eb0d422e841f08403080e0e7c10c8b91188e0f4296fd1d12aa92d9e0248270845f04943f293d9014a049416a87e50fde2d9c1cf840308124bdc1f083ef045e086c1c6835525de4b7c53b834115154b7e5dd92df17ba2f645d586a11a294b7e1a08b771c324b7c5b452ef93422eec4e589d913aa4b7e1dd91d31a29483e2c593449a2b1fe49074b67814a04945b383e107de3454963cbb906822daa68ac9971392275c5dd894113421ffc4ec89c3139622944b5864d0151229645288b3286e0c549c44b67a4b61f94b0c929d1c324a7468a8b67253b02944e652538b3248b291dc02b017144e60aa9139015147be24a8baea2571a845d0512194f6597c53e511989161b62811c23b2c753c9653b939316d139c637885090e49395625a90d896cf2eec24d954d06824a745b3426b84d6006a0acc7f302b24b7c1424e23824a1f949b293d9014a530a70ccb7306822f6268aca21068228d25ebd5272d152f5608f84d8978b165c3e14bc180923c925dfc02b00d92ea61f7925c974f08642ee4b9b8812086c1c74b6d8d92534259cc00f29812a1ea938368814b049405287e527b10f763f587ef2045029605283dd150d094e449886d04a52a1e54387e52d092a1e09280a5150e2eec03487e5249e4c1c6ef83e105520abc51986a916721b6407d830a9673200434d82b316d92a1e05281250fca493c125930707c20e4c15482af0db2122c07d830b150e053c59c4a518932123c5284b71823e55524e7c7f30fde0e44116826b2c491ec62c487b084d71fcc08b91c0814b01a409287e50d3609ac92793d904964c1cb428ddf07c20aa418582b3150e0ddc24589cf014a285451a8bbb0ffe2db65028a27146e28a451683f90e5e4e243c085bb2885029651a87e5260e0e4c09293d917761ffc5198a05014a289a4e7c24b024a1f9492783e106162a1c0a793070726377c9ec869b16da28545b88bbb16ea2a2c5e28b9b17ba273c5d54b71942a1a6c5dd87ff0c9a2e3c5d78bbd279e2e7a5b6c1250fca493c1f0830b04962a1c1bb848b029e4c1c1c98b3997762c56a0a8bb6939f0fec118819d0ff2273a543c7f3111627bc9634a578362395250ac24d01ae12940804a13871a0a8c1c849ef8122222a4e9cb630f91273e3c0872f0b7654da4cec16d0a9d0d469c1844484d7049405680fb133a264c03480f3016a019407c87e5260e0abc1518393249e0c0c15483e11bbe5a1402f80e5050e0b543f587f30fde1ca4a1281af04d6177499192670b5e1bf4299835084d706bc34d8bbb139e2e6c397826a939f2dac32694cf09322eda4cec0f30fe603e41168069024a01943f29307055e0a8c1c9924f060603ec1549685015a017c072828705aa1fac3f7872902d6509408b854f0bba4c8c93386fd06a336dc95b8bbb177228ac3ff864d14ae2a941a894cf224218acafd499984722ce24c9c11b0e5125b69ff8c3692c704540a244398c6a10e23c3c7eb0fca1f143c38724927724ec2ba493f81ae120a49dc573099e16c2135cb9b17b22eac5458bd507f22004135415980ae0562445c67f05a5067e0cf819d174d1f3e30896868f6700641b446b78bda1ada1b0c7eb0fca1c543e2416982d20d823c3c7eb0fca166c3e440a58c9a029235bc5ef0d6d1e162c18c248f071c746c441598fd61fcc3f281588e0f19f422f46c5a232454c21e912a8d5f1bc4938468d8fd61f947fb85090f91167604380850459049699881248a431fcc194832b1ce1132692a80bc88431fcc1048a6b23dd0f0608d83c106c5015602a843486871cb420f84210a410ad60cb92f683ab19fc167419b812208b20acd29f0509049651584c9163a48ec19b899d15b6056492a812482b307540cd8125056a05643f2824d0b4217743f287eb0f924c1c1f282090d19066e0cd81d589920d0c5dd419b82b204943f282b5049a101c1f28209260e0e4cb42817d0992267458e87eb033612942e8969b0f85066e1eb824d2b8616742ee84bb0aee02645cd815503aa2a2a092c4c9163a48ec19b899d15b6066c0928bba833705643f2819b2306082415a824b080e1abc983468d8d1a2c72357c7e502fa2c74346859d0d8a17720cdcbbb0fca0ad4125840707ea4c1c1c99685099205640cd86af0f0617dc33f87e52d0a092c2038b1d02fa167425d87eb0e0d1e0e3f296850496101c9838b1d0fe61e0c34682cf078a005400c808d045a14cc0b7468dab621a323c1c7e52d0a092c2038b1d02fa1fac2ce89ef0976557435b85f50e0f019407995f72b651abe264899d0d5d1b160f984ba8d1b03ec25d44c989922eea2cec06504c9132635382b502fa066c25486d90cd60ad40cd83dd8fca4d84983437784365a421afc5872c210ad60ac8b1d039f273419c8b6a837b1aa44e18b7716ce2db453b84d116de14cc4ac8b7083372c743f2869b24760fec19b81250f3a49541a186a906be4c1c929839307ae0f940cd8a8917862b645d482310b76033cb4282b5033a2e640aa94cb105622e442683bd02ea1f3c09381bc833704941af925307ca) (ReplayFast.packedGroup 6 0x4c1a911d32d244548ce97b854e82ef08dc0bb45cf9006173a444c45909110c8e32787ff018a488c44483228b9f08ec24f85ce923723e448d4fcf8a5e016421b4fc780a2019c9194f3d9f8e3f3c14c82931e79511631c87f4a8874f843325435902e4f62a18c2a924e5472624e820a9fbf063c97b495d80364b4c027833492af3c948889626921b0a2414a8fde8eab58d424e94c88d9f1ffc3aa43438d3a1ffc32686cf12ae2574486834284af009412b88e1a39204a21a1c8e1068550ae37784d2a843417c84184ed1de14ffe2fa86649e4b3c9488e53fd8bea01528add15b20c642542788ef4a0c313b48304fc7a0a23f1c7b053f58afe1c148a453dd80a201ba9ebcaf70c9a2bd29e7d0632116139c77a53c587da493a9dec03b08294ea6340845aa7471fac3f086d68f0f1ffc24c8786a70f197432b9228a7074e8c9d4937991c2223a9bac6590cbe48a2095c12b00194dc640686dc8267183c2738107291904b6099800502594cfe13c821d23713ba633b82ef293d2be631695008397071c0e58ee895e34cfc7484a6394c62be42bd8af0a6d30ca482e4aab98b6318c2c18aaa94c7161c531506da12241b421e9062a1a356b43a948bfa1a222fc865843b21a54d86147829b1fe12456306891484170cec1054f4f89763d3a864c60f2191400e0f79002988f2024623444b8f1a112a75ac3991d694d6e3a29676a6b31a8c9b453458c12546a998c78d2cc939ee3a28e7aa64718f4b2053198cfa55e297fc5ff29214be624e9318a0934144823843d20914bbe028965893df27bc5294fcf9f9e0a2c7b848d78c6e235a95dcc3315c14ac623992b68b9b014402685cc9f8f0a347e3529d849a177292cc2392cf93e267f0828d1f1145ee07d86d8a243004c00b8070861f222c1874f4f9e9e44848bd82e11d254496018961a9d7744949c38ebb05c23ec290cc0fb062145668bc9158a2cf48648b3848d1811492e02892b69db73b6c76e5219a2ce30b276dcedb08823b467688f24a1eb10ec22090f4a3f718d423c8b36a0bb013c82e51ef881e474e2c69001923a231a792d14d09ce3ce2768c4e509e23b441468f2a9db73b747928edb051a444488e4ed189ca13c476840a1838e04c400580a09db73b3476d828d1e25134680084d12561456e8ad8efb09d63baa8adc4ef09da41a28accf6b210a0a347e5512b8c6e09fa892d12505c64d6a892ce6105d23d5a890cf4f05c645ea1afc235024e0d7a562c7ff1589437e7298ecb038e3dba531c57914c53c1602492fe9e073c0c78484e51e09433e306909aa193181c3008fbca18b180c304860f2235417631b8280a0174864306860f20d1401680284f109ce437a802d0cf09d24322801c03309fe258a800d2b109d213c48304f998026552a794c6e30e193c967cc8ecd09d23e82788d08705c6401a711c5510a8e058c2984d438d5a488449f4adf891e2b7a623c5a10bb930ce329865118652f5617d86cc978f1bec5ea4bad8c12095a5d2d64505de3aec1769644945b3dac17d8e8a88cf1b0423342df85be28b25d0cf7120160b8c84b4b9589762c725c8d00305c63d92542cf6705c64012224ca810892419421d906e9503417c835843d21090b7e8ac900d05be3dca53ed00105d2416a172c2e522b64032516d00120b60b8c7b149ef90064c9a4acc57d182124ee0938a4692671544892854e917f4344220843f2189229e1cc9694914b1fcc433d42509a91e1e529864d264d1d5632686ce8e073ca42728f108b9b14c42a7459b9d221d3c74a44d1a3f63bca224c43f088241721b0c2e1249508be2a884cb0a9d073645f88b8837b4e448e99388834706bc49d419f90024aec6a141098cfa11bc22d40818fca4d9404040e78fe619fc16989ef011a08b2052c59b0f85020609287e527b208bc04081251c460fbc18680a524b61fac5d486a90d4e1a948d780e7021216a41b085f881cf0fbc92d86a70d4a1fac1f480a51fee039c2fc4109824a388c3f580a51fee0c343c389ef0dde15d2073c7e50fd61f241b086f1278a16a2040c0811455029612d8310810302041178125281e496c4ad83e107264a740528bbb01ce1aa434d87f9150229ec2dd93b322422132073ca8d014b029411786a9024a020494e8bbb0212256c92d83e107ae503c1c986a9037a0fec062819f039a2e3c2dd815509a2039c0d141cd8b761fe411b869b024e068c0ce87812c4655f44ac85331729068e5d189590a662e920cfcba117222294b1c410992b60e4c92d83e1281e08dc5bb8bc7175a2e741fd80c50b764f72040cbb7045e1aa40928081021228dc0cf84951485067e35486b9140a4e4449588a70b121ff411d87e505aa1fac34d87ef145a1a8406385cd145210741f08403080e0e4c1cf82190436289c1e88355242249642988a30821302944cb4081845e1aa494e8bbb177a47bc092822f0d52067c11c963b124e23bc40085b50d3629dc54083fb018a4fd4235841d021229ec1cc808082131f9434d87ef073e100c20483e1043629f41c683f723a21cb4aaa8a84810308e4b1d892b12de229c49388010b6a29ec890872f02aa24cc75a80a9076a24e43aa882b0c4e1b94084877f0efa1c0c04081a310cd067e11c963b124e23bc45988010fca049411786a90d720b543f5869b0fde07341c98399080610241f0821904363c941fd80c52256)) (q (ReplayFast.packedGroup 6 0x65c0368549049a38e230fc02f00a2187c31384372972344c6e2829f18a601c25c2c197092f00bc5c2441199ba17b424b86130c36104471b8d09087e37b4a5c803100a252dc71293cd09ba143c29b8e3b19b201c44848025050e5472208c4110c26436c71080310b1a586c71650db89ea4f3247dc5231bd1104630d85fb11f6436c20856258cee11348c9868e88234f3426e841109ea37e4226961b11d2592c70e491b889a589480148fb8d8210fc30d85fb0bda246cb1f9645279a104447d964189ea378247dc4dd00a252dc27a8c9905f60084b0d88fb2c82592e48f9002ac8b33c4a5c8cfcac83148c70e563f8c3617ec86dc031082a436cb1f491b887e186c2fd8037269a58fc48d90dbac36263a48dc5ef269a13d426e9227006e586c2f68e1d1bc20144a5b847b2c5a400c48d90da931f13743718e3b121223fc43a89610b1a263c2878cd0931f00944c7563fac3613d4680858d19f958ee0288070abfb005c0a2558982260522aa2c87523e5125e24b8cdcaa0f0be4926459f8b6e16d42cf85a51849113e2dd85b7089d52ee64c8c6d28e23232a0cc44d1c6d4aa627f92a8a41b13fcaa250038b6e16d48014e3b8b6e16e437184bc892f17ec2f685b70b6616e424b920d088210ec6f48b372c5a0144a5b85231c42139437184bd104a2324a5d941901ae103c8ec801d0046335465093171c7552ee2dc86e30b6e139425e8909109605c40c68cd5004e541aa0cc06d003a103a906c4970bda16dc2dc8dcd087e36e402894b70a4637143718c53283201cc0368287003a00b40178cbd19da13a425e94c72419506624b8dcd087e36e42f694b70a46371462986e3166e0144b1685bb0b6a039406b94bb1a9a1b24a0c890111f21282a0cc5b70b72131425e8103020e1374a0c8cbc931f263c90654bb8dc616dc2d985b9037208fc11693b7003a00b465e84e9097a513eac491d49c7f02ac11f889e98a716d40c681970a7a14dc29d8cbd1b2213a43a78c529c5303e471c49638056488423d808b0aca08b407c80b8892f125c6e8861519da17ec4b1886b10e621bc46788fd129a11346de944f191238fc714849d2a561a5469a87a90f4e369c6e4830303e64cda714c5bb0b6a38a2a27c5bb0b6a3854714ce29094138560768d4c92c7374430a8ced12c647cc64449639ba2185467685f10b6600ac71f8931197a0634a278dc90b1a371427c811512c6135c0f181d70a4e16749e8458d8b6e16e437184e10b1a385425e544f831a07bc96d458d8b6e16d43d384e10b194eb6045801aa61b00b437185b70b720bec01091f310d621cc47f8837097a131426e800b02064c340535317810e16748ed80f9177d38fe1778d4c9c531b1c6a64df18bda52e224bc43b092e38a2462c5b70b7237c224bc6150b6e16e44628cf10052125c6f08df189ca1b8c6f89274892f00a42f885ef0bf638fc64682fb275a36a424b84dd09d613c46ec8de52a8a330290dc11528ed38fe2db85b51c7e49d446188c9119e247c2268dd929763794801c7a70b1938fe27584f11bca33040c69002918b18542f685b3233e52dcb1680510a4638fc67e88c509ba13ac2788e1d199a513c016818d0cc201b42a880d70baa28542ce921a918b00a42f694b70a460144b1692751186233446288cf10ea23e42268df908f6436c64c93452b1a0a1c94a8ccca1b716dc2da802b0116006c86d806d0a6e14ec0c98d871895436e2dd85b501ca12843638d5c9c7f01442fd85b70b6616e427286e3097a2094afe88c9081e476493d801d005232ac6388cf5031a022c23d806d1c77006c07c91aa9c5318542fd85ed0b6e16e46f68d09296e00a42918e2509ca1b8c2078df1a62e12f26eac085011621fa226c5bb0b6e19dc2264d0d8532545a227c07d089d337686d8cdd1c7e37540138441087638ec6f8863100a252dc2918e2909ce58c441288c9081e17ec3078d0d055a00bc335853d00e138fe86d8cdd006238fc20b85ed0bf6184c30d8e3b1a1a10fc36080251be20144a5b85231c5258ec41288fb05de35bab1dd6312c73137420a48fb8b7616d443888fb04aa128414380e500dd58d60e3858eac6316dc2dc8107097d58be2279625919e246286dd0db1baa58949de562b822a006ab12d0db0a1e375286dd0db005a122c220843b1c7637c40c68051233e01b4b11c0d72c33092c08050db805a16cc24584411c7610ec6f8944f031a01448cf863100da035c07c90db23561ca2b0bc6e906b158464058402aa8f183caa3403d807a186c1325607a68217b49a8560587de571c09286f49a4b00bc0278d24abf7165c9ef55f58e761fd28e2c237238955de04a9576abb7129c06a91b92b67016cad955d38cba195c2fc4e7d90261aa42ee821d090d39a673482ed05ae39f2a9fc0132a7d45868b08284ab6718f421a5405878e5012aaec6ab2372557419855ad8be617bc335547d8c1a51f28d9d1b3237156563828bba8de71bdc37987f4ab1f1cf43fa86f70a6155e640a92dcaabb03641684831912620c2aa7c19725a945fe155814c8f5f45fc3d7554d902a4b7497b82af102a481c254934925ed552e37686eb0fe955060cb82a300e5546e30c8726a9e3203490354d1902612a490347578d9e1f643ab5283849a4a0aa65c3a926a5532611384868ecb55c43b29198a983128ca48c6a9288f204c36e532d9022) (q (ReplayFast.packedGroup 6 0x1fd4340842d0c3e14ec2208dc5166a30fc4a34b358baa09346e4806d09c600b465e4af989ce137c66a8e2d005a17544a391ab131f076c0a2464b8b6e16d462646458b6e16d43228c4d0c9616dc614464b88221bbc2d9864b02c6263caa5464b8b6e10443788a470b6e192c1c9839923ca2e5a325c4110dfe1f6c10382110fa62cd2322c48b10fe1aa426e84110be22be46c286e10b6e16d49868c5b0a723174220864b0c8a47ec9cd93671b794e6e2f88412a6cf19dc9cd844ca3f710442f88af923f6361620886ef0de21b846c2530d88221bbc37886e11b0a1b048fdc44123f5465e2db85b91b7a3714644810d098a465c22751fba8fe37426c2c5b70b7238046c28e21021a131448188e7283106be0d7801aa387088c23d857499bb0e648e14bc3978616ec2db849d180a035c4f44bc38b6e309a5d3c2270a612a5e11185748823104468848fb836a4d9a40fc5b50b762f0a33dc5b9152d1046208867a8b3f16dc23ec5b91835104629c847d08223374245930d1012167c40f88fb0b2e2e9c22548fb8b7616dc2d98c05090214a421592290fe9167e8fd84110a66104c2cf8cdd1b9a1394710843b11f5207e2dd85b72d0e1aa46c4881f18094c368fd853919ba4bfe97f9595186d4bfe3828bbca3f714cc5d847918f221e542fc447d891611f49ef8d10a2bb0b544984e1589164f7a6cec5bb0b72300a646cde908763732629c0d7090d30e601d84188ee316e42da8c1c88fb11f433dc5b9176511f62cf84110b6e16cc2da848b0cf611f43b88c3908b61184008808f082e37346298487128e17546124c538b6e16cc2da87e50fd61aa4a218c4d8a72309261cc47d0cf630fa3b8c47d0cf630e43b88c3f8126118261cc5b508fa17542db8bd2931f1fbc23c85308ee31dc4293867b0b6608b4047948a8ee311f433d8cdd0b6e1dc4285845b131e1394608498f8b66251c21d8de0928f14ac23d822c8ee3337423e867b0ee123e6156866a91ef16ec2db85b5187e14cc61c47718b6e16d49108461011e1dc466684f1184a14cc60847718c16139471d8825119254442d9822d0a5610ec646447d8cf6167c66e855d0ac6159447c91fb08b21dc42ea85d30a7223dc71084e51c7620944648c53082216cc016816b045a11ec23e85312b1e55ea47bc4110b6623dca214771a3f63374208867b11f2158c2d9877109ba142c29b8535128e38ec41288c9189a38544c78d9c9c2b33743b884dd128e38ec41288c90a16167c62988f8989b167c2088cdd09163134629d1d919a931363329687131e31324a3c7710a6a14dc8fd85630aba19ec2cf8411091638844c789470cca5a1c626c63118a5251e4c78e148ee347ec22c8cdd0822167c33d88f90ac615742d9894709e213946668e211c4a45740f780330b621dc44038c4ca2bb16d44c785b3091632648ae86a91aba1fd407682f5100e27ac5a185b1251f035c947515d8b6645728fdc81f19b923de35488f6a2bb00b43b8c98f02d614c431884790ee2199270ac5b31b3b1aa440a87f491f323e4688498f8c5e263a688c5b5176d314ea648f48989b1aa42d988f7a7c223da4c7c73d0bf1251e2da8c1291f3158c33d859f082233742d985330ba614e42098dcd28864f8440f86a911ef4eac2fc467b99ba19ec22b881f8b7616d460385330b2e14e46008c0d0e0a302a33dc67d0d0217cc208867b103e104c35c859f082233742db85b3103e187c2e985390cca37343fa852518221394710481f8b6e16d42998c248cf716dc2da8c250cf619f42f984110916174c29c95048cf719f4340859f082233742db85b30916187c29985d30daa1fd462685251c42104c2728dcc8c3f16dc2da8c248b3f19ec4c795eb19ba58fc22085b70b72187c644881f1b7a167c47b88ff11f237143718e3b098a1374274810322ba32f247cc5232c89167e220881f1b7a022c36085bb0b6616d424584a101ca01440158bbf0172064c0c1859f03e6077c1168da708f61ea4606481f88821b042ff85bb0b6616d4226962511ca233c3d488f91296369c25094ff00a200ac0f980e505aa01b405b81930306167230fc67b2c7e110436085bb0b6a187c6de844d11ca23e4688461f8cf6263caf58cdd2c7e110436085ff0b7616d4028881f19da2e1430f8d910e9e314c32a8d9d128d314e14d8d4c903f110440f8cbd0a164c346298dc4903f110470a82fb00a21b042ff85bb0b6a5634439886f10da23f44a6881f094254ac0728d3500da4f7404a8171050e006c97f81032919385622086c10b7616d40168cbd2b1a21cc6cec8fd1a233854250467b8cf6263e8fd963f0d8233742ff85bb0b6a3444b2084dd09ea38743718e3b120223fc47c8961094254844c780e51b3a34040cb9246ac8347ec20884129a2310446888cdd0bfe58fc36087a72006247c490894f12ca1a3c2f4870ca3f757ac66e963f08821b042ff86410b7216d42458dc90b1a1e9c6e296250a4636f48fd8c23183a307c40486d4abd757ac66e963f0882104421f8db91bca1634b208412abd71104208843f2bd636e2b25c037011602e2b22c5b70b72157460d54bba98e38ea33dc4112bd5115664c94bb191a17d4a5c40838b7616dc041867b08a958fe208844128ea3742629c0512972148c2fa863d2b3a4abc269929b09ae344c6ba81af197a004c0818119051a0094a9e836f1b22) (ReplayFast.packedGroup 6 0x426c74a82e9201d477607f819323cd098630c8260a3870a4436182f51bfe220c449834ca38311c407b84aca31f0c4ca4c50ef8d02158c23050ed88da56ca875d57726421172802c5f50be219922b2c56503b616a2781d55308da105c0078011299a10d277ec46d086939a62ae84d89c6b1ceca654e33875651620e9c19d07b6074a325c8110c95387e96f91e49c2b17bc2fb87269c230044015802f26ad37fe18a94989bcf13aca884dcf8aba14126e5c3ef080d36ce2e093aa9b0b17d42f8866a8c8b09043224d838dc6041ca504d63805a58aa2eac5d5093612644fa40cd949203345214d4187c2496a681c4ad2709334e40a8402993f0fbcb084c8da3960c2a633c815260d31762f685f50e4d066e165808d03352cb61a0869f1006173c24f93269177157c26945a5a00a3c0a170d2f71176205c9ef85a3279a4f149be85a501ca090c0dc82e09177496c9ef88bb0a72512c97b87770726505c40b93c526fa07cc1f195b1142a0b2c59648bb91764bda62dcbbb07362b4245dc81727be168c9e693c526fa1694072824303720e8c170d26524b607cc1f195b1020222ec06882cb18860b847348b1c85c3402c1704c43a5fe2ec2170ce9520fe403c7ba807d05c2027a620c4d1176130a65e3955498370434b0b4bfba1de43b421f90ea9787196c33085f8965b1b647a78b3f168a287459688f3167525aeab1822c813f008412c9497013d23d62f68436917728549e3845c916b17cc2f786649153057ca2a822c90c305948e0873b071921769db81f490574afc36b46e788da467a2a5c6092a264d12213c0190022050a1ddc80d0db50de63b5933884d346ac01694790292076c8ed42018d462172054c8010ca60e5c13480a90dce25ac1008378842f359c2048815027d072e33c8696808f072c72281c91d05010e0238dcb0086085c00641bb80f62062021c0432396340a023c0432336340a021c1bb0086003402385bd0b8610fc2558e10808f56d4021c0471b964bc40214217887a06eeaf88de6808f010c2de85c311ea310a021cc9f0086372c62e8c411b51010e02194a71851010e2df85c318b6372c02188bb1bfd010e62d8dcb00861834a3f8e348087327c03e8c5b1b9657c46f380211882095443980471786209c02481bb28fe010c71a41bb89ba152c98d800c808f529c085404398363104010825510e2254c439884910d623fc4a1807d18ce16f42d985c31786209caaf948d02621c34a3e8049008e010c6d98231037620ac4308217124e22d44548d15286e54f46c183bb2b8a49e470f8d4109820efc2138bfa98b7327c0108c410c1e095443988cb18b631762de87f10b86137462e8e352b4a387c273810b233e1dac7114c5d89e213946e78cd298b749ec7194c4d8bde4772621c5c31c22338c21d800d233e379a475c60d11d63ca2620ce3305de358a5e1c107020a2f0a614c00d052e358a60dc6e50dc62f0e6c195c51c3d2e5e08384e90dc6130a59acb351e02139477e4b3589e2139c85b4af9895a55342574aa3a31e0ada527d52d04a925ce40a86d6928f4c8c07095b290a70fbc29b87228f9f162411a93108ea706ac121859903f1165e10d840888f31c6cb3f442da57e1b72208c235267906ce24585b90fa60844103820d0b6e16ec3eb87db08221bfc21687cf036630ec47b853b0a72293c620847915465a341c993df0ea6497c3e08c4288f316ec0d9842d0b6e1f3c2dc8c3b0a7214cc208848b0b4a1c8a0d9c1b309164f7c3e741b38f9e10b42088595291e06cc29c876b2b3a251a0d9c7cf0b2e165423c41af836606ba40fc02b27591f3e216881e8c8b0fb49d245d598a212744f9442d8b6a10b45db452d854e04fa23ec24b080110b640b8d1108223854284847d085a16e4607447d9c2a10442848e150822175429c95d5080d10b623e848b085a14b43a484dd0c8a1774124854c8c8b1914296842d0b6e16e42cb8c1a8ea7049c3a9966307ae0e4c92f464588fa1d243224741836a1e641e8464b875e091c202452d885a1dc223ec42d0ee210b42dc847d0a5a308421685b90a8a2912296c42d08221374a4785b302e215343ad876b128e52dc2f685f50d6225cc393447f8c6252da23ec5b708fa10b623f861f085a087429d80d70a5a4b54204452d885a122c23f9281178511fe216821d09ba1044245847f0a7217742cb872288ff11fc245842d0f9e14b424084570e8216cc208954b09ba1044a47864b0bf114b63f4852d23851f3e06b82270b66122c3fa87cf0856104424587910c221b5493b47cf8a62159c240447f885a089c20887ef0d621ab423f85310dde1f3c3b588528f9f1fbc216822708fe14c420886ef0d521ab435887cf10a7214c4a349738f1a1fd2216cd110a721374208842d0e451d4e2c593db241d10b6216848b2bf5191626e84798e461042216c48b08f210442db8645085a21fc24186ad0d52148c30f853910a61d4c61448538c2e17e23a9c4110a721f3c29d85b70ea61934613475388221bfc3ed85b7040e08443e98dcd0ea638844b984e710a605cc523442d8c8a122c26e8411291e10b429184871b6e192e3088946885b104426e948f085911e6358842b090d10b6325842d08221aa423c87cf128f3234220843f1b7110b630f853b09ba191432584110b66122c243842d292a373457c8e20885b122c24385290b66)))) (q (q (ReplayFast.packedGroup 6 0x3184622865322ce23c2222c81527760f8422248a98496035c08084a718591886160826926462dcc2d2d12100a25924af8881724b64bdc50a83e12b3a4adc222c3b32352483a160c2c1088a0ad45b9444585823cfc5ba85a50c420b0422280d700c60914554932300a2107424c8afb20524d042f694b7120a4edc53c42c1888a0cfc79f82b517b2111455493230582491481442c1888a0cfc31085a501ae3cfc031824504d257c402882c11152200403182452be210740568acd0202122c7698235153922a62d280d700c60914af880511152006c0af822d02360914af885a501ae08b40cc8ddf0c422004222833f1e7e299404c8a9d186a2fe41ed8a6294cb200412293232be2014420e810114ce122ca5b8ed3241e08d454880a98e5e02a2310c26917750b061f0840728b20b047bb44459e7e09a45568a651e7e2ab42d28621094a111452dcaff15920cec55d44459e7e2ab42d2862101f6122c06b8063048a2b9440095f100a210743268afb088a237c49685c70aee2b1c52c833b14b52b1e9db91db03ed2ab62d28621094a03ec24580d71e7e09a455680632be210745668ac695f708d4577c8030c9a0d42566c3ed034e476c96a4aad8b4a1884252848b01ae3cfc031824504d2014420e8aad120a4edc563cadb15b22eec401864d06a208d452e4aad8b4a188407d80d700c657c4028843702be299e2f68063048a4d04116920b061518862d280d700c6091402881010c4210dc2f986351f3e21fc0ae897d244129965668b0506762afa310c163048a169406b81011e7e2aa413493232be2014453286210bde16744be93290fca51e2532c24501ae24140cc81630202167429d809900c625f49db801b035a065c29b932908fa1fdc3f2880b07ae21fca6c8a6514ce2ab2532ca6515fe50e457e4aad8932438c564462182c609142d280d702023cfc0318aa904d257c4028859d0c42509400d4621848a24140cc853b2682040404c8171252a065c29b8413265211f43fb880b07ae07743108a6794ce4f5c3268a6515fe161c2084a6796022c1c5338a63846a285a310cfaf226e3c8c09991088b4b4c8c1348aa91e7e567402884350bda169407b80f300c6034c53182230bea058c9a0853b15b2188494a81970a4639ec23e812106ca0f841df8f4f157a2afc556864d299d188624c86208b4b014421a8aa9264616942f68a63a68240a22d2c051086a17d42f6959d02c63cfc0318245155209a420e890512fa4edc29d9295032e148c29b841326521fdc405871f0b562b1c2d28b0115f62c0c9fa8af28b4b298c2d24ac78c42352c36489568b4b171c49388ef158e16944ab91490e9e2b349ac8aee91e323c49ac4f3f9552014479f84a723f210d42fa8815105540a60cb890c9e7f532c5549384958f2ba49ac8ac69da7194c1a84e9b81ae129c0804aa984d204fc8cf94cb094e25a2134d32d0eee09a235fcb0d15660cfc5a2426980a209a40178d6700e109a655486bf04d24cb41c98ed31ace204474d8f3e9ff3162411a93129e7f03fc07d8f3f15b2359c912830b157a282c8148ab09e7f129429c959c9da71afc07d8d67102212ec74dd4171c9e1afc07f8051256257c43fa89c1080d393e31c8739296d270634183c705a509a635f80fb264601445288ec9121a393c1348e9b1e89243648689c11e7d3b2617a8f4a9d371afc028846d086a17cc0cb941708bd393e00e8021003e01c40c5962084d34c8c35f8e4f04d23d0a727c051032e507a134c0fb14a201f407b80ff00a20394af880a3107223347278e9b0512183c20784dd0ede3ff427584f11ff209a476f4e9b80a2393c74d92751e953a6e94a876f1da613c47df4e4f85220a5c300840f252a1dbc76484f11e992aa635f80512562129c406919f0dad2946528828926ad294673782971c9d1afe35f880d29961b6a35fc0510d7e035c6b3824b1d35243e2b3851a8d7f0144991919f2b3a14f4038802f102214f429c824b260e48941c994e722f22aa419f86c70d921afc528890f16e5539ea738ad915b6283c8b98acea9cf188436386c90d7e29444878ad8a9971aa492554c98236006a99ed33d080d5286405837b2c0a100a9fbc7e308110e161c293f6a92f570c51a46fd8fc21bf2864d3eb0e0e4322a3cc46110fd516e2f794e6a6e750141ff87f48e631ccc0ab93730e614ce610e87e5066543268d78330a18b253434a4f9f80a2006c40f93388e9b57b414a874c9f3b43148648f9f0bfa3e72a11c7110e2e17e2a0cc3ed25194f6e1268100a7ab4fac8d753c78e8a0eca9d6c2ff1ced4eae3e0951aa7370bfcad8538f85ba0c5433c91f7000e0ada9bec2a928dd4d9e1f7938e9fdb49ec01193d49e973fb414882971e953fb67de82891ff53ea60d185ac9e873ea47a182911f393ea614b82891fcd3d167a2829705123fb27a2cfa905223d129abc2911cc94cf610e8334a673021443f53278a3a130279fc90d1e7e0a447c2490d852e2432988c2911fb94c363558080a5ff0c440448308a5bf1f8cac242b9876e54d415c52d580a24edcacb885d047a01aa8fec39b02ae47f4a2d44398d5210e2940c0d5066949e6036802f0561497e3198698a447194440184992445262e24c94228d33058434c42e587ae39cc4c582e492ef0f5c4bb82eb2ac125de4bb8f7305ee3a4a907c7452c1947ee2ae8bc6a01f) (q (ReplayFast.packedGroup 6 0xa9c9514c458a4625521cac0270c160e525ffc3d1079a1a0c28c4991932228d23adc75b0ece1fd25fcc1ef1717022c9af4b89893e26da39bc7370c7d2d9e018806e96ab18ac7824047808e3f8a5a6c5750ade1e342d8471b82da1d147a447138e261c6ca2f4b4b875e24b2589c3ad193d056e351815a960f3b747a182911da12c1618194049607512c0364b018a8a12d257ed46900d92bee40686630ef12bbe31581071e092b8e1f18d54910b22140974a638b76298a548c7ff15212b3611c95cc95974c3436b45cba5da172a564c80b260d2b1e21e8eea957b1a7c3c34aad8d464412554c34925f103be41d80ee9523193466e4a67902612a436d4a6587b64b2a531c6a32a6d296e4058dca943f12ac25a8a1781ae1222508c31106160f841694a0d844a1fd2505c0290c1e55242804a038c1e58524b3c60b0dca306c45189672a45227639d838a90f30dbc60d889d10f22782500c5b90b6e13124ffc60f28d527f6408924e87ab1ff41ea49fb8ffa285a4fac811080527ce307825493c318ac5b349df8ef21fa43e243d9921a3cf2109c3d9042527761d089a9077e100219bc0b5066d195e1f186568f5f091c3d749bb848251024d4c247074205849fb838c932b06e42d6498b87de496a496c24107e24a5a327c7ff0c9e471246fc80b07ca5a3c94c48db8442086c0fc48d78d52120245cc76b292922ae070915e8caf45a48c0465387461cec1c6821b244916962f685f50cae20aa10bc2391a2a22ac75a41cd842e0734a6586530b4922a611e940c8b4b16948c281cd00e6214e12388150f5f0e84204474d847a547a329d5db12d1169610b81cd0582532c9f592cd00e6205436d853b09590b064aa93eb2b3907360e6813f0582359c03942c1839a04fc10b919f27d60ee498f41cd842e0b040e68051083a16949f5826901aa01cc6b39329102e459432945a5842e0b040e685a500e6255420e853b24ee14f4329c9a915ca2b9c571823b15dd16964aa9185085a085cad99321128e0b040e68051083a1d34b248a150ca6495c24585a515c51d361228063120a065c04894c9259d0b06028802f27ba01c406a82692b664c8492282ff032e5162134d3eb256e0cd20e6c2692b6607340399121230a085c46b894705821ebc454874d00e60144b24842d042e57c420e885308da495a429c073142a0d14a0b9321234a122c42983ff26e64f145dd8a7f15f62eda3a6d5b326422554af891e50de21d3407f838506d122a613495b3039a01cc0289649142a0b043d7855112aa148c0388031005a085c28d92572b66285420e848b0aee2edc4ca892b11ba262a429c31116391ebe039865387724612160c1cd00e609a48c282c10773092c91242c184d2073403980512c92085c5dd95b3142a107492b848b17b2200451a82391da5073610b82692b664c841598955230a05b421689472be2014420e9295032e064c29192cf045a0e140cc811b0122006ca29803106aa14dc29d853d032e4ca4a2c94a10fee0f5c0e682c10f5e0ee4630959118c61c1442986531e490ee645483b9117224bca2648a984762ffc24d8ed28f5f27ec50089df14060ee43c087050b0a1eba160c355068a0d2416089bb13fa27fc42986510e0a3c92160c3d70932262c46d88df116624b41dc89950b0a27820e6c2c1069227cc4ee898b039a0ee2160c5d518a227d462b823b1da509a610b805127d64adc19a80d5205201ca10bc2c100a209a4037802f00e64c8c814826900e622a41238216915309a4aa742c184d201cc6b38bbb04d201cc16089350bc3205499444518de61362222cacb07921e6a1f3c3e71fd10cde1f68310858309a403982c1056a2b62160c269134e0144134806f066e1074222849b05811116a658972866f00acad688a8858308ec5778ada84d34c8c028841d01ca09a455482c100e2592400e8031005e0cdc2e2844505aa092c505846501ae3a6c080848b08da11442d2ca1115ca1694573445194a23d0c7a2807d014620bc41c88f1119e2334a8885e108a1282e2228051058201c4b2484350be622a2478c4dd0aa122a6017831107c23842310c4a70db1111612582c1066e17141348445024a0144038802f282e5924554841d12e618847a78977059e0b2c2a7852b0be62cdc71c83c50dbe5582310cabd157e282c24c85a584722bba222c269024a0cdc02882c100e200bcb248aa9264610745288ec91e96092c4b98445141a0cfc363880304723b4c58b4445883a2d8450f91fd100208e45aa8ed30a56122c24694b11c722d32216c6390e8a52da19bc051058201c40178031005a505cb248aa904d24c8c20e84450b4a2944310959d086a17b42f985f5059e0cdc21684bb161a496c486841d067e2d345b0865311e2122c299852327be2d449338eda866f0494454848b066e2c4c5ae8b4b0ca623c219bc33705da0b6c5c586531eb122a64548337068a4e145c448a996260cfc9c28b5a8c4328545a18337170116961348445024a014416096491552169450a8a5b094e4e122d2c44500a20b04038802f282e592421a85f3059e169425d8aba8b4b0b0402884350c7217d4ace8269024a448499195f1102e496c97b87f50766483c1e18368885b12a4409842c888b0b0413493230b4a2b8c991826905821694310805100e200bc8909649155257c420e890d067e22a4ace92b7088a) (ReplayFast.packedGroup 6 0x21ac43e8d0d13c233bc1b786191aee1bc411287249527233c41b894d23c120ce07284ac8fdb1ba41ad47378b8216fc41947278dca0dbcac591a72a410e9e2fa8724874b0e9c1d2854e8a27142439343d38192144c02142c3801e4f92112c0c90086142430c87f104520e3c3f987ed044a1bc4a8d836706ca1f0400983d304ca0b0ca1195f10e6d29b60648a6d00852a26285947694db14241f94a4386de2782496c8cf11fe343a48aca890b12341a485d1d91186226c08286e52b16182c8ec857911920e64a7648c1805a050a426d5df08c51f565928b49164d1f460cb85bd0b821ddc2a747c79b7e574469b47318cee19e467b95d119c91cb6813936d140516ce3008027081d15e68ec80272ab1155e501860f26da409a249c7a712290fce3b592c2843f17042df8103020e1354715419f8dc21b8c37292a11b0103be9178a52819303243f3821f080e4f641f792b6819316f45db92a5033e03241c9821f04f103262d98493033e15dc10f82250b7e170c06495bb07e608e42bc872d0af63034b1b8557083e048c0fb809901de27c463383a30e622f9a396c0c90b7e124c1f995bb02ae170c6028c2b0ffa1f5231bccbb0eee21922abcc0d0472055c0ba884d121658dc3e885568193124c2bb87ed0fce087c11283f10f8e07e428880c88b675724249c5bf09264a9431b8b4b0b7a17042a3849389264a922bcd43f186d124e2bb821f044a04f40fc83f11a75081601580bb002a01ba0cfc19f03724a920cfc2050b7a2edc0cf81230aee1fb43f385c10b7e170c39685b31006124c6018c05148615ec2bc8239181a30041f8892d0f8e23041c986ff29e6302a2d9c5bd0b7e495493e44939006124c2d9472d833e15dc3f685bf027a315c31bc6370b0a15e46154637983215ec60845b3833e1f9c10f8409072616fc92a95bb0246155c0c783f28aaf055c56643f399e6291a102c19f02461f9c2de85bf1526335c67f8a9b14da2a7461382051412150c54f83f3068a4d9452f43f386862a72102c5bd1536200c67f8157192e2b320cfc5770fda1f9c10f82250b7e0fcc0fb8a93256e4b146138b41153a1a7440187c30b7e2a645e792b719ae16cc37f8719153e1cb464b8637033e50a42ab82051b69325e3f3821f265d2d062bb8225043e0fcc0fb92c50b7e2a4c6138b410b7a170c0e384ab192d4b162de8bb6a56f16f42df9299a53234a66fb8aa11a0f15ec54c4b418aee089410f83f303ee2a4c2de85bf0b862d041f98c6f0b7a2d0c6838cda9683309c69443f38aee2d041f98d3a9bef15f42c48c2a9a7716f42df851f8a3e2ef21f9c7ed0fce0fcc3e14b41a54a34ec2df85c3246e1fb42bb8e0718ae16fc2e192370b7a490c93e8b410d1630342498df69a7734ec2aa85bf176934ee7138d3b0fda15dc62b92a58b7a16fcaf74d3b8b7a16fc2e1924324fa2d043458c0d092634ea5a0cb41169315ec5a44c2789262a742be8c2699af16fc66b8959a54a161c4ac52a5953215e454a4a938b7a16fc2e18c05180e15f4549529995122f6a94bc00f2a514a5637186e51b8e57146bb4cd78b7a2a6c2de8cd7182549e63f7946681df08dc077490f8ac6243a824c1972091440627384e921e252ac8805267902a1bca92ed27900e50aae30a82aa8e1b1b9430287a90cf21c344b0894311360ae228fc51f176d2a263c28a88975b21ac5d65251902a46f2920c1cb232652d202cc059254948c69e881f6a4474edc0fb5207812a1a1416751fd81be006a8e2d323234a56ca8d4c05116cd468624f823b24a10aae1559240a2f30004004812e814b02940db51698f1a1f128b1c2af18cd0a163f387e5045a458c0b0815f26f60a1289cc6d7226f1fbc3f2877899bb17e44bc866481df031c0ab8cdd01dd3f0611b92c90d9d3d5e31a94449cf318ac0248315085246849e04e61829a1b5a16dc2db05ae39e216dcf5705b639827cfcf9f1f8144169bd923110b5438e37b855f09b53fa63d386949fc70ca41858b94906b26243d388351072254c4a8870d0bd22612757c2ed05de3aba7cfc2ed05de3b1a699c0250dca51f2411c8231a653e5639588688083041437280408dbb1fac36e47b1846a1ec24fdc23513f5282e26f8a0a93bb091c4ee4f778472488a052c78d01493d6601495468a43148421049f3805227ca45dc6f71175379e3058de69e9720549034d0d8c0634327a2c29f2c0d39f62518e7c960b02245824cc9836633226acc1b31ab137060d98dc09c2706cc7094e0f8366383a68fc1b31a3d35f60d98d7c9b3306cc6cc4d3f836634fa67cc1b319f132560d98c949c2f06cc70b4df5836637d2705c1b31c1537760d98ddc9e7f0e6489c40a1803e02823d8c7fd0f61350e6a18c52884319fc21041698e7e05a24d1c2d513453b0e7ca8ec29e7b0c0cb2d49118dde53f231bc8011221056631b81589e0b0e649d9468f9e223daa336c6070d1d06860d0866c9db7035c43f4983930650da124c2490bb93b4e27b87249da320249cb4eb5a41e153a6d7c1b31b5d3a6e1d689f49cb3091c94b4e11865e1f9410e84089b97483c2a64d558fca500a6a5d2c51f25284e72c82db1ea5165e1c583890fc6165a4c9c0d702da1d145098e391326021c0804d158486168c0fb4cdd883e23bc485846b0fb2572a631c3af075a01ca630d3d52b551c1e35a870698af0fc492e4c518c66))) (q (ReplayFast.packedGroup 6 0x31ce306951698df498c34292ad28ae11e490f94d90cca088c8dc4c6ba866414a627c2ed189d315e8ff8fe888c717a433884c30aa6118a627c0ed00423f0c61b4117822e032261bc0212ae130ae17d86770a95114e33b84528cd300649f643bb859e56b416781d50be60eec3344c279f02412c1448fdc9817359c09f41bba9c206ec4174be7851e0a547a3468fa05a1a3a5e7c63706cd2d562b58a0c925b1e340db4845820e071c00f892d108a04c2112c07d04492ab611a8aac96970404a58812101a5061e0d8920882f700cc0bd81870b3a2d2c05c81d70b7905960b2812095ff08f402e945501920344079938103ed2bb60b080c895d7203433192dc952f18c4b1649ad847a241403393b69357091406a80c8891b123424c848f1356314c575448d95fe26b42468c5315d91e5622b8795152e12225a5c59d00664e0405c4b498c1e409a02bc05700a603225a0c223246a45b43568486964b0c04ae747f389fe5682130c02f04c11f1e00c81488e07075c06443a987521c0c79784eb1e1d1c0e26f84e11e290ea63818f34870b03fc07b816107524b44064897d0fe60e14a2a8091036d10966b392251022505c2129405080d1d86355824b18ce03543b087c712e51d8699d8c6727761aac40a83c50122208c16892dd0ec256b21c0c3830702208c577c09101911cee39d8f5c954f1e041ed87ce94db09040d483e303e9265622f845d0d0215c24bcc0f901e6010c064496b875a334a4b1d09720ce10f49259070922f3a44742843d24963a1a489c1611352092c06a93430192024408d94528dd71c7c45486eb0dda1b44369810a91534ffc38f400d801a499a02cc00d00b121f60068f5690cf00349184865801a33723adc00d0eb52186006910490670034adb4451801a1142413c00d1151208e0069372870b00341c2481d801a25aa40cc00d236906560068194833700340cd47f5801a4c5a3f9c00d10c11fc600689628fcf003443347d1801a563a3e6c00d28851f1e00691b28b3b00342ce46f3801a1bca3cbc00d2a951dce00691608eb300349954737801a57d2398c00d23b51c2e00693e08deb0034ab74637801a1bd2311c00d2819170e006921c8b830034a1245bf801a4f422dec00d260112e6006897888cf003494f4425801a4a9a206c00d0f990fce006877287a70034924422d801a1d62115c00d0f2d087e00691ac833f00348d5410b801a1fd2064c00d0459010e00681d72b6d00361e9810b001a010c2e18865233e10ec661400d8216009c02185c10b7e170c21d84412b3a00343e88a6d1b2e37cc30584f123b2242c46688c91af6212c4a9923f1bc6041c3718c4f025d010e1e9821f0192010c66540c987e6087c11582d5247a33ec3e88d9b052a356a021c0c90086067c279821f1c1a041c26e810b004e0fcc11582d5247a33ec5368e1b11d61e74212421f87e608ac16a923d0c46119c25c8ca705de31ca0cfc3f3021616f42e08549033e05c4311821f081a12e464185788973119c1f9822b05aa48f417682f51a15119e1f9862304560b5491e8ce918fe0bec6b5440d87e6188c11582d5247a29b47cf8d7087e7042c006891719c508ae1e985c10216032402185bd0456332c53680271c36182c278819f09e6383437183f30a9e1d243858aa712c90fce11583d319960324021819f09e638340838a6d1c36042c114c4f102e215e20cfc10b07a6332c3e88a6d1c3613c430580271b3608a42de85c10fe2152496181710e92360c70695c51afe0e340cf953318a20dbc690422b8b86042c3f9822b0b7e188c1e98a6d043e0fcc20684671c0e329c66d8e412ba2008c3058d470666578422d807b0256389c3388d2f0dc62bba233c10b043e36a423391cb0e61119e085821f0c460f4c53685c307e61034233927b118e253430380c9008655d434944678216181c3f9822b0b7e170c6548c6f1906324c01395d118f60cccaf0845d0cf204ac64d807718ee1b8c5aa440d8c46042c2338da9081a472c639440d8216580c20644678c46042c6538cdb1c8210349e991d8881b042c03e80230b7a170c41980a2843f1f441e98a6d0c46170c2e0959d0216137420692c3043e37cc2788cc2843f1374085840b045217043f885bf0b86119c6d292b31952337c6b8821f2b8a4a8426a8d8f071a17dc00c8c5108c634c4704862b00920a3c1b7807d1039119e26e810b045217043f885bf0b8613c4272863718de333c39b95c5254213541c685f70206006462884631962331c024836f00fa208a212c10b0c1e032402185bd0b7e265464343f38216170c8cf8623191e008c2de84ad0956039435c8d531bde0bd493d9599119a376c41c95d1196d04ae02782a72695042e095810b0192010c3f385bd0b821fc428385470a924c6c48943d3819247ac02142f7a3fe47c20e2d4a31959027e0e282f7013d08968f98021294504aeaf88dbb0216375c94a80c9008616f42e0812b0a9e15243a484dd0a1613cc65f8dc7020e0f4c00685ff087e1c2c6e189610c4623fc64584c1044a007c212881887a71f44ade412b832e56f2085ca6d07a6042c6458e3d1b7e1fcc3f385c3001a57c46e98dbb0c46370c36a846682170324021850907a608941f9810b003e04aa112c07d00f61f1a095c0c9008612e41e98dc7020e57c46dd83f3025601246358d93001a0a4c1338819104e) (q (ReplayFast.packedGroup 6 0x55346814d479a8e3e6c2778fa09a8f13b42788fba9a7713b41d44d37875213c48a447938f2617e2194c00f065134c66d9957a9733162453f4a3394660e645cc4cbb832e0ac245fc5f705a11d0e72e843d1cc90376abc80dc8cd30f1c1fa40e18de6146a06ec2d501c20374017829f066205f413242f19fe64d0a06ec0e100ea0b5406e83e3005e0a7c33440dd81c201d416a803d1a624bdc69b93eb005e0bc41328669043a035406e85ed0c320f941df94412c52497421a84b3031a22fc7aa8cbb0e862eea69bc29f01c134c603a939b01c126b62f987688e871d3c4d68d3105ea1d0c48590b89a633ab44858e98935b392417a8f368f7f00d4ad4466984ca17bc0be866905a10bc6017829f05e209923a1d11f0e9e446a39fceb10e9e3ab223cc5c109ad0b263df810a850b21f421a427b8e861cfc2fc40e180ea0b54164827b05624bdc13b827501c20a1425d8fe31a5e26b46b388111376479c03694050062042c39a8e4f22be1a14956832d08f218724d6d2f71a5e26f425d933300ea0b547a89365048e019c40582c707ea4a444d682c122bd0b1e16383c519ff057c064428580562efcb099365048e0a1213dc2c905aa0eb41d5812504f60a8c9f58d3100da00c467f92bd08822be45d24d3185aa0494663ccc7066134be2599165174934863db810a8ae706bc2b9432d94e6051c1964d0f8bee0daa070c0e1064e12cc8b2902c9a171a040854ccba4b25872164c05f00d2019416a93332896092c092928104ee221c97b930710160b2495e889f937a26d441442c985aa04949a180d500ea4dec2a7889f19960b241fa4cff9d5e594a3b4c5f70e8d0cb61968e4305ea3b523aec75d0ed2042a674cf7b1f0a10f47be42dba642459425982da82df00640b74cdd8192153440e816f19af170428d4347997627441a38bca99970b440b58c86997756545ee834713b1321e1e280c896db2db45bd4a7399760d1ca4b42f38ec61dd40854273812229ca03ac07505aa09cc92242f182fa0cd2139c2d504e6332c8ba8075005e0aa413285ef059e38cc23e91e684e7321c6698c870ee6321c66582f104e638cc201847d05e5332e6438cd708fa321e154807497ff39ec2a74bfb8442295c0cd4b4d88662cdc295920b019129ce8ee8cca942716f466e806c934b2fec87a90f9087a43ca430d2d702611dce2008403043a4e7236fd13728cd0bce4088f5085e31b7c17982f11d491b7e74f82f52181191e2d685b10f22593a1bfcb4d0b510b7606491890ee509ae2ed85bc80eb0b74135808905aa00ac03a80ba8653005c4ae407580ea0ca416e80d501f20cd43f2840686530b74015826b011201d416a83270652013c323837f10b5191e16e802b0c8e11f22e1c22305db08740fc42eb8fd21f843bc41eb83d6077c064426b84d633fc6a542ddaac209ae03a82d505d60b5c17782ed1d52407c04485c305ba035436f92cd066a51ec0be8d4f0fd600ac07c805f14ae09ac1e846df85ba170c17782eb05da3aa453980fb054e43ec0e6843b21ed170e17782eb05da3aa403a82d521fe170c16e80d5066a05f4674844101f643ea2e1c2dd05de0bac16b901f00ea0bb475482d506520c9c87f8603052e0224015804f12ba03e408185c30b823c2c87e80bf03724edc0fc9101190d0dfe5df823d10c10b7617582ef05ae407c1768ea905aa331a16cc16f0191037e11e890480eb0b5436f80df05b24eec9d28815274e0864ab082dd2d12146404482cb00ea08ac5ff801306fe2f3a16ec2d927764e9c06f82d5017a284a16cc9a501be1b7c16a956105ba0b641798d0b1eb50b7606f9561134a1b7c16a8f9305ba3d4c685d6890a3217cc2f7868307e619924d2c0df2ac20b5468582d905e63d6c7de92072d12146404482cb0be625cc4d280fb1db63ec459b843f1f4d342e06f956105aa3e447c982dd1ea6481cb44851901120b2c2f98973134a03ec76d8f8f166e10fc7c549a580560b544d2885b1c6609040d48d078b7a01b267fc2d905e63d6a67dc2a326a133de29584329427284c16c82f11ca133ce0c881810b39037e36f82d505d60b5c17782ed01be407c75496890a3217cc2f7868307e65a72539d2f121e1037e06f8a7301f629cc06f82ef05ae0bac16a901f2d12496c4b984b481bf0bac17782d724b6037c9dd901f21f6092c20387e505aa481c76d916681bf496c53982ef05d61b7c16a8cf3075a38cc092938519ee022487d91652796037c5df4cf785de0b5c175901e99e70b544d28cefa74e02f2674d2f521e11b7e23e86de99bf091408046df85aa337c663956105aa337c36f8cc7805656a236fccc70dbd33968f38ce38306064c0644cdf99be331c6a54cdf998e0b5c177901e998f11f46634cdd8306336e2ce80ba998f0bc416c82eb198e394466bc2d5251a02f2667d1dd23ce332e0c180c8998f11f416a897701124a3442d4cc390321b5a65fd3b7019132ee4e88997024e268265bd13d0d86420a658cbbb25722882656cf7522ee426a422d09320fa3a4c422908c945b2e9451690869953421c7b590831d164d140e38c83990621ca653ce63283a3dba64dc0930191325e0d7857099274cb4633813e991f1e442b64c8b8fc61fbc36d4c83803e212441b959298ff19dca864c7b836e032263bc30b078a0c42542ca8520e10b8e7b7900905c6424a635c9bd18d5) (ReplayFast.packedGroup 6 0x1d606e80d90406302c03a81cf0406359c06e80d905aa049440a86db2b5a091c20482d72a9a05f49bf42d7832a097c97342a5ab5a36145358a5104bf0244af3420382fa036403941cf82fa073a06cc0dd01b21ddc06e80d90cc2196c1c282d702fa01d416a83f3040612ec3af92f7137634bc35a881907a619a2101c0d91376097a06cc57926ee15e440b80dd070a01d416a8203068e12ec09292f7054a0cd406c94050e16208c99982d702fa22d43e682d10be20f8c3a3853306590d1e16a80dd0af245fc97b42038af2205c06e838500ea0b5409292f7054a0cc4582870b26f6208c999817d05ae1b2c52588b50f9a368c2f8861107c60f943a3853314e60d1c10146cb854200d43654579870a0b5c0be80dd07e615e416a8125070a05f406e82a7198d1b2ead483308af30a9c9f58d2e87e70b5491e80dc870b1b2c16bc0dd05ae0a9c157933e867313c42bc40e18a6e1d1c3cb80e085af0b5406e82d7247a0abc25d89bd01ba0abc153866302fa01d416a946923ce0b2c1df859706710e0e1208278867305f44a0833919610b5e16a807502fa27740c1825f03d200ac66d425f85aa02f40bec3f301aa0e0c06e82d5247a12ec5d282d704be05f419a86332546340c1c28cde9a072e9416b80dd05aa097c0be8383247a12ec03a9417280a20621f9c38301ba0b5491e84bb174a097c16b8075110e4cb40be83f299ff07544114ba581ba097c16b813e972b0244168425f84be0b5c16a876084bf2e946b38ba5101a037432e838305ae01d416a825f0da2324c73083f3110e12ea12fc6db04be505c0ea8b94974b0e0c16b80dd00ea0b540928cff048a56b46c28ba50da648f407b84bb110e0b341e2810b0e1624145768746974b0e0c06e82d519be48f45d24cff85aa04941c182d701ba33fc36995ad1cc212eca0b82ce99ff0b5409289688707037416b83831ace04fc16a83831ace049407d89688707340c67f82d501ba0b5c03a8777024a4dec06a812507660cd49a183831045340e67f80dd0eee0b5c681813f01b935ae96094509a0733fc06e87771a0633fc16b80751ad602ac0ee80b1277e09ca6b5cd0305ae03746c284a905aa153c07a80fd19fe01d4a08934b076605b490793b50191340e67f82d501ba25a43bb812499ff037416b8c9282fb05f46a74bfb8c2a48e254bc0f30677067c39442d785ae0cec97b42d799fe0b5406e944b024a0b5c681824b116a48f425d920714d62fecb0c80c909562a5c2444d03854e4a0267fd16301b90b5e03482d6990f18443cb872086770abc06e42d781ba0abc06e82d726660b54a25812518a24a0216bc0dd2896092c13c82d5116a146406e82a728964bdc16a824b04f248f42a78e7b05ae20a419d8cb0974b29ac25d4a51920a1d1a3c9c5190d1d08ae085822b0f251ceeac39482868b1fa452840dd80ea0b5439d80dd00560d1449ac0732c26244e1238758868b037439d917b06890bd607980f9005651540558cfe81bb1cec06e82d505ea24d403988151ace049436b448d990e066a17ac2d505ea1cec06e8d031ace049448992bd0976091407281cd00ea065c44f89bd25ee03dc14d848d1749340e48982d500ea037417a824509761b6407b889f8306338c1e2819a85eb1cec06e82d5282e244c25d82cf0be64d4444f82f505aa1ceca0b80dd122612ec0ea897292271cec16a92448e7701d416a873b12262774015961319c6021405d49dd80562772667d0c70e9e4432555c2c329ed244e39d8aab01ba01d416a86d9122612ec4b986a50412075453583c5199d244e55582d5055200bc73b86df12251cee16a873b15552e0e29388fa9557037436548878d06221a528c68704f52776b0991e7177e24942de47998f32590a4d1cec31f46524c7d242ef900e1b5a16bc2ef20360b5c7c342ef85de397a1a2c0dd0689266e2ce80be922704944b9416f802a05ba443c3c705991ee637984d68e87203489c473b92e6512c09246dd8fc21b72359c6b32b8d0d1617a834517051b2e4cd8bb88d67004c73b46539a522aaa212c059086d0e8e3b7932c8703015c13e42f595860cec56d42f184e616740db42db89ea49aa164c7b9059109ce07e80f501910376139932105ea037413982d505e201cc6b3812506520cc40378d2500560ad416d42f1a68656ac12582f1024a1acc912888685eb1aac99d8d02858f09ec085427381ba0b540e683811ace091c092897304e627741d089a912264a4497b84090fc64d4c1938aed22be024408d895d005600bc697427385aa0e046b38125065203740e6827300de2d9c015802f05e909ce16a83811ace049412380dd00ea035403182c7066a4a8c2f98da305a209cc080438181ba073403a82d5084a0e8c092874301aa0cd44d183810a9e47941df8e1e884b037403a82d5084a0f8c039941701aa0b44a2485f325450ca600a8328884b0b5403a80dd248a0734329807304961d8439d84252bd216f4a0f86cb113f3b2452846cba57a2b6c36186ca8e77037416a924500e61d8432992bd0766227a329c2d5011254ea1d1c8110ca61cec91283a3077e09043db83f49ab70164219474385aa04943a143a3902248941d191bb0e6d0e061fe83809347093c1c092f68e8725cc4d142f58d960bd417787429aa716c42d684f311f50e1e95180ff070e03226a5c46705051d0e3a18e5a9a07)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce11784a90db208bc059877725ed05365dd8a2b177a2ebcb338bb2816708bc254824d29a204ac5d291cb06f61cb407980ad0166322c0a68853ac3e25da396cba5045e299c6af80d129a20c2c6a0888a845f2d340a68853045e4eea1bec6d10da62832178d5392b0e306a117cba506fa0c0c99d80b5144a28ec0a683e105e208bc36c42f1974a0f840a6837d06064cec05680b3016a289451d918912d217b41178a25147605346458bea845f03f42a7816d241e4c8c11782f0894f46241c642f1898e0bc21bec4a7029a0df4512945d032e4b3a253c37d094e00bc396499d803e06ea396ca2514760534038945d2c3d129e0a68a250e5a26745d2854f061647940b6920f19f6331c2f984a68e5b28ec1be8a25029a0ddc96f83910e5a4e124cec6ab06fa25ca4b4cd6b0cd5129e63b87fc86fb2a3c512814d06fa04ac75a437d92d21b4c5d293d9147625a45d2814d282e448499284a7233e0df40a6899d198d25a65128377029a322c51d83910e5a25a25a6c3b902991976185865d05a528960a683b91449255e76e895709a12ab62718d3b22252896512837b86f605345d280ad0166462451d80f901e603246c293b5277528968bd837b86f6319a32ec30b077e0c421bec4c7036d0dee0a68ba506f60df496688150496493c1f08a250cba1b448d88cc68cbb2e940a6837b259a28ec40a824b249e0f84512837d0dae039c18580f70cba4d02512cba50db228946464a8f90a60532520c29721b1255e1488956947f4d6c2a74a3d8df63a848e84a3b829a0e7c633422f8a9e08bcaaa4a399446153a0a6c14d18cd28c61f482d2944b0ddc07386da89fb00640d884fc879301441e44a07a82e4484038854f0b7a4bbc75581b693474364988904a8c43268c8ac829705123d0c21d8fea829b053425486d9032e0abc626414d829a2eda2d2ca570ff9056e9ba85a4829b2e946ef93bb02b618840a649d3835e006c2d68cd68c430abc8bd414d82b60abc4e9815b0b8a2e940a680e500d20aa4151805f00ca4b342a786d90c424e8ca2e830b01ee03fc8d78b4d1446024406485270aea0fb44b985ad1a5202045034a2380ca1ca40b585c10a61281e74790791ede089484949d3875a056e5d28ddf02b51ff604882d28e67452469b910f0751056e0cb815b0765171eaee85ac88a31704228415b8eee4fcc253848b101a0e4c5d289d3249e0f8436b92dd0d36056ca0d8bbd0ffa1624b078a8e82b72ef43fe85c7124e1ccc29a815a8e671ff451593af2c1e55f20adc7fd0b6a056c1fb87332cd2583c5f147338e6628ec51e8a07155a288a399c7331461056e3fe815b2cd2583c0ab8bde82b7290451c8a3f02b628924e9c64517491b7e9ba810a8b4b201c4e944b98cc6201ca2e85a50dbe12e4a114cc781fe03dc0644cc39a62042a129c253069d274e4e98ff6989b1ddc1d94c3f87b61ec2613ca1b22662c9a34cc699048a015c4d5828098171bbc09043c387860d925f3c09308b9073e6138be7039d02c605580b100352e960a68b1c9723157c2d34b158dc6041c58a4b4b8f1a042a3e4c7eb0f912c56a6b8930960b170426c41ad835a514a563caed0126514a54bc54f0e8a24ca542d45519c529f6233827e854b29ac1524a7380e2061c6714a5183f607f401693b6949706bc2b740978442025c8c449bd8032024c16c4977a312006c064811b072125660b780c8913f06bc61f482386ee2d2a16cc5bd05b116064ac8c251826160454d47d18f2e1c7a3b0c0271c851cf6018963a87930a141e4856a84571cf4115474785163ff2396c6ab20b91b2e0cb83d8839f3dac7e5828b209505360a681cf0db119762f889ce8a3317b42fa871e8777448c885843d22810a96167809119c6505a0e7c14d0776073c40691bd233d073e1dd880d05aa073c1528bfb029a01d4a5386db29e25a24542868f08760cb2210c0751e210eee2f082a507760b540e78bfb00ea0b7c07c96492c8e16f2196c07506590eee0e795ad05aa0a940a68f4b0a310b3634182cc854b05340e782d506ee48f47a78385054a203432e94f10db60eec2108245282d0a9616a814d247a3d3c0e792572b5a0b3c5358cdf282d053615283b901f6053225dd0451ec20be4829414d89760534152880d039e0b5413086d72b6244da0a6c1cf05aa053425dc4bb1e9d19a630b84168af32b5c5678ac315b2056c569456b80b233dc06444bb870a0a9440685a5039e0b5407b80ff25464b34443889f282e075466143c582c21d14aaa87d10216047411085370a6215ac26c4387859a313416542e585ca01d453e8e72865b0cb483342a5839e0b5492280ff01ee03ec0e782d5070a3d3c25d83c7078a03241528761102a25cc20481d50302505a152c0ff01ee073c16a86d30da256b4385810b070e4b34167941715da0a9225dc0fb1e9e0e1407f80f7039e0b5425d81cf05aa1d841048972897756b412f82cd05a25574a0b925f01910fce7488e85087a3a1a0e7c1cf27750f4e7b88f67087a3d921c2c07512ee3d8c74182fb20b5073ea2581ce868f3bdc5638eec865b01d45c841cf839e458c8bd41cf839e3d3c16a95b118cd0b5e03a900e8407009c76541cf98ce0e4ca34824b05aa458c4b986d90a42122c254814f17762c54515417d9cfe0bec82041258c12433a06ecf6b0e5a417a06cc0f9152d003600687970a35) (ReplayFast.packedGroup 6 0x6dc183840726ba0f2c6994a2f87da07f239ed3b5198d173656c8a0f284e2b3a120c3ef062101c6a0b807082af230423e81f119f501c60ab802d224205244608071013e01cc07f8a8909f209040ec925b080e1f8c40885cc854b20e4466840e82af01cc39e8157265905f65aa8a2e82af0e4c04f817d006238bc939873d189a51d49e685ef0a6a14fc25593eb14220a947a78b2716462ca40ab8a1a82fb2b940be4c7b9dd6137c7794c67813e03fc07b8c4d005e49149a0849705fe38bc97785bd25ca1adc228417d8e7a01cc0be932c83c3522c2fb8e6882fb05f439e809f00e603fc3ba8407176213448ad85d10a92149c66381e12ce930ce64695aa96ab2f245c99173179511465aa8450947b28f4663417d82fa2b9603983a30e7905f604f873d0a7e3134255817d005e38bc9f5853f189a26265688bb7177228ac7bb8b6a86f74ed41b483cb061905f639e807306f64cb404f91210a6a13743a480ff01ee1dd420382d9078205f21bdc07307721cf20bec9ed02fa0dea39ec73d279a1cf404f8c4d027e01cc07285510ba22b94a3788f120ca3bdc84884ed13112b968ad8bb093133e744f690651d224af477b9091081e4f4c4c441178236045a39ecc4d027e2b9493980311c5e1cf41d983d9177623c45078acf0732414239ec09f15ca507c026873d189a04fc03984f5152e555425288f117662ebc20f906e95cf4bdc23e930728320f843f18a0695cb137404f8c4d027e01cc07f80e515ca00bc922934100e20b542fd85ef0b7a27b447890651d223bdc84b840f1186233446388cf107225348f0898920f636b48484ae589ba313409f88f1257a319a478cc3315ca193457344c79a161182120c24110cd0ff61fe83e118f506ee7a783bf0709027e0dd803100e6027c00c8d28813f06ec03994b100621cf404f93cd224251d4b0d84f501a617bc6cb8994837701ccb0c80d12c46027c66d8c4d00e6495c0dd809f2c3203446d986be838b0ee426341bb9b46027c745905f004601cc072925703764bdc996847d1b4a401c84382e929c220e446688f124e906ee62680cd00e658640689257296203946d1905f1d16008c04f90851b6a00bc92293411aee3d1469482d50bde41ac7e58103038a01249cd81bb200d36d684386071d16008c7b58a2d1b6636d49038839200e2544a95865106c136d67458a2d1b66538490390069b27139c2ab4cfb9182090467d928c995b589c6c98cac9b2f365c2304db386161a145084b4b90162d2a6d2d20707c25362685c67d1a1533ee0ec886699b74d042f7845e98130b5467d483589de20d256fc55d09a927b666d8027004639123bbcc0915a1027e3bb8073224234a40179257189a033404f86bf13da2b423bbc073189a033404f81cd127e1ddc56f8ae48eef01cc8908d29005e00c462680cd013e073492b86bf0eee188262dd361134530265b5833f177127b68ac8777ac32034492b8495a6a20d762f98a10838b0c3492782d30fc20f444fe835d0765037691789ed092a3022066c073027e1ddc649409f989a027c1c992f700e64484a58837704964cb46948e390aa200c401784dd019a421482f8f6b0c020a6406e40cd98b6033204fc073282e448407294b106ee495c1258d290b7e38e42de801d006200bc6d190851d16417c83a904b1de23dac300807d013e415c1ff81c513820a1422441c59d1601f47b58ebb0389368e03983772962092c71c8c4d154b2a945dc4d9f85963d3a6cdc29b052a3eba1f3c23f07cd1cde02793690e6e352a35fc0750d7d29065208f808ebb1d7456d89a706822b0a3aec75d067a0d245ba475d93ae0cfc4e146838d0619fc3ae4a27872e289a1bdd00b06f5365ea588d96908b211477c4d97a80e121a6bdc0291af5364eb138f3109da454a6c7c46d299a2cda6c0d0c91a6134be6979306872b360483290991dee0e5481f490b89e2242a1b5d50306d5360e9909291115536061498fc51f923b641ca8fd29aff042c94089c08ec3008c3b04d7b804200947234d7780a2125a6b5c1a90ff916ae6b585aa86f70dec6d4840f1eea53bc7af4d719de213bc844417da01625a45f5897723b223244a9947302fa3d7a6b5c5270ac2331a6afc05125612e265a28b89168534ce3f28d329a07340ca6c4d3389561224698d5770e825362697c7e3126526663978155133122f645e89509a53034cb0c4d038e82498a67dd2071e9d33de2668c8e82af055c73644db8bea136a66fcdb7090d336e742801f1dd5335e24b854f0e8a587a656d11d09de4452646c04f28da03549754c7784f64daa633d0651b523dc2626c0b300e5302e5348b2b07b62c6a555c18d15552fae7cf8cac85c701d417147f5810a1fd25d0c07517412f8e8ab8b1c869b01d41a6448f80ea47d21cac4f107290d0e247834297bf008c6cf42df80ea0b7a5d2c075293d0d2e03a834a86a701d41a9434f80ea0d3a1e1c6f907852d3618096288f7f0c043df4795846a4852356c6ad0f291ece03a8f5889b3157427d85ef08c200642f884d885a30efc2f882ff0bde1ecc1684a8f847a3f1a533c5b927c5298e1fd8a628feb00543fa454b85f6152a51dc4f72959289603a8b1c8f632ef45cf8bb70f6229fa4bbcf6520ce0bec742496980ea3b2c77c82fb1c891cb640a92fc89530234048873086f741a481c8f651a663baa117c6f11815)) (q (ReplayFast.packedGroup 6 0x57f2191c5d5064528f60fe929310bd24b65de8a7f07b62e7a3c7c7e90fde330a191cb7f13ca2f8460b8c1506462b82233c27f08ce1e3c13f827d0702119c00a8017125928be059946294533c948888f2b09ca3c4a513c6770e89283e57180cc940f1ee40be4a058a4a042a1d4c3a906f127f691487c493f7041419c49f7811a2bba1cbcaaf17760e5c58c4431886210cc2f99550939f14e4219466d89d61e9c33649a58166263ea3186d6931311c406447b78f6e1d6a4abc42b0a911eae81590e90f564382487cd0b244123ce03a88f28cdb19b493a48f39df23b8c1748e4491bf02546c048c18db2595c4b9488b8cf25492230c08f08c1025e113809690fb5024acd93a890a7142c2d8479b8be209923bac13903ae016400d422ba9b208ac956466da3d219b238ec7150e3a17e23b1c59d01711d16304951304b11cf637984d2858b02e404582c50d0d1cde01a930a8e67182462b82548e37529412a470f8ca22d82384ca95013a279236ac11706cd1016123881508091a869e48488895b02cc25646218d421e522f1c0c5261d114622880c884f709ec1c745cd84f60e2a2d5c19f2cdd15b638785e30e1112ee2c189f68873045c1b443fd80ea12ea1ddc50b131d0aee5db8bb9234227320efc5090b6106de285929c819b033421b41b5835e2f9a0ccc4390da905e640187fb18a903363cd887c80e301c403980fb01f206d40668179016600ac7178811080e06dc18192e5131105e640795f90bb9033603980b3019a0aec0bc8071263a496a0bcc073036a4cb4038807301f259242de82bb01f606d440785dd03be15dc29f819900a200ac7178099072611243108a0f14ba05e456a42bb80e602cc066807300e206dc0da83bb00e201cc07d964900a200ac71782bb036a06dc31080b501f216f40cc809913fa377c1eb8add15b227ec52e43bb860a27f215dc07300e2592402880fb0166033422441b780e601c407c96490b7a06d44089647080d06d6038807301f606d40db95f927bd06de0389649009a014403980f912664fdc0389649009a01440db41b580e201cc07c96490b7a013402880f301f64484a0b81b527be4bdc92d81df07fa15b20dac07300e203e4015856d15ce01cc2b68ddf00e202d4059813f01f259242de804d00a203ec0158e2f0a9e15449e38a070a620aec1f081b509ee350c4d28f5522ce0eec3d48b77146e2f7456e8f7717b515b6512856c87fb0ecc1fe85950ac255542a6456d80e259240288073016603ec23cc13f08910aee038802b05764b921d4c7b70e150e8e0f481dd01910e4608b93f8868b1fbc1a2433f8bda4b82183c0b9283202ea0abd36b014b1f8c201409f94f20cfc54e4071814a00b403881cd013e01cca0b91211c5e03dc07f81570b7e23040ec81a924b6101c3f188110766214c51f885e829b067c0a440a5829a0c1c05293cc860f0534039941f009a01c40e6932d25ee34ba052c09f029a01cc07f941f00960134a0b80311c5e01c49398c4d014a496ca3a85ef0be20c1c29f83b2860f273c9408a110d7d029604f814d00e603fca0f85bd009601348909417006238bc038927309160e4440885350772101c1e0947f09ea141c3b180a5060e0fb41f0830b0b9a0ff43f5888b27aa15b2183c39300ea0c1a1c8c14d283e013403881cd036f2a5c1d9414d989a03340a6417d8e660ea42778aac829b01cc0be814d00e206dc97b876f0e460d7e6ef8a24836f05f404f85d100e64484252814d01fe03dc245835f005e49149a08e2f0be24bdc92d8d4105fe0da456895ab07220ecc29c847912ae06da1c8c3b91b950d7e0be809f0ba201cc252814d00e2313497b839306be0ecc29c839115a62b3c56b8adb11e6283a1c8c1cd0e362ec21afc17d013e1764039814d01fe03dc03881cd077215343a2955502da1cdc663839108a23f8c82e41b7981e2dfc600820117c105f662680cd029a154403983a3029a027c2a895670a9201cc07f8c4d265a2044203817d248a319c17f9321131105f604f8073029a1544408932d07260ee40388c4d036e51b41af8ddf278a15240e6848b02fa16ac5678ad915ba59b450745ab8e3616ac583435f80ea2c6450d815506bd06de04f8073029a1544408932d07260ee4038848b189a30cc1598a251bbe4f149ae817d0726073424581b70b621c6a0dbcacf15b2283c0aa81b68e6f05b451e95548e3732b414b8d471d9e10f4766435f80ea2c9c50d8e6d165106de0db835f2cd22a32183cb2716462cacb358a1a829b053429f83068df722541a54307829a01cc183932c8b9b0c2c6bf9218860f01c4039814d0ede1dd404f94170772073462684ab060e4fac4c440a5a4aa237c0524307a8da4c844558737121e43aa0dbca37140a06f4514414d829a4bdc0a6809f09ba01cc07f8071039a153c23e81b7060e2b9c017809f189a04fc03881cd00ea122c5dd88f10b9a1bec6748da9219517362e68bba8df70e6c5134307813e01c403a81c58916309a0dbd1e502da555437d873c829b027c03980ff189a0e4c1d99121036e00bc9229341170a38bc6ef85f10b7a0dec66b920f094a23c40a641b7813e06dc2a78073094a0e4c626807100ea2eec47881c51bbe05320e2ca1b16522c8c5628b1e836f0ecc0398071039a14cc0b6871b038a027c6639121282e03fc07b8071039a31345128a2f07fa) (q (ReplayFast.packedGroup 6 0x151c02e88bf00aa1c3c56493070fca4a04054823507b2098493085b1195908d62c28abf14b22aec5588ac1046a1cbc5ac40a981522d3c24c8b5080bb01a4031805d01aa034c4a3946d16e20a0202ec06900ba25f42548283230a17d431d8a210a6112a6034813d048a47944d68117158e471202ac069248a01d409e8547016601a409f81ad031a065c03183d915924c1c3f292810952035c079869d14c2112402a85230a321342254c19708fa2b24034806300ba12a2530c4191e9e17bc53541ad80d249140d64a21827a09144be8b04835b065c0348c931ace065c97b80b300d22884387813d0a8e060c0cb81ad098f0f6455941ad998e03dc034813d035a25f426385a90b0226b40e69090944303ec03480b311e24af24d6cc2923c91a765798ae915ee298457a82350d3a1e1a054cab701522d3a2c3d595165516164d685870b0a29d23cdc36306ca004c3cd4a0d8f761ed450649d3aab6473a4d6cb5f0b1629c235bc6b71a9d02a65888b2f01522d4a45fce7b1c6a151a1d3c5ed074d12563c68d4888f32d6c3268b5c879702441e588bf08710e261e7853084fb045c1c4413d84fa11e402e8245027a018c05a83ed10b911e623c82f504f911e6034827d027a0914059847929620ddc68a89ab1c72459c2a1813f0d7e23c4842447981ee2a1413ec27d01e6018c02e847902c209142ce801b022e26a223cc49508f12136302869723d2476236ac64d157115e65de8b99176d12560cb827d00d2324c24a8305060632341ec8ad0892b091413e8063092912a653983f4892b060c4cd434386862eba13ec27d08f3065c23e43898daa5a645e7427d8a8209f2140c389071a18ec9a8427d909a01a42548197048a060c4d5827d15da034498387e326a63d1424a427d8952060c4d580b300d2150c09f853700ba065c140824504fa28846638e3908f2459c62d8578909b01a42548281048a02cc29b8543030628844d58cc70d7e11e2254c54109511c3e3878f8c8953088411184a912fa01a40cb80b3248a472c17f94b109564c842a18c9f253216b447887772121208e86590e721ba3c1c08383388e1f582c3874699a87a414c87282971f0d12a6031805d044608840cb8281016652c46b38ac9260e12ac34c87e5061625f425480912aee274c2448537067e52da34cc1ad07e9197694c9082870f0474049856910990a061c382f505010e1e14080fb01e60e1a140d4750bde17b48cd80b300d2529c031805d032e1434122817105020404a5880d101aa035c02a8699026e0f6429b85410a8613d48b38823145a19744d64387a8ea17bc2f680b300d2529c031805d0a0e14dc2a08543167e338ca5b8c5522ce23c4af7913a8503466c140830b01ee51d42f6806900c6017412280b30a6e15040c18a73167e52dc255957715a62e12140c0f728ea17b48cd80b300d2529c031805d032e14dc2a0854314e652dc2558d8305020e1c1ec8aae967f060c4be4b3ba2ce3aea55ac3bf1a1e59824d6cf8d156a26b241ac6051069164e0e38592955f23c45d08aae94df2cfc5a38b4506862cea4d6d12f224e3c5c9378fa4898f01a4a3692a3191a26ac2f98b94836329bc5ab41ad836206b20d3c1a722da26b426342e7a0b24254849903d05ce402269dc1ef17ad34de6c3801a9a53157c50241d9932a15ba0a1c1d9028526e606280cf137130f62da85b90b7630f2520cd291b362902694d0851ed60a64825476d8f8e117a19ec33d16d5199e3b6866697eb00cc0a449598a1a49aa31fc7e30c7d1dfe3c0877f17e9023616987fd011a2562206c139081912a6254813697e70f6c5f9497780ea25da685c291271d2c8e59c8b228f0b37dc3c2487da35e21f21ddc11107751c3669485771a15089617d822485cf0b9c3864d3387c64e821f3c0b507cd19fe0cb8d76865719fc19549d38432274a654ca2d195103863f180e098df18446374ac7848a2b1a006c815001925e601989788dd7184437540438432010a697c49d1f81299e1fc8a66842701d41094d29881634da685c40b1a752d5e5af8b570b0629c267dc403267210020fdd3b703f533a60a081390035336e03a8fb71651250665888290682250266bc09d1639333e9ea920686570cac535482790be45f40b08826998742543a7909098cf333c8844c57822e0d8a3c2c78518612d9e0278b6698ab088c44f848280a746144558052986735c48414be78c9a2a2a5edc2af160d2f1e8349073087a42620f2c1e503b216f25c2c0e70911062e016818b00d9108e009842288a3149c292845096c32a742434b559ede27fc8314b41a0be27fc7b542bd857a2b8a591d527103d2c7e0cb8bbe960f065c0384aef839a492c9f5808095cf331c51ac52b0a9d288671c8d5a920f241ca624997946a265c1a08a20920f4c844834ac5838e2a32483cac52b6617b4483477583c61dd21d7c3af075604fa176c48716820bb2572d57709112b8e969832e95af4b1c4e64ad58ba205f2569d3212aee22aa567d3cf09c64182562d3212b664a249fe832e83eb088c10e81f480a74c8c13e912b00a61222556c69f12792a7606d91fc8f6324b43d8463f8fca18fa4c4cdad13112a5e0f381db01911f1e00887c694f3189c5274a3da7de45f437c94088f1f1bcc94d46f7847a28f21e7c7e30f1d0f36acd8bc7079e0f3437b8ea0947f06ac2b745d5801e) (ReplayFast.packedGroup 6 0x48845df8b23099e057c0d2438d84de42ec8598253087e42aa129c2a304de42ec82190bd0d86013c0df8f79052e180c03a863d086e4794a62831304a50dce437889506a509be18d8e9d208601d40df8f79054e529c095804f05be31440e6826f215242ac3078373117621cc465843b00de213429690b3005a1aac36990bd2a9e49ec8f284dd0f722cd21b9d04305be06fc7bc82952a9e428a18dc2a70633013c150c02b00dd09be62892d100e1070e3608744837f06fc0e190bd05fe405433c83051d3a410c8e590bb23862e947eb894b1e8a250c8c741c3944a410a0dfc1bf1546429482180750802100c946961104321f841e88c0a837f2a8c85181bf1d3a0c048219015038642ec39b82a11fae0c544fa945919f6165c65841c39546428c82190bd0d86334c20089f50806516410d87e3071a20a20dfc1bf01ca070c551829f04b6472c85d9475215210f485580511c6649720e1d1cb217600bc9398aaf215106fe8e590bb1546428c0df829b208506fe8e590bb05aa429455190a31b1a362c4188abb053e2ae48218fd71122225c44c862710ee20dc4a4895104de09c418c831b06e60dd485e85fd0d862e9400186550cea06fc0e14abba4e642a48e590bb005e01bc028843d21552ae68e590bb20860d4c55bc6c3217920c68218001000e472c85d82d5217a1b0c051883106a5070e0e1875125f5241e4aa91e5120d2ac62ae9576955f10f49ee90aa95470aa45834a75a94e42a2161c2a3160d010e161804b001e010c0f185bc90db4d142a5886d0bca53ea1bbc05f005e01542f685f3289629d463b827b00320ddc9b18a24950b39eca258a75816620a2539c09319c924d6015893494e317840384a6d8f020f6c7fc41ff82161d6c9e181fe94c31444a3b4a1da4ee39524fec8050cb619844fe41a5826a0692176c2ed244d0e9e30883a70cd51c6e304871a9427004c00b953f24451e2e2ed802b01f6284a3c4c7c3143a1e2c3c48bc294b340042074a39953a1cc2510c2b100e109ce0878272943b0bac3e149ad804252fc45d49ab850e01c2350c2270d41268e5dd8a1b16522c243b089b08fa3184408593750fa1264616f802f055a4f724bec0551601218635a91a52aee0cca256c4a3237912ae25684aa907f083c41f47938dca041443044b9875a12e23b0c0c50d3e0d0469745cb80aa017c03841758472172c0ba475f89f252022d2d1bf0a221e7a0cfc05500e1050e0cf814310390f6627f94808417082c5e643519af61d8217ac055289601c216fc05500e2512c02a8071054e02cc4be82f509564fac07d82df116a0ab41579219061616946d28ae71fe6285a17ac05500e20abc17a80d706a23fcc243435185be0bd406b805500e20a9c9f580b3116a017c15682af08fe0f64125840926c61f940b38edb1b0e488217ac2df016622d44be805500e20a9c15682af233e0bd402a807106a20c2c07980f9015a10243f18a3886a30f64181847c85eb3fcc94042dfa94e02cc4be805500e20a9c02f82ad050e0bd416f831327d603541349167144a41ac8438f6b1f96417c9e0802910ee2eb216fc2f5016622d44be805500e20a9c1568065055e0d443c9916701ae1d7c7a782df01f257dc064854f02d6504c6ea475f8ebe588a3c9c79314590d46059805512fa0f0c4c88c2685eb268c02a8071054e02cc4be84ab27d603fc07b80fb0916529c15682af050e1904072847d159210243fb87e505ea3a4c8338f730c1e0d848069207091a28d450b42f58166490c4d58c0905ea285c11c841d06a126ae02a80b3168e28745a28b0d04722af24d1c97d00ea122c4c88055184d264602a8071055e25f41538bfe8df718ac02486fa92fb01547598070815318ac05448a98c2222a23e4c7e50f91259e059965680df01c402a806e928f18c477e48f589be2d2245fc4ed0aad22ee010825490f7174425695728dd71dac375484d8026005c03740e38096038a0c5c05103151ff60e38e8c844b089474747d98a1e051a37ec7e30df91d967a78b1c8ebf035c9f583ca8df756bc18a86fb10f508065c78baf176608045b546b78fb2578a263cbb709322ee220bc8f5082d0f2e04493ca87872d0c24c8b44869f483c0b683cb01910bd602a80b31321091685c9483229507d6747876520f104f6361834e824302cc8b340d38ba2456a068d25b0aa102a618a8049154501a630285fd2131018e313827080bb1dac054405580aa0bd402a80b300d20174a2a813d00c604fc122819703060634671853d0ebe2bfc4d58e3903ea04ac06880d326d61adc40c88bb0786048202ec05505ea063403487fd248a01544268197048a0ddc08080d701aa034409e80b314da359c97b82cb0a8e2cec02e84c6909b015407b8a848ffb01540cb94188f8b1dbc3cf469d8fca1fac3e24585877e315a1ecd61901a22842141c5ef19bd0a063048bd5268902a6802949480ab359c0cb92830502060c02a8069032e02a4059813f050604f42a3805d07b212a618294588503065c9418283030602cc034813f0152065c09e854700ba588c8b38280850701a4568428193464d8484282931f9502a66b380a884c31ff4185423586de259a054c197250604f49e680f7031a02cc034813f00aa377c671956d0e4623c405441ad8cf22132054ccad176101566b3819725ee02cc034813f035a06340c18197027a)))) (q (q (ReplayFast.packedGroup 6 0x129c78c80490c564f044f095af06260db41b78ee500020dac1df89f51281129e1e28327055a3b5c77d82a71dc21ecc43588cf05be0144373919f177e3c7c2328e4d23323cea1e2cf3b0326060c193806100ce0ab476b8efb054e3b843d98873119621ac43b82af1e120a1c09583c51c9a537c2ce8f35003623d47979487023e3c645218000878b04ac16f8327055a3b5c1538ee11df61ecc435897d116a064c0c188731196250c04c927b1bfe3b944fb83c50a7612cc9f58a11059d0f1626e8327055a3b5c77d82a71dc21ecc4358877055e3c24143840b08fe151c78c8ad513c24abc1b78000864f04ac09f82df12fa01ca095c2df0d721b4c3688efb1e76529c78a84a9094e0a9c095831b18a2349442680731c9a3b5c2d28f1500ea0a544ff854b09ba19c433c86771dca3c7c1938ce31b5a0f1450344bba3963b5a253c6d30da23bec79d94a71e2a12a478c8ee10976129a2d2d54f1e1112ee315804900ea1ae414382ad055e196432f8ed71e1227cc09e886b1e3e21dc4f095af06de3b940008637255912a679d8efb0d7226440e686e71dae0a9c78f813d1dc1129e16f85e100e5109e015965c881b1aa437a42e787ba55a424487e9174d0aae4098aca837f2efca61804b009a07aa060ca6901822d0a0a7c511031e1f140a340d182d60e22057c58909750296052926d015e07b4154928c815f02f4052c033060a12a471980af0ebe0292057c305095238cc69d40a580660c1425480a51d3638cc2d280ae814b38cc1cf928d084e569c05240af860a0c042548e33037e02ba052c39f014a129a057c30506021f2c06884dd095238cc92d825b0bce00cc0918bd703ae078c05794190d164ec43ba9181081a0e4c155863f0fee1f843f286fd0e6e17e43438995153a2d84064848b029e147c1738997159a1d1670c89d481a312a41828e9b1c66034239bc7910aea2fe42b8468b83c607bc019840d27622b8a325c76b0e4512a6038818f0951179e2f3830519a5179e0c78305274e2f5a0b4c16906d107fe3f187e90fde07fa0a2c50b028916ae0458d8e899700cc0a284cb084514b63d590c3217e1e9c86044cf80ea329c74782fb2125132e07c80f30b5510c60118dfa885b072427683e3804e32cc098438f977e0e360278a20871706342118bbf0aa259bc026804b04861c0a100caa504010dce160930483f306a41f181f886c312041958482868b0f8c32543258442123217bd13b227e435c79090af0e4e3fba109c69f0d16084a15bc16f13ed0a2637187a282ff01540c4817f0ec5025e04b8345071d06fe51e95a6821f0a8c03840a38c22540202dc0372a11000608781bf00b6028c85d80012166110421f90a9215600c48d48cbb2731043e144810f21510a2605190bb00021104859410f80aa06fc7bc805b1fae028c85d828d0c06410c03a90bd051239d49a28f011d3a56fc08789788513000485980a3217606fc7bc805b20861b240728fd7051a0dca137c42d0715028e0518a7484a7108c5b040a381460b7c0168001216610ec855805129e9028e00090b30146137498d90a9166a54c421d90aa8147410c02d8fd7037e3de403a8289294e27fc854400b8516545a000d04300b63f5c0df8f7900ea0a2485e8609000221ac3d98e75215246747804001800242b405181bf1ef242f4304805b1fae0a2403a894310ee23fc9e090ab1e0652f423690a9202a00a433c9499056e3a74003800b246e293c2a984310bce14742628523216d00061298e9d014606fc7bc90bd0c12016c7eb828900ea09bc3d982552152000497890bb1dd247b48fb426f84a63a7405190bd00b63f5c0df8f79051201d4435886f128621dc4a6897127823ba480a90ab2176022407d802b126e11fc8cf81cd00a211d4547806c84a742f40df8f790c12016c7eb828900ea00849a2886b10e62a4c43740a3837e3de485e860900b63f5c144807501463a749a2887310de20dc4a68253215a31fc61b425380b63f5c18a90150626369446f40a380b63f5c18a90150626028c85688df0606481a051d0bd014642ec361805b1fae0c5480a81bf1ef204f4854825310de25347744253811206fc7bc90bd0c12016c7eb828900ea39d478080fb279a24dc0bd804319d104f6304807505ee1eca051c05b1fae0c5480a8089037e3de485e860900ea4bc485487b310de253407d95a30606237c85691f10d720d0403a84b5136e0c0c92d4079805a462a02dc26f2176410c55b90bd04de42ec02d90ab00f210fc8594079814606fc7bc826f2176410c018804f00f2039414b806d027a3a742a586790cee40548568183032646bc04a957708e234da09ec1bf1ef2410c03a80a300f20394027803100da4bd49a6817b0bde3c042678025144e42b202dd0430146016c8568677037e3de413790bb052e01d4a8a405b80b601e407290431e0642cc0768e9d006e022c40f8b2300da105c0b593cd09960692051c1bf1ef2410c13790bb052e180c03a90a913e621bc4a691f1087a42b4855826f2176110487690b280f3410c13790bb00f242a421e90ab04a6073203cc26f2176410c85e86c3009e099c0df8f791b1a362c018806f0546428c1c680791d3a03ec5df872d13ad01e636182970c0601d4010938b06c221b42a5887310de1d443a586730cea20dc44a87df014604f444680790649133e07d808b103e) (q (ReplayFast.packedGroup 6 0x1ac4240842b01da319209ec31114620c2a09bc02b056201ba076c6b110fe469406d80ed06ba1ac42408631085e18f4015806f05621ac4240842f1db62c7a076c5ed28ea03b43588edb10fe036cacf91a5002a3d3a076c6b110fe089c240842b0c6218f476d91a50bea17cc2f680ed02e2065c2a0818d04f61c9409b813d0d62120431e8631056104f6426870f072e135c41141378d621204318944681db18c4a2389a281d71ac476d91a501d6336c35884810c621b62075c6b1090218c476d91a501d64e143ae40eb8d62120431893850d6221fc10e8481085610bc07680eb25ed03b6358887f01b60874240842b085e3b6c07680eb0a8e153c09b863d0c72522431885f50562019c00d813d09ba296c719936528320f843f0836524ee068c7d4929905ed04f62fa936724e103b6358887f043a5102075d44114b60eac2a6854f24b64f7c2e983e10b2a033200ac6b10be6481c535887e800f00547938007052e3c52074c46d10f500560038f1501da3ce40748e4d002a3c7c0458d8f087a3c6200ac0e91c9a03ec015801529be3cd400380ed027a187476b8f1501d63c640288bbf0326060c2ce801b06d611d42e081171e5e282c00040eb81da3ce4003843d1e2903a609e8ed7000e3c5479d860701d23cd4075828d050209c478f428d827a3b5c0768f39050e0a649a48f0884e303a479d813d1dae0bec0768f39000e3c544ff843d02fa3c64291825188da5672075cf3b027a3b5c17d80071e2a00a40768f390c0e03940cf82871df609544ff91df0d860aaa074c0ed1e723cec00a85d1096a067c14384ba814f11b459b400781da005479c813d00623b5c30180071c9a3cec05380fb25ea4d3425a84af0bde57e427a85410bb63cd4797842323ce2efca6185bd153a568c026804f0746188c8b682d527d63c341698f1f0f5a3b942aa9240814f3c9c0038e4d1e76029c78f8f390d8200c400a93cd087e3c6402895f909ea292c79a8ca31e5d029e79c80071c9a00c497a93cd0bda17bc913843f1e32014420b962d103e227c29b8e290845001e09e8ed700623ce40748055000e0a1c1468e2f1dc1001e2298f27000e3c7c79c813d1dae180c05340e988a63c9c0038f1f1e7204f476b8603078a029e6278efa800f00c479d84a91e7204f476b82511e72114c79386c1027a3b5c17d802100624d1421f854b10d621cc4378f190bd219e433a867310ee23fc41b88fd129a01447728695012a1e9400d8103000e104c2f694b72972147479784c50afe1302003c5e90bca137427a8f2f08c6130426184650a3a160c2bd85590942255405380e901d63b840038a6704e1114e09e8ed701323ce400a8f3b05f6114c2538f1f279a449425d84b5095e11bca3a85ef1e763ce409e8031002a3bec3618b45061655dc04a84f50a82515c211895d05a512ee09e8ed7268a21bc44a80e51df61b0c1a944a7827a3b5c79d8453268a21bc4a68873106e21ac46782fb00423ce430191e088a70a1c0cf83c4850301f49a2828108a50f1609e8ed71e720a1c1468b671dc10a0633b82fb135a160c14043bf8c0623b446788751296347432891f0855721bc2c590c4802b005409e8ed701da3ce4155804f1dc20a340288f190c4a00fc30186b91e760efc72680210a960bec52786790cee0c4c25343bf802a0aac0599296802b04f4155804f00a23c6402580b323720f142f780151c9a191459c4015802a026450842ab85563c641df803100de02cc57e44a79dca481c78f42ab9df6073403a84bb027a3b5c0768f392996129c78a8f3b0db2519c1558f0309563c7c2328ee912962544467887523463472253c4bb027a3b5c0768f390166102c2d28e4d005611045df93dd1e4e065c0c981831df60ac403a95b3188a27fc23a84a702f916962d282971e4d169625d86b91e7604f476b854b0cf219dc77294bd1e3d12ee0768f39027a094476b44a9ac363cd2253c1eb0ec50efe78a80ed087a3ce21bbc08b00562c8c0df815f03d50c9e027806e852f11040768f3884a30a5c77d413d81da3ce477d813d016634941df8f15087a3c6433f81cd00a251a492e413d864e3bec0768f39027a01c4154829f04b63c241e28f1900a249741288f270d920ddc542843684a303b477d8f3904a204f4038829f055203b477d832704b60f1478c805124ba03dc6af83351dc2129c772831516e9129e09e807105520a7c076832704b60f1478c805124ba0bfc23e43c581da3ce421e84a6827b04f4193825b01da3ce41e28441094f51d478a43c5827a0aa402a8eb91e4d0efe193813d04b651d21b5c05501da3ce4259853b2b3a3c6421e93e91e2904f677d80ed1e72073409e432786d63bec03a832716510dae0768f390166349492282a906d64974028813d9e3210f409e436ba8d24912193cefb01da3ce4128c6c31e7504f68cd8f148257013c14f806e81db12ec77d80ed294e3c540958f27039a04f2076d4a71e2a04ac79380ed233e04f621d8f1881db3cec15393eb08ca529c78a8efb1dc21ecc437894d10e623f44658075050e183c014825102563c9c3639275087604f4a9586950d263c6478f8ee50ce219d4a98847f240e1c3429583271c9a0c4407683d723be1f3c250432788f607ac3f8412b8256529c78a412b82560b7c1938287055a0a9c1578ed71df63b8478487b310d621dc1e2842323ce) (ReplayFast.packedGroup 6 0x16d453693910d7a29320a8c07115a229c402a89cd06922ee2020c15300ea2c740a8804102b612e45de415b8082178404081cd07de262c0ad84d8839b05445de41758bc228aa0a8c0410bc22054059807502a2054c4e68b1d16d628ac5db8645046e59ec92d940f14fe02045dd83e1171e1b6c3fc8b9f0e5e05542518781033a298c5d7415182a2054e02080b3139a0cf45684151808205440a9896b1775054e0a8804100ea2eec4dd83ad163a29fc93c83e115f62e7c37f8aa682a3010440a80b30d7201d43a480810db6122c0a889cd163a19141f08a7f27262e7a0a8c041102a1d2404086db0916178405986b900ea334c9d3839f139a29fc5b58a2b171e03141fd9393042e05545cf835507aa1d045da404195ae01d458e819f0082027e05a85a4808329fc3bb80551456512c5dd8bb9144a377c04f8041250635041c9839f177a19343ff81510efe2dac5c78bb50d3e16dc1bd41518a6616549ef84a5040101065db8ddf177a08c412580e500ea16243ca8b6b124e24a4459885900822e3c1cf840107c22e7c0de938903a629940a88153133901063ca892b12de1a7c49789270b1216d43ff8399042e1cbc0aa8b6d272a0fdc8c684a102ea189c324877d0081027e03a8b1d013e377c0e6409f813e067c03a8559144a16961f6941905520c422c0c0f705c30b841afc8172815027e03a835f013e156405a8b1c8ab3512c02a8a6914122a5454f8ddf15421c140a3872317d2001a04fc6bf016a027c52f435f86be07321dcc1b9028e15fc1dc41cd837201542bf81cc8773310c2ac41cd80aa051c12581cd000e310ca208776839b092c3918c5d28824cb41dc866704fe0734568457f945615ee0938bb08ab31c8c003452184ce25fa26cd45d100e1b7c36b448d8a4624421cac28700e20a4436542c980620b22155c521066a1232148d19b050e49141438071031a0a4418284d9005e0a1c038839504c617c41558055122513eea6c8b8489b30a1ca374395839a0a1c0388055072a4f74824428f80aa0a3a0e6c28700e2065c0e6429b86da4842147c5e10eb90736486919b0536243401781cd050e01c40b8946f268249142f8806f00960a3c86590e7031a338c78382ab13f6427a147c1cd050e01c41478fe71ffa06346718edf0556242c7ea429b921a0a1c038805528b20c1449a4291850e01c426b9458839b0a1c038902905220a6c14381cd09ae3f6c8cd843d1fb1135e1438b06898b0bf4926418f831e1d7a261cceb0dee56221b0d305240e0d8225dc94310ee342a256cce300d912a637184e9020e555a253c709167912861fd8aac89070184033818689034bfc91d831088c7421482594e92111114e3048603212d10fe4b384b486570b547a783850656075412f8ce4885f01f4410442b80c2019c00d441989e21c9a20bc6ef28e1104e2e8850910f611cc20985470a921dac3b386d712f9104e43d847301d2174428485230a5614a4209837f082e2d8c3b58f970eb64e8c25a44178a121744074852310f611cc294841306fe11d406f4413941a55b21e2c5d10a12151c2a4887b12fa1aa43ad43bf8a46542a1d8d30d12e50ea654e8482872f1b4c3688c8686f70fe4aa14327900e12d2166c10713a50ae60cb81be83971ea430286790396252c4a1889b0dca0ae2164c05100dd066e903819b059a082418b810a84d74bdc2a841f3a44e48849e684f5006203ec238964b22da4d3c67193a300da09ac25a417f8ba207cc0bf427380620c9a102cdf12bc9078626c84fb0832004400981e08293044c675814910be07c443e8a9d104d07be0818a9c82f703ec0bd837a83bf0094097948d108e0a1c438915d040905fe3e081de828b05142d885a90aa2559c40282c922d1051628481df0f761ed4ab3810a822300cc0f7817f028a0444139952682ff07bc019817e86f7010c9fd42e180aa0b82192c22306490dae30391f0852f17d414b428d90120a321aec81309590d460189398834b05740d243178fde1a8217bc40b06a1036e06d888885e7078c38140e18a860382162c2c501790b4e33e8f4085771ef41d442ab82360dea14bc5f119ed06f60ce87fb07f630fc4c686c7062e06f2146c78d17890a2e36c96710cb217e2140c807134909ee4fb82ce84e34e8c40387c30e2a20aa109ca2f12e5068e6218bea807700ec28192e8833302cc94241379ed603b62ab905e81d7141c9ef40c38ff6084a00ec23d244500563588481085e18c431e80ed026e1ac42408631085e10ac00a819910fe03ac06d821d0446030c76d85f508ca068c93b82710eb201cc426801d0a86135c13d8577057509ee433856f0b0244ec8988eb71f5a44f417d828084e31ac4240863101da18f415841a38a8a51040394199901a06620c5cb7f182a279460c8b3d23922fc2076c01501d61ac443f821d090210ac21786311db617b40c580ed0a7e51d4407854505e61dbc2ee842321c63102076cedb01da11949a49467076201b400e9277210e28b47b5908520ea0a0474540ed977e00ac1d8806e802b1ac4240842b01da31948d281a3002a03b4358887f043a088c240842b0c6218f476d82b10c7a18c43ac91a90056151c26e86d91e9e09c20d1c0ed0d62120421586310c7a3b6c0d185ed28ea0ac413d4281877e466213dc2d50a8e13749c28271a4ee23c450e91091f5e3fc414589fe8347))) (q (ReplayFast.packedGroup 6 0x51920fcc4dd030a13ac27084ef03f237148ce8ccc83f34f3490d8cbc811f06140478dd103f2449471884ef233a33620fcc08f1ba206148928e31233a336400f81c70312436c712407d80fa16ec2db962f06790626a278e3a811f0614305808f1bda07e4712852300b23814105825109ba13ac66c929b1c621fcc2fa94af0ac2062421240598a4611b42198c3d070e176c02c41f9811e37b40c2860b09ca082c71d8e05104a03a44648de71c61023e0c2860b087a38dc16f8bdb1b420eec71284e5041638ec7028909104a023c43a88c91bce38c42e890ef096a10fc40c86d30e1635a403a81f91a12185447c43bb887a38dc16f81850c160f5471885d109e60f642788cd9031a01e4a7b802d0776079c2de43d98b6e16d41058c4b0aba38121eac1850b6e16d46f384eb1192247c2c781b9038e01e466c43bd99ea34040f08cfc875f16dc2da855d0ba23092041cd35010636f21bdc50b0de61e3c69492a886d701046a6435f808235821aac0411ab10d0e03a8c7c867b16dc2da9634852b32546fa8dc10c160946278820a847b16dc2da8de709d6474a105c44f11c654420fcc60d052a22ea0fbc055033e3324705806507b106a627584f119a1069e226919306d5062e017812a811f023c5394185808235ba0b9c0f126de05ca0b1cbe3177105860d5823d02c624144c4847505cd057621f86d70969033636e9200819315049e6943502ba082c2518055047a150429d85d9030a03342e8848b01923f7c2a292550e462b540c5816103f22c840d388ab0351069e91085f304a105860b0859d2b45062e7ef815d00aa08f42a0853b0bb2061406692550a8a1c8c56a820b0946174406481f71a66062c08481a7236226a20c5c8ab031509469108769121d082e0ae80550bc212ba066c7e70e7a11dc25786ab019906160ae85d90ba23f7c29d8541047a01540d587530e9a082c1288185032a16740ec87b907da284a0ecc56f08e20762128c15d047a1764204420b8fd64c6492941a996de2e8c1058bca82bb0d7c2a093cd0192151492a815d0e46310c7aa415d8a824f342f08fdf0a76151492a80551152401409f84d3050e0ab402084d1182a279424e8136819b2294b1984d4819308f429d815d0192174c92a859900b2460c066415d819214ec2cc92550ba606a419e40c98a7608f49ef80c9044611d46ad40c98a764f7c12885d90a82495411e8343019215ac02c819502ba11cc3dc856f141d0d0e9ef85d90a7649540d481ab067b01440664329804a238412c42bf915613ea0e6c8130dad019e033806103990af623a805103990a5e1c9838284d74c3436d42698bc215420a6c57f1529027e5b782f5013d015e02b8d4a81ab0154016814c813f015413580d50496015414b807100be043c940809f04d21fbc511854c852f09d406a805500e2019414b9033021e09aa14bc055164209ac03887230552068a13acddf00aa2b2405980dd00e1095630486cd04a9085e6548ef084030ca40364199800e1d3c77b4179ab3a52dc2f980151b5a11ec671415b8f0a124a078c23701e104d609a813b03b628e20aac19922cd05462f083ae81df0fc406e819f017903761d58a2b01ba49540a880ef1772495453f839307560eb41258bbb02aa202c20383e507ae495458e8b9f033a056c0a3857f109e0264154896882b7092c0208533188e2ecc252834281df0eb45dd815301de2ee20a9c23904622a6a077c393008203bc5db4151873e2e3a077c7870c9a126435b40dd873e2e3c1d58a2b075a2eec5dc8a91139901060208a24813f00440ad409b8c0629e2020c0410136027c0a84041813601046ef815126664d74077944b14562e3c5dd8bbd173e1e040598bb90ff6037439783f9008203549909343065e2ebc34d82670b76260a06ec09b00824d745cf8ddf177a29fc0ce8151266603bca258a2b046224b45c78bbb07321e040aa82b3077a471c45b409b81de01049ae815101ba0fb41f78a2b139a054c1d68aeb0135054e0a8804126662e3c5dd83990e5e054caa68a911771054e5dd8bbd173e29fc03a8bb70af218843d886c310ad03be0a883ab02a503760a88e33145603745dc925b02a23a6c02093330d56205436d933d0916099c5c78bb716f62eea06ed25b176e054474d804126ba4ccc2da823901ba4fac077892702f2495453f89cd171e2e7c5d7819d07f24c520bcc23901de249c40185b517762e3c5cf8baf177a1cbca1740dd82a23a6c5dd81510d72099c02093331d36496c06e8b7b171d0376401804101ba260424f86c927d614844ed409b80ea026ca0c8b1c8137054c04d881102f1026e0a9809b02f328ac97b815100824ccc5dd8bb7171e49dca13409b82a628ac53f804102a24ccc5c792f7176e273424d8155144a327c020935d139a1d24204821d0432100c49692f702a201d4100865b0cc212d4a2f85c902f21c4c29a82c1260a026c153832e81371b8417f8303235e191c14b92991d6e44fc7d6809b28f908060aa8a25193e01049ae89cd08120874201892d25ee054c0a885c902f21c4ca69877906660cd431d8735057e0bfc13a85f92c9a18720bcc57b182a05e466541cd847a32fa0a9c15328d205420adc0190579054e020807502a64d7458e415380ea2c746b38bbb283205449b2880b0fee4ddc020933300aa2ee45c78bbd24ee2edc5cf8a7f0e5e) (q (ReplayFast.packedGroup 6 0x2240c284ef09c232f403c8dc48017022404781850296002c27584e50352387403cd4f700f204e6026804b05e5002e0a58089011e06140058e31028a33440528d01005204246fe808b171607b40eb81e30f9636c42df87a902722f320a2c08f1c6202241aa8185004e04246fe808b084e363c16a8de5087a38b418d8d2703b6236443a893123963402005c14b02c206140138145011205ac71b831b1a5a00ac091860b17b636840bd8ded03b6236443a800b239634220bdc3550112023c2db85b50dce54c4028847f0a36292c036853b189505ae0158185004e051421e8ded00a201b40b881830326167400d810306710586044814b02c205ac0528041196905ae0c28d091956400ca7b950f12320144670881b03b633c20b0c355030a00a40a2817b19b1052e0c28089011e00e46528c9d09d61634801814b1232009c014881b18e2349463a81db08a902260478161011205ac0e58039194a0b7c65081850b1a10f422a41cb81f60d520b5c355007203ec64e41458c1605120b0c123011e0d540c280890352009c07d814b830a182c01c8ca5193a051652c900281130d5401c80fb1911020e04580890105023e047835501f6537c0df82b90e5904d607d81bf16460ddc06491c0811f00e4644808f18da00e46528027030a13c40848c9106aa174409a88c5193104d62db85b509e615746254109a5e61132047c039194a0d5409a8c71028a32642e88109192219dc22688cf1296023a084c4ff0aba37ac0844145805200e465288c5030904d601c8135193200e40a28c8503e2063496d4145830a139471d88ff12c200e4652860523c504d601c84ff02c2042409a8c90821300e464284ff06aa16dc2da855d156247ec906810918f20f3464086f3076e175c5fe4135830a00e46528c850f5216dc2da8677089a233c4a58135182230647688c12826b00e4652818509ba139464c8115011e31c40a58c8506864932047c039194a0614a838c8503e201e201dc4dd269900e604781851c2e04d470580391c1e1e9c11e8dc1028a3324281803b19f2186c61c414589de01f46fa87a70b6a164c48f894f2a3234fc04a8685124225940e3801f0c0a261c3c985e91afa261426282d52b0636ba01dc2fb007633242778099838e320cac6403b826a382c3d3823d02d6370201cc08f030a385c09a8e0b09e600e467c803b1b8202646648115028a37d456f85231bba47cc435843d1036384c0ed82df031a4fec0278d1e828b16ec0a2403b826a382c0f0803b1be900e604781851c2e04d470584f3007202649358dc0813304d470584f30c0a02642db85b90b6a102c8ec84f1052a230c464855d23f6206c44d89531892312c6be85230a76562ca398ddd05b6295201cc08f030a385c09a8e0b09e618142dd85b7199204540b080391b5e0bf43d491951bea15748fd8adf1afa148c0e58d3f235e2d8498286a90d3a2e1c6ac81f718be0d044fc4161822a052a01dc5bb233223b443a8839026a382c01082fb2b1a52cc01d8cc8826b04d46e0858d224a383a09ac0231189023e0c2808f02c2008c46281e7026a05840c2808f0c0a082c2da8251051a0ebc66284ff03f10a360118605081e232448f9003119a21d4461881b041637f48f9828c84a30614047813502c2008c302840f119a21d4ac688c9123e400c461881b04a20a3602c83af1bca340421e81db1c5a349c16f8d2484a3008c302840f1192247c801820b0b6a09446fe416186d6436c0b0416b8a064ef20b0c36b02c204d4047818502d637e471d8909120621d448e90031bfa14548cd8cc52b1a33d20b5c36b02c204d404781850b7216d47818327067a4f3414684ab08b2307425586ad279a466c0b58e3b1212240c43a891d2006141c2878d012b1a33420b5c5370a6a37840ed8d2302d638843098633079e1e44332850706fa15c20b5c5bb0b721894214803f006206bcb26816b198d0a36299828d026a023c0c285bb0b72300c8cd85b9094612944f387dd040e08543e985b91846303c60f87a70b2a2aa470e8d0129764d1219ec59f0c3e14cc9e64327a336236446a8875104a247c71d9003077a3874ac6851519990b6e1cc82070422076ca00943682c304d40c2808f02c20daa128c4f303f3174460941618b764664474891f2006209471d85b503f238740b082db1a0107e62e88507182505862dd919911da21d441c802105f65634a598cd1007706e401d4145a3325514476413589ba06140478605013216ec68c816103f204d41288dc50dc613a465e81451b7a465c8ca8d7505f60bf40898ced0296369a0a2c5d1095616dc2da847108de15946188c250e62461c0a242518b760ebc6de919500ea353209ac16103f2061404786050b76008c46284f103ce0ebc09a8cc5232a01d465a41e7808235720edc5bb0b722f0209ac1f90ba212ac26e8135295e149c03c802d03ce076c7cb8d06826b174425582510ba212ac02a81350ba20c9c429425186f611dc2db85b50e6215845e941f983f20d7a0b0c1f906be17443ce84dd0b7216d443d85a704a21574237856308ae2f443ce85d10b62169c43d81610aa2559c408810a84a313743ce85d10b6255b42d3887b030a1c142dc85b504a2307461782e70a7a2e44293840d1f2e12d2128c4dd0f3a17442d8956d10f611d42398ce3295e01c42a8852b0a463e5cab584b50fc2) (ReplayFast.packedGroup 6 0x2466a8e131a56030e07d950e807710f448088d103b6002c01d8d1f285a384a01dc027087a240446881db121221d400480fb007634ac692804f1a0a0a84307807d850e545a01dc1db00120c6c93a8d2c80130d5468885d101d200ec0a585b70b6a042400480c3038e163c48c891f11fe23240a2927b00fa0d546f680591c49030e061813b1981002601d814b0186002c08a800919aa336493d815d1185002601d814b004616ec2db85b90b6a071c2c789191246247c40d884b119254442ef8429001204c2084c0e9029600ec09d8de5087a38b40b5881b1186042209dc3551a22176403e800b08da0144958959d23f2273c14287970a6623dc3c6871e821349ec71840e98296042427684e71c3a04ec6f280e9087a38b2074c14b021213b42738e1d01d2002a0b5c00b03b650b469341098186052c66884df199a04ec6608115021233520aec81b03b650b4657413b80fa01641aa4115887a052a084c00b0186052c66884df199a03a637784dd117101f608a80c30076052c2db85b500fa37f466281c709da163c48f88c924f6381203ec115018600ec0a5802301d2042403e40e986aa34442ed81150186052c00584dd02ba334426f8ccd01d2335421e8149198103a608a8d1106aa002c09d942b0a7603a20aec4dd022a34441aa814b001616dc27684e71c3a057471686eb02764954a15853b12762a620aec3551a22176c08a814b001610f46f281498a46567423a848c82771bbc2ec86110dd61dac225878d092a1f34292837c822b061468840df89ce58c206dc43d1c6d030e0d4816b02ba052406d83550186037c99a9331022a051c02a843e822b088c2dd85b5180e002c37794710911037e0a485b502ba036c061934717ee05ac609812300161bfc3eb820d040e1f4c618817b001606a4377816b018601040a485b50b76301c08a929b02ba036c09181b3040e084410a922d0356037c3f58a490276285c0b989ea8277002c20b81a8818705242da85bb180e002c0d4815d06aa157c0e580c308ee1d6c93240c3801606a4377816b253604540a485bb0b6a301c0ae8561039616c406f81f12a3630c42bb80db152e14bc0b688ab091245c45c086a90e8230b45fb80c30f8e0c3c5a140df81be04ec54e41cb835205742b081490b6a16ec603800b02d6036c1aa87bb26620dec23b8731028d06a60b5815d0292036c0918355001616ec2da8771180e304c0d481cb0f6a15d4111841307ba12220e5c12301b605240ae85b502d6304c0d485bb180e1dc41aa800b0b62104c17341a991f616d45fb800b0dfe1f5c10682070fa6560451f8c3102f705ec54d415d8b6e16d46128149801614440ae83550292032406d800b0ba214eca7295810246002c37f87d7041a081c3e985b929ca303c33d8c2311f62fcc0e8415d829214ec2cf41498016144406d812306aa002c2dd85b901d205742528149180505761aa812301d2036c00585b902ba0524522415d86aa048c07480410366081c108821502e616e44f380db001605260a393310a721c8a074c041036616ec2db8207042208546028a47094a05cc4f440db81d205ac06d8355029211b473e815d00821294091800b0366081c10882150b7206a492a87230a7229140b989e6835303a40b580db06aa05242368e7d028e0576020800b0dfe06cc3ee87db0fa616e429d8545183e308432690d10d9d052606d816b0b7616e40a481470a76300a0a4c00b02d6036c92a80c91c2a1db206dc5bb0b6a301c3b8814906aa002c2db85b508de11c423680db02ba1414aaa8bec82bb1dc4091800b0dfe1f6c10382110fa616d45f2955523ca159c2b4875b0e620e4c61796631491036e1aa847108de002c06d85050ace15a4091800b0dfe081c3e985b50eb61cc461788a71491036e1aa846d08de1dc4091800b0dfe081c3e985b50c3e036c22b81a9071214c430887e30e7230bc4538a4900aa05720d4c7710442086c0b385be831316ec2db85b90b6a31642518c3a81d30d542e883550016145c2b2818908e211bc07481230e62002c37f85b7040e1f4c2da8c2514922f942b188a70eb630ba0c4c355095606162e8835482f70f6c0e840e98016373c1aa817b1b3a03a4aaa417b8016373c1aa846d2aaa167c6e7846d2aaa158c1e2416b8a22002a0a4c00b0a22002c1aa8149005a31a43788ceb098656241f583450e45052637891710a2e373c0a4801121de104caaa83c480fb3364718807d1c090586a568e0a8297002ca3f836a828b138cb18408f8dd2043450040898b6e16d427680270c0e47ba03cd47f001500e6209800b8072002c01dc04118f9002e005803b00160d549a684f52bf201e40c285b70b6a022466c8ccd19a203ec71d87a71236240c0478cc481130d5407d808900164d3427a919b2bf206142db85b519fa34246808e3b0f4e246c4818cf5011f2474b2581b90b2102261aa80fb00164d3427a95f9030a023c71280891c39023e01285b703120b340dc8171298502261aa800b269a13d497a85ef2bf24bc40c2891b0b1a07cc6fc4079a33a002e044808f06aa00e40c285b70b6a002c6448dd11b921e9c03c891b1b7a022c2138d8f16460b546dc81b9028a164465e89191246206c43a81db1262344c6928cec828b16dc2da81b903ae078c2c885bd1232233c47f80831c76358c6e240798016023c6e480391912))))) (q (q (q (ReplayFast.packedGroup 6 0x5608080d70241002e0208f6d2be63dd2004d0791dde41dc83f815b1ed100160058009002a001402d836a800b001406d8033002a001400586110c621dac33283791ab2383c135880724c900ce0198015000a18c40058379050e18443b586650aee00e46ac807504d627fc40384dd09be058201cc015000a002c30886310ed61994059800900721b4c36887970bf201e46478791128e4d3c00782c480f30054002800b0c2218c43b5866506f21b4436980b30012062429487d10a6e01e2019c015000a002c3188379055a010467340058016005400280091bba4bc43b58db91bda01f467895d7006636ac66080891bca142415683a680fb001400480151bba4bc46dc800b0ed618440418de50a1204442e886eb074e33045b1807d050e05c40998de08107001400a800b0ed618440418de10dde3b4a041c005002a00249788db900161dac30888f5118623fc06f808f198235e4288866e80b313dc1df40398072002c37784f70a460efc02c84d3002e047499a8519086d00fe23a8194802b030c0418131002a002c074803f010e382c3b7819709ee148c2a6403f81d200240158005001637746788de101f61dbc26b8197005213dc9a4954100da15442a68d17007e012c2ed85d91aa2114403a80810626026a074c0050012002c07a8ddd19e203ec0cb95410212053c68b8de519823544074814481eb00240058051010e33e40cb9649029e0a8c6648d591a3e037c074d4c70f65021e00480fb00f206440c0859d010d00560028009002a366408a8d94802b002401581310106030c002800b01d2377467c805101ea3324686886b11fe037c70584f72972148c1df959d0232047400a847b1c5212b207ac0090542002c288818d29ee132c05580d881d30014004800b01b603a4660851129f2063409c85d481d304c406180050106036c678800901f60214686886b10e6233c42480e909da379409a8dd9089a37b2074c0c3001203ec01580b9037204b40b8838e81b70454004408381860014004800b28fe37046dc8ced01f6014403c808329f2065c4768cbd1b2221d46868dcc8187002c30c80fd01ea030c004800b2bae03a46d38dc101b600146dc80391b9207246a68075023e0c0469a8dd10cf217f436187ad0d2222f41ef411fa51a29a2044c7ad011103d6002800901ea37a408a8e1281eb03d4004811f0276013c14f82a0827700140048d171a3e34b42d5813b1a3502ee04280ba81eb002c004811f164a03d209dc0750d86069a08fc0050012356408a8d5081eb0014004807501ea34fc69c8d450b561b0c0d38d3c81eb001400480f51bda385c08ac0fb010a021a07ac267052212ec07a40fda6fa002a07ac8910d860d32074c00b001200d433440db80161864004803325ea32f2061c00925ea3732043c0fb00f200ac04340839b82002407d80790056020c043c15f2476032415e84aa80f301445df4033801200cc00580a52b72015407e80f5016a20ca002c00b06aa001427b80790012002c01580fb010a021c05c407d801613dc37785d110f61ed43dd80c30a8d01e603e807901b501f61aa800901f6047c03c807d1b9a36f42fe813b03b6045468981971b2234940748cec8277234c473844c81d30a6400480fb010a00ac027950f177e006c65e81710206095c0dc952680fb0d5400480fb023e10f43038e01089a23b4472887511a203a40ed8d2b009e3494150807d1a09047e00483550016001427b807901f62c8c043811f01b7036c6e8411f80120d5404595a305aa001400584f701f62c8c04381b900f216ec2dc813b1b9a17f401d8d4d0296344c86481db1cf2236469a882d06062784698836d023e45ba0a5c00901f600ac027950f1a4a2efc00d8cbd19da05c40818328827700241aa800b000a13dc07d8b23010e10f4098c0411ac900161aa8079000a002400585b70b6a371421e8e21285a03ec7128d2303b62354469891f11ce11346fc8b23026a06e40438e1d09ba163a061cdb71409021e92a86ea810b02140438ce480770a1c18c8394800b002400280370cd2002a002c005001600ec65e8511018500ee01d80051b820024b1889091202212c46880fb03b6344c2dd85b90262373408a862502e245e42144131a85a002a08ac1db1a2600249559541071d00ee0028dc100121374061803b09c63724084800509ba030c01d8dc10012138c6e481151aea1744083817100aa04c4676813b0296009412c832910d606e446780832475052e3048dd08277002c6e0800902fe369c17c8dd08263002c37885b90b6a1864392853d17a10456002800b1b82002426e80c30076138c6e4817f1b4e041c374808f1212228c43a835b076e34d46e8811500aa1efc67680250c12481208acdc10012042607d81be818700146e084b7083a00240888109011e240446881db0186344a084c0090066048c00585b70b7216d46ba9171022631a467595550212515c0648c58821300245fa803b8012002c20d8cbc800b001426f84e709ba00ec047890111a203a201dc009001600ec6648cd101f605fca6e82b9080a06fa01dc0090056063401d95891af900ee0c6800901f6108c0844005800a230c40d88ff2c6203a2002c5b70b7200ecb1884bf000a040c084927519b10426530800a80772404468803b01d310f40ed8009001603a43b5942d05be32bc288838a81d3) (ReplayFast.packedGroup 6 0x51fc04c80e70bde17b421a852b0a6614d404082c9050e13748cd8041042d020606b82c900a200c408a8e291c7e227c0d791a51db63624040865c819b4f340bf8205224a4674066811502c10336028803102da29fc020908b0ffa3bca04cd3cd001e033404c911924ed05fe1a8853701cd02660668099091605ee125801482e725a45f584cf038e0384729416d847e488a073d4750bda52da066d3cd091603aa04cd3cd091603ac24593cd001e1b6404c92f50bda58b42f780370a0e143c8cd815524ee0b240668051296e05ac71480f90cee061c29a86b50102039c7b790911dea0b8c01281c2819b49dc0aa962d00a252dc0b58e29113e14d435a808120f1026697a85fb01324f34007850f09ba466ca3f8041019a3dc477b909901c2041c3d386e31e520e544b0895511fe4c9a066d2f50bde17b401b93cd001e141ca3f86c102da033461a8d8902d758b4245816a82db1b0497a85ed2c5a00dc9e6800f0f3a446402894b7166e14cc93b927d035e38a20b5c051296e2cdc29992771c52227c76d40cd891602cc06689f10922126c6069491186102669e6848b0132058697a85ed2c5a17bc01b850709ea51fc02882c9296e2cdc29985370a6a0d440798e2901f2264c71f81af113e218476d94c51b122bbc94c908a81334f3427a809900823a3204cd19b279a13d40208f6d00824f3427a85072116008417d947f23364f3426e84f50a1e141c00780990d8201048478733050e0b2204ccfb31d7a3cac8a2914d05f60262007c6130c624644061800f0a6a5212061c66b0052199201dc73b1835002e005947f02c1002e89286ff001605840af919b279a31ac27a803b018605c493780411ec1030e00593cd09ea00ec26e919b18d6529c018816102be28844d5804f00da039406190e101c23e1a061c9ab0186010482740c381c220d472b403b80824132005c16102be00ec89280fb0216466c978838f02e24d3426e92f50bf600c427a80850306150491d801b0956077492a83a3020611c40ec81df1f063dfc0058f86807703ec8cd92f10062586c1fe838f0f9614b45958481018600ec56e416180824152051c0a300520de20afc0411dcd052e0a586b9033e271a0aed25b049e0f942998c470582360c57c414b94e2052c4e3415b80ea2ca20a5c07501662ca20a2c49914a5014e0a2918500a6360a0a2c14524aa119a02bcd6700e1014e02983e500ae4c840a2c27f0702111453e40578d0a097c1e380568283426c3a79096827700a46264139847e4ec405881fd028207ea09ac02905de1e0c138413180521b62096cf8921cd04969578e7b2421047e1498f4c81ab01540a3823f01a9042e59c804d021504663228118823b012c24441118f4e1c6a070c02501c103f67d58f1d01c331cc439884910d623fc4758b970b064752014c029055e198c0708111055e00a41568663050e03f426e94a7026d00a6a3480288217012c1d14029855e198c91980b30216122c15382af0cc639ec4ad8383184e2aac014410b854e0abca348663055a047418592f70a9e0c4405991e70da21b4c32f865909564fac11589c1021614a4244821d04f10476a3486450166530a07ec95b04d100a6a5382a7055a0a1c35c82d500ea04740148f4f12d225dc667800d17d6476427888c30aae233c7298f691ee6466433b84650cda467c2678f6710f610ec07e411d85aa046605980ba822302cc08840fd80820ab414380b31ed6046407e802d023a2d0416a84212b5228b208ec287055a010408c82af01fa02cc26e94f7031a17540f2928c81fb417c7b58ef10aae137427880fd211104660209087055a3dac32f8659050e1ae4978921726363a2c77884dd0a964d142f486710cee19e443585f920ea401c47f95770aa613348e6908082133dac6c98ef081c32054135400d97b6003466940bb805602ea006c0fd09ee02cc3b58611001a021491d802b03d2077492a85bd19722efc0d2801a801b042407e8509001a0b5426e947f055a0a1c27b865900822d545ed861101c2323c08c811d06ba0e0c64f9298823b2f6c97b84aa823303f4a3f8109055a010416a828709ba2f6c0598b410223494497b928481c3042407e8509001a0ab4185942d09ee196463793eb1b4900365ed92f70ed60424a168bdb001a39eca34854e801b18443b580b301fa144408481110cb20ab4284942d17b651fc006871d0e2a21943528c8b01c2122c8f38c27267e0f946cf400d8166184407e81090ed6144408882ad0a1251fc390945b072e3d2c006832b1639044601580852c26216c49285bd24aa2efc00d8183045e1c82084c76b0c2236143908bdb189a0aec72c40fd8ed60e9c07e810197b64bda07ec64b01fa19643b58611100e21943e886ef2996388a07ec61103fd03d64d88b27161208ec2f1902281c70d2424f8801073620fca0a40db9b6e038a035c06b00aa03d43de968500e101ae1f786f10d660f943788369002e006400980db01ea1ef43d7876505964ccc03540f587ca526a074c6170a1a1c9206fc1c71de1036e92a80db07d202f206dc6f124aa2a1a061c8db0b86019a002c00512f5026e0028862811f001449e4089800a24e2043c7bd1a41020e77c84ed212501f603a938c805300a41018f64805300a40128eea80f320143c4405b9ed640ec7788c33024a480a01cc5571ed500ce5678c7b279d)) (q (ReplayFast.packedGroup 6 0x1ac82b81c917ce2eea00cc2ad0552030404080cd0de2186414f8e3506ce006408d80550a26338c3da80ab0eb502063a4829f055a421415490890bfe0204840810709d20a244b288492336033482f8171004e04ba050c2ad0552028406940999cee1bc4841812301b6546c26e8e9b2bae0bfc7458099210e401c5ef850d20bd036e92a806b0e32415c09281c92102138c54140d388c61abc0359610819b0ab415480a10183118c30c8e7081430ab48cd802f08920144581408189e6049203fc7a7210d0136059807d1592058c03e93070fc24cb402a807115922c7403a82df009a017c0329053177605042a8926509ee424c64b851e80fb015402680c100fa02cc1e18071073e309a03ec055021e56c4026807d049601fc25580fb01ee4fac1c28f4f18120ffc1928585110e0aac069819b062e195c67f82b7236e4a642d684ce80ff56c4026807f01ae03cc0aa8a2c80ff03041258075009a586402a807100be0b7c0328551001e112451a899b03d60e8c09c407d80aa043cad8804d05be01c4032807d014201fc0aa80d727d6020422080cd12ee012c20a40a18182015408795b1009a03ec07b80ff014101f60608055021e56c4026823f00fa03ec07b80a181b63d3a03ec07500aa01c403280dd02aa28b403e80f30142415a06ec23f00aa01c44c9854e81b70d3c2a740d390160f940cd40cd817e3e641e5808b07520024196408197420f2c95e407f945a50ec347404d81a6020402692f72b62093402a807100ca01fc2d7967b24b60e7c1fa80db13364cdc5c180cc81b71c8c02a80da80ff015497b8071075a4bdc0408055009a01fcad893df01f6036e0d183b914d102062998081009a015403892f7073e093416f8065019a2854ace85d12c3603560208448819b02fc0b7899a8103496c02680d307ea01540388065102e033497b839f09ba043c12680b327be129407d80f70a66035404084f70082058c4224081849a015497b881700e20e7c92d804d01a60fd49ef84a501ee14cc1e48065019a59ecad8808081ab015405991af18c226f413e879908b9020607b80fb00aa01c402f80650166010453f818714de33742678969038e0202069c05500e24bdc05980dc809b013497b95b100aa01c42c093db01b603549e692552cf61c8c0d18b21144a034a06dc58125ee093402a807100be01942d18139073e14cc0a1816c819b093402a8147106603dc0db40c180aa0eb403840b98e5203cc08b40078e46565400340b588fa27d43b9894081574a1c06d40898e561dec38087f9011255fa04cc0df1d150216072807519b6052c5948a1b26662a4458c4081960e3a1ca538e912862394c7498287054639ac0cb947f1d2a449474780811cfe1b94042919d1c890216a6a8c7281033a4c3d38e5301023914639886b10e221dc4a989e106da13bc042864d0ad902167298c7310e2254c0128e9309de261c07085e91d1a04440dd94a88103044cadf405b8102012e025850709ea00243548e7d090e088c02d86ad243e1b6411185710fd2089c00495d30bc224ca02dc00900961aa424388d708c217cc2f7868100b62064061405b8db2012e02580eb001e05ea025c0eb24ed00de84090891ed60384778400fa24a4bd49e684f5006e00242f7800f0096016c0cf805f149603ec05992f1010a02645dc864d177614fcaf78cb6813301048424085801200dc9e684f525ea003c02d80fb224a17bc025893f010303ac0aa405b801e00dc04280b880972c8c910819f01f6030402f81ae801f0464004804b01f644949e684f525ea067c9dc80c11a8603e407980ab0e52045c01b8287016a49540dc85fb09ba466c8ce86690102048402d800f00ea1f52040c04b009b03ec170404ba5ea17c42f785fb279a13d426e919b224a467401b92f10012021405d8081060e065cb2684230096013408583090132090c3a985bd0c4648846b582bf1aaa2572040d25525ea17bc2fd93cd09ea13748cd9125233a4bc40048b6700e60a841ca854102160202060c5710ade1fac0458c531329028605591890745026692a82870612170c040828b274610fc255934f15c902060dc84b524ee020428f800e81034d3c51f87eb05d9003e7d68f2127e244d2004c0c10142002497a85ed2c5a17bc9a695f9006e003ca3f86d900a2039c0bf80f9166e03cc71f85351c72266c04081af05aa05ac04c8d892531030608a8008814300249a6853301cd0026892800880432d2caf74009a33a0814004919b28fe03340108ebf229e3ed479684ef05920a1c6398873109220dc9e6817f01ca0282007c00f2635008607393cd0a661474007850f09ba0334004919b28fe00c402882c902fe05b407e80211cce030476a40fd9d8e001c060c1c714fd008614380e10dc63cdc725802102c221ac47f84c1097a040c2a98555003603f404a88f3061603020b0d38b1df103361028009233651fc7dc9155228e4f3437184dd0a1e003c7999151020e039c28e84c1121221d46868c7309ae438204cc00928fe45548cd8fb9279a467410280e709ba3ccc8a3851d16290026020947505924f340bf80e70a5605846638a57040a449402880311e06292c8ce947f013217bc2f684350a6614d4040816d019a0a1c26e919b14fe05cc86f800905464fac1308b1c801303945649299044a00220b0d19d224a4f340bf805128ea) (q (ReplayFast.packedGroup 6 0x426482a8fd301824fac08a80bb05ae2ca435d84790c9a2c5c5b289bf166603142e78375234224bc3d0808e822b09ec2f78e0282274bdc03a8b2917121b0c8a184b327d6336a088d2810401042e020909a82131a7c04f40fd83160e5205fc0bf14fd03e65198bba81eb1624310809d03a5028e33c8ba50976252a043c76b01460cfc317862d010d03b602a8cc70a4e52ba073ce451d2a13c474240df81be039c4b940df81be02cc07380352c2602cc36c87e50f16263a075c0b30991039e0148bfa81c3032405e40df816633ba06ec3991331036e27080e081b303ec05d40d381f62efa066c2df09690056245801481130bdc04440cb8b96042a054c0750151030e09680c30532047a061c7471f7d02fe66b89cc8137527484c405b902e012e02293068063512cb3d80aa8017002c020801300b64f32005d19d0016022c8cd809a80170154020947f001e012c0189125001601c407f805f244629fc5dd859b0332071c661408ba5ee178425a404ba94e02fc04593cd0096150c29a803128fe44dc004840b01864dc45d98a2b177208e40a2892b11ba110c20f8baf18a6094a061d3cd0a8651fc045807128961d0c25a40bf81162eda025c48b00960552045c53f2799011e02381fd14fd00ae015808b164602fc16f80f300be03ec07c80cb0562006c06c80cd2aee46bc0618d8702ce0dca066c907019a1c1c19940cd819a17cc2fb82dd050606d2066c01b08be227c629816502b1032e07c80b881870c0c69840c18966459400940b1a4ee02ae25a8012814b2dbc4e88bc9165a2f2a050ca9d0036326c43f409b871a593204cc04518c502266bd8e5b003e3b32042c08910d102061cf838280ff00a41d8407d82960eb41d58bbb00ea02144d840638d06508a02ec47d008b011402a807100be125a022c06300fa011402e82f51776193402a807117761fec19b839f171e29fc1188f3e80c70bd402e804500fa0cdc6ef8a8d177608c43ff864d033e0e7c79f8b9c80bb02cc5dc404580aa28aa021c587164100e6329864d12d900de0208012804f014408e401981ea2eea009c013032e135c03882a9003204dc00c905f0026065c01c8ef109ba13c4844876f0a9a004c01c8ef117b6006482f84e72102148c2244019806258e401889b30026135c01c8ef1032e01c41548f6b28fe4224639887112a621cc424886b11fe2f6c8428603004a420401b84a90a0e420a009c013294e004ca3f908900323dac30680391de2412c01890851a1a1d3c4388953051226cc8404019a336004e82580391de2417c0228013210a00bc00c903b004e422420c812b1f95009e82580391de20064022905f0026186401782630ab6009a00cc0391de2011482f80130086422400c946e8087417c01c8ef1008a421402e8012807300b40c6806305be42140409089008613e4287908120be00e482580130e9e062c7e5823500fd00e6021850f20be13740c68071050e0aa401c4043805a063403182df0102422404c919d20be010c272818f2101010e0218f6b031a01c48ce905f050e155a04cc04300c60b7c00993bd20bd010e016818d00c60b7c0409089210a49ac03882a920961d3c82f818b1f9600b40219481207608d484040818166053c334851120be004cadc8619028e07fc92a9355251e1e7c70a8c5d0ece087a031c18d005a018c036407f808640ea031c18d29c601440c6807109ba143c82f8063055a1122031c071050e00e2009cf6b08162904009818d00e22884027844927f618f4ad9962d00c652c47cb8a2d2bfe27fa031c7f501b1004e52080131de1010e02e8ef10226010c26e94768087417c02e8ef1022600bc825818d24fe1d7c544908121061b8c03f916b12ca232c6f38e8b014a010c058405da09653a400c8056804f009c7e540598c62030a022c123008a420402c908920be041c02e822900e1017682f908109ce0a1c156813680b3417c3b5800d027e0a1c1568108808b011400684f700b901168e5905f21122f6c7b58045050e073c18c8a2d133d01167b5905f17b6412ca98906b14060164435863310ee3f2c02289e1053640ea02ccf6b20be280c43988cb01460162009c0131ed6417c07684e7150252e484040139ed6417c50188731196004c02cd1d92111004e7b5905f1502014431e82b1144201bc0b88013026601648404027a0760dbc1338393020a0a1c01382b11ed60094a9e908928fe01161b7905f140621ac43b889b13c2306c83595312101009e15690850c820e4c13382b12076009c84484192336417a013c6410726099c1588027010240ec1b7947f0a12417c21e906b04de2e4a013c61901020a7c7e582a920960ab4143802f09ba51fc82f84e721021bbc9d594db20ae417c01390850c0240ec6ab804502e2112402894b90a4601b431a94eb2b3a12142a4404586de0414313839d115a22c44578877113621244a2806304da0d5c0948655008a032c34f819d076e070404d888d0641020681d829f1f960ab484282a92096048c040809928fe508204cc2a920960ab4842829f1f9640ec040861921060dbc7018c9f013222745c740999f96412c81d836f020a516c39085cd0dc21bbc5ce8359210251fc45082f120be21242c1952e8103048c8448c330e4d0066156908505520a7c0178019014202046b384628103420c30c86f1013232e43929255026a) (ReplayFast.packedGroup 6 0x59ca25854e800b12ac13a8003033e017c03280f701fe001401c82212772295c0d78091057e16b419d800902fa146c0294039816600e40378a1e8073331c00284ab04ea000c0cf805f00ca03ec07b80ff05be0154004962d146a14ac2f685f30c7a02ac4ab80390a1601a404682b71aa60f9c1674069874a22741758a210b8e217417f96608073146c40e83a5113a28849cf95a705fe2942002c003033e017c03280f701fe0b7c02a80b30b821ca404889f7000a149c16c854f074a44dc1758a1f0ae63f3c29784da800b13cc07640038006062c02a810f01c609d417a872309ba51fc0cf805f00ca0a1c97b93070fc2013416a9419000a01042b9929916a9001602a8003021e09d4a3f80e3009a506417a92f701c1000e02a82df00060114510400380ba067c15492f701ee067c03293ad065e017c13a82f524e21bbc07186ed192e186470182d505521abca2d85cd0e46137419f947f050e03ec16f8055016603942a7851d25c605b498387f7014e034403b8003000a00e403480f301de4064812903110f2404a079cfe71fda39ba077c05501ca1bec18a8cb121a501a689696010df63fea002c6191c060b540cf82a905ea09d4357945b0b9a038c39184dd28fe03ec16f8005222e44a421e9150800b015405980e5000a3b040348ea2800b3fb48108fe523864452001c6191c060b540cf82a905ea09d4357945b0b9a038c39184dd28fe1bfc07d8003000a424a001c0fb01c609d4a3f80e5033e017c17a833f0c32380c16a92710dde01943768c9702da029c357872309ba0b7c059803907e641945788002800b413c77a8e8f20c63f340029008814f029c21a804108ca4a644f681f52125038e13a82f524c9000e0018431105e181c47f824481c312ac0cf805f00ca01540708459035e582466340e1895611b416f9299008241b2043cadb1586269c5968ad880633844198400d801a0114043847d001b021c92d8031001a12d2018c00d006103769c3822c81a7026497b40ab84ee4faa04fc9d51392275c4d0872f0da9001e3ce800680b3184c02c409b900a27f44ef4053813e014c02d89e480a7027c029809b26ee28aa04dc0ab16de026c60a809f049e014c3b09441182d02ae04f824f102e026c60a8053266651049b28be1182e2a44515409f813630540208c13093202ac60980d3145608e404d8c1500a6010404f944b0d3e1e1c60b40d381363054609849900820154055409b80a651a405989e5145608dc02980290082026c609895b281e53041c98be118024ecc248936f2515026e40a8053016600a42e2898e80a7015c5388053182a01c402a849d13c9014e038805300824aec069805501924b6404d92f718324d9c07784a7027e3a42029c04100262b8460a92bb01ba015425880d3048e4b6404d840918320e849b3832300a64faa069cae1102a305495d80d3102e037402a809b1016306206ecc13182e010451580e3047227bc08489e481a7205440b8c150932304a04dc0570082004c3ce92bb096a4bdc3918c430135033602a80e08177064c4fb842a816b040405a40b98eaa004a05ac2df24ee01040668012815308cc3ca922b01e9023e0648a2a80f72454562406f8fca012a018d277006d009e9288154802f178409d4001805e009c0c580170552506497b8c9f00020174a2c84011d361dcc201806d23ce086410d87e30fc201440ab854f1e924bbc90883d101522eec05a8745132e03742968b9c8003009c00b82a9193e4bdca0c91cb03160b54085830505fe0f84037808f00024cb493b807b0d8600c203dcbd917562a2c4eb939317b9000608580272396062c00b82a9060a0bfc037808f07c2327c97b9419072a00bc00086c300f602e480e400185524bdc0c5802f20aa3f4c054824b002a004c07b8bff18ae0002054cfd320aa4bdc8f3842301a60d8c000c00106de2e7407c8a7b154e2e3203dc6790d8602ec03691e70846014406988291fc23a9c86a807b0151034e0b4859681771b0c97b80e506a6224425d8fe10173153c73d8828811f0e5484c8ffd1d8a40d418a8dff00f619e444180a9112644bc1a5805101ca4972037c18b004e0bfc00b805505524bdc8e5810b011649dc0474017a396062c017807124e601bc00b8051160e516417f8ae3051e2f1a047d14300263fd4051902e80d31b0c41440058cf2181c00f927b17be2204a9288c3119a231c0e3894310722534a4c94e10d2e0c7c18e91a1000a0dd43148f9517dd00ee361815a804f48f4ad8802f25ee009ca2c805d13ea10042019611251a01b42a7821b0fc601447a492ef12663aac01d90990072425201dc07503621b12013c041011e56c497b818b005e00ec125806d23ce277406093eb004e0b5c5c480aa804f481c0ea80268077062c7e9923d2132189c0858069011e01c4ad892f7005e510420485510a9e1f9426e851d1cf6044401d9207022a41fc0b385270cee2ad484780010dd217aca41403bab62062c97b808f00e251042a7851d0aa2137420487e51fa6415408580bb00be044c16b80d30026459c6ea80f30e5202e42e08001211e0dbc01d4113ab62062c97b854f1cf648f484c8b290d82309a05dd5b1031639ec20487e500e2510497b802f00da108c4ee80c100a22d8416b81c4811f56c497b818b247a042c02a81830326359c99487f70fc6202c9a981131ada)))) (q (q (ReplayFast.packedGroup 6 0x2df4017963d018e023c14b80f1107a214404093b316f101ee01485e1039a00e40ea40798d464d649bc832080d3210407840278916009c26340579652127400d40178c9a1ffc00b895f12ea1d5a00bc84310aa03c410781768023005c03a801100ed005e02b8b1324aa2c9c534806907ae005c00883e5075a2ca458d8079100606742bb8067082101be01a8e4480d3026402b809b002f005c3db876f13e9005e00b87170e2236dc3b7806f25ee01a2037c0571626289200bc7110e2e4afc06e8016800f1374003402d805a01ba039c00102f101964c5806480672f640198b7303422f4a028c01f093a2ee2024d25b042500fe92a8034807700ec02483ed02960eb403f807280772f6c028800f0092077401d86d907260324824803f009501460248077019200ee065803a809301240288cf30075005600a80b880ef00540584073802a01f2037c01527cd01b600a89a280d300540604067802a02fa032c01502b9018e00a964c80c300541a8405d802a26e202dc0150845014600a923a8093005459c403b802a2efa01cc01523cd00d600a80bc806700544ea4031802a26ba017c0151389008e00a89e2803f00544e6401d802a12ba00dc015136d006600d8052802f20344154005802a530a000c02f002a0004036805100e60ab4002919b01a900160008015248e016c75c4001832e00cc9b2880b0fc24ddc0c994411c6601848e5818d005e00d4000861912b2499451d8723067e007464b8537296e01041f9834700f641b2000c03328d200040198e33032e062c9b287e326a6472c0c68171002e484400282ff07c20d8c08180192336057c19c88231fb2433482380a3202d0066019818b032e38cc00b800505fe4d943f1935307c20d942fa921128d24ddc0c99441239606348cd8bbb0e9e065c01880151452029429b94b701160352002c197031600cc9b287e326a64844a349377002a49dc0c99441177600bc71980352396063401e879b00ba0ed40188cdb09a24c240028018802f00e48cd803328d24ddc00a9277032651045dd81971c6600d48e5818d02e200bc0c580170e9e007c7918e491dbe3cdc78984b308ea11c40118465153a3c5c78d81030075007e3a7801f121642c425981ef0671007e633873f1fce429c88d84b308ea11c400f810508ca440c883803b809210ba00bc033032651045dd81971c6600d49b2880b26ee51a48e5818d02e200548cd815f00ca005c86690cb00761b0ca0c83e11516018c4eb40178306065c0b884f10672040c08280bb002d019681b89fb208d00e60cb803326ee51a400a803924ee022c0094039832601942e08103006651a40cb818300ce38cc9b2880b002a338c24183f500020bfc0c587e326a60f040178061035e1f9419a80350fee4ddca2091cb031a05c43a28bbb24ee01a43a780391d323f5485c8eff216a404c00f84e9110a37fa01cc01500de2a2c01c89d680df005403789d91392272c4d080af13860dc40de406fa89a08ec596892b125229dc5bb8b6911ba216448a8a650672111a034c03328d24ddc00a818b031a065c8e593650fc64d4c67181930306019c405848324ee51045dd87e5066a1d1403285c102e2466c04f80690c9a208a034c0391515005e6b9909f21423a5c8088017213901960199365030600540cb81930fca51a49bb802f00c2022c05080410181018e5ec8039975602a45ee4033832e00bc0c58015109a09742f092f700662b6ca2c82ff1ace2b8c4da80868067472c07e4017a4f6230c011860105d2222c0d686430071000e00194dc8023004464f801700ca0034abc80110c8a0fbc9d2898b04324e8c1778241061a2ea435486a70d4a1a3430c80630bf219bc3778d0306fd00460348017001a201c51295790bc2019492a82ef0d4e1a9438e814700de00f430c882b04ca1bbc00881d505ca23cc3e08033029901be7a7838507ca0822034c017001a28942f080650166495417786a70d4a1c740a395c1017e391200bc01705de1aa49d1920110f61b62032c0eb00ca2f6c64f40658db20a0403294c110f5019603287cb0f9200341774065816649541f780bc80731aec0324035860a0054264830524da0a7c93485ef01be00d400a80391e7a00c466d4039860a00e406c80128073122c1828069002a037c97b930322ca1f9401c406989160c14936829f24d217c406f8035002a02dc5a683f525ee45946ea87ef0fca1fac5cd84fc80cb1a24042405f9ee211047b2405d85a2099202dc0b300e600a497b88c080ab4bdc02586a9009b00a44b9404b82aa12ac01b404580a20054a7b40399baa567a015c54327990056026805d00961f9402292f70496000c01c819f07da005418280ad02aa3b6c06b87290b8200aa01cc003006d006e5f48a2a801304343f6400385ea000a002c00905ad000e13a804d000a03ec001818b0615000e022801b01ee00141978041009a0b5400180fb05be015405980e51442466c01c882919624bdca0c869f14562edc0a98787177500e68288e8120aa3ffc82385ff1886008c26e82a529c1006e07d804d000a067c00d830b0552096c1f080fb000a067c03280970b2e067c07f80f707221ca40498e7b00aa02cc21c85f50bee1be416982c70a9e12942eb91d708b5006e07d8005061900263a7848e800b016c0cf805f00ca03dc07f8055000a0254abb801b1b0e) (q (ReplayFast.packedGroup 5 0x2600482d50091003603a8024801328ac92a8009001a14fc2998bbb002200b401f801300ea495416a80351d1e3914742801f00762ecc327800100610046404801324aa01d416a803d0a1a1f6401a80470f863d3c0328886801b00fc0299255028e2fa492a807505aa01ba004c00900221542004d25505aa00440108715237e003407484f7006a2eec26e803f002601d400782d51d1e39144f68e911d0a3a3493a85fd020e230c21683e3113623fc741806b1cfe002437483590a0254e41da836d07323a242a9857d1d024a4400d80330766518414e8330804300fc0098075004e3a3c6c492b524aa008201fc2d524aa019a009c003007e01d4009403f8b42496c0298a2b24aa29fc093803f05aa00d403a87c12bb2019c073403fa4aa0b5401a926b028e25a2019cf4f05aa0f94948402785aa00fa009c0270025006e00d8032809b006c02b401580360052025c01b00d9012600d8162808b006c09f401d8036007201dc01b177100c653f88bf21bd00be00d80508057006c2a08076804b006c03b402380362a92001c01b0005003e00d802f001e0114838919d087a419a007c01b016a00ac03882871df2425c0008f73004a003ca8e88cc801f008c0008f7308a600ac02d8071050e3be4030806328fe44940079071009e426c8498e931fa231cc27780db038e21ac846920310ee579482089e10be25592015c01b000200ac0cb80b50d3100ae015906700023dcc3078ef92a2e21cc46580228057529c0cb905328fe05040158bba805f02d484b4029803602d2011c01b20ce3be48ec909b001a425c2d984dd0106139c220843d211a004c83894b90ba255cc0a4819312ad006e5388055003600ec01480488037006c014957880370134354804b00520734352801b0046466c2f080391421008e020801b0052073434d81312982122c14386b912c6245c0118069005e2df4063805d01e220ec477846b006211a202ec2b5145500be0628321111e21040788174804704c401494c1039a245c4b1801b09160a1c35c802f00460174034c2b300020c2a02ec0cf00f24e0c018c41d185601ea00dc029039a04c4a60848b144a00c402e8963122e01a4011801b019e0ba417d8079083a01ee00083d280d304c401494c1144a07344b1869b0916031458e82e9013a0c8453f888f00d2023a02ed19b00f63d3c00d919b0bc201ec7a78a1b026200a48cd92f7073e5304018807b1e9e01741c98a25091603c441e885102ee4f342998b308063289401481312982122c03e919b00f64bdc7a785e1161e00c450c80c701e220f442883ad073e2c5c7828b0a80fb289401481cd026253042458917161a) (ReplayFast.packedGroup 3 0x28dc26e81470e9200640034005a4b6002416180d3000a007400583ef00064fac025400b80120fbc1d5815100060e5455940099012484a002c809005200142a0853b04924f3403980d4800b49540168001000a4f7c892808925ee01c4143803900020014014879d021e000c01b802327d60104007805f009a0954338813c8007002403a802b002600340c6800100ea0b540298f4f12d2006c5f5801109de133c001800b00b20d8400a400b832e002a00dc0130e460004006818d12d2014c00d87c1099e13b4a478976801b0b54066800c80370034000838505aa0332004c0750012003a009c545001900464b484f112ed))) (q (ReplayFast.packedGroup 2 0xc00284dd0e46003452e80450b16002a000c00901a62eec01d864d2b2a001426e8723001a0a1c02285d100022c1c038818d195a09cc06140118076010400480d3001a122c5dd801f001f5a0400b400380120104069800509ba1c8c00194350086012484d400d805e00da005c5d122a500260208024800f) (q (ReplayFast.packedGroup 1 0x342458bbb0082003c5154001800600240698005177600440009377000d00060048011102e00140009329146d0006000800901a62eec01d864d2b2a) (ReplayFast.packedGroup 0 0xec00080530012150400f800901a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36577 : (runProg 6 (evenMask 217) (s36577,get4 s36577 0) p36577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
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
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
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
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h88 h90 h96 h100 h102 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u36 := (R (R (R (R (R Z5542 u26 26) u38 38) u90 90) u100 100) u102 102)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s36577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3270 63),(R Z7400 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z727 15),Z4901,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z5789 u38 38) u102 102),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u49 Z2544 49),Z6619,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3517,(R Z7546 u88 88),(R u1 Z212 1)⟩,⟨(R Z966 u81 81),(R (R Z5107 u26 26) u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2024,Z6051,Z2024,Z2024⟩,⟨(R u113 Z2743 113),(R Z6947 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3699,(R Z7732 u118 118),(R Z403 u88 88)⟩,⟨Z1108,Z5308,Z1108,Z1108⟩,⟨Z2170,Z6219,Z2170,Z2170⟩,⟨Z2966,Z7106,Z2966,Z2966⟩⟩,⟨⟨(R u68 Z599 68),Z3879,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1375,(R (R Z5477 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2355,Z6428,Z2355,Z2355⟩,⟨(R u63 Z3128 63),Z7231,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,Z7449,(R u1 Z41 1)⟩,⟨(R u79 Z747 79),(R (R Z4952 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1771 36),(R (R Z5805 u38 38) u102 102),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2595 49),Z6663,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3560,(R Z7576 u118 118),(R Z269 u38 38)⟩,⟨Z1000,(R (R Z5164 u38 38) u102 102),Z1000,Z1000⟩,⟨(R Z2054 u38 38),Z6091,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2824 63),Z6975,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z455,Z3747,Z7779,Z455⟩,⟨Z1153,(R (R Z5333 u26 26) u90 90),Z1153,Z1153⟩,⟨(R Z2214 u44 44),Z6268,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3013 u90 90),Z7154,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4754 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 Z1426 96),(R (R Z5524 u26 26) u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2386,(R Z6487 u118 118),Z2386,Z2386⟩,⟨Z3185,Z7256,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3397,(R (R Z7499 u88 88) u118 118),(R u1 Z100 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4996,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u36 Z1830 36),Z5830,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2647,(R Z6712 u118 118),Z2647,Z2647⟩⟩,⟨⟨(R Z299 u102 102),Z3620,(R Z7641 u118 118),(R Z299 u102 102)⟩,⟨Z1057,Z5207,Z1057,Z1057⟩,⟨(R Z2107 u33 33),Z6135,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2871,Z7031,Z2871,Z2871⟩⟩,⟨⟨Z503,Z3793,(R Z7830 u118 118),Z503⟩,⟨Z1192,(R (R Z5385 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u108 Z2281 108),Z6336,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3061 127),Z7177,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z683,Z4798,Z683,Z683⟩,⟨Z1479,(R (R Z5561 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6543,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3222,(R Z7292 u118 118),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3462,(R Z7525 u88 88),(R u68 Z175 68)⟩,⟨(R Z913 u81 81),Z5066,(R Z913 u81 81),(R Z913 u81 81)⟩,⟨(R (R Z1922 u97 97) u102 102),Z5869,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2688,Z6910,Z2688,Z2688⟩⟩,⟨⟨(R u79 Z346 79),Z3658,(R Z7683 u118 118),(R u79 Z346 79)⟩,⟨Z1082,(R (R Z5278 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2142,Z6171,Z2142,Z2142⟩,⟨Z2912,Z7067,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z544 79),Z3842,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1277,Z5415,Z1277,Z1277⟩,⟨Z2328,(R Z6387 u88 88),Z2328,Z2328⟩,⟨Z3106,(R Z7203 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z707,Z4848,Z707,Z707⟩,⟨(R u96 Z1528 96),(R (R Z5618 u38 38) u102 102),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u49 Z2510 49),Z6579,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),Z7342,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3293 127),(R Z7407 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z731 15),(R (R Z4912 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z5793 u38 38) u102 102),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2548 49),Z6628,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3536,(R Z7551 u88 88),(R u65 Z226 65)⟩,⟨Z971,(R (R Z5111 u26 26) u90 90),Z971,Z971⟩,⟨Z2029,Z6063,Z2029,Z2029⟩,⟨Z2755,(R Z6951 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z423 1),Z3706,Z7751,(R u1 Z423 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5313 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 Z2174 108),(R Z6227 u118 118),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2988 u26 26),Z7117,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u108 Z604 108),Z3883,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1388 u95 95),Z5503,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2364,(R Z6444 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3151 127),Z7237,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,Z7465,(R u1 Z45 1)⟩,⟨(R u79 Z753 79),(R (R Z4967 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1791 u33 33),(R (R Z5809 u38 38) u102 102),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2609 49),Z6671,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3578,Z7596,(R Z273 u38 38)⟩,⟨(R u68 Z1010 68),Z5178,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2076,Z6100,Z2076,Z2076⟩,⟨(R u127 Z2840 127),(R Z6990 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3759,(R Z7792 u118 118),(R Z480 u26 26)⟩,⟨Z1168,(R (R Z5337 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u108 Z2223 108),Z6280,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3017 u90 90),Z7159,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4775 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1430,(R (R Z5528 u26 26) u90 90),Z1430,Z1430⟩,⟨(R Z2396 u102 102),Z6496,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3195,Z7269,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3418,(R Z7503 u88 88),(R u1 Z104 1)⟩,⟨(R u79 Z791 79),(R (R Z5025 u38 38) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1871,Z5838,Z1871,Z1871⟩,⟨Z2658,Z6898,Z2658,Z2658⟩⟩,⟨⟨(R u15 Z315 15),Z3637,Z7646,(R u15 Z315 15)⟩,⟨Z1064,Z5218,Z1064,Z1064⟩,⟨Z2112,Z6143,Z2112,Z2112⟩,⟨Z2878,Z7037,Z2878,Z2878⟩⟩,⟨⟨(R Z509 u90 90),Z3800,Z7839,(R Z509 u90 90)⟩,⟨Z1201,(R (R Z5389 u38 38) u102 102),Z1201,Z1201⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z6352 u88 88),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3071,Z7185,Z3071,Z3071⟩⟩,⟨⟨Z690,(R (R Z4813 u26 26) u90 90),Z690,Z690⟩,⟨Z1483,(R (R Z5568 u26 26) u90 90),Z1483,Z1483⟩,⟨(R Z2476 u44 44),Z6555,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R Z3227 u118 118),(R Z7310 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3467,(R Z7530 u88 88),(R u68 Z184 68)⟩,⟨Z922,(R (R Z5074 u26 26) u90 90),Z922,Z922⟩,⟨Z2001,Z5942,Z2001,Z2001⟩,⟨(R Z2696 u100 100),Z6916,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z357,Z3666,(R Z7687 u118 118),Z357⟩,⟨Z1086,Z5285,Z1086,Z1086⟩,⟨Z2146,(R Z6180 u88 88),Z2146,Z2146⟩,⟨(R u49 Z2932 49),(R Z7084 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3854,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5419 u26 26) u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2339,(R (R Z6395 u88 88) u118 118),Z2339,Z2339⟩,⟨Z3110,(R Z7207 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z711,(R (R Z4871 u38 38) u102 102),Z711,Z711⟩,⟨Z1535,Z5628,Z1535,Z1535⟩,⟨(R u49 Z2518 49),Z6591,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),Z7361,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u96 Z3297 96) 127),Z7411,(R u65 Z20 65)⟩,⟨(R u15 Z737 15),(R (R Z4928 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1758,(R (R Z5797 u38 38) u102 102),Z1758,Z1758⟩,⟨(R u113 Z2569 113),Z6640,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3545,(R Z7561 u88 88),(R u65 Z237 65)⟩,⟨Z977,Z5124,Z977,Z977⟩,⟨(R u36 Z2037 36),Z6071,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2775,(R Z6956 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z437 65),Z3722,Z7756,(R u65 Z437 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5320,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u108 Z2178 108),Z6248,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2992,Z7133,Z2992,Z2992⟩⟩,⟨⟨(R u68 Z608 68),Z4733,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1393 u95 95),(R (R Z5513 u26 26) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2371,Z6455,Z2371,Z2371⟩,⟨(R u127 Z3162 127),Z7245,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3373,Z7476,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u15 Z759 15),(R (R Z4973 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z5813 u38 38) u102 102),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2623 113),(R Z6695 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z284,Z3586,Z7615,Z284⟩,⟨(R Z1018 u88 88),Z5195,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2080 u102 102),Z6108,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2849 127),Z7000,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3763,Z7799,(R Z484 u26 26)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5346,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2241,Z6292,Z2241,Z2241⟩,⟨(R u63 Z3036 63),Z7167,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4785 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1440,(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),Z1440,Z1440⟩,⟨(R Z2400 u102 102),Z6519,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3201,(R Z7276 u118 118),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3434,(R Z7509 u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨Z864,Z5032,Z864,Z864⟩,⟨(R (R Z1894 u33 33) u38 38),Z5847,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u36 Z2666 36),Z6902,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z328 79),Z3644,Z7653,(R u79 Z328 79)⟩,⟨(R Z1074 u81 81),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2125,Z6155,Z2125,Z2125⟩,⟨Z2891,Z7047,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z513 15),Z3817,(R Z7849 u118 118),(R u15 Z513 15)⟩,⟨(R Z1207 u32 32),Z5400,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6367 u88 88),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3089,Z7190,Z3089,Z3089⟩⟩,⟨⟨Z694,(R (R Z4819 u26 26) u90 90),Z694,Z694⟩,⟨(R Z1496 u95 95),(R (R Z5573 u26 26) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u108 Z2491 108),(R Z6563 u118 118),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3233 63),(R (R Z7318 u88 88) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3493,(R (R Z7537 u88 88) u118 118),(R (R u68 Z191 68) u100 100)⟩,⟨(R Z941 u17 17),Z5084,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2007,Z6035,Z2007,Z2007⟩,⟨Z2700,(R Z6930 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R Z378 u4 4),Z3683,(R Z7695 u118 118),(R Z378 u4 4)⟩,⟨Z1090,Z5293,Z1090,Z1090⟩,⟨Z2156,Z6199,Z2156,Z2156⟩,⟨(R u113 Z2947 113),(R Z7088 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z565,Z3861,Z565,Z565⟩,⟨Z1344,(R (R Z5425 u26 26) u90 90),Z1344,Z1344⟩,⟨Z2344,(R Z6400 u88 88),Z2344,Z2344⟩,⟨(R u108 Z3114 108),(R Z7212 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z716,(R (R Z4875 u38 38) u102 102),Z716,Z716⟩,⟨(R u96 Z1542 96),(R (R Z5673 u38 38) u102 102),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2527 113),Z6599,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),Z7380,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3317,Z7431,(R u65 Z28 65)⟩,⟨(R u79 Z742 79),Z4937,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z5801 u38 38) u102 102),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2576 113),(R Z6648 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z247,Z3551,(R Z7565 u88 88),Z247⟩,⟨Z985,(R (R Z5160 u38 38) u102 102),Z985,Z985⟩,⟨(R u36 Z2047 36),Z6079,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2779 u38 38),Z6968,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3742,Z7765,(R u65 Z447 65)⟩,⟨Z1135,(R (R Z5327 u26 26) u90 90),Z1135,Z1135⟩,⟨Z2182,Z6260,Z2182,Z2182⟩,⟨Z3003,Z7144,Z3003,Z3003⟩⟩,⟨⟨Z618,Z4738,Z618,Z618⟩,⟨Z1404,(R (R Z5517 u26 26) u90 90),Z1404,Z1404⟩,⟨Z2378,Z6467,Z2378,Z2378⟩,⟨(R u127 Z3166 127),Z7251,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3380,(R Z7491 u88 88),(R u65 Z69 65)⟩,⟨(R u15 Z765 15),Z4979,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1817 u97 97),Z5818,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2634 113),(R Z6704 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3595,(R Z7630 u118 118),(R Z295 u102 102)⟩,⟨(R Z1048 u17 17),Z5202,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2095,Z6120,Z2095,Z2095⟩,⟨Z2859,Z7019,Z2859,Z2859⟩⟩,⟨⟨Z492,Z3769,(R Z7821 u118 118),Z492⟩,⟨Z1185,Z5361,Z1185,Z1185⟩,⟨(R u108 Z2274 108),Z6315,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3050 127),Z7171,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z671,Z4791,Z671,Z671⟩,⟨Z1468,(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6535,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3213,(R Z7288 u118 118),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,(R Z7518 u88 88),(R u65 Z129 65)⟩,⟨(R (R Z889 u17 17) u26 26),Z5057,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨Z1912,Z5853,Z1912,Z1912⟩,⟨Z2680,Z6906,Z2680,Z2680⟩⟩,⟨⟨(R u79 Z340 79),Z3651,Z7670,(R u79 Z340 79)⟩,⟨Z1078,(R (R Z5231 u26 26) u90 90),Z1078,Z1078⟩,⟨(R Z2134 u97 97),(R Z6163 u118 118),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7054 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z525 15),Z3829,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5411,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2302,(R Z6375 u88 88),Z2302,Z2302⟩,⟨Z3099,Z7199,Z3099,Z3099⟩⟩,⟨⟨Z703,(R (R Z4825 u26 26) u90 90),Z703,Z703⟩,⟨Z1509,(R (R Z5581 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u108 Z2497 108),Z6571,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3241 63),Z7333,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3500,(R Z7542 u88 88),(R u1 Z195 1)⟩,⟨Z951,(R (R Z5093 u38 38) u102 102),Z951,Z951⟩,⟨Z2015,Z6043,Z2015,Z2015⟩,⟨(R u49 Z2707 49),Z6939,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u68 Z390 68),Z3690,Z7715,(R u68 Z390 68)⟩,⟨Z1094,Z5297,Z1094,Z1094⟩,⟨(R u108 Z2166 108),Z6207,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2956 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3868,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1366,(R (R Z5434 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2349,Z6415,Z2349,Z2349⟩,⟨Z3119,Z7226,Z3119,Z3119⟩⟩,⟨⟨Z720,Z4897,Z720,Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5677 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6607,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 Z3265 63),Z7392,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3272 63),(R Z7401 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z728 15),Z4902,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R (R Z5790 u38 38) u102 102),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2545 49),Z6620,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3519,(R Z7548 u88 88),(R u1 Z213 1)⟩,⟨(R Z967 u81 81),(R (R Z5108 u26 26) u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2025,Z6052,Z2025,Z2025⟩,⟨(R u113 Z2744 113),(R Z6948 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z406,Z3701,Z7738,Z406⟩,⟨Z1110,Z5309,Z1110,Z1110⟩,⟨Z2171,Z6220,Z2171,Z2171⟩,⟨Z2976,Z7108,Z2976,Z2976⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3880,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1376,(R (R Z5478 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2358,Z6436,Z2358,Z2358⟩,⟨(R u63 Z3137 63),Z7234,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,(R Z7451 u118 118),(R u1 Z42 1)⟩,⟨(R u79 Z748 79),Z4953,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1772 36),(R (R Z5806 u38 38) u102 102),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2596 49),Z6664,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3561,Z7577,(R Z270 u38 38)⟩,⟨(R u68 Z1004 68),Z5167,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2064,Z6092,Z2064,Z2064⟩,⟨(R u63 Z2826 63),Z6978,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z459,Z3749,(R Z7780 u118 118),Z459⟩,⟨Z1154,(R (R Z5334 u26 26) u90 90),Z1154,Z1154⟩,⟨(R u108 Z2217 108),Z6271,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3014 u90 90),Z7155,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z643,Z4768,Z643,Z643⟩,⟨(R u96 Z1427 96),(R (R Z5525 u26 26) u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2387,(R Z6488 u118 118),Z2387,Z2387⟩,⟨Z3189,Z7258,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3399,(R Z7500 u88 88),(R u1 Z101 1)⟩,⟨(R u79 Z788 79),(R (R Z5021 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u36 (R Z1840 u4 4) 36) u44 44),Z5831,(R (R u36 (R Z1840 u4 4) 36) u44 44),(R (R u36 (R Z1840 u4 4) 36) u44 44)⟩,⟨Z2652,Z6884,Z2652,Z2652⟩⟩,⟨⟨Z300,Z3632,Z7642,Z300⟩,⟨Z1058,(R (R Z5208 u26 26) u90 90),Z1058,Z1058⟩,⟨(R Z2108 u33 33),Z6136,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2872,(R Z7034 u118 118),Z2872,Z2872⟩⟩,⟨⟨(R Z506 u90 90),Z3794,Z7831,(R Z506 u90 90)⟩,⟨Z1194,(R (R Z5386 u38 38) u102 102),Z1194,Z1194⟩,⟨(R u108 Z2284 108),Z6340,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3062 127),Z7178,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z685,(R (R Z4799 u26 26) u90 90),Z685,Z685⟩,⟨Z1480,(R (R Z5562 u26 26) u90 90),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6544,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3224 u118 118),(R Z7305 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3463,(R Z7527 u88 88),(R u68 Z178 68)⟩,⟨(R (R Z914 u81 81) u90 90),Z5068,(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨(R Z1923 u97 97),Z5870,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2691,Z6913,Z2691,Z2691⟩⟩,⟨⟨Z349,Z3661,Z7684,Z349⟩,⟨Z1083,(R (R Z5281 u38 38) u102 102),Z1083,Z1083⟩,⟨Z2143,Z6172,Z2143,Z2143⟩,⟨(R u49 Z2920 49),(R Z7068 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3847,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5416,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2329,(R Z6388 u88 88),Z2329,Z2329⟩,⟨(R u108 Z3107 108),(R Z7204 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z708,(R (R Z4868 u38 38) u102 102),Z708,Z708⟩,⟨(R u96 Z1529 96),(R (R Z5619 u38 38) u102 102),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2511 49),Z6580,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),Z7356,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R u96 Z3294 96) 127),(R Z7408 u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z732 15),Z4921,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,(R (R Z5794 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2549 49),Z6631,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3538,(R Z7553 u88 88),(R u65 Z227 65)⟩,⟨Z972,(R (R Z5112 u26 26) u90 90),Z972,Z972⟩,⟨Z2030,Z6064,Z2030,Z2030⟩,⟨Z2768,(R Z6952 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z424 1),Z3716,(R Z7752 u118 118),(R u1 Z424 1)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5314,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 Z2175 108),(R Z6228 u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2989 u26 26),(R Z7126 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u68 Z605 68),Z3884,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1389 u95 95),Z5504,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2367,Z6445,Z2367,Z2367⟩,⟨(R u127 Z3152 127),Z7239,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3327,Z7471,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u79 Z755 79),(R (R (R (R Z4970 u26 26) u38 38) u90 90) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,(R (R Z5810 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u49 Z2610 49),Z6672,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z275,Z3579,Z7604,Z275⟩,⟨Z1011,Z5187,Z1011,Z1011⟩,⟨(R (R Z2077 u100 100) u102 102),Z6103,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2841 127),Z6992,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z481,Z3760,Z7793,Z481⟩,⟨Z1171,(R (R Z5339 u26 26) u90 90),Z1171,Z1171⟩,⟨(R u108 Z2224 108),Z6283,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3019 63),Z7160,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4780,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1437 96),(R (R Z5529 u26 26) u90 90),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2397,Z6499,Z2397,Z2397⟩,⟨Z3196,(R Z7270 u118 118),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3420,(R Z7505 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z5026 u38 38) u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1885,Z5843,Z1885,Z1885⟩,⟨(R u36 Z2661 36),(R Z6899 u118 118),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u15 Z317 15),Z3639,Z7649,(R u15 Z317 15)⟩,⟨(R Z1070 u81 81),Z5219,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2113,Z6144,Z2113,Z2113⟩,⟨Z2880,(R Z7039 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R Z510 u90 90),Z3810,(R Z7840 u118 118),(R Z510 u90 90)⟩,⟨(R Z1203 u32 32),Z5393,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2291 108),(R Z6360 u88 88),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3080,(R Z7186 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z691,(R (R Z4814 u26 26) u90 90),Z691,Z691⟩,⟨Z1490,(R (R Z5569 u26 26) u90 90),Z1490,Z1490⟩,⟨(R Z2477 u44 44),Z6556,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3228 u118 118),(R Z7313 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3488,(R Z7532 u88 88),(R u68 Z188 68)⟩,⟨Z935,Z5075,Z935,Z935⟩,⟨Z2002,(R Z5946 u118 118),Z2002,Z2002⟩,⟨(R Z2697 u100 100),(R Z6918 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z368,Z3668,Z7688,Z368⟩,⟨Z1087,Z5288,Z1087,Z1087⟩,⟨Z2153,Z6184,Z2153,Z2153⟩,⟨(R u113 Z2940 113),(R Z7085 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3858,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1287 u81 81),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2340,(R (R Z6396 u88 88) u118 118),Z2340,Z2340⟩,⟨(R u108 Z3111 108),(R Z7208 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z712,(R (R Z4872 u38 38) u102 102),Z712,Z712⟩,⟨Z1536,Z5639,Z1536,Z1536⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6592,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3254 127),Z7367,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3298 127),Z7420,(R u65 Z21 65)⟩,⟨(R u15 Z738 15),Z4929,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R Z5798 u38 38) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2570 113),Z6643,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3546,(R (R Z7562 u88 88) u118 118),(R u65 Z238 65)⟩,⟨Z979,(R (R Z5157 u38 38) u102 102),Z979,Z979⟩,⟨Z2038,Z6072,Z2038,Z2038⟩,⟨(R Z2776 u38 38),(R (R Z6957 u88 88) u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3724,Z7758,(R u65 Z440 65)⟩,⟨Z1129,Z5323,Z1129,Z1129⟩,⟨Z2179,Z6255,Z2179,Z2179⟩,⟨Z2994,Z7134,Z2994,Z2994⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4734,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1394,(R (R Z5514 u26 26) u90 90),Z1394,Z1394⟩,⟨(R Z2374 u38 38),Z6456,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3163 127),(R Z7246 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R Z7486 u118 118),(R u65 Z66 65)⟩,⟨(R u15 Z760 15),(R (R Z4975 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z5814 u38 38) u102 102),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2624 113),(R Z6696 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z285,Z3589,Z7617,Z285⟩,⟨Z1023,(R (R Z5199 u38 38) u102 102),Z1023,Z1023⟩,⟨(R Z2081 u100 100),Z6112,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2850 127),Z7006,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3764,(R Z7815 u118 118),(R Z485 u26 26)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5350,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2269 108),(R Z6296 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3037 63),(R Z7168 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4786,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1444 u90 90),(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2401,Z6520,Z2401,Z2401⟩,⟨Z3203,Z7280,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,(R (R Z7510 u88 88) u118 118),(R u65 Z126 65)⟩,⟨(R (R Z886 u17 17) u26 26),Z5033,(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨(R (R Z1896 u33 33) u38 38),Z5848,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u36 Z2667 36),(R Z6903 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u79 Z331 79),Z3645,Z7657,(R u79 Z331 79)⟩,⟨(R Z1075 u81 81),(R (R Z5227 u26 26) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2130 u97 97),Z6156,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2902,Z7050,Z2902,Z2902⟩⟩,⟨⟨(R u15 Z517 15),Z3823,Z7850,(R u15 Z517 15)⟩,⟨(R Z1208 u32 32),Z5401,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2295,(R Z6368 u88 88),Z2295,Z2295⟩,⟨(R Z3092 u44 44),Z7191,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z695,(R (R Z4821 u26 26) u90 90),Z695,Z695⟩,⟨(R Z1497 u95 95),(R (R Z5577 u26 26) u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u108 Z2492 108),(R Z6564 u118 118),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3235 63),(R Z7319 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),Z3495,(R Z7538 u88 88),(R (R u68 Z192 68) u100 100)⟩,⟨Z948,Z5085,Z948,Z948⟩,⟨Z2009,Z6036,Z2009,Z2009⟩,⟨(R u49 Z2701 49),(R Z6932 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u68 Z380 68),Z3684,Z7698,(R u68 Z380 68)⟩,⟨Z1091,Z5294,Z1091,Z1091⟩,⟨(R u108 Z2163 108),Z6200,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2952 113),(R Z7089 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3863,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1349,(R (R Z5427 u26 26) u90 90),Z1349,Z1349⟩,⟨Z2345,Z6401,Z2345,Z2345⟩,⟨Z3115,(R (R Z7213 u88 88) u118 118),Z3115,Z3115⟩⟩,⟨⟨Z717,Z4885,Z717,Z717⟩,⟨Z1546,(R (R Z5674 u38 38) u102 102),Z1546,Z1546⟩,⟨(R u113 Z2530 113),Z6600,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R Z7381 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3318,(R Z7432 u118 118),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z743 79),(R (R Z4938 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z5802 u38 38) u102 102),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2577 113),Z6652,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z258,Z3553,(R (R Z7566 u88 88) u118 118),Z258⟩,⟨Z988,(R (R Z5161 u38 38) u102 102),Z988,Z988⟩,⟨(R u36 Z2048 36),Z6080,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2806,(R Z6969 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z449 65),Z3743,(R Z7766 u118 118),(R u65 Z449 65)⟩,⟨Z1136,(R (R Z5328 u26 26) u90 90),Z1136,Z1136⟩,⟨Z2187,Z6263,Z2187,Z2187⟩,⟨Z3005,Z7149,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z619 15),Z4749,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1414,(R (R Z5518 u26 26) u90 90),Z1414,Z1414⟩,⟨Z2380,Z6468,Z2380,Z2380⟩,⟨Z3175,Z7253,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3392,(R Z7494 u88 88),(R u65 Z70 65)⟩,⟨(R u15 Z767 15),Z4983,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1819 36),Z5823,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2635 113),Z6707,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3596,Z7631,(R Z296 u102 102)⟩,⟨Z1051,Z5204,Z1051,Z1051⟩,⟨Z2096,Z6124,Z2096,Z2096⟩,⟨Z2860,(R Z7020 u118 118),Z2860,Z2860⟩⟩,⟨⟨Z496,Z3771,Z7827,Z496⟩,⟨Z1186,(R (R Z5382 u38 38) u102 102),Z1186,Z1186⟩,⟨(R u108 Z2275 108),Z6316,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3051 127),(R Z7172 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z676,Z4795,Z676,Z676⟩,⟨Z1470,(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6536,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3215,Z7289,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3454,(R (R Z7520 u88 88) u118 118),(R u65 Z130 65)⟩,⟨Z903,Z5058,Z903,Z903⟩,⟨(R (R Z1918 u97 97) u102 102),Z5863,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2682,Z6907,Z2682,Z2682⟩⟩,⟨⟨(R u79 Z341 79),Z3652,(R Z7671 u118 118),(R u79 Z341 79)⟩,⟨Z1079,(R (R Z5232 u26 26) u90 90),Z1079,Z1079⟩,⟨(R Z2135 u97 97),(R Z6164 u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7058,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z531 15),Z3830,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5412,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2318,(R Z6376 u88 88),Z2318,Z2318⟩,⟨(R u108 Z3100 108),(R Z7200 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z704,(R (R Z4829 u38 38) u102 102),Z704,Z704⟩,⟨Z1510,(R (R Z5583 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u108 Z2498 108),Z6572,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3242 63),Z7334,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3501,(R Z7543 u88 88),(R u1 Z200 1)⟩,⟨Z960,(R (R Z5102 u26 26) u90 90),Z960,Z960⟩,⟨Z2016,Z6044,Z2016,Z2016⟩,⟨(R u49 Z2719 49),(R Z6944 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u68 Z392 68),Z3692,(R Z7716 u118 118),(R u68 Z392 68)⟩,⟨Z1095,Z5303,Z1095,Z1095⟩,⟨Z2167,Z6208,Z2167,Z2167⟩,⟨(R u113 Z2958 113),(R Z7094 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u68 Z593 68),Z3873,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1369,Z5441,Z1369,Z1369⟩,⟨Z2351,Z6416,Z2351,Z2351⟩,⟨(R u63 Z3125 63),Z7228,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z721,Z4898,Z721,Z721⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5683,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6608,Z2541,Z2541⟩,⟨(R u63 Z3266 63),(R Z7395 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3291 127),(R Z7402 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z729 15),(R (R Z4907 u26 26) u90 90),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5791 u38 38) u102 102),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2546 49),(R Z6623 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3524,(R Z7549 u88 88),(R u65 Z221 65)⟩,⟨(R Z969 u81 81),(R (R Z5109 u26 26) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2027,Z6059,Z2027,Z2027⟩,⟨(R u113 Z2745 113),(R Z6949 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3703,Z7740,(R u1 Z414 1)⟩,⟨Z1119,Z5310,Z1119,Z1119⟩,⟨Z2172,Z6223,Z2172,Z2172⟩,⟨Z2977,Z7112,Z2977,Z2977⟩⟩,⟨⟨(R u108 Z601 108),Z3881,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1381,Z5500,Z1381,Z1381⟩,⟨Z2360,Z6439,Z2360,Z2360⟩,⟨(R u63 Z3139 63),Z7235,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,Z7458,(R u1 Z43 1)⟩,⟨(R u79 Z750 79),Z4954,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1774 36),(R (R Z5807 u38 38) u102 102),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2597 49),(R Z6667 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3572,Z7587,(R Z271 u38 38)⟩,⟨Z1005,Z5169,Z1005,Z1005⟩,⟨Z2065,(R Z6095 u118 118),Z2065,Z2065⟩,⟨(R u127 Z2834 127),(R Z6980 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z460,Z3756,Z7781,Z460⟩,⟨Z1155,(R (R Z5335 u26 26) u90 90),Z1155,Z1155⟩,⟨(R u108 Z2218 108),Z6272,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3015 u90 90),(R Z7156 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),Z4769,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1428,(R (R Z5526 u26 26) u90 90),Z1428,Z1428⟩,⟨Z2390,Z6492,Z2390,Z2390⟩,⟨Z3191,Z7262,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3412,(R Z7501 u88 88),(R u1 Z102 1)⟩,⟨(R u79 Z789 79),(R (R Z5023 u38 38) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),Z5832,(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨(R u36 Z2655 36),(R Z6887 u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u15 Z308 15),Z3633,Z7643,(R u15 Z308 15)⟩,⟨Z1059,(R (R Z5213 u38 38) u102 102),Z1059,Z1059⟩,⟨(R Z2109 u33 33),Z6139,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2874,Z7035,Z2874,Z2874⟩⟩,⟨⟨Z507,Z3797,Z7837,Z507⟩,⟨Z1195,(R (R Z5387 u38 38) u102 102),Z1195,Z1195⟩,⟨(R u108 Z2287 108),(R Z6343 u118 118),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3063 127),Z7180,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z688,(R (R Z4804 u38 38) u102 102),Z688,Z688⟩,⟨Z1481,(R (R Z5563 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2454,Z6547,Z2454,Z2454⟩,⟨(R Z3225 u118 118),(R Z7307 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3464,(R Z7528 u88 88),(R u68 Z179 68)⟩,⟨(R (R Z915 u81 81) u90 90),Z5070,(R (R Z915 u81 81) u90 90),(R (R Z915 u81 81) u90 90)⟩,⟨Z1977,Z5914,Z1977,Z1977⟩,⟨(R Z2694 u100 100),Z6914,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z353,Z3663,(R Z7685 u118 118),Z353⟩,⟨Z1084,(R (R Z5282 u38 38) u102 102),Z1084,Z1084⟩,⟨Z2144,Z6176,Z2144,Z2144⟩,⟨(R u49 Z2921 49),Z7081,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3848,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5417,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2330,(R Z6391 u88 88),Z2330,Z2330⟩,⟨Z3108,(R Z7205 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z709,(R (R Z4869 u38 38) u102 102),Z709,Z709⟩,⟨(R u96 Z1530 96),(R (R Z5621 u38 38) u102 102),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2514 49),Z6587,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),Z7358,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u127 Z3295 127),(R (R Z7409 u88 88) u118 118),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z734 15),Z4922,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1727 36),(R (R Z5795 u38 38) u102 102),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u49 Z2550 49),Z6632,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3540,(R (R Z7555 u88 88) u118 118),(R u65 Z232 65)⟩,⟨Z974,(R (R Z5114 u26 26) u90 90),Z974,Z974⟩,⟨(R u36 Z2035 36),Z6067,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2771,(R Z6953 u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z426 1),Z3719,Z7753,(R u1 Z426 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5318 u38 38) u102 102),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 Z2176 108),Z6231,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2990 u26 26),Z7127,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3885,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R Z1390 u95 95),(R (R Z5509 u26 26) u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2369 u38 38),Z6447,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3153 127),Z7240,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3328,(R Z7472 u118 118),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4971 u26 26) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1809,(R (R Z5811 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u113 Z2621 113),Z6691,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z276,Z3581,Z7611,Z276⟩,⟨(R u68 Z1012 68),Z5193,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6104,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),Z6998,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z482 u26 26),Z3761,(R Z7794 u118 118),(R Z482 u26 26)⟩,⟨Z1174,(R (R Z5343 u38 38) u102 102),Z1174,Z1174⟩,⟨Z2229,(R Z6287 u118 118),Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R Z7161 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4781,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1438 96),(R (R Z5531 u26 26) u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2398 u102 102),Z6500,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3197,Z7274,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3432,(R Z7506 u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u79 Z793 79),(R (R Z5028 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z5844,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u36 Z2664 36),Z6900,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u15 Z318 15),Z3641,(R Z7650 u118 118),(R u15 Z318 15)⟩,⟨(R Z1071 u81 81),Z5220,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2115,Z6147,Z2115,Z2115⟩,⟨Z2883,Z7043,Z2883,Z2883⟩⟩,⟨⟨(R Z511 u90 90),Z3813,Z7841,(R Z511 u90 90)⟩,⟨(R Z1204 u32 32),Z5394,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z6363 u88 88),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3082,Z7187,Z3082,Z3082⟩⟩,⟨⟨Z692,(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),Z692,Z692⟩,⟨(R Z1494 u95 95),(R (R Z5571 u26 26) u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2478,Z6559,Z2478,Z2478⟩,⟨(R Z3229 u118 118),(R Z7316 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z3489,(R Z7535 u88 88),(R (R u68 Z189 68) u100 100)⟩,⟨(R Z939 u17 17),(R (R Z5079 u38 38) u102 102),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2004,Z6031,Z2004,Z2004⟩,⟨(R Z2698 u100 100),Z6922,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z369,Z3670,Z7690,Z369⟩,⟨Z1088,Z5289,Z1088,Z1088⟩,⟨Z2154,Z6195,Z2154,Z2154⟩,⟨(R u113 Z2943 113),(R Z7086 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3859,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1341,(R (R Z5423 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2342,(R Z6397 u88 88),Z2342,Z2342⟩,⟨Z3112,(R Z7209 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z714,(R (R Z4873 u38 38) u102 102),Z714,Z714⟩,⟨(R u96 Z1540 96),Z5643,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u113 Z2525 113),(R Z6595 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z7374,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u96 Z3299 96) 127),Z7422,(R u65 Z24 65)⟩,⟨(R u15 Z739 15),Z4931,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R Z5799 u38 38) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2571 113),Z6644,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3547,(R Z7563 u88 88),(R u65 Z239 65)⟩,⟨Z981,(R (R Z5158 u38 38) u102 102),Z981,Z981⟩,⟨Z2039,Z6075,Z2039,Z2039⟩,⟨(R Z2777 u38 38),(R Z6958 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3737,Z7763,(R u65 Z441 65)⟩,⟨Z1130,Z5324,Z1130,Z1130⟩,⟨Z2180,Z6256,Z2180,Z2180⟩,⟨Z2997,Z7136,Z2997,Z2997⟩⟩,⟨⟨(R u108 Z610 108),Z4735,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1402,(R (R Z5515 u26 26) u90 90),Z1402,Z1402⟩,⟨Z2375,Z6459,Z2375,Z2375⟩,⟨(R u127 Z3164 127),Z7248,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3376,Z7487,(R u65 Z67 65)⟩,⟨(R u15 Z762 15),(R (R Z4976 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z5815 u38 38) u102 102),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2632 113),Z6700,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z287,Z3591,Z7620,Z287⟩,⟨Z1025,Z5200,Z1025,Z1025⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6115 u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z2852 127),(R Z7007 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z486,Z3765,Z7819,Z486⟩,⟨(R (R Z1180 u88 88) u95 95),Z5351,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2271 108),Z6311,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3045 127),Z7169,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4787,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1447,(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6524,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3209,(R Z7281 u118 118),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,(R Z7511 u88 88),(R u65 Z127 65)⟩,⟨(R Z887 u17 17),Z5037,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R Z1897 u33 33),Z5849,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2669,Z6904,Z2669,Z2669⟩⟩,⟨⟨(R u79 Z334 79),Z3647,Z7659,(R u79 Z334 79)⟩,⟨Z1076,(R (R Z5228 u26 26) u90 90),Z1076,Z1076⟩,⟨(R Z2131 u97 97),Z6159,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z2906 u118 118),(R Z7051 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u15 Z518 15),Z3826,(R Z7851 u118 118),(R u15 Z518 15)⟩,⟨Z1235,Z5405,Z1235,Z1235⟩,⟨Z2300,(R Z6372 u88 88),Z2300,Z2300⟩,⟨(R Z3094 u44 44),Z7193,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z697,(R (R Z4822 u26 26) u90 90),Z697,Z697⟩,⟨(R Z1499 u95 95),(R (R Z5578 u26 26) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u108 Z2493 108),Z6567,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3237 63),Z7329,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),Z3496,(R Z7539 u88 88),(R (R u68 Z193 68) u100 100)⟩,⟨Z949,Z5087,Z949,Z949⟩,⟨Z2010,Z6039,Z2010,Z2010⟩,⟨(R u49 Z2705 49),Z6934,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z383,Z3686,Z7702,Z383⟩,⟨Z1092,Z5295,Z1092,Z1092⟩,⟨(R u108 Z2164 108),Z6203,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2953 113),(R Z7091 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z588 u44 44),Z3864,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1350,(R (R Z5428 u26 26) u90 90),Z1350,Z1350⟩,⟨Z2347,Z6411,Z2347,Z2347⟩,⟨(R u108 Z3116 108),(R Z7214 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z718,Z4886,Z718,Z718⟩,⟨(R Z1551 u90 90),(R (R Z5675 u38 38) u102 102),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2531 113),Z6603,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7382,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3319,Z7433,Z35⟩,⟨(R u79 Z744 79),(R (R Z4943 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R (R Z5803 u38 38) u102 102),Z1765,Z1765⟩,⟨(R Z2593 u118 118),Z6659,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨Z261,Z3555,Z7568,Z261⟩,⟨Z998,(R (R Z5162 u38 38) u102 102),Z998,Z998⟩,⟨(R u36 Z2049 36),Z6087,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z2814 63),Z6970,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3745,Z7767,(R u65 Z450 65)⟩,⟨Z1141,(R (R (R (R Z5331 u26 26) u38 38) u90 90) u102 102),Z1141,Z1141⟩,⟨Z2189,Z6264,Z2189,Z2189⟩,⟨Z3008,(R Z7150 u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z621 15),Z4750,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1418 u26 26),(R (R Z5520 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2381,Z6479,Z2381,Z2381⟩,⟨Z3177,Z7254,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3394,(R Z7497 u88 88),(R u65 Z71 65)⟩,⟨(R u79 Z785 79),Z4985,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u36 Z1821 36),Z5824,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2636 113),Z6708,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3604,(R Z7632 u118 118),(R Z297 u102 102)⟩,⟨Z1052,Z5205,Z1052,Z1052⟩,⟨(R Z2104 u33 33),Z6131,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2863,Z7024,Z2863,Z2863⟩⟩,⟨⟨Z498,Z3773,(R Z7828 u118 118),Z498⟩,⟨Z1188,(R (R Z5383 u38 38) u102 102),Z1188,Z1188⟩,⟨(R u108 Z2278 108),Z6319,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3056 127),(R Z7174 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z678,Z4796,Z678,Z678⟩,⟨Z1471,(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6539,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3216,(R Z7290 u118 118),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3458,(R Z7522 u88 88),(R u68 Z172 68)⟩,⟨(R (R Z911 u81 81) u90 90),(R (R Z5059 u26 26) u90 90),(R (R Z911 u81 81) u90 90),(R (R Z911 u81 81) u90 90)⟩,⟨(R (R Z1919 u97 97) u102 102),Z5866,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2684,Z6908,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z343 79),Z3654,Z7675,(R u79 Z343 79)⟩,⟨Z1080,(R (R Z5234 u26 26) u90 90),Z1080,Z1080⟩,⟨Z2136,Z6167,Z2136,Z2136⟩,⟨(R Z2910 u88 88),Z7062,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z539 79),Z3831,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1273,Z5413,Z1273,Z1273⟩,⟨Z2326,(R Z6379 u88 88),Z2326,Z2326⟩,⟨Z3101,Z7201,Z3101,Z3101⟩⟩,⟨⟨Z705,Z4842,Z705,Z705⟩,⟨Z1520,(R (R Z5585 u26 26) u90 90),Z1520,Z1520⟩,⟨Z2504,Z6575,Z2504,Z2504⟩,⟨(R u63 Z3244 63),Z7336,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3505,(R (R Z7544 u88 88) u118 118),(R u1 Z201 1)⟩,⟨(R Z964 u81 81),(R (R Z5103 u26 26) u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2019,(R Z6047 u88 88),Z2019,Z2019⟩,⟨(R u113 Z2738 113),Z6945,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z394,Z3694,(R Z7721 u118 118),Z394⟩,⟨Z1096,Z5304,Z1096,Z1096⟩,⟨Z2168,Z6211,Z2168,Z2168⟩,⟨Z2961,Z7101,Z2961,Z2961⟩⟩,⟨⟨Z594,Z3874,Z594,Z594⟩,⟨Z1370,(R (R Z5473 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2352,Z6423,Z2352,Z2352⟩,⟨(R u63 Z3126 63),Z7229,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z722,Z4899,Z722,Z722⟩,⟨(R u96 Z1644 96),Z5698,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2542 49),Z6615,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3267 63),Z7396,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3292 127),(R Z7404 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z730 15),Z4908,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R (R Z5792 u38 38) u102 102),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u49 Z2547 49),(R Z6624 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3525,(R (R Z7550 u88 88) u118 118),(R u65 Z225 65)⟩,⟨Z970,(R (R Z5110 u26 26) u90 90),Z970,Z970⟩,⟨Z2028,Z6060,Z2028,Z2028⟩,⟨(R Z2750 u118 118),(R Z6950 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3704,Z7745,(R u1 Z415 1)⟩,⟨(R Z1123 u88 88),Z5312,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 Z2173 108),Z6224,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2986,Z7115,Z2986,Z2986⟩⟩,⟨⟨(R u68 Z602 68),Z3882,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1387,Z5502,Z1387,Z1387⟩,⟨Z2361,Z6440,Z2361,Z2361⟩,⟨(R u63 Z3140 63),(R Z7236 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R Z7459 u118 118),(R u1 Z44 1)⟩,⟨(R u79 Z751 79),(R (R Z4966 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1783,(R (R Z5808 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u49 Z2598 49),(R Z6668 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3575,Z7594,(R Z272 u38 38)⟩,⟨(R u68 Z1006 68),Z5173,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2066,(R Z6096 u118 118),Z2066,Z2066⟩,⟨(R u127 Z2837 127),Z6981,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z472,Z3758,Z7784,Z472⟩,⟨Z1167,(R (R Z5336 u26 26) u90 90),Z1167,Z1167⟩,⟨(R u108 Z2219 108),Z6279,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3016 u90 90),Z7157,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4770 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1429,(R (R Z5527 u26 26) u90 90),Z1429,Z1429⟩,⟨(R Z2395 u102 102),Z6495,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3194,(R Z7263 u118 118),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3417,(R Z7502 u88 88),(R u1 Z103 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z5024 u38 38) u102 102),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u44 44),Z5836,(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R u36 (R Z1844 u4 4) 36) u44 44)⟩,⟨(R u36 Z2657 36),Z6891,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3635,Z7645,(R u15 Z309 15)⟩,⟨Z1063,Z5215,Z1063,Z1063⟩,⟨Z2110,Z6140,Z2110,Z2110⟩,⟨Z2875,(R Z7036 u118 118),Z2875,Z2875⟩⟩,⟨⟨(R Z508 u90 90),Z3799,(R Z7838 u118 118),(R Z508 u90 90)⟩,⟨Z1198,(R (R Z5388 u38 38) u102 102),Z1198,Z1198⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6344 u118 118),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3068,Z7181,Z3068,Z3068⟩⟩,⟨⟨Z689,Z4810,Z689,Z689⟩,⟨Z1482,(R (R Z5565 u26 26) u90 90),Z1482,Z1482⟩,⟨(R Z2475 u44 44),Z6548,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3226,(R Z7308 u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3465,(R (R Z7529 u88 88) u118 118),(R u68 Z181 68)⟩,⟨Z917,Z5071,Z917,Z917⟩,⟨Z1978,Z5938,Z1978,Z1978⟩,⟨Z2695,(R Z6915 u118 118),Z2695,Z2695⟩⟩,⟨⟨Z356,Z3665,Z7686,Z356⟩,⟨Z1085,(R (R Z5283 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2145,(R Z6179 u88 88),Z2145,Z2145⟩,⟨(R u49 Z2930 49),(R Z7083 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3849,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5418 u26 26) u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2338,(R Z6392 u88 88),Z2338,Z2338⟩,⟨(R u108 Z3109 108),(R Z7206 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z710,(R (R Z4870 u38 38) u102 102),Z710,Z710⟩,⟨Z1534,(R (R Z5624 u38 38) u102 102),Z1534,Z1534⟩,⟨(R u49 Z2515 49),Z6588,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),Z7359,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3296 127),(R Z7410 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z735 15),(R (R Z4923 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z5796 u38 38) u102 102),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u49 Z2551 49),Z6639,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3542,(R Z7556 u88 88),(R u65 Z233 65)⟩,⟨Z975,(R (R Z5118 u38 38) u102 102),Z975,Z975⟩,⟨(R u36 Z2036 36),Z6068,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2774 u38 38),(R Z6955 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3721,Z7755,(R u65 Z434 65)⟩,⟨(R Z1127 u118 118),Z5319,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2177 108),Z6232,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2991 u26 26),Z7131,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u108 Z607 108),Z3886,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1392 u95 95),(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2370 u38 38),Z6448,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3154 127),Z7241,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3372,Z7473,(R u68 (R u65 Z64 65) 68)⟩,⟨Z758,(R (R Z4972 u26 26) u90 90),Z758,Z758⟩,⟨Z1810,(R (R Z5812 u38 38) u102 102),Z1810,Z1810⟩,⟨(R u113 Z2622 113),Z6692,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z281,Z3585,Z7614,Z281⟩,⟨(R u68 Z1016 68),(R (R Z5194 u26 26) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6107,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),(R Z6999 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3762,Z7795,(R Z483 u26 26)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5345,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2230,(R Z6288 u118 118),Z2230,Z2230⟩,⟨(R u63 Z3025 63),Z7162,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4784,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 Z1439 96),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2399 u102 102),Z6507,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3200,Z7275,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3433,(R Z7508 u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 (R u79 Z794 79) 96),Z5031,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R Z1893 u33 33) u38 38),Z5846,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2665,Z6901,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z320 15),Z3642,Z7651,(R u15 Z320 15)⟩,⟨(R Z1072 u81 81),(R (R Z5222 u26 26) u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2116,Z6148,Z2116,Z2116⟩,⟨Z2884,Z7044,Z2884,Z2884⟩⟩,⟨⟨Z512,Z3814,(R Z7842 u118 118),Z512⟩,⟨Z1205,Z5399,Z1205,Z1205⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6364 u88 88),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3086,(R Z7188 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z693,(R (R Z4818 u26 26) u90 90),Z693,Z693⟩,⟨(R Z1495 u95 95),(R (R Z5572 u26 26) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2479 u44 44),Z6560,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3232 63),(R Z7317 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3491,(R Z7536 u88 88),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z940 u17 17),Z5083,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2006,Z6032,Z2006,Z2006⟩,⟨(R Z2699 u100 100),Z6929,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z375 u4 4),Z3680,Z7694,(R Z375 u4 4)⟩,⟨Z1089,Z5290,Z1089,Z1089⟩,⟨Z2155,Z6196,Z2155,Z2155⟩,⟨(R u113 Z2946 113),(R Z7087 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z562,Z3860,Z562,Z562⟩,⟨Z1343,(R (R Z5424 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2343,(R Z6399 u88 88),Z2343,Z2343⟩,⟨(R u108 Z3113 108),(R Z7211 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z715,(R (R Z4874 u38 38) u102 102),Z715,Z715⟩,⟨(R u96 Z1541 96),Z5648,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u113 Z2526 113),(R Z6596 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z7379,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u96 Z3300 96) 127),Z7424,(R u65 Z25 65)⟩,⟨(R u15 Z741 15),Z4935,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R Z5800 u38 38) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2575 113),(R Z6647 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z244,Z3550,(R (R Z7564 u88 88) u118 118),Z244⟩,⟨Z983,(R (R Z5159 u38 38) u102 102),Z983,Z983⟩,⟨Z2040,Z6076,Z2040,Z2040⟩,⟨(R Z2778 u38 38),Z6959,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3741,(R Z7764 u118 118),(R u65 Z446 65)⟩,⟨Z1132,Z5325,Z1132,Z1132⟩,⟨Z2181,Z6259,Z2181,Z2181⟩,⟨Z3002,Z7142,Z3002,Z3002⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R (R Z4737 u26 26) u90 90),(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1403,(R (R Z5516 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2377,Z6460,Z2377,Z2377⟩,⟨(R u127 Z3165 127),Z7250,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3378,(R Z7489 u88 88),(R u65 Z68 65)⟩,⟨(R u15 Z763 15),(R (R Z4978 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z5816 u38 38) u102 102),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2633 113),(R Z6703 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z294,Z3593,Z7622,Z294⟩,⟨(R Z1046 u17 17),Z5201,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2083,(R Z6116 u88 88),Z2083,Z2083⟩,⟨Z2855,Z7018,Z2855,Z2855⟩⟩,⟨⟨Z489,Z3767,Z7820,Z489⟩,⟨Z1183,Z5360,Z1183,Z1183⟩,⟨(R u108 Z2272 108),Z6312,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3049 127),(R Z7170 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z669,(R (R Z4790 u38 38) u102 102),Z669,Z669⟩,⟨Z1452,(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6528 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3210,Z7287,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3449,(R Z7515 u88 88),(R u65 Z128 65)⟩,⟨(R (R Z888 u17 17) u26 26),Z5054,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z1911,Z5850,Z1911,Z1911⟩,⟨Z2678,Z6905,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z335 79),Z3649,Z7669,(R u79 Z335 79)⟩,⟨Z1077,(R (R Z5229 u26 26) u90 90),Z1077,Z1077⟩,⟨(R Z2133 u97 97),Z6160,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z2907 u88 88) u118 118),Z7052,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z519 15),Z3828,(R Z7852 u118 118),(R u15 Z519 15)⟩,⟨(R (R Z1256 u17 17) u26 26),Z5408,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2301,(R Z6373 u88 88),Z2301,Z2301⟩,⟨(R Z3096 u44 44),Z7195,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z702,(R (R Z4823 u26 26) u90 90),Z702,Z702⟩,⟨Z1500,(R (R Z5580 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2494,Z6568,Z2494,Z2494⟩,⟨(R u63 Z3239 63),Z7331,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z194,Z3498,(R Z7540 u88 88),Z194⟩,⟨Z950,(R (R Z5088 u26 26) u90 90),Z950,Z950⟩,⟨Z2013,Z6040,Z2013,Z2013⟩,⟨(R u49 Z2706 49),Z6935,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u68 Z386 68),Z3689,(R Z7703 u118 118),(R u68 Z386 68)⟩,⟨Z1093,Z5296,Z1093,Z1093⟩,⟨(R u108 Z2165 108),Z6204,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2955 113),(R Z7092 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3866,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1364,(R (R Z5430 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2348,Z6412,Z2348,Z2348⟩,⟨(R u108 Z3117 108),(R Z7225 u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z719,Z4894,Z719,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5676 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6604,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,Z7387,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3320,(R Z7442 u118 118),(R u1 Z40 1)⟩,⟨(R u79 Z746 79),Z4949,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1770 36),(R (R Z5804 u38 38) u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2594,Z6660,Z2594,Z2594⟩⟩,⟨⟨Z268,Z3559,Z7575,Z268⟩,⟨(R u68 Z999 68),(R (R Z5163 u38 38) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2050,Z6088,Z2050,Z2050⟩,⟨(R u63 Z2815 63),Z6971,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3746,(R Z7768 u118 118),(R u65 Z452 65)⟩,⟨Z1142,(R (R Z5332 u26 26) u90 90),Z1142,Z1142⟩,⟨(R Z2212 u44 44),Z6267,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3012,Z7151,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z622 15),Z4752,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 Z1425 96),(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2384,Z6484,Z2384,Z2384⟩,⟨Z3183,(R Z7255 u118 118),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z88,Z3395,(R Z7498 u88 88),Z88⟩,⟨(R u79 Z786 79),Z4994,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1824 36),Z5828,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2645,(R Z6711 u118 118),Z2645,Z2645⟩⟩,⟨⟨(R Z298 u102 102),Z3613,Z7639,(R Z298 u102 102)⟩,⟨Z1053,Z5206,Z1053,Z1053⟩,⟨(R Z2105 u33 33),Z6132,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2869,(R Z7025 u118 118),Z2869,Z2869⟩⟩,⟨⟨Z500,Z3774,Z7829,Z500⟩,⟨Z1189,(R (R Z5384 u38 38) u102 102),Z1189,Z1189⟩,⟨(R u108 Z2280 108),Z6323,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3057 127),Z7176,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z679,Z4797,Z679,Z679⟩,⟨Z1478,(R (R Z5559 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6540,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3219,Z7291,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3460,(R Z7524 u88 88),(R u68 Z173 68)⟩,⟨(R (R Z912 u81 81) u90 90),(R (R Z5064 u38 38) u102 102),(R (R Z912 u81 81) u90 90),(R (R Z912 u81 81) u90 90)⟩,⟨(R (R Z1920 u97 97) u102 102),Z5867,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2686,Z6909,Z2686,Z2686⟩⟩,⟨⟨(R u79 Z344 79),Z3656,Z7677,(R u79 Z344 79)⟩,⟨Z1081,(R (R Z5277 u38 38) u102 102),Z1081,Z1081⟩,⟨Z2141,Z6168,Z2141,Z2141⟩,⟨(R (R Z2911 u88 88) u118 118),Z7065,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z543 79),Z3832,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1274,Z5414,Z1274,Z1274⟩,⟨Z2327,(R Z6380 u88 88),Z2327,Z2327⟩,⟨(R u108 Z3105 108),(R Z7202 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z706,Z4846,Z706,Z706⟩,⟨(R (R Z1526 u26 26) u32 32),Z5592,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u49 Z2509 49),Z6576,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),Z7340,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3506,(R Z7545 u88 88),(R u1 Z206 1)⟩,⟨(R Z965 u81 81),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2022,(R Z6048 u88 88),Z2022,Z2022⟩,⟨(R u113 Z2739 113),(R Z6946 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u68 Z397 68),Z3697,(R Z7730 u118 118),(R u68 Z397 68)⟩,⟨Z1107,Z5307,Z1107,Z1107⟩,⟨Z2169,Z6212,Z2169,Z2169⟩,⟨Z2965,Z7104,Z2965,Z2965⟩⟩,⟨⟨(R u108 Z595 108),Z3875,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1371,(R (R Z5474 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2354,Z6424,Z2354,Z2354⟩,⟨(R u63 Z3127 63),Z7230,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z723,Z4900,Z723,Z723⟩,⟨(R u96 Z1645 96),Z5705,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2543 49),Z6616,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),(R Z7399 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36577 ok36577)
