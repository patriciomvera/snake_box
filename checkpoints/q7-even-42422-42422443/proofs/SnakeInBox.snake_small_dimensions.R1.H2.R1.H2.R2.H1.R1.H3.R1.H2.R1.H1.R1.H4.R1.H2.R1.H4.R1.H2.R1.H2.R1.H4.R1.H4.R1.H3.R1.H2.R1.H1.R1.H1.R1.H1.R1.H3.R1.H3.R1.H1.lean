import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s22981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11677319203) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 1117002666804346952) (lf 1351843) (lf 1351843)) (lf 1744981) (lf 16577781975)) (node (node (lf 79791760605869320014209028) (lf 9150666003643397701648) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12684927117) (lf 8117513223126915891208) (lf 12684927117) (lf 12684927117)) (lf 68725718605853) (lf 2105583)) (node (node (lf 1140957193) (lf 9298113862040845713436) (lf 1140957193) (lf 1140957193)) (node (lf 33539064487979) (lf 93469494558756) (lf 33539064487979) (lf 33539064487979)) (lf 15906676901) (lf 3260709)) (node (node (lf 10537361547) (lf 8265042160611307880494) (lf 10537361547) (lf 10537361547)) (node (lf 8486430125394151096454) (lf 1507384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040943823) (lf 3473761))) (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 8265123246295321624660) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 117112149942421) (lf 8389615723)) (node (node (lf 5033271307) (lf 12482723864) (lf 5033271307) (lf 5033271307)) (node (lf 96218677297294) (lf 111060070252556) (lf 96218677297294) (lf 96218677297294)) (lf 139103053717661) (lf 17249018081)) (node (node (lf 14161191059) (lf 100066832859176) (lf 14161191059) (lf 14161191059)) (node (lf 173731159187484) (lf 115459727441956) (lf 173731159187484) (lf 173731159187484)) (lf 8121016393) (lf 3211569)) (node (node (lf 85835946946058649289785356) (lf 113262180548666) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 50033081294923) (lf 129754989428796) (lf 50033081294923) (lf 50033081294923)) (lf 17181843692) (lf 3285391))) (node (node (node (lf 13221568645) (lf 7379454313390888255504) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 81372987424776) (lf 2751782921) (lf 2751782921)) (lf 135804116066455) (lf 68727732084845)) (node (node (lf 15944059559941) (lf 1117024657037197336) (lf 15944059559941) (lf 15944059559941)) (node (lf 11289920813158002606098) (lf 7231871355800711905300) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 17181712544) (lf 3293449)) (node (node (lf 116558702747794) (lf 8855274917277769089064) (lf 116558702747794) (lf 116558702747794)) (node (lf 565315) (lf 107763280150566) (lf 565315) (lf 565315)) (lf 16040960235) (lf 3506491)) (node (node (lf 8117414157133615939724) (lf 13825065036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 51132458688525) (lf 134153572876356) (lf 51132458688525) (lf 51132458688525)) (lf 2007157) (lf 3539325))) (node (node (node (lf 11208351879) (lf 117657408552976) (lf 11208351879) (lf 11208351879)) (node (lf 101166412497032) (lf 103363220307976) (lf 101166412497032) (lf 101166412497032)) (lf 138003407855771) (lf 139104664527069)) (node (node (lf 5301739535) (lf 116558702215196) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669479) (lf 8707773011286746021908) (lf 135802102669479) (lf 135802102669479)) (lf 1990851) (lf 3424537)) (node (node (lf 13745439023113) (lf 9150593959243499175976) (lf 13745439023113) (lf 13745439023113)) (node (lf 954873085387358340) (lf 120957688315946) (lf 954873085387358340) (lf 954873085387358340)) (lf 16175177963) (lf 3490127)) (node (node (lf 2214830097) (lf 131955757547606) (lf 2214830097) (lf 2214830097)) (node (lf 130855776862350) (lf 1933420) (lf 130855776862350) (lf 130855776862350)) (lf 1117027414004498644) (lf 131948912074776)))) (node (node (node (node (lf 155659) (lf 12215148598) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 9298167929425630068808) (lf 1351717) (lf 1351717)) (lf 64327135158341) (lf 2039929)) (node (node (lf 92918464454789) (lf 1080949679992307736) (lf 92918464454789) (lf 92918464454789)) (node (lf 103365502861452) (lf 9003001974662858768392) (lf 103365502861452) (lf 103365502861452)) (lf 68725987057741) (lf 140754267586798)) (node (node (lf 720655664502898824) (lf 9298167905236374257692) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104750433446215706) (lf 97867541135396) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1099008066820014244) (lf 3211559)) (node (node (lf 14698111123) (lf 102266795671606) (lf 14698111123) (lf 14698111123)) (node (lf 4899528773) (lf 107764756545596) (lf 4899528773) (lf 4899528773)) (lf 16040714415) (lf 3162467))) (node (node (node (lf 1409359877) (lf 16644595832) (lf 1409359877) (lf 1409359877)) (node (lf 100616656707719) (lf 8855446081551400173658) (lf 100616656707719) (lf 100616656707719)) (lf 134704470204565) (lf 8255135803)) (node (node (lf 9597722763) (lf 14227767320) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 1146892) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1135028616763703452) (lf 2105569)) (node (node (lf 14161240211) (lf 113260972589096) (lf 14161240211) (lf 14161240211)) (node (lf 16980091067) (lf 120957285662756) (lf 16980091067) (lf 16980091067)) (lf 8121098281) (lf 3227955)) (node (node (lf 85837127663781805736230924) (lf 123157785346106) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129207314800843) (lf 111063828348996) (lf 129207314800843) (lf 129207314800843)) (lf 7986896947) (lf 3309941))) (node (node (node (lf 11074183301) (lf 8264898028930557345808) (lf 11074183301) (lf 11074183301)) (node (lf 335909) (lf 6789140484234552836104) (lf 335909) (lf 335909)) (lf 135254360244374) (lf 68726792364093)) (node (node (lf 9887797112474035109892) (lf 756690504405811228) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 133602945163411) (lf 93468420816916) (lf 133602945163411) (lf 133602945163411)) (lf 942187) (lf 3293453)) (node (node (lf 1237015) (lf 8855337967672552390696) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 1359910) (lf 1614019) (lf 1614019)) (lf 16040943819) (lf 3547567)) (node (node (lf 221207) (lf 16107044940) (lf 221207) (lf 221207)) (node (lf 59928551661581) (lf 8707773038774536716358) (lf 59928551661581) (lf 59928551661581)) (lf 13724918087124272316500) (lf 3441023))) (node (node (node (lf 13356032135) (lf 136349106503696) (lf 13356032135) (lf 13356032135)) (node (lf 12550791339) (lf 7453367386077380771848) (lf 12550791339) (lf 12550791339)) (lf 1126020867820175514) (lf 9445872513900345131228)) (node (node (lf 9731956871) (lf 131951865233436) (lf 9731956871) (lf 9731956871)) (node (lf 1107986675685179542) (lf 129752305074196) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 893029) (lf 3375389)) (node (node (lf 10330428900450345598996) (lf 9298275998224501112872) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630279) (lf 115460666966066) (lf 1630279) (lf 1630279)) (lf 16980484325) (lf 3342675)) (node (node (lf 6509830161) (lf 131956025983066) (lf 6509830161) (lf 6509830161)) (node (lf 120410953392339) (lf 134156257230956) (lf 120410953392339) (lf 120410953392339)) (lf 8121147507) (lf 10469531676)))) (node (node (node (node (lf 1204357) (lf 622627) (lf 1204357) (lf 1204357)) (node (lf 10773348921001831055364) (lf 1117009263874179148) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 51132995510293) (lf 136905775554745)) (node (node (lf 756683911430455428) (lf 1008898681950502936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129754989887628) (lf 6936804511016068513804) (lf 129754989887628) (lf 129754989887628)) (lf 51132995575837) (lf 8658067553)) (node (node (lf 1204243) (lf 783718699239850024) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 103365099356196) (lf 102816351084699) (lf 102816351084699)) (lf 6912794663) (lf 3162411)) (node (node (lf 8043618171440365453450) (lf 116560447045686) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 110514274869385) (lf 8117477222917199183932) (lf 110514274869385) (lf 110514274869385)) (lf 7584211053) (lf 3178857))) (node (node (node (lf 2483134469) (lf 9663873040) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 7231754255613330292744) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1098995421161226388) (lf 16980598971)) (node (node (lf 11476787339) (lf 16107044888) (lf 11476787339) (lf 11476787339)) (node (lf 7583637521) (lf 120955675049996) (lf 7583637521) (lf 7583637521)) (lf 193520556802080) (lf 3227907)) (node (node (lf 15944596496403) (lf 123156577386536) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685090977) (lf 93469628776486) (lf 12685090977) (lf 12685090977)) (lf 13282196226605658472488) (lf 3359031)) (node (node (lf 88521223348365) (lf 13422395464) (lf 88521223348365) (lf 88521223348365)) (node (lf 981897982089117834) (lf 1605700) (lf 981897982089117834) (lf 981897982089117834)) (lf 16443662547) (lf 3449251))) (node (node (node (lf 2617319431) (lf 7379481334988652527632) (lf 2617319431) (lf 2617319431)) (node (lf 335881) (lf 7231871349203642138632) (lf 335881) (lf 335881)) (lf 12765561280206010400794) (lf 114852675792886373586534460)) (node (node (lf 86321394720901) (lf 9297915703657241051164) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089971177395601554) (lf 103364025614356) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1990885) (lf 3440913)) (node (node (lf 5838675991) (lf 1116985074618302504) (lf 5838675991) (lf 5838675991)) (node (lf 1613893) (lf 101166478721066) (lf 1613893) (lf 1613893)) (lf 15772246187) (lf 3342661)) (node (node (lf 1319063) (lf 136353267253326) (lf 1319063) (lf 1319063)) (node (lf 1504262753983479822) (lf 120959835799626) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 139104664576213) (lf 9663963152))) (node (node (node (lf 22541666164741) (lf 954842291477512208) (lf 22541666164741) (lf 22541666164741)) (node (lf 15772115115) (lf 8117450172732132589576) (lf 15772115115) (lf 15772115115)) (lf 53332555817037) (lf 9335178535360133824700)) (node (node (lf 13892706443) (lf 954848888547278876) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136297) (lf 120956211920916) (lf 66524279136297) (lf 66524279136297)) (lf 7852630117) (lf 3359007)) (node (node (lf 1269787) (lf 11677564974) (lf 1269787) (lf 1269787)) (node (lf 118211393167559) (lf 7231970454783723536440) (lf 118211393167559) (lf 118211393167559)) (lf 7584211023) (lf 3424599)) (node (node (lf 1319057) (lf 136354475212896) (lf 1319057) (lf 1319057)) (node (lf 133604958691475) (lf 129757136912476) (lf 133604958691475) (lf 133604958691475)) (lf 7986798647) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 1135026961187029068) (lf 15369281669) (lf 15369281669)) (lf 121510330785989) (lf 136905708437688)) (node (node (lf 900812294115631238) (lf 927837185984806936) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3154436111) (lf 107761535320076) (lf 3154436111) (lf 3154436111)) (lf 139103053766869) (lf 17249050873)) (node (node (lf 5570453523) (lf 8264925063722461151272) (lf 5570453523) (lf 5570453523)) (node (lf 1126003273486385306) (lf 107763145932836) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 16577781927) (lf 3309867)) (node (node (lf 33537050976269) (lf 136351656640566) (lf 33537050976269) (lf 33537050976269)) (node (lf 110514207752328) (lf 129754989428796) (lf 110514207752328) (lf 110514207752328)) (lf 140753663541484) (lf 3178861))) (node (node (node (lf 4630814725) (lf 85771570872336) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 6124985639985762959368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1540295949585891350) (lf 16846250171)) (node (node (lf 13624500363) (lf 1080973869248479256) (lf 13624500363) (lf 13624500363)) (node (lf 167133283942416) (lf 6936714443421567451156) (lf 167133283942416) (lf 167133283942416)) (lf 17181712604) (lf 3326211)) (node (node (lf 10182981046450943836164) (lf 7379517376979811090472) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 17181409464) (lf 103365233573926) (lf 17181409464) (lf 17181409464)) (lf 7315742763) (lf 3522871)) (node (node (lf 121508719730837) (lf 123158724870216) (lf 121508719730837) (lf 121508719730837)) (node (lf 51132458688581) (lf 8117513256112264724548) (lf 51132458688581) (lf 51132458688581)) (lf 16846315731) (lf 3375485))) (node (node (node (lf 9597689991) (lf 109960827043856) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 9002812823478508863496) (lf 101716168319113) (lf 101716168319113)) (lf 121510733439131) (lf 139105067180253)) (node (node (lf 702640716170477700) (lf 102265050841116) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437512781245968597014) (lf 8117450179329202356244) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 1892547) (lf 3293461)) (node (node (lf 12282159239) (lf 8265096200508301541416) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115943859833552900) (lf 8117414162626811232298) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68727060930637) (lf 3391821)) (node (node (lf 1237135) (lf 131955623329876) (lf 1237135) (lf 1237135)) (node (lf 131405532684431) (lf 8707854105766852788298) (lf 131405532684431) (lf 131405532684431)) (lf 139104664461525) (lf 286744))) (node (node (node (lf 40134926082057) (lf 8265123208911926280208) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906201765) (lf 111059801817096) (lf 15906201765) (lf 15906201765)) (lf 68725718605909) (lf 974959)) (node (node (lf 7600842263877932630150) (lf 1116978477548535836) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622839) (lf 6789149506826970382372) (lf 16711622839) (lf 16711622839)) (lf 7852564517) (lf 3522847)) (node (node (lf 6107127819) (lf 123156980039726) (lf 6107127819) (lf 6107127819)) (node (lf 118210990497927) (lf 107764488110136) (lf 118210990497927) (lf 118210990497927)) (lf 16175194347) (lf 3318163)) (node (node (lf 303139) (lf 138555109113976) (lf 303139) (lf 303139)) (lf 133605361344659) (lf 16712130775) (lf 927833893154439208))))) (node (node (node (node (node (lf 155653) (lf 11678277678) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 9298113886230101524552) (lf 1368227) (lf 1368227)) (lf 51132995625029) (lf 16577781943)) (node (node (lf 92918464454791) (lf 756690501989793816) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906349221) (lf 9002956938666584981512) (lf 15906349221) (lf 15906349221)) (lf 53332555767885) (lf 2056439)) (node (node (lf 10035172900632860393480) (lf 8265123215508996046876) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33539064487963) (lf 93469494558756) (lf 33539064487963) (lf 33539064487963)) (lf 16443547845) (lf 3309861)) (node (node (lf 12550643867) (lf 8855337970971087274030) (lf 12550643867) (lf 12550643867)) (node (lf 8486466154191170060422) (lf 129754720993336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040943791) (lf 3490145))) (node (node (node (lf 1597587) (lf 16643981347) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 9298140914424935563348) (lf 100617059377319) (lf 100617059377319)) (lf 134705007206597) (lf 8389615707)) (node (node (lf 2885804043) (lf 13422362648) (lf 2885804043) (lf 2885804043)) (node (lf 130853629149350) (lf 111060070252556) (lf 130853629149350) (lf 130853629149350)) (lf 1135030266232520916) (lf 2105593)) (node (node (lf 12013723795) (lf 102265856147496) (lf 12013723795) (lf 12013723795)) (node (lf 1548475) (lf 1343524) (lf 1548475) (lf 1548475)) (lf 8121098341) (lf 3244337)) (node (node (lf 85837127537679366701088780) (lf 116560715481146) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 58829979623499) (lf 134153036005436) (lf 58829979623499) (lf 58829979623499)) (lf 8255348851) (lf 3482023))) (node (node (node (lf 10000375941) (lf 756683907336044560) (lf 10000375941) (lf 10000375941)) (node (lf 335911) (lf 8117233999950018412552) (lf 335911) (lf 335911)) (lf 135254360342726) (lf 68727329366109)) (node (node (lf 42333143965709) (lf 6420223628153316507676) (lf 42333143965709) (lf 42333143965709)) (node (lf 11289920815357025861650) (lf 91269397528596) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 843877) (lf 3326217)) (node (node (lf 116558232961156) (lf 900812289551695912) (lf 116558232961156) (lf 116558232961156)) (node (lf 581699) (lf 108862791794726) (lf 581699) (lf 581699)) (lf 16846266603) (lf 3522875)) (node (node (lf 8117414155484147122316) (lf 14227767372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 59928551710733) (lf 8707854102468317904964) (lf 59928551710733) (lf 59928551710733)) (lf 68727597867109) (lf 3359103))) (node (node (node (lf 13355835527) (lf 119856431841296) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 103363220307976) (lf 1400875) (lf 1400875)) (lf 1126020867820241098) (lf 139104664527037)) (node (node (lf 5301985295) (lf 117658213859356) (lf 5301985295) (lf 5301985295)) (node (lf 828762948696850582) (lf 115458653700116) (lf 828762948696850582) (lf 828762948696850582)) (lf 1990819) (lf 3490073)) (node (node (lf 31337759285257) (lf 9298167911833444024360) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026930679425286276) (lf 129753781469226) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16980484331) (lf 3162451)) (node (node (lf 6509830173) (lf 136353804124246) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 1998964) (lf 1728595) (lf 1728595)) (lf 1135041812513980628) (lf 756694358065217564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214362166) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315073083908046852) (lf 981901273039798348) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 46734814781461) (lf 8121147509)) (node (node (lf 110510650499205) (lf 783718697226534936) (lf 110510650499205) (lf 110510650499205)) (node (lf 129754989936804) (lf 81373255860236) (lf 129754989936804) (lf 129754989936804)) (lf 53332555702301) (lf 2105473)) (node (node (lf 87970662170764) (lf 95668786282536) (lf 87970662170764) (lf 87970662170764)) (node (lf 11585104749883086422042) (lf 6936804524210208047140) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1892455) (lf 3227943)) (node (node (lf 12550627467) (lf 109963377180726) (lf 12550627467) (lf 12550627467)) (node (lf 40136939708425) (lf 8117450201319434911804) (lf 40136939708425) (lf 40136939708425)) (lf 8855513644349823500462) (lf 3228003))) (node (node (node (lf 2483101701) (lf 16912769148) (lf 2483101701) (lf 2483101701)) (node (lf 127005875314855) (lf 9298167939321234718810) (lf 127005875314855) (lf 127005875314855)) (lf 1098999269653364932) (lf 16980599027)) (node (node (lf 10403029131) (lf 14362001432) (lf 10403029131) (lf 10403029131)) (node (lf 3154452497) (lf 120955675049996) (lf 3154452497) (lf 3154452497)) (lf 1135030266232471708) (lf 3162371)) (node (node (lf 14161436819) (lf 116559507521576) (lf 14161436819) (lf 14161436819)) (node (lf 1548445) (lf 129753378816036) (lf 1548445) (lf 1548445)) (lf 8120770601) (lf 3277107)) (node (node (lf 86322065875085) (lf 131953878499386) (lf 86322065875085) (lf 86322065875085)) (node (lf 129206509461643) (lf 111063828348996) (lf 129206509461643) (lf 129206509461643)) (lf 7718199347) (lf 3342709))) (node (node (node (lf 13221666949) (lf 9150341744470226436112) (lf 13221666949) (lf 13221666949)) (node (lf 3825541157) (lf 90169080578056) (lf 3825541157) (lf 3825541157)) (lf 1108003719927611542) (lf 114852675792889672658419804)) (node (node (lf 86321394720907) (lf 7895963154052764991516) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213598867) (lf 8707628896098669903892) (lf 133603213598867) (lf 133603213598867)) (lf 106994141370981130044981282) (lf 3326221)) (node (node (lf 1677910035) (lf 9150485872852442087464) (lf 1677910035) (lf 1677910035)) (node (lf 1630403) (lf 129753513033766) (lf 1630403) (lf 1630403)) (lf 16040943787) (lf 3178821)) (node (node (lf 188431) (lf 16643981388) (lf 188431) (lf 188431)) (node (lf 59929625468941) (lf 1622086) (lf 59929625468941) (lf 59929625468941)) (lf 13724936101522781798484) (lf 3506559))) (node (node (node (lf 1122313) (lf 138548129792016) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 107761266884616) (lf 11745452171) (lf 11745452171)) (lf 1126020317460381850) (lf 9445872513900345131196)) (node (node (lf 11745239183) (lf 136349911810076) (lf 11745239183) (lf 11745239183)) (node (lf 1107986125593821334) (lf 115458653700116) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 958565) (lf 3391773)) (node (node (lf 10330428896601853558792) (lf 100067235512366) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 47834058006599) (lf 1458226) (lf 47834058006599) (lf 47834058006599)) (lf 1135039063399416036) (lf 3424597)) (node (node (lf 10805813393) (lf 136354072559706) (lf 10805813393) (lf 10805813393)) (node (lf 133605092925651) (lf 120960372670546) (lf 133605092925651) (lf 133605092925651)) (lf 8121147495) (lf 783718705078321192)))) (node (node (node (node (lf 1335429) (lf 622659) (lf 1335429) (lf 1335429)) (node (lf 1315106069256880132) (lf 1135023662652096588) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 64327672045589) (lf 141303956283577)) (node (node (lf 900799099506311300) (lf 1080956277062172696) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 101164465455116) (lf 1433647) (lf 1433647)) (lf 68725718556701) (lf 8658034801)) (node (node (lf 3422724115) (lf 7600842277067709333544) (lf 3422724115) (lf 3422724115)) (node (lf 846779546229620890) (lf 103365099356196) (lf 846779546229620890) (lf 846779546229620890)) (lf 16040911047) (lf 3195179)) (node (node (lf 1286173) (lf 119858981978166) (lf 1286173) (lf 1286173)) (node (lf 13490503876) (lf 8707773033276978577468) (lf 13490503876) (lf 13490503876)) (lf 925807) (lf 3211625))) (node (node (node (lf 4630618117) (lf 1008885487810838544) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 76974940848136) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1098999269653250196) (lf 16846315739)) (node (node (lf 13624270987) (lf 16643981336) (lf 13624270987) (lf 13624270987)) (node (lf 167128854757392) (lf 129751768203276) (lf 167128854757392) (lf 167128854757392)) (lf 1585337444088905760) (lf 3260675)) (node (node (lf 15944596496389) (lf 131952670539816) (lf 15944596496389) (lf 15944596496389)) (node (lf 17248526521) (lf 97867675353126) (lf 17248526521) (lf 17248526521)) (lf 13282196226605524254760) (lf 3408183)) (node (node (lf 103914654638221) (lf 113263120072776) (lf 103914654638221) (lf 103914654638221)) (node (lf 1053955576127045770) (lf 120959433146436) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16443662515) (lf 3506553))) (node (node (node (lf 4764803079) (lf 9150368766067990708240) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335525) (lf 91268592222216) (lf 101716168335525) (lf 101716168335525)) (lf 12765696388745191374874) (lf 139105067245805)) (node (node (lf 9731940485) (lf 95667980976156) (lf 9731940485) (lf 9731940485)) (node (lf 1089973376418857106) (lf 107762072190996) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1876131) (lf 3457297)) (node (node (lf 5838921751) (lf 1134999473396219944) (lf 5838921751) (lf 5838921751)) (node (lf 46734412161093) (lf 7231970447087142141994) (lf 46734412161093) (lf 46734412161093)) (lf 9224444023324234301610) (lf 3162439)) (node (node (lf 1319055) (lf 138552290541646) (lf 1319055) (lf 1319055)) (node (lf 1504262753983447054) (lf 129755928952906) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 139104933028069) (lf 10939924496))) (node (node (node (lf 22541666230281) (lf 981863889644388368) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 8707745983091911983112) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 68725987057755) (lf 9445872510601273245884)) (node (node (lf 11745222791) (lf 981870486714155036) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136281) (lf 134150351650836) (lf 66524279136281) (lf 66524279136281)) (lf 7315693637) (lf 3408159)) (node (node (lf 1946378251) (lf 113261375242286) (lf 1946378251) (lf 1946378251)) (node (lf 127007486189767) (lf 7453331383668640809016) (lf 127007486189767) (lf 127007486189767)) (lf 7584210991) (lf 3539287)) (node (node (lf 15100813457) (lf 138553498501216) (lf 15100813457) (lf 15100813457)) (node (lf 133605361377491) (lf 134155183489116) (lf 133605361377491) (lf 133605361377491)) (lf 7986667575) (lf 819747502097350696)))) (node (node (node (node (lf 1204363) (lf 15033720928) (lf 1204363) (lf 1204363)) (node (lf 1026913085091496068) (lf 1080987063388209228) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 134705007206611) (lf 140754200477880)) (node (node (lf 900812294115631236) (lf 1008901980485435416) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11142328842320922066958) (lf 107761535320076) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 121510733455517) (lf 17249050865)) (node (node (lf 10134659219) (lf 8855220874082240544808) (lf 10134659219) (lf 10134659219)) (node (lf 1126002723126591642) (lf 8707745998485074772004) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15503777959) (lf 3326251)) (node (node (lf 51129237020685) (lf 138550679928886) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490503816) (lf 134153036005436) (lf 13490503816) (lf 13490503816)) (lf 16175186156) (lf 3244397))) (node (node (node (lf 9463472261) (lf 92368640737296) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 6272559592575707807752) (lf 1384489) (lf 1384489)) (lf 1540295949585793046) (lf 16846119099)) (node (node (lf 7453250302387237781643) (lf 1080977167783411736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 90169885884436) (lf 1466419) (lf 1466419)) (lf 15101296800) (lf 3178761)) (node (node (lf 117108525670547) (lf 7896026211044618059816) (lf 117108525670547) (lf 117108525670547)) (node (lf 140750106329248) (lf 8117414160427787976742) (lf 140750106329248) (lf 140750106329248)) (lf 7449960491) (lf 3359035)) (node (node (lf 121508719730829) (lf 131954818023496) (lf 121508719730829) (lf 121508719730829)) (node (lf 59928551710789) (lf 9002956971651933814852) (lf 59928551710789) (lf 59928551710789)) (lf 16846315699) (lf 3391869))) (node (node (node (lf 10134560903) (lf 9664299024) (lf 10134560903) (lf 10134560903)) (node (lf 101166412513444) (lf 6936804508817045258248) (lf 101166412513444) (lf 101166412513444)) (lf 121510733373595) (lf 141304224719085)) (node (node (lf 1171471) (lf 109961632350236) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 8707745989688981749780) (lf 101717107957927) (lf 101717107957927)) (lf 1990891) (lf 3326229)) (node (node (lf 14429642887) (lf 8265105207707556298792) (lf 14429642887) (lf 14429642887)) (node (lf 125908377215173) (lf 111062083518506) (lf 125908377215173) (lf 125908377215173)) (lf 13429788193594314408036) (lf 3359055)) (node (node (lf 87971266216078) (lf 136353669906516) (lf 87971266216078) (lf 87971266216078)) (node (lf 130855776895174) (lf 1720402) (lf 130855776895174) (lf 130855776895174)) (lf 9298276040563618513108) (lf 1335320))) (node (node (node (lf 79791760605864921497911300) (lf 9298140877041540218896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12684976269) (lf 8707773004689676255240) (lf 12684976269) (lf 12684976269)) (lf 51133398294557) (lf 1720445434587955310)) (node (node (lf 1187857) (lf 1134992876326453276) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 91270471270436) (lf 16711622825) (lf 16711622825)) (lf 6778560549) (lf 3178789)) (node (node (lf 6107389979) (lf 131953073193006) (lf 6107389979) (lf 6107389979)) (node (lf 127007486173319) (lf 107764488110136) (lf 127007486173319) (lf 127007486173319)) (lf 16175194343) (lf 3375457)) (node (node (lf 319523) (lf 8855401025763917086774) (lf 319523) (lf 319523)) (lf 8929188018558074372242) (lf 16712130743) (lf 1008898686447255592))))) (node (node (node (node (node (lf 286725) (lf 11677491246) (lf 286725) (lf 286725)) (node (lf 1400995) (lf 8265123239698251857992) (lf 1400995) (lf 1400995)) (lf 64327672045651) (lf 16577650871)) (node (node (lf 110510650499207) (lf 10469212184) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906152589) (lf 120955406614536) (lf 15906152589) (lf 15906152589)) (lf 68725987057749) (lf 2056431)) (node (node (lf 79724190736521) (lf 9298140883638609985564) (lf 79724190736521) (lf 79724190736521)) (node (lf 67623924949019) (lf 6936777502612443775012) (lf 67623924949019) (lf 67623924949019)) (lf 16443547813) (lf 3326245)) (node (node (lf 14698127515) (lf 8265069182209072152622) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 129754720993336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040911055) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 16644333688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 9298167936022699835476) (lf 96218610196615) (lf 96218610196615)) (lf 121510330671253) (lf 8389615675)) (node (node (lf 5033385995) (lf 622616) (lf 5033385995) (lf 5033385995)) (node (lf 130853629149326) (lf 8117477196528920117260) (lf 130853629149326) (lf 130853629149326)) (lf 1008927827197329564) (lf 17248952545)) (node (node (lf 14161207443) (lf 109962437656616) (lf 14161207443) (lf 14161207443)) (node (lf 12685107357) (lf 120957285662756) (lf 12685107357) (lf 12685107357)) (lf 8121000009) (lf 3309873)) (node (node (lf 85837127663781805736280084) (lf 117660227125306) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50032947060747) (lf 8707854098070271393852) (lf 50032947060747) (lf 50032947060747)) (lf 7852679251) (lf 3178869))) (node (node (node (lf 11074117765) (lf 7822176171160722800656) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 8707529810309797806088) (lf 2751782921) (lf 2751782921)) (lf 118211594469526) (lf 68727329366077)) (node (node (lf 9887580933094851559428) (lf 92369446043676) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 7231889370199221420052) (lf 102816619585683) (lf 102816619585683)) (lf 876645) (lf 3178765)) (node (node (lf 954848892909928580) (lf 7822320299542938452008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 614467) (lf 111061815083046) (lf 614467) (lf 614467)) (lf 15906726091) (lf 3277117)) (node (node (lf 8117414157133615890572) (lf 14630469708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 59929625468997) (lf 9003002007648207601732) (lf 59929625468997) (lf 59929625468997)) (lf 68727597867093) (lf 3383707))) (node (node (node (lf 11208417415) (lf 123154966773776) (lf 11208417415) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 8117414143935113560072) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 990912328639266970) (lf 139104664395965)) (node (node (lf 81605370723237347941498886) (lf 119857237147676) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1107986675685277862) (lf 1212436) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 8929278100447367282850) (lf 3522841)) (node (node (lf 84626873552489231146975240) (lf 9150666016837537234984) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8412670170696942895236) (lf 120957688315946) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175177957) (lf 3277139)) (node (node (lf 2214797329) (lf 138552827412566) (lf 2214797329) (lf 2214797329)) (node (lf 102158438002440724053245970) (lf 129757136912476) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1135043461982748884) (lf 10469269532)))) (node (node (node (node (lf 1106053) (lf 12483584058) (lf 1106053) (lf 1106053)) (node (lf 1315106069458231330) (lf 1008922871206674508) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 64327135158293) (lf 8121131065)) (node (node (lf 110512261111941) (lf 11274616856) (lf 110512261111941) (lf 110512261111941)) (node (lf 129753781928076) (lf 81373255860236) (lf 129753781928076) (lf 129753781928076)) (lf 68725987057693) (lf 8658067577)) (node (node (lf 87970662170760) (lf 6715398561528040243240) (lf 87970662170760) (lf 87970662170760)) (node (lf 103916399648939) (lf 101166076067876) (lf 103916399648939) (lf 103916399648939)) (lf 843847) (lf 3260711)) (node (node (lf 14698111115) (lf 12214435894) (lf 14698111115) (lf 14698111115)) (node (lf 4899528713) (lf 8707746011679214305340) (lf 4899528713) (lf 4899528713)) (lf 1974385) (lf 3260771))) (node (node (node (lf 4630585349) (lf 131952334995532) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 9298240000213807661152) (lf 100617059360903) (lf 100617059360903)) (lf 990909030104334484) (lf 16980599019)) (node (node (lf 11476770955) (lf 14630469656) (lf 11476770955) (lf 11476770955)) (node (lf 7583686697) (lf 129751768203276) (lf 7583686697) (lf 7583686697)) (lf 1843297) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 117659019165736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2072765) (lf 134151425392676) (lf 2072765) (lf 2072765)) (lf 13282160192310947151912) (lf 3309875)) (node (node (lf 103914386186389) (lf 136351925076026) (lf 103914386186389) (lf 103914386186389)) (node (lf 129207314768011) (lf 8117477227315245695044) (lf 129207314768011) (lf 129207314768011)) (lf 16577896691) (lf 3252619))) (node (node (node (lf 13221798021) (lf 9297915697060171284496) (lf 13221798021) (lf 13221798021)) (node (lf 2751766537) (lf 90169080578056) (lf 2751766537) (lf 2751766537)) (lf 1794139) (lf 114852675792889672658288700)) (node (node (lf 9731940491) (lf 8264898035527627112476) (lf 9731940491) (lf 9731940491)) (node (lf 837769598262853778) (lf 97866467393556) (lf 837769598262853778) (lf 837769598262853778)) (lf 1892581) (lf 3162383)) (node (node (lf 1677910023) (lf 954855485617045544) (lf 1677910023) (lf 1677910023)) (node (lf 1663171) (lf 120957419880486) (lf 1663171) (lf 1663171)) (lf 16846250187) (lf 3195205)) (node (node (lf 1288047087359016974) (lf 16912449612) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 12249124504285601153036) (lf 129755660517446) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 139104933028083) (lf 3539327))) (node (node (node (lf 13745036271623) (lf 8265042144118633463824) (lf 13745036271623) (lf 13745036271623)) (node (lf 15772016811) (lf 7748515291257270468616) (lf 15772016811) (lf 15772016811)) (lf 1810525) (lf 9445872513900345000124)) (node (node (lf 13892722831) (lf 138548935098396) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 8117513229723985657876) (lf 1515577) (lf 1515577)) (lf 827461) (lf 3490077)) (node (node (lf 10330428900450345598984) (lf 102266258800686) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 47834057990151) (lf 120958225186866) (lf 47834057990151) (lf 47834057990151)) (lf 1957999) (lf 3359063)) (node (node (lf 1319069) (lf 138553095848026) (lf 1319069) (lf 1319069)) (node (lf 118211795902611) (lf 134154512400466) (lf 118211795902611) (lf 118211795902611)) (lf 8121147479) (lf 11274616867)))) (node (node (node (node (lf 1597573) (lf 13825064995) (lf 1597573) (lf 1597573)) (node (lf 11342749829) (lf 1008926169741606988) (lf 11342749829) (lf 11342749829)) (lf 64327135043605) (lf 140754200477940)) (node (node (lf 7379454313395251101828) (lf 1134999473395925016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154468903) (lf 103363488743436) (lf 3154468903) (lf 3154468903)) (lf 68725718491165) (lf 8658034785)) (node (node (lf 5570207763) (lf 7822203205952626606120) (lf 5570207763) (lf 5570207763)) (node (lf 1126003273486450858) (lf 9002857874867945439268) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 16040911015) (lf 3244331)) (node (node (lf 33537051025429) (lf 123157516910646) (lf 33537051025429) (lf 33537051025429)) (node (lf 110514207752328) (lf 1540156) (lf 110514207752328) (lf 110514207752328)) (lf 8657969261) (lf 3309929))) (node (node (node (lf 2483200005) (lf 1080943082922508304) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 76974940848136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1761367) (lf 16846315707)) (node (node (lf 11476885643) (lf 16912449560) (lf 11476885643) (lf 11476885643)) (node (lf 167133283991592) (lf 134149814779916) (lf 167133283991592) (lf 167133283991592)) (lf 1585337444088905760) (lf 3285391)) (node (node (lf 46731190542357) (lf 136350717116456) (lf 46731190542357) (lf 46731190542357)) (node (lf 17248493729) (lf 101166210285606) (lf 17248493729) (lf 17248493729)) (lf 1925227) (lf 3424567)) (node (node (lf 103914386137229) (lf 117661166649416) (lf 103914386137229) (lf 103914386137229)) (node (lf 1053962173196812426) (lf 129755526299716) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577880275) (lf 3187075))) (node (node (node (lf 2617368583) (lf 100065222246416) (lf 2617368583) (lf 2617368583)) (node (lf 92919941079177) (lf 9002758780282980319240) (lf 92919941079177) (lf 92919941079177)) (lf 12765696388745191309338) (lf 139105067245789)) (node (node (lf 10537279629) (lf 783712102170083356) (lf 10537279629) (lf 10537279629)) (node (lf 1499191) (lf 7748515297854340235284) (lf 1499191) (lf 1499191)) (lf 1925351) (lf 3178773)) (node (node (lf 12282159251) (lf 9150512894450206359592) (lf 12282159251) (lf 12282159251)) (node (lf 97926681079912863791333380) (lf 103365502009386) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941613) (lf 3293511)) (node (node (lf 1269911) (lf 119860995244116) (lf 1269911) (lf 1269911)) (node (lf 131405532717255) (lf 120959835799626) (lf 131405532717255) (lf 131405532717255)) (lf 139104933028053) (lf 9664225296))) (node (node (node (lf 40133852274697) (lf 1008885487811264528) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684976293) (lf 9002893888271801679880) (lf 12684976293) (lf 12684976293)) (lf 53332555816989) (lf 1056891)) (node (node (lf 13892706439) (lf 1008892084881031196) (lf 13892706439) (lf 13892706439)) (node (lf 66524279021593) (lf 8707854076080038838292) (lf 66524279021593) (lf 66524279021593)) (lf 7315693605) (lf 3440927)) (node (node (lf 3959660571) (lf 116559910174766) (lf 3959660571) (lf 3959660571)) (node (lf 113812943986823) (lf 8117414170323392626744) (lf 113812943986823) (lf 113812943986823)) (lf 7449927727) (lf 3359067)) (node (node (lf 1843361) (lf 136355548954736) (lf 1843361) (lf 1843361)) (node (lf 120410953375891) (lf 9003074078436385194076) (lf 120410953375891) (lf 120410953375891)) (lf 16712130803) (lf 837761900606865448)))) (node (node (node (node (lf 1335435) (lf 16107044899) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1135039055815114828) (lf 1368103) (lf 1368103)) (lf 121510330785941) (lf 140754200461496)) (node (node (lf 1138699) (lf 1080959575597105176) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 8117450174931155845132) (lf 96218744414351) (lf 96218744414351)) (lf 139103322218709) (lf 2105597)) (node (node (lf 10403094675) (lf 9150368779262130241576) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 9002893903664964468772) (lf 1548349) (lf 1548349)) (lf 1108016365720617126) (lf 3359023)) (node (node (lf 51131384569877) (lf 109963645616186) (lf 51131384569877) (lf 51131384569877)) (node (lf 13490487432) (lf 115461338054716) (lf 13490487432) (lf 13490487432)) (lf 140753663541484) (lf 3260781))) (node (node (node (lf 10000343173) (lf 6715371526736136437776) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 6936642379230459625480) (lf 22542605918217) (lf 22542605918217)) (lf 135804116164807) (lf 9298289549712696230074)) (node (node (lf 1155085) (lf 1080981565829988376) (lf 1155085) (lf 1155085)) (node (lf 32439284424723) (lf 90169885884436) (lf 32439284424723) (lf 32439284424723)) (lf 140752589652128) (lf 3211529)) (node (node (lf 117108525670533) (lf 8264961092519480180776) (lf 117108525670533) (lf 117108525670533)) (node (lf 17181409440) (lf 8707709970787567370278) (lf 17181409440) (lf 17181409440)) (lf 8255266891) (lf 3391803)) (node (node (lf 6936696433977169445004) (lf 136352864600136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 42336231399437) (lf 120959433146436) (lf 42336231399437) (lf 42336231399437)) (lf 16309182643) (lf 3416479))) (node (node (node (lf 11208302727) (lf 113259361976336) (lf 11208302727) (lf 11208302727)) (node (lf 92919873962120) (lf 101164197019656) (lf 92919873962120) (lf 92919873962120)) (lf 138003542139035) (lf 141304224719069)) (node (node (lf 1140973575) (lf 10469605404) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669491) (lf 9002893894868871446548) (lf 135802102669491) (lf 135802102669491)) (lf 1925315) (lf 3375385)) (node (node (lf 14429905047) (lf 8855401018067335692328) (lf 14429905047) (lf 14429905047)) (node (lf 117111478853765) (lf 8707773023381373927466) (lf 117111478853765) (lf 117111478853765)) (lf 13429734148749317144652) (lf 3408207)) (node (node (lf 1318945) (lf 138552693194836) (lf 1318945) (lf 1318945)) (node (lf 113813011087502) (lf 120960372670546) (lf 113813011087502) (lf 113813011087502)) (lf 1135043461982863588) (lf 548888))) (node (node (node (lf 79791760605869319544422404) (lf 8855446040869469945872) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15906349227) (lf 1114120) (lf 15906349227) (lf 15906349227)) (lf 68725718605901) (lf 2105595)) (node (node (lf 1140973581) (lf 8043735265026314502172) (lf 1140973581) (lf 1140973581)) (node (lf 136351858475176) (lf 91270471270436) (lf 136351858475176) (lf 136351858475176)) (lf 16443613413) (lf 3195173)) (node (node (lf 85232590957988797898440714) (lf 136351119769646) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8486466157489772093634) (lf 111063023042616) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16175194319) (lf 3408225)) (node (node (lf 352291) (lf 9150666024534118629430) (lf 352291) (lf 352291)) (lf 8929206032956583854226) (lf 16577880279) (lf 1080956280485314600))))) (node (node (node (node (node (lf 90119) (lf 12214255651) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 8855446071655795523656) (lf 1466531) (lf 1466531)) (lf 51132995624981) (lf 9150697582724241866934)) (node (node (lf 110512261111943) (lf 85767007469592) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906349197) (lf 129751499767816) (lf 15906349197) (lf 15906349197)) (lf 53332555767837) (lf 2023663)) (node (node (lf 88520417976457) (lf 8855446047466539712540) (lf 88520417976457) (lf 88520417976457)) (node (lf 11585104750433446281242) (lf 97867541135396) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 15369543845) (lf 3162407)) (node (node (lf 12550627475) (lf 9150666020136072118318) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 7453367414664683094076) (lf 1646665) (lf 1646665)) (lf 16040911023) (lf 3539297))) (node (node (node (lf 1089541) (lf 16643981379) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 9150666042126304673878) (lf 127005338443943) (lf 127005338443943)) (lf 134705007206549) (lf 8255266875)) (node (node (lf 5033517067) (lf 13825064984) (lf 5033517067) (lf 5033517067)) (node (lf 130853629116558) (lf 8707773006888699510796) (lf 130853629116558) (lf 130853629116558)) (lf 1135030266232520860) (lf 2105585)) (node (node (lf 12013756563) (lf 11274911784) (lf 12013756563) (lf 12013756563)) (node (lf 16980091067) (lf 129753378816036) (lf 16980091067) (lf 16980091067)) (lf 8121098313) (lf 3162419)) (node (node (lf 85837127663781805736280076) (lf 119859250413626) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233316286277107722) (lf 108864805060676) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 7852679219) (lf 3277173))) (node (node (node (lf 13221601413) (lf 7895963147455695224848) (lf 13221601413) (lf 13221601413)) (node (lf 2751766537) (lf 9002677715489687502856) (lf 2751766537) (lf 2751766537)) (lf 135254360342678) (lf 68727329235005)) (node (node (lf 9887797105876965343236) (lf 7379454319987958022172) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133603213631667) (lf 93468420816916) (lf 133603213631667) (lf 133603213631667)) (lf 876647) (lf 3244301)) (node (node (lf 116558702747780) (lf 8265042157312772997160) (lf 116558702747780) (lf 116558702747780)) (node (lf 680003) (lf 8707773021182350671910) (lf 680003) (lf 680003)) (lf 15906726059) (lf 3350935)) (node (node (lf 270359) (lf 15033172044) (lf 270359) (lf 270359)) (node (lf 51132458639373) (lf 9003074065242245660740) (lf 51132458639373) (lf 51132458639373)) (lf 112434676557187077582389332) (lf 3408255))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 7305793433487435923464) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1126020867820241050) (lf 139104127525053)) (node (node (lf 9731956875) (lf 123155772080156) (lf 9731956875) (lf 9731956875)) (node (lf 1107986675685277846) (lf 120956211920916) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1876069) (lf 3326235)) (node (node (lf 10330320810210796666888) (lf 9298239969427482083368) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1026937276495052932) (lf 129753781469226) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16980517101) (lf 3293523)) (node (node (lf 6509830169) (lf 123159932829786) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020455122562727954) (lf 134155183489116) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2023543) (lf 10940022812)))) (node (node (node (node (lf 1138821) (lf 13423370312) (lf 1138821) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1080980466318344268) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 64327672045637) (lf 13872528070710259515448)) (node (node (lf 110512261177481) (lf 900812289282998296) (lf 110512261177481) (lf 110512261177481)) (node (lf 129754989936780) (lf 90169349013516) (lf 129754989936780) (lf 129754989936780)) (lf 68725718556749) (lf 8658067569)) (node (node (lf 87970662154376) (lf 6862972514117985091624) (lf 87970662154376) (lf 87970662154376)) (node (lf 138001394393267) (lf 7231970443788607258660) (lf 138001394393267) (lf 138001394393267)) (lf 843815) (lf 3309863)) (node (node (lf 14698373275) (lf 113261912113206) (lf 14698373275) (lf 14698373275)) (node (lf 4899512329) (lf 111063291478076) (lf 4899512329) (lf 4899512329)) (lf 7584211053) (lf 3342691))) (node (node (node (lf 1409392645) (lf 756683904919994384) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 9298276037806919712880) (lf 127005875364007) (lf 127005875364007)) (lf 1098999269653364884) (lf 16980599003)) (node (node (lf 13624254603) (lf 15033171992) (lf 13624254603) (lf 13624254603)) (node (lf 7583686673) (lf 115458116829196) (lf 7583686673) (lf 7583686673)) (lf 193522637217884) (lf 3219847)) (node (node (lf 1220629) (lf 119858042454056) (lf 1220629) (lf 1220629)) (node (lf 16980091037) (lf 9003074047650059616292) (lf 16980091037) (lf 16980091037)) (lf 13282196221107966115880) (lf 3326259)) (node (node (lf 103914386186381) (lf 138550948364346) (lf 103914386186381) (lf 103914386186381)) (node (lf 1053962173398212802) (lf 8707773037675025088580) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16846332147) (lf 3424633))) (node (node (node (lf 1105927) (lf 95667175669776) (lf 1105927) (lf 1105927)) (node (lf 466985) (lf 8117306057544056471560) (lf 466985) (lf 466985)) (lf 51133398278219) (lf 114852675792889672121417788)) (node (node (lf 10537246859) (lf 8855193845887406506012) (lf 10537246859) (lf 10537246859)) (node (lf 1089973376620322978) (lf 103364025614356) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1925349) (lf 3375377)) (node (node (lf 3691192343) (lf 1080956277062467624) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 134151559610406) (lf 1728707) (lf 1728707)) (lf 16846250155) (lf 3293509)) (node (node (lf 1319067) (lf 123159127523406) (lf 1319067) (lf 1319067)) (node (lf 12249124504285601103884) (lf 1654858) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 136905641320661) (lf 1335363))) (node (node (node (lf 13745036271621) (lf 8855337954478412857360) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550758539) (lf 107761266884616) (lf 12550758539) (lf 12550758539)) (lf 53332555817045) (lf 9445872513899808129212)) (node (node (lf 11745222795) (lf 8265042150715703230492) (lf 11745222795) (lf 11745222795)) (node (lf 31339772715033) (lf 9002956945263654748180) (lf 31339772715033) (lf 31339772715033)) (lf 827429) (lf 3522845)) (node (node (lf 10330428900450345582600) (lf 109962840309806) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 98531217821732469624815622) (lf 129754318340146) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584211047) (lf 3408215)) (node (node (lf 15100813469) (lf 131956428636256) (lf 15100813469) (lf 15100813469)) (node (lf 120410819158163) (lf 9003002015344788996178) (lf 120410819158163) (lf 120410819158163)) (lf 8121147447) (lf 11275624488)))) (node (node (node (node (lf 1138823) (lf 13825065027) (lf 1138823) (lf 1138823)) (node (lf 15369314469) (lf 1080983764853276748) (lf 15369314469) (lf 15369314469)) (lf 12544308438262509879316) (lf 1153058410315284664)) (node (node (lf 900812293645844612) (lf 11677319192) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3154468879) (lf 7453367388276404027404) (lf 3154468879) (lf 3154468879)) (lf 139103322218715) (lf 8657969249)) (node (node (lf 3422773267) (lf 7895990182247599030312) (lf 3422773267) (lf 3422773267)) (node (lf 1126003273486450842) (lf 107763145932836) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16577781959) (lf 3260715)) (node (node (lf 33537051025421) (lf 131953610063926) (lf 33537051025421) (lf 33537051025421)) (node (lf 110514207752328) (lf 120958896275516) (lf 110514207752328) (lf 110514207752328)) (lf 925805) (lf 3342697))) (node (node (node (lf 4630683653) (lf 6198808649475800924176) (lf 4630683653) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 8707493781512778776584) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1540278906820018198) (lf 16846250203)) (node (node (lf 13624369291) (lf 1080963973643681816) (lf 13624369291) (lf 13624369291)) (node (lf 1369155862459121680) (lf 8707854071681992327180) (lf 1369155862459121680) (lf 1369155862459121680)) (lf 193522637217824) (lf 3293443)) (node (node (lf 10182981044251920580612) (lf 138549740404776) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12617973920) (lf 103365233573926) (lf 12617973920) (lf 12617973920)) (lf 7315742795) (lf 3506487)) (node (node (lf 121506572181645) (lf 119860189937736) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058124478159274122) (lf 115461874925636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577880243) (lf 3219847))) (node (node (node (lf 4765048839) (lf 102264245534736) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335497) (lf 6936777487219280986120) (lf 101716168335497) (lf 101716168335497)) (lf 121510733439179) (lf 139105067245757)) (node (node (lf 10537246853) (lf 100066027552796) (lf 10537246853) (lf 10537246853)) (node (lf 11437512781245968695318) (lf 107762072190996) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1990887) (lf 3277077)) (node (node (lf 14429642899) (lf 9298086847040151207976) (lf 14429642899) (lf 14429642899)) (node (lf 97926681115941660810297348) (lf 103365502009386) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68727060930661) (lf 3244363)) (node (node (lf 1269903) (lf 123159530176596) (lf 1269903) (lf 1269903)) (node (lf 113813078204559) (lf 129755928952906) (lf 113813078204559) (lf 113813078204559)) (lf 136905641205973) (lf 92369915805720))) (node (node (node (lf 40134926016521) (lf 1134986279256686608) (lf 40134926016521) (lf 40134926016521)) (node (lf 11476967565) (lf 108860778528776) (lf 11476967565) (lf 11476967565)) (lf 51133398294605) (lf 1007735)) (node (node (lf 13892968591) (lf 1080949679992700956) (lf 13892968591) (lf 13892968591)) (node (lf 12416639145) (lf 9003001981259928535060) (lf 12416639145) (lf 12416639145)) (lf 7852564549) (lf 3490079)) (node (node (lf 6107144219) (lf 117659421818926) (lf 6107144219) (lf 6107144219)) (node (lf 127008023060679) (lf 8707709980683172020280) (lf 127008023060679) (lf 127008023060679)) (lf 7449731119) (lf 3391835)) (node (node (lf 1335331) (lf 138554572243056) (lf 1335331) (lf 1335331)) (lf 133605092909203) (lf 16712130791) (lf 92369916100648)))) (node (node (node (node (lf 1597579) (lf 16107462768) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 9150666037728258162766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 134704470319301) (lf 8389615731)) (node (node (lf 2885787659) (lf 12214255640) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 8707745985290935238668) (lf 131403384971431) (lf 131403384971431)) (lf 139103322218653) (lf 17249018097)) (node (node (lf 12013707411) (lf 9297942731852075089960) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860061) (lf 111061680865316) (lf 68723570860061) (lf 68723570860061)) (lf 8121098343) (lf 3178801)) (node (node (lf 51131384569869) (lf 12482871354) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663051) (lf 120958896275516) (lf 1663051) (lf 1663051)) (lf 17181843694) (lf 3342701))) (node (node (node (lf 11074084997) (lf 6862945479326081286160) (lf 11074084997) (lf 11074084997)) (node (lf 2751782949) (lf 7231790284410349322248) (lf 2751782949) (lf 2751782949)) (lf 118211661586583) (lf 2072701)) (node (node (lf 15944059559947) (lf 1080987063388209176) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225878470707) (lf 8707601874500905631764) (lf 63225878470707) (lf 63225878470707)) (lf 140752589652128) (lf 3227913)) (node (node (lf 85771907383428) (lf 8855256902879259574312) (lf 85771907383428) (lf 85771907383428)) (node (lf 17181376672) (lf 107763280150566) (lf 17181376672) (lf 17181376672)) (lf 7181262891) (lf 3440955)) (node (node (lf 8117414157133615939732) (lf 138551887888456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 59929625469003) (lf 129755526299716) (lf 59929625469003) (lf 59929625469003)) (lf 9224480056519836713138) (lf 3441021))) (node (node (node (lf 13355786375) (lf 116557896908816) (lf 13355786375) (lf 13355786375)) (node (lf 101166412513416) (lf 7231970428395444469768) (lf 101166412513416) (lf 101166412513416)) (lf 120410684874907) (lf 141304224653533)) (node (node (lf 3154255887) (lf 113260167282716) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 111060607123476) (lf 101717107859607) (lf 101717107859607)) (lf 1925283) (lf 3408153)) (node (node (lf 963870385950048390) (lf 8855446054063609479208) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026937276696404162) (lf 1392682) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 13429788191944845590604) (lf 3457359)) (node (node (lf 2214830105) (lf 123159664394326) (lf 2214830105) (lf 2214830105)) (node (lf 130855776895118) (lf 1802332) (lf 130855776895118) (lf 130855776895118)) (lf 1135043461982863572) (lf 131948911812632))) (node (node (node (lf 79791760605869320014209030) (lf 9298167898639304491024) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15906201741) (lf 120955406614536) (lf 15906201741) (lf 15906201741)) (lf 51133398229021) (lf 2105591)) (node (node (lf 1140973577) (lf 8265096193911231774748) (lf 1140973577) (lf 1140973577)) (node (lf 1531963) (lf 7453250307880231714852) (lf 1531963) (lf 1531963)) (lf 15906676933) (lf 3227941)) (node (node (lf 10537361555) (lf 138550143057966) (lf 10537361555) (lf 10537361555)) (node (lf 7896134315035445444742) (lf 8707773031077955321912) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175194287) (lf 3440993)) (node (node (lf 417827) (lf 1080973869248512072) (lf 417827) (lf 417827)) (lf 8929206034056095482002) (lf 16577880247) (lf 1134999476013858856))))))
set_option maxRecDepth 524288 in
private def p22981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e04412804904361404282812f11662a2418e82fd05aa0c8c19589ad11d6287404d81df0222048420086ef08da10aa377c1750c4a069437786e90e921f143e0873b060e0b0439387b50f4a172464285a18b4227d2001c339000624d44fc82fd162629643a782db197d0cee26b85dc8007000c2ef8401104a24d44fc8a81151214142d985af0436318c01f88b318da21a419c833d00e60bf40e781ed05aa0c5c47589ad063e28f452f8bc514ad000e4fc8cc1148e000c19c88b3126a0bf416a82db06761d3c52c433b962a2ae4582811305821c9c3da87a50b9204d452c4003916624d4001833b03e21ea664e886900e62922001c2fd05b6000c3d48a59981e23aa3d4c9350e9f0c7c4d68c6d10d20cf40e78a59055625f2001c2fd05b60b5458a8b05181e026c20085c90f4a1ea43da87790e4e1d3c160800306ae0444587804b027d1cd63d88734999301840ed4cc7891a27c2523ccc113f2291c412804904361404266893518da21a419e81ed027e006411a82b1187627d252cc2690625291e19c882505fa0b6c16a88b3151224d46368869192a0cf403981cf03da23ac6638a4714b229d409a8bc4998f331c52f8a3d14ae10545e24cc7863e19144d6831304f209dc5228199146d33161188233001a133410d4cc38b920d5c63f87a8998324d465fcc6d10d20cf40e9814185620aac4fa814112f932f60de8185094532ee36c87a8997313fc1b34cb780ba01a41cc4cb580d2146c1c24cb381e603bc012435786820d5a600c18b18012ede5db840d08122b5a5dbcaeb082a2eda1fdc34f07f532c60758140995f05d40d24bb9881a2ee2656c0e703b532ae0f18787034a32a63a486ee994f01041b24ca58af615e42724ca38efe1ebe3d887ae9943078c24384b2993f03540e14c9d80ba2fbe01e8090978b0d0401b813106ae0b04632874a88172bdc5e2840b17dd0fee2de83fa9937060406781bc99331a6c2b3866a992f18041bb844887f704ac1fd4c95807e0174048471b8a72027c26582650f1e1d1c38d4c93809a0d9a648c0190121323e28c85150d110b060ff82c0991b18c418b4c8b869e0fea360c7790d8132263188318990f07ac06a810a956f07b419b4aa58546160e2c3858309c91a9635284c0953f0a040844a9d8d520cfa54bca97153e2a741dd8ab6953f2a5c55283b9153d2a9e1c784ed06ad2a961df8a97954e2a941e28a96943b012409f4a1b8d0619f430d4a17942e28742398a1a990b1a3c3264c8387820ef45e14c818b5e16cc18a40a783fa029c1334c7f8ef21d3a544c507009a086a540c5050bb91b663bc86d88db71d443a386da94e32a04544840914e131f626a84d70c7931ee26784d10c792ab628d8aac98f31aa40fa833a98ef1a743374c758d5207d419e4c7381d6042a197c32f18e31a7419e4c6f8d2e12d2636c1f1067919ce06a80cf0ce601840124c2d89e230b2635c7110df531a631686990d112f1e3548bc685530aa405980f70765319e053826498cb1ed43934c638402012410d4bc783ea130258ecb1d09f213d45e34b1d963613c458e46bd8d7a1d32630c34b00c603dc1c24c5f85b62ab262ecbb1078a2f7a62dcbb107922aa262ccc17004a05fc0ed471d8f8a1c7262bc4b5034631563be8c538f7a1baa316c62d0c561392608c1f101d604325dac20304692ea605783b2955b080c6084aa18d460be419f4a9995422ed454c8ba895432a841de83bb15592a865e983c9154131461a581f1021a018c0768384821f07c40874a9987860eec54c4bfb81ee2fea627c0af07691e0e3c28782989b07c40864c4b865a19aa624c04b06c5311e2de812b05a1311607581f1021107162d684e50bee17820e1c1c3039e0712621c415022604e21b7c51100ae0dba620c20f187f01ec61ec6fd0d7b1edc35e4c3b8afe167261cc043027d30de08f861c986b07cc35484c08c3b010c0da813e842307e437d82108c33187433f861898671db43e286dc986309341074c2f8c860f2c2af4c2d8c8a157a106c1f904191e6e3d6879a96a30a545a84c2b8c0a0574173421383f2084a614c017001e024a613c40d022a04e2612c4f90425308e302815d088d30860f181cd09661bc43e2877a8daf04e438087a10dad1ece02383628dc71b8c3c287b2828f074c0e882a70d0e0ba20a0c57f054d026e0a380110281026604d800d01311d561a68754983f2bfc09f459b8b361a042d047558aa202e41d946398c720c52002c4e50b1616bc3444003800a000c3aa4aff823a046c0ed470795fe1c1a5fdc58907bd19ce0d581b1019e076c08d8bfa8ce319c433e867297f7080c06c8025035606c45fd47558b4e0b023a9c7790ea91ab63568752983b080410d4c1b800a0004287821e95ff1ed43c847938692306a3b2c5390a6e2bfa388c7b50e211ad635a87648d5f1abc3c9472b8d6a1caa60dc50308520d9a384c7090f6e1c4a60cc6930c1d1ca63da87068e2b1ca43d687148da71e8c3694c1782ae056c0124c1582b205540124c1381da03a401283ef08ce11942a683b2982301a411b4c0f83da0cf2606c73b0f8a1ee2605c11f05a1302604180890049301e34085e584d60a922efc5e509a2177a602c1d303ae0702107c1f9041d300e10184d7058e08e2600c67d04de0c625ffc67d03060c5a5fec06117f701940ed4bf984a60a425fbc04706cd) (ReplayFast.packedGroup 6 0x1a2c4fc8559091232e425a81e3065623aa65cc31d0e9f1df43d0874e996b1aa46494c6783c6319a653c37107c2325634384488f9b1f3425a474f8e9e193a649c003049224d2641c0eb054931ce01f8c1c98cf2ae462a81a698bf03ac10c4c57834e313e62a84b48dbf314c36f4003865a000a624c1f30981086e0f784be80070cac49a80030435278e2c482a48f9b1df43d08c530ef61cec18e8323135a05d43128309034e193c13180bd0aaa0a32001c33105da000c17e474f8c4a1d3a001c003126a22cc03c88eb03be27e426089f10d221234259877f0ef610743ba816d02de07240a8813513c6276c3e68c22988f0c8c16947cd87c60fa44f5862308a51f2607086b8800724d4001821a8f8f193c0a0c7a10ef9000e001893505020a0c3e389350f9a2a7c4be400380061f240a04c438df21dea617c18513d53096048805f0725304e35c877a9817016402d81da980f07343c54003926a000c10d4bf7802e024210dc33f03a607c443482ab0562086c4be89f5178b09f461d4ba98d222cb624684b2954f03bc15047cd855a166c4fa47cb8afe0a8a001c0030f93090c49a47438e861e1a328c12b0b7a0b4a001c2ed0ca2000a3e3c86905620aac4fa897d0f8b15fc2ce4651865619420a2c00d00320512328c8b3066219423e1c41d02d9194647581df13f20c7426089f10d221234259877d0f4213ac27486508f7b1934278864e8ce7010c339421189ee08423ddc0e718251c6e0fe871a8b43080c2d047b783c6315a154c34d05511ed634a84b28f6313c461747ad8786320a3d3c02d154d1e8e29f8c668b3b1a9c2ce4785806a30923bcc03718851d862fb86148e9313bc109420b83f2082a133c1fd04cd09960fe8264844307ec110421f83f6087a161c1ff05850d561a0835486b30d041ac43e5868e0f92373c7490dcd1d0e3a487428e731d2439c46e58e921b920e6c78503991bb63c286ec8e8f1e143b0417d8e8e05f2005c74700151c163a387048d971d1c36546c38e8e1b0a397c7470e5d1ade3bc86b68d931de436447678ef21d9a3afc7a30ebd1dae3d8876a8ee31ec43b847a18f7a1eea3bbc7bd0eed1d663de87588e7b1ef439e46f98f8a1be235cc7c50d711dd63e287748edb1f143b6475b8f8a1d6a39dc7c50e751cc63e287308f1f1e843d347458f421d123abc7ad0ead1c8e3d687228d8f1eb436347218f6e1c8237ac7b50de903963da80e48d571ed435547638f6a1d8a33dc7cd0cf51e363e3867a8f171f2c33d47898f9219ea37cc7c30cf5132e3c684ca8def1e2c26546f58f12132a378c78f0995073637b81cc8dcf1be40e646cd8dea073235cc6f1039905f6373817c81cb1b34072400b8d72002a35bc6b700151ace359800a8d631ac400546ab8d56002a58cc04b084a0d9a1d3c345074d0f9e1a383e6962b0d2465c4b0f8692329a584c25519292a760fa8a9c960b0d245fb4ac38692324a55ec51b18bd2ae60f48c6e814f14fc0534a9f83e231ca544c34d189d297e1a68ba886df0d0c1b74a59869231223d9c3490f650d961a4836486c70d241b1436186920d821b3c34906cd0d7e1a4835e876f0d341db43b1869a0ec21d7c34d075d295e1038c0a846f080c11b4233840608ca11cc20304710b3610382cc85a3081c16843ff869e0ffa118c20304610e0e1a5838294ab03bc60342cf840e0b3a169c20705a509ce1028272870b0d2c1c2438186960e021bec34b06f90dfe1a5837e87670d341d943b5869a0ed21fec34f07f9293e1a58cb4948f14146314a3d84022a22197c1ed065d1ea61038c468f27012c3c9414186560504459474f864626b20a0cafd05fa0cc416d88eb03be0c744fc861f098227c4348848d09662c243be85a70f7a1eec32640038282000c58646eb8afe167a038c10d00c22ed2001c00313f20504038832b116623ac37589db026a2af2393c03b01211bae4fc88b305fa0cc44758afd05b61d3c20082d5157a2c240988bc505822c6439384230f6a2cb43d285c880e301c457c86eb0ddf07c419f46eb91661ea449a46e182d212f63bf841d8f621b82038c33105fa24d403888b300d60cc417e831d06460cac4d688eb013605d420e874e80e322cc18e8323065626b4475809b02ea01c420e84bd149d10760ef812f08da10740d28c230dd6278c3de81510dbe0592038c0710dde1d3e25e8b288ddf100421284271632330c59644bd897a331a2d0c231046e14541524235955a0e620a0c003028224d413a833f03a607c4434821b85560ac44be89f5043315fc15241418dde26f43a782fd06622094544893504ea0a04141832b04322a0428285ad0b66086c006803f147a0bac0ec8a9f028221a210cc8eb08020bf44128a89105224d421882350432086c01f85a112fa0aac08788688b430a841518aa503b21a1c2de82ea843322cc4128a89126a08645238a5112fa0ab42d04a51854203cc0758090948f2b0c099825114aa330c5284235904a2a2411a821b001a00fc51ec935137a0e6451e851b176908d64128a89126a26f411a8a3d18e6325251ecc3b13ea311415888688de71bcc0e6474f93f2276c459831d05020c8c19589ad11d605d40ef81350926069437587bd0dbe2b0c4128a890e9e08d410d800d176a146c01f8398846b133465b82348e9f22cc49a874f00d605ba3a7cc4510d201cc52046ef93f2)) (q (ReplayFast.packedGroup 6 0x972602c153180934ae047810c9a5318a46664d258b661782116c0f3045a0a9a691c3e9088d304e0a88c13096d347e27e85dc985f16246174d17854207641754d158ab21f020a0c485028133ee1e8875f8ebe1e02654c48503ce32a267bc11f059933b60ae8448828332140a08ab8995312cc0a0864c8cf71ce433d4c938d22324a633ccb3054d30be07b82a68f93053c3e44c058be60b5a529c18903b527d617b833f0cfe1a044fa47c182ea18943e081a693f31cec35c830702920aec17349f184460a8c150868713e127d611182a713e3076417449eb864633da4f1c26913b703dc4f149d18d6e1c624e5c6af0e9926b6035821d04bd26660238b1492fb00f46058024926b00f4605809091d7075c08648b380820d823cfc517070503f60f181350f3e328206dcc53034d000e00180db01fa03540f58c8703ae06f408788b3025e3014236806b18ea31b419b89f10d160bb40f3879f0969036e07e80031a22036a1cbc18f062d065e26784db0bc1036e47589f91396274424a80fd00060e5c18f89ad18ea07c46368d1d066e33dc4f8868b0cfa27d4176897d096a1564156877f0ef624d420e82f7133222cc0a78d17032e313406d86b8872f23ac4fc8397139526f61378d1e872f274424a80fd000631d46368d1d137a27c4345867d13ea02f425a85590efa2e64629827f034e05c40ba839693a3000c0f18c2e937b000c63a89f1175212f407e810f000607c454f8d1d066e25f44fa82ed055a24d417b88b31332053c68b48698ee21dfa1bac37507c1209e60a82fc847f292c11f8a52904b04d40d148238eee1df233ccce506ad0e5e18c89ac81fb21a433c800303da0cf43458d0313ea0cbc4fc8ab705da31d44f88ca905620abc49a897d05ee2664459814f19da26f407e80bd139612242ac8ab90ef61df43c0875b0eb21b4c1cb40fd99da26f4157897d13f2000c4ed8ab90efe1dec3be8781083a1d6c3ac86d301fa272c2ac8397879e0f341a8839f17f627442b880e107a6040c1b4806b072d03f607e81010d7205940b8812f037919e643488eb104a000c4fa86a7067a22cc0e7833918ea27c465488271046319c3bf877b0e6a19e44be8c3b19ee159c4d6882913f119e63ad82ed0d4e000c06f82ab126a0bdc4cc814f0d7205dc0ba89eb135a18ec18b82bb0f520b5c23585e70cf20e7c34483d10afa274267cc57d19dd319e5d489f90ace33e4258482590d2000c63a89f10d2e23ac65482af12fa0ac449a8d15017a33dc4d681751396122c55c8c670ef6349418f81cb01c227e44e8869d104a22cc19c89bd05da33b267bccfb04d20cf40e781d319ed34561588935055e25f40018c7513e232a469189ad02ea272c061848b18ce2ae418f877b13f2349434e80db01c203fc19c89d11466162468a4d2399f6348c693c1d3067934960018175063e1ae44fc869d11660ce40a782f71331348e67d826906720a2412982a09a431db43bd84b69a3f0b140124d1d8d4e31b268dc14d02960b04359c72b0d6534661318cf382ea33ca68bc06b02d9065e4cc877d0f421d643bf8735000605c40bb817513d626b418b82bb0f520b5c2358677073e193c0cb83cc830305fc0c080249a2b095c1534cf3863e33ca689c14f02d934460f88c709a1f06140e0475d8eee1d72686c17f027606fa3cfc4bd02dd1b2e365879e9a1717f43444d098742341e2bb83d09a0b18d418b85b78b6e1a22681c1ed1a031a9c19e4cff8d5e1bf267ac681054d32a600181e9185f31d44f8454f8a9e09ca4edc00308da11cc61781c0905307845d4855d863e1572412ccf513f2122c55c877f0e6a1a5c06180031052209434e833d067222cc0e982ed05ee26640a782af12fa16241538ca9043a089c12989ad05b205d42f387b70d1204d431689db0ad217641ad850899eb122c55c877b0e760abc4be80f70b1232a44d6831f19e933f634884b499f709a433e86810632075c6544cf9800611b423a866f0c5e27aa67bcca90d0a0c6267ac48d02ea189463387c7017a1554001828f04c60abc4be8269135a05d4679c625061133c623587a9062d33be353859e8f8701ac3e140038656000a676c1e900ea33ae25b84bd02d91f1e34b87c7157133a6035821d04b9339e0ba81a718a61df42584ce58e0a1d42671c62907421152670c08901a6043a66fcc1505d13376047810e8e9f038c1e94003865a000a2bac63b08d5000e47589f9178e27c43a789f5000615d266dc287021d33662b284e499af034c066802499ab305417147cd88d611a41f484aa8007123434881e300061a9c0f8833f0f9a1e661408259021d15d63a788eb13f22f1c4f8857510d117c62f98153087515d6246869103c60c744138823064626b425a855d8c4a05d4246869103c61dec3be873b18a61e841848307034a069c327864d0f7a027c29c85a70226030c2ae87990e22319437a8265058217c42ba86f88e9f23ac4fc8bc713e21d3c4e54cd38be20b023a7c48d0d22078c18e85590e9e12d2668c04301b132a613482a48f83193c65487c0999f05ec314830880070cb40014ccd82f61152665c2730519331e131828c80070cac5e389f113f223ac0f18002998701745da4cc1976a0baa649c7c70969000e64986a700060824348848d0f9932fe27f835e997306142344cb58a360e0a649cc93139632d434e89f513e2) (q (ReplayFast.packedGroup 6 0x7640844c438c52310a72bc6810d0e1852651cca3096d395607582a09ca72c5c1e48a8e8dab1b5409c4e51839e075c08446bb805a0e3c0288e090d7601ea727c1eb037939360a88cea9397017c1c0475193960d52397c1eb02111b0e028874b0ea21d3439486c30d5e1cba339c2030ce51eee0eb87ba8bcb35dc2f24d6b8b0635aa609c1e7182513862fe84e08b8f13c42e342138062084a6f7c68d1bdd35560f18d5499531a446544d1383ca344a5c8c1e31721392e01a820e9a13038c6844ce382f6338a662c201198935d6353833e94ef056453b4d618bfa35d25d4c31f1ac11e9e0f18ba886830d043d347a383fa1e8a724c1cf03ae042a286c50d0a1e2d0a00ac013002a3292363c40d0d8d29261278a489c8f027c29c826488af115c1da44e189c6138460b802506f21122125c4ed0072092a676c60519d91f1e24687c685b307b416c42d78bde0b5a722c0ad01520a92721c4b50ebe0f4a720c18508cd07be0f784ba85df01e41778d3c9c7f1a1c34285bf194938f6033837e9c77144c1c04ba780c6076a53bc22905d129ae53e81011551299e533838d14ee29aa533cba714cd38e612c809894cf29dc5334ba7871e2e9a71bc50f043d38d62cb89f694ef0e2453b4e338b6e0b4a718c0ed03b52e4623a84b2970f2e1c1e283bb17212e1e5c583bf170d38be2438af09c5b0cb46884e2b8b021392714c0e10ae20f4a713c6990c29389634a8bd88d8f00d43634d218d2a079c69084389c471ebc30745dd8b66177236bc0350dae083a480c90111fd388628282531839387e34a8d4898d7096404b478583f21e1463587a29c3b09546c14e1b84a628f270ccd87041d092e125820e8d771ca435d4211807208426dcc0391b71385e3cb87050419379e20183b91bcd01f6028807c9c2b0b6c1674e1389fe1eca708c2810cd5383e11d8a3c8b8f190c2e3470b852a1c2a706c01b027d36b66d6820e9c17047c09f474980621d22561c507158538262878051048a087a703c6dd02d91db636e876d0875381602e80969c07012c58a4e018602029a6ffc11f05a5375e12c8c72984f13ec6eb46c78b4a1b1c61346cd8ee21b326fec15103ce1a4437084b29bf7271c46e8475138937e627f8b18876f02e42a883b69af316cc1694cbb8ae203846034359807235e41ac46c79976172a358c6c70d61287608f8a1c8a031404639472f8a5a1cbc03d4df78a8a0eba6fac05f06fd2406480847311f937ce31d818f0631233663a88cc9be3080c100825a996b01a465a4def890a17143da8ca30c1d37b634f861a9397272c2964deb85b6300c1684de980ae087a3b3c7670e59379e2278a0a8427066436b82129bcb15141d94de383f21e126f0c4d51769377e2a883b499ff33fc10744a3894606142554ddd830a11aa6d7c24d1b5d0f9612685a502320f946d74ddb8c6219aa3b4c1f90ed21c143c24d3f8c0a34fa6ecc37d070a017c1ce4dd78072084a6eac26f03160c4a385c21f056e1c8c3854dd3823216ac1f34dab9b561e2a6e8c4fd0bc51e7600482c28e5f0abc10f40a38f1e1e7202ac2c30e5e1bc2005c1fb0146015400546d58d561b526e7c729043d37366e482cc9b9700ec6d04dc98022006c06c4dc7852a0ad23d8c5390f6133961078ce506a937162d884e48d7b00b41ab86bd00f5370e14882890a8e09ca6e0c4d50ad5176e27e85db09b615aa371c6e302d136fe2a28a5e9b7b136c2ee4dbb801a00640a14db98cf2083a6dbc2cf059a135c00c82389b6b02b413941bb83760a2a6d9c09f018d36c626a82389b53154405c827287cb36a41f24daf8056082a6d6ccff0a59318e1298c629b57038c0e64da98ece1c0a6d3c6b70e05369628d80690471368e2a28a889b43024c6cfc01701b1367638186c90191366e02f8382960b140c2118b049b3315142b54d9780820d8a663c0bd198d156e3cd855a9b2b027c0644427884e06dc04d4d938036050a6c8c3df0709363e27f8d84961f140c5874d8d8b5604641f24d8b8242050a6c4c2130b92361e3c787009b0b01041b34d83807e36062828c1c9aff01741184d7d8c4a1be26bdc8db137e0c7c4ce4d7999ca083a6bbc20504060a8a6bac3f70895166634f85988b6f16ec2db464f8c4a193a2f2c025196617926b9c035041535c606181e1034d35be28187b29adb17442ec85829ad70a94153826d044e13926b4c1d307bd359e2a3856a9a0f038c6834d658cfe1a1c2cc4cfb8bda054421d4c3d83d2038467d84b680fb01f461e820e9ac7039c07480249ac305d431283069abf0ca46444d5d83ea12ea6adc60305d5356623883a117a10b66195833c82a717cc0a982d89aaf07c46a7c2fb1a9d355624681a6887305442f684389aa71cd439f4d51892a1f02108c6f50421353e351833e8f830c7c3e04a4984a209245244d15863e34526a6c4b71a8a1ce639c87869a97305c2244d4983c605dc23a8c56975b0bcc5d64d47982e111a6a2c2f3029e17bc16c4d43883611aa6a0c6250ae21be269fc15d089534f60f3816c97b317b43074bad829e34ca094ca970f5a2eb41e48bd8824b04a409281da9a770fbc2534ab397ae2acc1de8bbe9a7312242458471120934de1f484429a6b12242458483120134ce34a8ceb83ce33aa0c1c18303b50dd607a857d06e934c60c183189a2701d46894d2f8b1203dc1f04d2d8722) (ReplayFast.packedGroup 6 0x26a2656c54b016a32b26d5c1f3188703b4085479984b2095417440b5816a152a2a4c1df02ea18942f78daa89b31e6436f80cd09b2152408280d5020e1a0463683231dc630245e38189024a07542b68687088e39c462145498a921e66738881e8a931b7c082810703b603540448681183e1bbc6368799064638b477184d9019a023c07d823b1812305c0928123178e15b473882b90e421bf462180030d0a3ce42a48a5f13762c8c7a28d6f1e8e14941074f47807200d456b4f458d0a1a1c2df8f4309ce38aa7a1c20d164513661a584d8869f1a1c1a78447194a0fdc27046df8dbe1a0466d8c6c9e83144c1c24f3f8b2e2e6279ec6850d0219ac78d85e09e733ce42354f3b8ab2324a26cc34d09b20f7607683dc9e7311a41f784aa9e4305d462746df8dbe3c8434080691dc63c4a799c68504f60c5c2a54f218d020974790810e9887000c7998c428dbf0e6c36f4f3580a631060158c40988727bc4d588e913d21a546214c3f805630fc105406580ca3c4a36fce2d0b363cd473889bb021e1a0436f8f21850231b236fc687021e33847748f390a260d2c12e86df040601a465a8cd7088e0fdc1f685df1e413ce61a5836306c2134c10b825d00d232d466b83ed088d3cde09584469e6b166c73889bb071b29f41c68bca9e6717b42f789fa936f26fc4dc8473136d2d965b2829516993cc60f88e309e5f0bb4377454b8a9609ca796c17702ea269a795ca7d071e2ec2794c16315c93c9e0f580d50211069634b81a49e4b144c1be4e5983a2396278bc4cd1e2d3c8e789825c9e43097428482031c552ba656f8ae907762b4a78fc6850d0217443354d4b869e352a774c1d11dd13c162d98f049e3b0814100828c9e371a1434084990cdd379e5e78bb117b6379c5ef4f19851e0c5c13941a983c606a278bc4cf0b153c5624a8481142913764bf874f13a5136626c84dc9e271a143408f089e2315241d94f0f8b662a02786c0ab0152076a785c00d001e03e2031c06307013c26647823891d7073c4754f07821a097407482389e0b27d421846e385e61b8a781c13509261a440d24ee783a23b9a780c6850d020c9c3358d010b66073c6464c0d981a193a77fcc2b0ca2112a77ec4871d81310e6218b909df703b469549c5891211cc4e24ef985e625aa62bc48b18ad313e2468c4f1aa9068662a81a083471df40e48c5303451b8e34686e29def04d446e46e383be04d42e286e29deb04d44954ef382de193a752c14f1d491ede24587b69a2f081410182071a2d37666ec839286d70dac25b875f0e9d3bc61f985be8f1b338c314878c8dc7053c2f786e29ddf0a64776c1750d713bae17382e502b22ed2774c1d902193b9e0ec810a935b1a544d6472d87d6111a30fc1cf0679137626e858a8967026c568443987c610e203dc1e71bdd00a60f385ef029e1a4c24684b30efe1dec20e87351afa1be40b482d71a8a187c098802905860144293807b0d821cb2772c203040e0b920d2c1df09661dfc3be841d18a606940b4478d8eee1e32771c2f70ddd38ae2c28e2a83eb07d46a743c9970a2dec1e48a929dc30fac0adc4470886056c1c0434f869e0d2c2214edf82ba0bac61189f5840e0d3c2de84e4828f0bdc4fa8223028d26b674f89ad1759328601d80968dc3079c09a86e119412f660a88d2117b2103472e4edd8c5205ec2294edb840a080c72a436d83ce3b1c3bf8771083a17b40a8843b1a6605a41b6802900f53b661f584429daf13941f58c229dab1a4424484ae9da72d2414a8b5e87132ec41c48bca8ebb338c3ae8d0885df053c1774ed1986634f2767c13511a53b360f3814f1d813b2e0a78ca89ccb0544654c69119d501c6661807095fb092457e46df94ce399412e46b183ce37bc2e286771951032635880c882cb1b7c0b246e38dc6183a4fcc1750c4a27e2764c2f710aa0e345d64e238bde35f23dfce230f7d3b1e34a84b69d8b07d43524ec385da0ce2760c6e109613afe0ae82ea9d7b23a409a89d89d7733a45d64cab995612d275cc2f90c2d3ade0f381e510913ad634a89649d67235c09a89909d6327bc5d689969d5f1d4c0e34ead8da6040a755cc3302d93aa60e487b6949709441248a4a9d4f053c16b4ea585760b5a751c46908c606246454ea18d2a3a7e0f38d4c9d3b1a5c25b4e9b829e05a274cc697095d0c4618881da9d2f0dc42c54e95982a0b9c749c12703b53a460a78e8f8d2e33aa53dc7230571190632086f8946f3a3c53d83bd146d3a3e1dd8a789d1b063c0c383fc9d17396c1074e8982ba0ba272dc6ff0e460ad26e7cdcf0df5339601c8ce48ab7156c37f4de99cb61bea0e3c5111bd105be2368d5c82d705bc0e3816a834b07240d24c0782ea189460346b782e61ada0d4c48d0f4e31540d44e87949e31841504e85870203cc1504e839cf201a42c48e3a9d03000c41882f310a939fe001899705e622c273ec041012539ee0768c4c9cf301a45da4e6780ca399a383c50f1c121c1c2964e7782a2053c4fd4e758bde37ba739c69503d20f4c3af84b69ce3165c5f04e6f8d021a1c30d4e6d801e005c04b4c078bde053c6034afd84862bf2735c05d00b60baa734c69503ce12da384c14f19d5087e384821e8ea71c3c3a9836e9ccf0b7c11b4e6580d20e02731c59716551f1e31287c69cc306e404d4e5f87c6348272ec6e1096d396e38887a29cb3)))) (q (q (ReplayFast.packedGroup 6 0x7444d782e702ea19446098d3f13c905862b686950afa274c61e839f01c2079c763877b0d0a2734061848b074234cc0d189ed02c21ae40b887cd08d6397c4f2429b89b2000c43588390052163411d82b90e4a1b0438f86ad0e22079c340857d09b21a1c4c2877b05360bb47408339109e217418e832301c627e442b429b8afa213c42e80e303ce1a544c2877b0eb61c74246823b0ada1a1c7a483d106d60db41b78d4d0536215405382f7063e27e21b5c3690d2a079c340856d0d0e3b241b58339067e26b4430832303a23bfc42a489b80ae0882014c68105b21364340868700520bdc19c833f153a0c8c19681dd03a20b9c15d8c0d1136234c15788e89137000c44d89f713de26ac40e88210aba261244dc2af12fe226c596896c981b20e4001885710d62194596cba90e8626163468b2c8d6f1cec68c402989b208ec4c2831d06460cb401480031e661adc4cb82af12d51ade35b88e912f626ac4fb8175181a1ba46b889c88d6f0abc46982f3055e1a4c0f286b711363574236897101863452014c83110aa219c2b6802899931564327402980063a04014886510721a4c435884f10ae30343dc85971de500a65d68839005221aa606c7310e76351414a8cf296e73034679498598ea1a047618b7311362dcc7998b7300062614340833d039e1a14664827906321ade0f48ec70ef61adc4cb88e912f626ac0a780df1dd933260f48ec70efe1ebc39a877b0d020cf40e786950d0a1adc4cb88e912f617bc0a78bad1d4e037c3078e5d02020aec35c85c1062e06547a28ce696e7136443284d9130a3a04001823b10621a0419e81cf03ba1a14427886716e609e418c8ec70ef61a5442a883910ae053c7778d4c96e71a0419e81dd1d8e1dfc3d786950ada215441c85ef175a3d643074985930a226c4c280031e663c841768cc90d6e265a4c2c4d910ca3d8400148bf96e22ddc1dd8b7288731a0416c84388dc3038406f8984887322fc21c8c750da30a1c2cd443988721b8445746cf8076036221cc8bf1d8a1b84473800309b222fc7b285790afa297c3708685017a21940ef87df12f2273c4e380df1ec601ac01d810301b21b4436780ab0ee21d6c68489e70f9a11ac21c89de9ec71a047b1868113e61a34342856d132a3c4c0a7825d0a920a0413b861f06313d962b3859a9ec70bdc19c828104c122fe34082d90dc2136445f832d18ea226c1968c7510c922fe37088bf178e226a45fc4d90dc2000c4328c75064602f46ae846d1062219c45f88389eab2e044b9c60d17c522662a0856a8dc33d5434086e10afa000c34a80bd11320ce4140826100d607a425b87810da6040c07080df12e5226644c8f630dc13d7640b88150aba2682711c8d71c46236244cc2f705da3d540f4868105b21b842be80030d2a02f426c84b70f021b4c44c806b1eb93d5634082d90dc2000c05e84d90d0a166c143827f0ace0cf40ee81cf06323d527b1c2850b353d5641c885710d60c7c7aa4f6189b220c466488549ebf234c4028801105225b220bc483082d22660f481031a66038406f88989eb7096c02e8f4a9d5b085c1304e118d0a1a041428e108dc3000c05e84d90d020b643708339067e0c74191832d03ba339c7aa4d338d2a12dc699878103963ab2370c6e105da0bdc7ad8f329ebb1f7c7914f5b8d020b64001868503d23b1c3bf87350ef61adc4bd899711d2037c0a78cc91d4e1ae41408277057605d418a89aa8d6f07a4763877f0e6a1dec34a82af100a2004469896b029e2eb474f8ea71cba03fc036806f1c12044c35c86b70e1d1b8626c800310620bdc176868105b202f411d86e09eb300a42e08f4510d51b860f38ec70efa1d6434a883910aa219c42d814f1d3e2eb4291848b0dc2014429385970d7a0f3a7abc56909c93c86130825b00ba3c4a760c7a10c95332634a8ebb1d3d01960328cc90471068e0f384b103463b02673c69519ce27dc4d58f2111d1339e15788d312da339c4bf4f558d2a20e442b8f2110d53d4e6e48c389ea304ac1fe4d71892a35c2673c48d19cd3d2e01d80929e931a447214f47865a31da7a2c6850d02312a3c2c2950f093cce4588f2f855e225a68ac8d312e225b468a897e917f1a4c0ef886b10b6345442b489b92f20abc4f74833913622fc15788329e530a2c19e80ad039e3cca769cbb117c20eec5e74d9f824210aa45cc013003a036245bc33f03a20ba2444ca7d1e522e023f0cb231da62d7c5e78ae50f0a2f8a3efc00d1b3d1b7e4b78859055e26ea29ec0170a9513665e386811dc61b7c26c853d011e020c451857d1c76166c2b28d97071114f636f808f010613642be8e3b00d614f42b28d9700060e247a389b88a7b166c26cc68105b213647a586811dc63d2426c85410dbe023c07d823b0ada3d442c5850b1e5e3d1444488c111721f8444e87df116e22fc45d85ef0d2a078c07184b70a4a1dfc3bd87af0eb61be430783d10b4614f437a871f05713cbe3408f2e9e8b1b7c0478f491e893d4607684d90d0231b40f88f4f850e042a7a4cf4909b23d2e7a58dab1e2e15047a6ce2d0ad53d2e1438c749e931b7c7a4806b0d02000c7718eb09e931b7c047806b0d02000c7718f490a4e26e27a4c5271e8f2eb44c54cad89fa15aa26cc6df0d02136463681f10dde0c8c12c828d1dce32b27a2c0030a4e228a2a4c8e712f227cc4e789950a92) (q (ReplayFast.packedGroup 6 0x386627c8e1909b93d7608a840d07cf16941f34f5989fe36627abc04701b1131604f84c49b9f062409644c59b9e1314261821f843e09926e7c20f08c21bec263871104c911866e7820e88bb118422e842c9ea313a412485971d153cf62eb85cf09c9161e2c386889a6f32942cf4d2b83e234aa0c6c18d1a6d3b0e01d8ec29e730cac6804ed989b6178a31dc1f1066d063e0c7863b062d36161c98d8507350d7e281835e869b0d3427e8ed89c1b012c1b34d37831200924fcc00f1c190eb61f489f91a6e1114341860103aa305c27283ad08d53cce0eb83d708d53cb66cb810e8aeb063c2ba4f218c6618dc2724f018afa0f7a77fc0ed07c10d9602583649dfb02dc1da4efb81da321a779c047015e0362777c04518393bb62a1854508c53b662a284e498d700fc6354ec980be0e4404b4ec7820e38c2761c0af00493a9e05680249d4b141c1b14e9f815202bc1ef4e9782420092744c5ab05813a0e34e8338874f14dc1d348699d3a21a421d4e7983e23bea66cc56119b1377e05c8dde80f301a403c4e5f83a60f8272dcbfd047101d641d8075111938be451807310b101e628d838080ef01e403b88309c4b18042244d8989f23622711caf515b60ee45704da781e608da6b8c5c5000516d62dc85b50d11112e2fe86890b72112a6b0c419197d35363a482491cb534ce2d785ad0d11346e28285e29a3304ec09e8cb29a2b17dc2fa84e49a13158c7ab49f1844627c413c825a9a0f17e430a4cf18d461bba673c5d51c4d328e34b81e9096d32662e68e2698af10fc033838287f317e4224408187f211aa03fc081000201fa61ec37d1e4a309e28b8688981b1aa416c4c05899a30725eaccb5054e16247924baf9aee0094659805d054d2d0e2938932965b135c0314aed865631b256cc04b06c12ac633e86830c292a5e34f859e9507369c10544a38946393c2554a2989fe15aa3f4c34b0fd1241e5148a2d0902241a510c4150cf11b1e27c86c687a715541e9472d8bfa1cb2505c2f31d4d27e62fe8ed88e9f15dc3a746a18d4231224c7c6051d11237e28d8e78904b055c6b0405583fe015240bc14f1a35205628a8e828fd3144c27247e5977a2ac41de8bd48fb3004400c80968f9b090c59c47ad97620f1c554474780be38ea3a1caa9179e0ef45d8473789fe365a356c05d0d591c9623f848b14411c761218b348dc3145411946c184a2297235dc1e3026a3bf2359c40f08062a0a2a4c2950a9119e661384fb007219e2356c515176919a659383bb163d152612286ba89e7169c2e544dd8b4a172a126cee911d604347188062847f08fc122824d15f513662de8f50887300d451f43d389e62c72029c05300a22d0a1e8c75f1a0d0e5e23a8a0a82b71a1c289815b1e490dbe576840915b10db627d8ce486d704d4717432983be2092183c26b019a0a3217fc26906520a2a14dc1210b7d07363d3874319e5068e69184a682fb062479c416189fa1772094c5131d2d02d634a8ca31c49029624c8668805307a40d1401f8d020b6400f4023952e04a43d683cb078e2eba00fc029014a10e42b3832d051e058463a86851e8e3c742be857b0af21d54011854b016a007c2528f1f09c9008e340832d067a073c19c82f718ea159c780817d191a008c16841a38186315a0bec5671e3a15ec2bc86850652058464c817d09c902d621c85670d0a058464c828f1e7a02d42d8846a82fb1a04342866f1e3e16cc1cb84a482c3085c2b28290814b2f1c0524117840a080414440a5814a22bc05288e70052029408b857d0dc227cc00181e50d0215b4343816105da0bcc19c833f139e05f44ca41618052029408b89f30afa1b8400181e5139e1a34340856d0d0e058417b8339067e05f618e832303a226a417381750c4a0aec32883070e821d1c0e683d302a20da469f89de82c31a14340856d132a053c2a48323067a073c18b82bb0f523a9c39b8747039a0f440bb839f08d6279a08bc0a509b22192052c029014a045c45a857d0b1a22143d3877f0e6a123434881e90d021a142b68687114e1f643ee855d01c2390c450836906460ce419e82ed05ee073c0e8889f062e0aec3d48c05089622aa08bc4d91061029614d800302c200a42be81a303ce3b1c3bd875b0d2a15b446988df01be30f41e98369022e235c17980a4822f1a042b6868705ee0ce419f832303a223641738d7d0ca217b469f88e2814b1fa43f281e71d8e1dfc3d787350ef61a5446b8e230bde053c74f8ea705fe1be430786b90a1e169c08b86230c42170c052817d0de1068e0f38ec70ef61d6c39d86950d0200a42be858d0d0a15b434381a305da0bcc19c833f0646073c0e88f5f01be3d7461e83d3073e0d141b4836f100e15744c441a383ce3b1c3bd875b0e761a5434080290d0a15b434381a301c230f41e9839f068a0da41b5836d05ee0ce419f8323039e07441b7c2e7057619445d48d3f08d626947968c1286db15b434a8c3d068a0e7c2c68685100e26342ae83a11312264c191818f19e10dae0f38ec70efe1ebc39a877b0d2a17bc0a78bad1d3e3a9c6be860f0d7201b403781fb0b4e045c16181730d65068e3bf87350d0215f42c68685102a205c2ae89a106460ce419e82f7039e263c752831682c323b4001829b0052079c763877b0eb61a54340857d0ada1a1c26e89d306d203840b082ed05e60ce419f899b0646) (ReplayFast.packedGroup 6 0x1b743988f870722059c2f683871a8a143c5918e170a5917ce21682fb011e2c3421682ed0b360da403588b102a221f475589fd0be61db243ec1e703ca2f1c43e4b0d885a0bdc216882700662c6c7c382ed0b360da4035889312ba2c3417c8eab12c92c6e75f812b8256308a586c1e710d1209e12b88de8eef074c34082a48ee70eec5be476f8eaa0a8a366c3ed0d991b96101802100651b360ab8f7c875703c41d545ed89de13b42748b1a8bcf17342e984e4885b10b411d8bc702ce0e441c38f73176213b45918be119ca36e462e8401095610ee1958ab6885b10b402f843b1f2511463518f6a8877237c149842d02ce166c7c6803b1ce217b41278932885b2f1c1a5808b011e07c4377867f0d021a74351842d0406237c55680eb153e320c7228e951d4d10b604581670b360e441a58f870066006c0108cdf1ce2023c1c38c7f12ca257c4b3893f03ce17bc1798def161a0c845bd41678b360d2c100803f104e059c0478e710c761bbc33f86a3085a237c7c3803318fe259448d801b19be24fc179827516a110b61408a9e875307cc085416780d6017c1c8803f104e30cc12a80331ce22e042cd886711622f1c00d82010b360da41a581e513de059c73f898f028e335466f82c50cfe0cfc0f681e511d2000c4d589e112f605d40a88cfb01be1b320b3c20106d20d2c30c8a1b1a9e1a8c63d850503da0ce430d843502a20c7413a832d0bce1a1c28b8d15070a10ec74b85530ede1dcc1d487770dca129c0b3812f085a0f8c47489f7139227a44e2845098f71a8c30d85f913c130ce01f8f8c923b2ab4153482780be00fc12c8827012103be07780b703b5209e48e8826886f05440b68c33086d247654f828118da09dc3408c82904f09644138c728edb1db40b6482784b200fc02f88270121245e48b82af108d245648e82af1095211648a82af1089209e0f8805f04b2237c019801b1f0e360c01f820107220d2c79b8c7b0cfe1a8c199882705fa0a3c17581051d2531ee71681f1099a166c19e828106463c5c63d83851f1f17e430282fc9e2f3e3c7c54c7b8042006c008859b069618544138f171f1e294c0858c7b0d120f547c84f8f87ae03b47c84f17899a134426783851e2e111c34483f50c793cde12c8c73099e1334019801b00be09dc13a8f8f1dce39246368a9f03e2042c076867f0cfa0e1479b8f189f2700cc00880909f232a644214f8f806600447c6c05f0121376e34e8dda99ab008400d801119a933fe55b809a98ff023c4494795961200e467f43558a2e17e41c2403396922f842cb8f8d09da3e1c1c3850f0a5a1e443ca87110e5231fc0038391070e2d7c7538aa918b600cc1aa4c1b8f221e5c39487051836083a753c20500be0d2c01d8ea69f1b0e445d84007852a14e471b800704c9360e12c8d8292232a642cd8e711391210e4a78911055e210a7c5c1f102153e262cb8b4a9f0f090c5a44f319f0e0bf475f8f309f0f3df4798cf3107092d061218b40969f090c5a743f39dce39241f94f858d3e34da69dcd3b09553d860be84a69ebf136c7b04ed786960ddc76b4ed183a60a9a6fbc0ed01ce0eca1f9c34b06ee0dc427285fd07ee111c6b1802507e637dc05d4b5196a22cd21fbc34b06ee055c22383f709c91d4601984ed0a1e1d4257cc24904862be234dc69b0b3d0ef61de8bce994715fc00f4b099ebe2d22434cbc712bd1e7614880ad05150ef61de8aa88e8b19fc343859e8bb7159c145426786021e7413343ab87560f7a190c4fb1b71092e1278b231ce216343048bb112e6148c1b6824b00721c0c3808c7f0e8a0d5c20085db0c7e19843318bdf172a124419045ed9526353458645a38b4621a42f68529107517b602f8aad11be080c1a5808b03e22a7c0758b09149e17b479c4b0993b62a7c13f8e7090d3017c55688df04060da41a5806b10ce24cc04581f1153e03ac4588ed113c2308c2f6c15d024a3c3401245a383d20da42d182b1161224b42f6886902a22232584c36906e224a4714875b0ef639a444645a381f61a542d18b090c4f0924591460b8d4e1baa2d1c1e91266166c353859f0ada15f4494856701c2390c4938489126d084634a82b1055e1fb43f8890b13d6248c291851f0b26328c5d88be31ce21dec30585010df22c8c31385a304213aae0a88eab19f53b4617a81511da233ea7c1c57d1e813e0607582a69eff024c01f825a9efb17e42234f7b8d3e1baa683cf3d1a0d3afe3028ebe9ec309b45524f399ec2293a76cc00f0121352612185971a921c4c3908dc69bc30ed46f086e99bbe276c1d846b7892a1f040d385550dd21adc14541a782ea0c7c0d34e97899e3b62665c00f007600fc6654d49852a391a3a0c32d06791bb667981750e821bb408580bd1aa92ace268856a904707b479c44578866115c21843ef83120fbc23246758a060d9a325c03d1d2d170e0a786e688a305dc22984510cea0e7c6a480bd07862aca25ac5c30aae192a22ac4b5104611527bcc32318e93dde35383389eeb18c463b4f73865a3a0a664c68f19913dc635386ee9edf1b842cf4f6d899a135c2f14f6b85f217ec30d4f69938635c44e64e8982323a227b3c4ef04193d9626f8f1c9ec72f845e783c31551137e26f84d30ad53d866118aac9ebf143c2964ea5807a050a2afc5390abd284e4788a13091a2832026c04d1d4907f60fe809f0d55))) (q (ReplayFast.packedGroup 6 0x17e4151831108620f8c4998335122e3adc21b4311862224ca1ecc1d906961844085863d1e7a0f644138f7d1e810d36191827d0d460a8422f83310c32186c7378d330bf20d346c8445f8d460b647b5833f08be1a1c2a083d486230cd41888845109a2124781883688bf0d2c31e85f90c22057c1c281db07be06442a2845708be162c499463d8c2a042c34484fd1a663c8431e445d802600443518f6b0696133426b851306e60ddc28b8aa50d123c2c0af861b0c2a31f419885e308ba076a002c05f000207c405886a3067a001435b810b0d351ade28b838501da3d3a34dc00101621a8c1eaccad0c290016000842d1f0e02c45e386a303e20cf418e855506960ddc1b885f90c2a13f40858aed06461a6c002834f8ff61ffc3f1824b0fe9042e2a085430d1102c62168f87016224cc000834f0aca042a1a7c42d1f0e1fba085c3d50216017c35b808b069d15de0a782f31a790d3e7c58ee701ce0d3c67740e381c615dc72146b79f0633ba1eacf8d070e0e442168f87016200f401f8b2309de1e52085c727016210b47c38001021621a4108c2871a39042e0008287085a02c47c3810b1a3a2592085c001050e10b40588f870216347463f410b8d2a12b40828c8700020a1c216810b04fe041c14280bd01623e1c0f38d011c5a246c467894f12ce122435b8b65128237cc253410b84fe3952058c42d000208440588e5504fe2a7a058c21103e2022c5e3842d1f0e000402f806b06d20d2c1ea863b1a220cf4176867f0cfa042c4b0896311221fec0588cd7019a035446681df0dc63aac60b895a8dc7077c755895b088e2c6c1f6893d0dc62562085c003085a3e1c085888c81630d2c28080b10511042e10881f107aa0cf433f863b05da3444045858d085a3e1c000805f00d60da41a581e71d562eb43b6810b0c760d2c08b8d630ebe0bf23b6c1f1020a033426f8025024a1d7c6a3893a8ebf2c6c49640b1840a09fc724810b0162358c6e18317058a0bf21eac211085a3e1c000831d178e15547168323065624dc4918931118a092e312848d03c6324a108cbc7085a3e1c000855504220f54125831d06460cac41d8311855e247c48c890f0f8e230a125c211085a3e1c48a8bc704960cdc17683108b171dbc4224311885a3e1c02f806b06d20244007803b007e0a246e183351d6e162c1b88f0b0ebe20d475f815d06211d7e1578913123238a43af8e68866b222c157882e849708442168f87122a00041c8838700be01ac1b481dd039e0744048800f007600fc6e1876d0cfe19f419a831705d21ea4223824b0b151db62c6836906720bb42c583711bca1d0c421458b922e3aac3b682af11150f562c68211085a3e1c000839100be1a742b1832d1086024419e800f002600ec01f81cf1b861e5c289858b07aa1d0a3cbc6310696341434485171a110846216800104221a74617805f1ee615a42b1832d067a074c15386870a263d0476f82fc842310b46178bc71f0e0da4108896912c6255c4268e290eb61dec7348894842310b46178bc71f0e0da4108884b12aa25842b880e103d23d242448950842310b43cb82111636308c75f85bd13d60b4a41ac83d10922eb4417421185fa0842419ced1067908461c88001085a3e1c3cb82110bbe347c39681d103b20cdc13e82a084232f1c1084797885a30bc2c6800100be0e14374c4cd1b81084641d821112611a6e617805f0696022c76d8e5501d609ac15380250d0e0fdc7a0460b86ee168e3028ede885b237c305869b155a10b45e3869d1ed6000c3cb85a28d3715fc34d460b91be182c374482789fa16c42f146e98dd2293c79c8aad11be27ac3288c2b05f2000c41385a3978e168c4f74827978e10b43cbc5a310ca0ac449846e980be10b40488011193a000437488df07220dc45fd85450ad632b4268845719161dbc3c8c9d912560ac442f476f976e2f8a3b6c82f1d56211a374c05f085a3b62372c58309ca151c152442d811e237c2168a9e8be719f42df442d811e2ab446f820300be0d2c66b815508590c1e2a085471905059e1248b2880671a442468b728003017c1a581670dca17cc000808b00660c1c012442d80be006c075808f020e294c0928de117f63ce2019c01b0066000404785f3085a1db428d8abd1cce1dbc6e78f390dd22fea3b7c5f3000203ac0f881248edb39c4000808f0b363e1c49940338be60004075808f085a017c0198121023e046c08e876d054e144c798476d811e3ce47638a9e806717cc00080eb011e022c21686e500be0d2c019813f0a36399c0c081eb03b507be0db81ee8bdb30bc788876e800317cc149842d0722059c2f683870eda08ec12b80331ce21e440008b230f2b1e5459f8ad30a1e00d46d6400187220e1c00047918be60a4c1c881670bda0e1c3c88ce5167e143c60d852c8f23059c59140018bda000458b8b271ca637240db83c51649000658487910f2e1ca4382820f000200e471b8b3e8edb017c04880270be60a4c0b38be11ea22c8a3a7c4cf1b791c9e02f87268be739c421688271f0e166c499842d0b360da404785f30e9e22f444e883506e2037c5e382fb117620cc46085771ce51d3e2f98b0d085a0bec413859b0e9e0dc4513876d13f51d3e2cd89970b36023c43e842d104e0bb41b4806b029e05b436e875b0eda261c3a78a1e8edb10b4176859b011e21f4035814f02da) (q (ReplayFast.packedGroup 6 0x15d23e7c9c5138e11f44f345db9e2a239a0fbcb0903ee045c195858d11723d920fbc1f7022e0c8c40641f790062c343f3881b0fa6207c2ed81f710561f3c4144b0d9d8a207a584c32d022d2be60338ba681eb03d40124aed8cca16c47468c8c95a7110c67685fd05a12a0e317866a8c47188c23986f90ef633f23aec1f915051d4e02581210842050a299c7530eb914c62d985051af20b3c00882231839130e29984c30a612a962898c2686930d247c246e586921b92216c3490859179e1a485e695470d246844a9b8692319a54ac3491ebd192e1a4864a950f0d2479e4a7986923b0a537c3491e410eb61a483ac831b0d240c64a27869234da50fc349175d28261a48d1883030d240c04a05869234524fec34919bd27ee1a48cd8937b0d244de4985869238aa4bec3491c7d25a61a48d6c8bcb0d242f249638692358a4adc3491ad5160e1a4858292b30d244be49578692335a4aac349194925461a48aa48ce70d243394941869231a249ec34918b107161a481c48c5b0d24316493b869230523ddc3490f75247e1a48c1692370d24604402586920092272c34909c91ec6100820315f9028e3d880a30b8d015608985a700a923be342859e8f8f1344477472583c61f1a052c62f0149117e2fa872483131a8c22f40818312020248cc5f519310eae2c083aa922f0d2414981bb1965244e0f38bd8921f078c65548ef89ae3c1240bc1ff102d1c9626b8ee08a2b124439240658a2a0192466c2f31a2520264ed8e8690070cac08b467b81da0f7a08bc117065e243a25fc67b1a89127e0e882ea822f23bc08b858d040208144664117822e207a24ec2fb0f2d125e0f68d0e822f1a9c16c811687431a0469341bb87421fbc4018d770d0e345c40488030376081410182a103a608046a787db00062eb4035825c837706ec40d43a19006080c10287cb10063b6c40f82b10fa5086e312847d074233320ddc2050406200c1508d7703a61a043e58edb037622e425f821b093a3d9210dc8031db6080c10287cb1aee1a0415081d3037612fc45c821b092e3d9210dc8031db6080c10287cb1aee1a0415081d3037612fc45c84a91e3a08041028667051106ee340821b093e137c7b28201040a06ea2edc32d040208142ed490f8402081447788b9051123f65058d53175123be10082051c5a3474466c4df051505960ef81650ff118f618981cf0c7a0c52461c1e31309230617d8098917b162478847fd88462c52240ca0911de120450247f78fee1ff42ac87fe812b010404a48bb88f6124c2438a2a913b15f454b489b952a2e5c0cd8ace822f22e408b489588d6119431784aa8baf0d242e785d71ad5224627b835691171a5c3da487d85f63dca434c69f0c2921462b5828a909709dc13048478d0a19b203dc5ef00f52116341866c80f70bcc03d478d8d261e32421cb8717262e341dc8ba48f1b15c43c647b583ce397225ec4bd0f6920d634e86ee901f0bd400147f9863e32ba3facec10ef91d0634e8740814f16ac05347e585220a3419182728e2b1a8c19e434b8d46303a053c11906020b0c38a80a686930d2c3f2834907110d6627d83588fd71a8c63647e586920d2c1c9880e878f1f941e38bab07822a6a262c03109891f8e41180d8878f0ee41e38aa28f8f1a4462747978d460ce23caca6f0edb29e41dd8a868ebf10ec06c475d8a22226a39cc6830cd51bb6238875c8b170c7c3764325864a162a393c43b0dc70b6435182fc8d6f0b8411b469b83da353a32bc32d18e9193e1dd8bd08c7b19f419e4033863e00ca30fc69d064e187c64645e3863e193a2c5cbff181d117e17c833888bb0be42fd82e703a22a8221bc1e7130a1ce450543fd955a30ba009c62f19ce0ff2000c01300020262009c00100be004c6508a9e8347068c255442d89fa1b921f9c31f16e50fa60f88aa080270004009809886ab0ab442840978b6a0ff2009c00100be32840f88c431c5a000402f80970fb2328400988df1bea0e0471d84cd09aa0d542b5803f05220c8c66543558d4e1bbc3538d1d06460d521eac1f118850d5617e8e331d7d0d365d88be3082a2b92188c4710916120c47e40e3849e2be2058ce6d0765004e000805f0d4607c4650833d1c923b9c71883551bea0e0471d8615099a135c34486570bc6348c1918c7c800b15f43a3400180be00042168f870162001434f859f0d0e15fc2a08f830afa18542b3801301161a8427e869f06d2208c636827d050e3b9c1f98f7d0fee1fac3ff87f90ff61f5c41383e91a72005634881e701c5004e0008005069602c434f859f0d0e18542b384fd0afa017c7c1857b0a821a141c88bc7104602440078013002a3794683834d0b6212ac0ea84691bcd001618880050162000402f834b1c5a140434c8f6b012215a42b1832d001e0044009803b1a2a370c19e8c99039e0b4464643118162001434c842d0002017c1a58c2f06aa389c64c84fd0ca6198c688833d0122074c00985870dc90016058842d00be1a8c7b580050122003c008803b007e0c4419e81cf03a60f5434186870bea0a9c16883171b850f5600080b10d46001402f8091007e00ec18882890a8e0f521ecc849055e24621a6c34b06ee37147be4311863a017c0588005012200f40098011001e1a8c5e3842d1f0e00042aa839100d60da416c827d064611741a681d3067e0bb41ec86150d0e) (ReplayFast.packedGroup 6 0x8466ff84d1183905862038c591775022e2cd821107aa3dc40ad83e91a3a056c2b282070d4e05840878f8b144e022c164416182b60b6c19181f10d4e0cac141810f0ca2159c0b0856115061cdc3ec879b05a63924605835f15fa1f1c3b7894488b312ac253845908612a0e0ad82f71ee127f677289fc868b11ac20c834482b7056c7b846798cf22ec22ccc5991bd90b2e08b82cb0631285659f8b4a816302c454c46178d3e185a434c56115dd1fee028870b8a1e1c2a3d8c491092a28920adc15b1a390d7e1eb8bd90711056e368810f02b6095c1af8cb117711eb63d68bde86bf0bec0ad431b8ce22a0c252415b8b3608442cd82fd1a3a043c2b2827d18be35fc34f82830ac22f1c18d8e490b3e15ec2be8e5703e2302c3d884e50b621fec1af815b0fe51fee34f859f1cae15f44348f4114291ec63d887fa859709c41658316993f369412e4415923e111a18dcd1d0da2043c18d8257196210545dcc01f19dd105617d831b9c5a0c6a1fbc02107ed102e205841517720dba3ffc4ad1a6a1ffa18dc31b05f91ffe5098485090e23ea251c4a3193d0c6e18d87fe999b299c66047ff821e08442cd431b86361a7c375859b0b3e3dbc4488565000a375c3f9c3890faf2bf4492431b8b360c6c108810e86370bb4035831b10d21ec43f987d71d961ffa18dc69f0b3615547bd8f6f07ae12b466682050402081c08b831d050e392418d882315fa0d3a666c69f0b3e15f40428f410af6166c2b285791b0932de57e86ec90d31d14434808b0b3615942b0869f0b3e285463681f1196e3d3a64cc663022d313e627868896430c7c1254b1f940a339a588cb0716422c7c58080a71621324e2d8812c973728147134b55940a32643298688950b19fc64940b7816e0ec2068ca85048e2ca2065c0cb01a200923c2cb55171e2cdc5888b9b0f0a2b3a187c30f1c65332e317868899671a143374a158af6022c6598392934f3afc46f8d3e86bf2a1c1af481f903e3afa396c72d1e8126864d3899f135235644d04a0d927600940ed812705d523d60c68efc88f71a7c3a2834909fa185a1cbc311142a283423d88f486230c441cb42c98592258a660c23f12491bb64938923125224c448586ed125d112e2258e2509c920960208ec88c03055c41243778c020dda356c57f0d5932de1fb8962996715e433a4caf88222eba482c46f12090e1626a8384967f2cfc1dd8b449957140c1b14481847a1202397c9630e5d32760838c9c994b2f44173482587da1112270c4e107ee2092516c6950d1a28b264ec10515fe246a27bc9751d9e225a1e9c4f709f60f4c59743b987722f5a095c12b18551d9e3b38d8c86d7223c4a388c706d6251264cca050c29324e01d80af14f2247c09284468bcf281443445798af2179a0afc01702bd323665b8238991730ac65a45b58b6a322a477cc8704710f5e33e88ee80cf019c1eb81da94331a8c50c4c8785ee0982483c23d120d08c65fe823098ff323c72d4c7b97a21a2211bc2a3054a018411b4c69955a0e6a5c3c017170d319e2bf829303761a7c502868898bb00041c94237991e08da3f3c7a90fcd2ebe5d78bf498b310441b7441586de10542054b87801a2e1a627cd0b0c021392621c48d11b930ce45782f3132930b64cd82f311690dde1bb851c984f22a400189911d42275a60dc77f0e6a305e00188b51a8a266a60acaa518c130265378ef097ef10542098bbc97b32a941c04bd18c0617fc27245e7950e395a2c3c699052606ec30885870bcd2f0e6b78618976f18443098688975f10542098bc282bf006c0af4441825a245a033c06708811af627686bc974f0cdc19c81d319e92e9612c839c97271d5454c46b784a62ada28cc5190d6d225644a84a496cb2d945c44b8d83b624ec72d4b878032287a5bec1d703a606fa36bc1150dad2dce2068e1885970b2c2724b65972e0ee45c74b1b8cb634ca58acd3309c92c3612b8cc28b6f16dc30f4b0985b6369257bc69f1cde167a577cded0c3213f45024add823e009256ac85f106204d441c479f80063be444b43d1831a119a105c3d11189066e5548bdf179e2c8c017819b0142367410547578c92191c5f446f79b0e13720fecdb303fa1b122dbc5b705a11ad65ed8b6b16be2e540538bce868b29bc234400989e214dc1a2844f0b4a1bdc26587570d6a00221e8c90b125224dc1e889308317062c0c38024888311043cf48919c2613fc79643d187a21e9a0aac15502591de63048d71090a2fca36dc4ff0dc9100e20a87790db622420a1c44702ae050a1b7c36f08062bbc2078ad48807100c2028adc86df0dbc57b4ad38c620c9c3364a198bf63ae22a6c3b30762153423345f7820e04142fb81da938b1a1c28b867b070117de0d58c1e847b34e42fb407d805608f403e48c389ae17822aec55d11850d0612183408d8710947304341871e1b0c1a048f389ae33023cdc03d027d0f9e16d82fc874f00c46c44009874e00241f344f389f213ca264c20d0e021bfc3c7879b0b961324616487790ee11cc43948b982a21ed22fbc5f711f611cc47945f788ea123450c45f58f9e27321cbc5f5090e0e5a2fac8f308de23c22edc5db13e516662fb85f50d0e27ec2cc482b801e2fda2d1c5a3103f237c676480d9efe0262133c5a709e2191429c85cb0f4a1c4463282669007108470147e795a6055c22247d38f52))))) (q (q (q (ReplayFast.packedGroup 6 0x3344ab898507620fbc37641af86b61a8472b8ab10ec23bfc57e820b0fde1bb41cf818d0689024600e803b0122016435182d90fbd059e0d981af03b5038e02c801d0076017404881070d462a8417a833c80b3007401d806b00b2041c5e38167038e0cdc19f867f019a0a044fe80e2838f0bf4176816718ba2f1c00e8059020a041c042808b104a00ec0358ced1c5a0dbc0668a3d178e255c506893b0d0e076c52983e11f02061c65b4167803a01640828107010a00ec10180cd12ae048c0b38337067e09ec33f82e30b41059e62e8059003a0c1c01d8203019a041c082808512ae38b406a82fd04062f1c04582df038e28f45298e71120e059c499430781160c1a17ac27b0b41016600e803b01221f7c00e803b012201744ad882b06922f1c02d806b06560b643408b8700b20f62071c0e305e90cee266833a85e3000c178800312420bcc446434f8fee0d3a1b7c00310321f6c40d87071c99060e33f833880b3016401d81ed065e208c16c81830cfe1a047358a1f05a6136c268827318e62142156c8d5055a23da0b0c3770c590546205836f08260582088c111125a257449881511119044608886c913de0ab44bc46c983ce12c43bf841d11020bbc156896a87bb248c1ee89308d3326fc4ce81cd11b50bd634c800285e30bd417846ab8656070a34cc931111a2eb44904663865a0a42297c10b0a5d154645489d713223a444ec41c79276294c0ed817f094d048e093812303b502c600180b1124a14a44dd40b18a562d0a00ec6630082071c058801b003a1a62058c663038e02c454f8a3d0d561542331c7731f16039c1ea80b1116e1aac3b98a9f0162198c7c546ab8162151448c882b016200041a48de51a5e280a19ac3351645198e0738551851a15443f245d58d3a332a297c5d5195914364938971055a2722262c74f19590f7649b8b2111890d0e3318d10822322c41568896818f3a5c65640b18162071c0638a3d02220d2454f84511afe39c47b18afd129d04460e380b1018e209454f84511afe1a8c0f8833d147a09f457e8b4916462aa45e58b5f00ae0a5426240c780020d241c48393018e2a6473889fe818f00041c985010fe602c40e38a9f08a235fa062c1210f3502c60e380fb016228f41ee8afd00022d245918aa917962f3c286874909de07ec02b80a100620d0c37d870308c21aac36482950222031c0628b5f1ec6064c3cd827d0f990c1e27f83071e990f760e380b1147a0d2454f8f8b1986039c26684d51e9a1f92058c001038e02c4100803f07261f6434c40b1800202c41c48afd06db2c8c3a1833586da2ec2058c1c700020f741a4838907262a7c66184d51c5a0cd437480b0866b28044ff85291285071e5e387730082024402e804f069200044a28099070e01ac0e342218d460b620e3cafd0a1a2d245918aa917961d2437d86fd0e521abc11084ef038e14bc16a82930669280e4b38987926620ec157890a92cf259c15582b112f5259e43382ad109d1b6e35185fb0db5251604c803f147a3092178c2f1113d184e30989448897325422543c195522f3c1e08bde87b30f6419acf8706690c1e26a830719851b1e5ed8be316461f343638ae4927f2e5c555819915cd1c762f6883c866b0cd438e461f831e187c19284a6923337dc7c5491592322a8a486c5690a950ec678883b3076218dc5db43fd87fa34ba201cb9715562ecc5738be708062db2449c26d1451214e2008ac2907b377c0c78da88f9b2b94554819917291c7649f895f175a224a34cc9631f15100e0cc840282a30544747454b8d322d521b5c43306d62d045a787cd0a96191c2078a02849f093c38e43d990a6245219ac33507b22eb441e82af1219220673b8d3c90a7220415682b110a522064c382ab1101245648a896492bb25744b3895f1cca224a4c2c98507c108b611685e48b4301746bf80eb0b4128a611784e493f72f444fe49bd89b62aca4adc011192125462a38a28849313bc1248e8a928b18440858a86916f0ecc2678c728c0717fc30189fb1ac91b6e17c88b68c571ab436d45d78d5a175a009c62b00251b9635686e4885b1ab42164403806e100a20dc41b15d924d66bb8a9a9227133c54a47ff8d5a256a3f1c6ad12a1084602482108e0f1a4c51646338d3a2b4a040c63301011ab676d81f6810f0234043808f03ee0092009c6830025115e2a284568c171a5448945a38c1633b225ac693096915e6122870686eb081c4de434981160d2401d882b0fc50d262cd8565011602640fb83750d3e0d242cf84d70af200046c243758b3614041ba454b84862d321bac3750b361594045882b0b460a2468081cf0d4e022c0fb83d719de289c2bf89350a95168e2cd8561011607dc2b2837505fa2f4441183310ffe09f4353882b013233bc513857d0afe15ec3568f110b46376402080911cd616cc3f04935862e0b1c17e47ff8f36047449a47c7939a267c4e3824b11b91ec63ff87b111fd0dd62cd808b013220ac3e3804101220dd402e8a3d0ac20ecc1eb856701c61a9c4118bc7067e073c49881fd047a129c5ef47c781161dce62e80988edf316c5f047458ee62e0a368c0250597061c1654651977a2f042098ad686bf16cc64942e385ce3b9449d408b9a3a1b44045810e8593329410182e283fb11ac23484190955056e01781fc81172a0c045815b1dce1d1417586ad19dd) (q (ReplayFast.packedGroup 6 0x3cc07b837e8c6b18f418c863505a10a6e14d8079099a3a12125cf2b04950fde151884910121a1c1fb47c5850a12ac2378bbd0f8a2ca2105c1b104150e8615083a105450df611f837c8f17219443588391642215a220c7d3059d0b1e163878a87630ec4220419f92ee218415789e0833b06740cf8a8a8da3045c6d480b90da120966cf84328faf13e4620424b978e092a3a4c85510ba215c433885b0e92218a383c23f07b9092e412832b06460cb418e839d0aaa26fc4dc88db0496267222cc00308b22134383883f02ea1f5c0f08837115e26544f989cf0bde053c3128cba906f20dc5908c1a8fc7280c4f583dc87631f8c1f8884880670ec4019484d91ae221475088e68af32b9c3fa8ad488df15e42374849922e0a822f8ccfb0be2227a053cacf158e2b3456f80a715c5211e5998b31166e0c0441f483783c612da412c82518da1a0471686e90fd60e74087828504fe320c41b825d198120de41b81f111d6396a422c9b91146000c750898a907f26244508ea1135120ae4f289a513be2c844714825873a209417d86b2904b0e74412883f05ee20aa3a1cd990e8520fe5258924906f0bdc0584825850a2092415c25d1372228c4c58003043a3a82412ca6b10b11fce3f9885a90370bdc64f48198eaa0a22407c8df073100ce4358865107200cc42b47f782c2313a3facaab020229fa3f9c9c9055e25c23f7c2f71e451f6e4bc89ef055e2192307c6950c1d1f6600187d790aa20c475088648f8f318415347c595e228845f9436b8dd20daa3dbc4df018d1ec64df89b1092a236a397c755154d1856728872f1c9d176e11e85da8c27024430a455d85b636da189c0431872382c08e8312818f26f43748613018d0c4665a8c231b490446188855d02210a6e4ed80790fc62cb415040498092318c14d478d954618b42df478b9baa124a220c2a103ae0764220477383ae074c0de472f827604f43974549967629945c5854916b10a6e15187e305421a1c3428917023e0a6a3a8c9170549184e3098d1e8e9317bc3c64745955a3b5c52747258ae61e2a323c6471c311c7638386910d2e28ba07ac0f101e91b6e22187c686430c845d846c98d02211a28ec6810a391b0633f88448d6726ec42c82b1124919e61f7844681030204166466d801e364a30acc4f036502ee05d891e8c07302425243cb8dd236641e545f99bca1d0a230c50f08c117de5ef8be3081e2ec22ddc1170ad218b433645b999ee295c2dd8d30892724ec17541618d0a0582248c5b9092612444a945b991a2123c46445a18d6629b42028a7488e7277423989d488df275c470848b13850e5e237848513d904461888111072d136633f83ee862b37cc26c83148af315e4241848711b915e64738491138d0c5618a83130b723a322aec39708ee1244481440997ba2f9c2048bb28ab71f3c4f9452f921211e448140ef81de0f1a28ac7b1142511664f7886711d220844fb89ab103a1572221c9cd11ba0c7c4cf443f89fa158c4b48090881717443298aa515450fe6308852e87df1a0c3438c4e855325d44ec82af10bd03be2a282a901de22f21ecc8e913ee0c7c4d543cb94de11aa1a4c34916e90f2652d810115210bc6316866a835f0bc404581f710d206ba1ddc6910fea33f21dbcb89171e0eec5cc42f19702097c04581f71aea0744178860305d10ec614a884e86fb212441b884d164220fa1bbc0b90e390dbe0db8cd086b730bc1db41af84be06ba105c13b03562be401241af9aca37b41ad820b0f8a237c53381af0d8224921b5c7df17690d6e10583990f8a237a105cd651bda0d6c2c6820b14ba2e1459a8b7b09d20e3c2bc8b5104f63dda1adc2f105d207446ba434f8ba2176427241c7886210fc0e3434996e20f145bb43458842110a183cbe1179e0efc5ef42f597c22aa41e58bde85bf156c107424f8e8a2de2122c079131e0df471e851705d1082e52e8b7b071e0f2452e8b3515262dec1228750838f10c4219843d034506ce3448aa50c0d064600b819117f906be492880f1145049e0938318831b048c1694171895632f435541679176121448241118a2a23fa05bc18d016d03f648a85130a95038e2b1890c8123196c3298c7a80b716247a0401d803a0164650805b013200ec2fb805901c6013400e80590122038c5e1801d00b2026408380910d42328402f8c0b00b60414045803b1c0a01ac17686a30db60cf40b380fd1c5a09ec52883f915fa24c446289270916044207ec31d02e202f471689bf13721c9446d40e38122007402c809901c6007402c8ca100be0e2401d8e050fad038e14087ea812302445e38059003a384c04c81071942302c0b8808b01f600ec70280bd01aa38b40268d6f15fa39c44b2894f119e257c15c87070f6e1c845918be30dfa378a048cbc700b20264045801d1942017c01d8e05012218ec1438389049e39c44a4409180b20264716801d020e3284605805901320074650805f05da0354045803b1c0a01ac1c4809115fa25244a5888f128e231c591869301fa19e2048c01d00b20264650805f0712035401d8e050502360c22c836a810b06342354059803a00ec02c80e30122021408381050d421a8c678833d063a0a040008c5d01aa38b413d83231caa06bc6c284ab099e13442818e571562185477f85f914be3a8c65b41af81aa1a84045835b035e2c1457e834f0b9e) (ReplayFast.packedGroup 6 0x33b4584881e825b000427f856303ee04b45e880270d3a0124149833d03a2074c0e38ca70b4633b464b82db0e8a139430185ba838f00745ca8be315ca2c8c53e803509f2091c74588c512622234496883b0d2e065407f8c12825b0bf4013c74103a20bdc34e856303ee000427f802707de19e464b87a909ca16ec1f58602804f1d040e9869d000213fc01386c10d9216ec2ea84d70ffe1f6c19a8bde804f0bdc0248001004e04b4236874103ba18fc1a885550fb60aa43f984b108321df43ac83cf017a1b1a096c0270cb21d040e981d1039e18fc27f89eb0ffe04b43d482cd1b921b1a096c12d074209fc36387cd08322382096c21d044a309c1ae8419025a16fc34385e4804f18fc27f840113320d9c6c7800f004e370c30f87a90d8d009e27f840106ce009c0088999051208ec34e863f070e071c696826a838f000c200821d053e1f6442685b506da071c0cc81011481071e5468ab5081a2aba024c00109fe200c024832b065e3d642b589bd0a86151c6988dff03670cac35a404980920ccc00084ff065a15ac0858df910063bb44de832305ba1ba41418d5d1c1a012c2aa813f03660bdc170801d0e0d06ce2008607086a18041c885db03e50126000804b0092372409f4049800213fc6fc8d5d1006012c09781f70aaa0bb4705813f003604741b788990ad626f41e585430a8e18e41448a3d04b2012417b839b03660dc400187db047a071a0d9c1b30d161f6c1bf88b910550dbe0008df9100607dc27f85630d821b2434e85d50c661e341da84d706de0a2451e825914d62f3c5ef83c117b6113c439436f867a074c13987ff1066224c17e421395ca2f6c08a8b2304262aa21b6cad1173a2e8c5b98b1286b30dcc2c283da85bb0b3c16e810a866b37ec238848b11c90c8672282a516fa0362153c1f717350a8e2b586e9137a244c6d386e4812b017404a426b94d629f45918053187d09a660080248497092c0178035151d092e55d8031151507ce5f38bdd16da29fc1f28b24833b067444d41c78fea1d220d1caf117e610345f54099844a1792033c5e50471016e5ef8be3080a2f6a000c001003a092a000c05b07120bdc17d824b0132000403582ed178e26e438e806681df03d41f0409980b60e4a043c3770511019e4dc898b0e12228a02dc0670a26092c02d808f0e8e16245868001011e021a02dc0670a26092c02d87470b122c3400080878a8232b472b84e080b7092c00e808d04ae07dc03385410d021a1c000805b02520dc40778087003610541f6809904fe0a1c1d04087811a021c0b8c26b1091026600e825704b20b6404c40ef8e5e22f204cc23b070e03bc26084b903a2074c254844705420fd404c40ef8956218202dc067000215046568e570496007402f805b003d019e03380010f6d031621987ad03e5022633f867880cf03bc125801d0112023c02f80010dd2137c1c083831df603b433d854511ea05c413481c7018a1e6c215811b034607c4033426988de12ac5ef41f388de2bc45f98b29177a2fdc1ac417183e6312454283a881df092c00e82fb00021314125801d00be000403582ed01de30a47a58093007a0bdc0b88457178e1ba41c0838307be071c195877281df03bc200824b003a0e1c12c823b01fb0c8459140ef8496007417b80ef00d60bb407e8171869a2f1c2a840fd84960074046825900be026c6c5866d1d4a0cac16c81ed023e19f45ff8aff1b8603e47998da306de379a077c24b003a023412b800105460a9c49a827d04fe03f44128bc7106619fc07787731a7610c2077c2a304d607dc02f864b082a03ba07ec24b003a095c15381d3054609fc13e826904d602341c3800110660bdc33f80fd0ee62f1c4de846f02e20b3c20140fd83ee017c325814301df1ba43e340019c5a092c00e8257000207dc1c385630ad20e2402f80fd1e96024c01e84e1070e0fdc07786530cb62c6c30940ef886617dc3d68a0f0a4e2842000ce2d0cbe0004460824a800338b4077865f0002092c19a827f049600ec00e8f4b04ae006442440ef8002092c0778335803e0072077c24b003a092c12b825904760db413e86670542074c0ec80ef06690db612c823b0b120a243aa836c842713bc109409984d6021a000ce2d0cbe00041258099185238e411d83350e820cbc0e98dcb07c217e232fc001072516de0fb8dc914f1145e2b185691c4e326407e40019c5a00042b1856903ee03f21fbc667022e20da047c08f00390f1e12b801c80030fdc716824b0002095c270832d078d13860008747185e007a1e3c3c70496017c7a5440b8cb6102a1e3c1f70496000412b82590476017c2b185691852024c0088335078e370c34e82f70b6d0f1e15385ed10a20f1a1fbc32d0496000404682570ac615a4270827f0a2e144c1fb801e8a2f092c000808f03ee095c2b185690da2197c28b869d0fed145e6df8dd90a2e1a742ea832f0d123d4c6e48653086616d46f346d18496023c0468e9f065e0362270c24b0002023c0fb808d04ae096411d805f0ac615a414486d10d0e007c3f4826b09c2016a368c28903ee158c2b486d10eaa197c430c3c70669197e32c865f189e2a946ec48518cb2197c6278c148da30a241b98c2f0c5a1b441ef80f101ea0b2c6e148378cb2197c6278aa51b351f4e07b8da486ff22c4797883085370a9c0e9874081ef276c14d40f397aa))) (q (ReplayFast.packedGroup 6 0x26c3f080c5178e009c195803305ee0c8c13e8283043a095c1cd881b13b60642024c0c5178e009c199833100660bdc191832b00023d6427f828704fa0a0c0fb835d137a1ba4024856b1132150c085860700ce34b405d83ad083204462ed8bde80cf0d740888069087a019c7b0842e8323155422c411186ba0eb4300819100cd03161b98032810f021c2ad4033803a009c1958027065a00cc0138283149203142aa8a9d0fc50316013832b0066009c1418567050e155400e839b06462a74677857f11be29ac1be4091855625c2019c027065a031401984ff012207dc17c82a2818b00cc27f80910ad6009c00e82fd05060ccc08582e1061e08fc4c34091804e0cac01385670b1a0a1c141855506460cc4352801d07ba1e2c15582a6806700741ce402780663a0c01980270ace000406281f70122009c0198793018a196c329866109fa0cbc63a833d039e074c3ff85d10b6226641b38467008204442bc40918ca6158c2c385670002196c27e81c501222f4421f8d25058e0a7c24f833c838b194c2b1858705f903160198e83004e00cc32d856700020b341b882f706e200cc2b3800106d6009c32d86530ac613f40fb80c5038a0d9c344800d011a1fba062c1f7004e00cc2b1865b067a074c0e7832f0f260dac27e84010ba2107c2058985018a084c13f836f0d690dc60fb802709fa00cc2b182fd17a200742b380010cb60cf40e8837106ce1784692800d11e50dc6019802703ee102c1cd436b80663a0c019856303ee009c2b3800115860d3c6c1865b0ca62a941cd40c7947a0002019c027018e00cc3cb84c4858f266456182888207079408141678cfe1472063c033004e07dc06340339eee059c17d8032805b13b4016416786e600ca043c5f50f9e11c44f64033804e021c3c98032810f340c63a801d058e12ac0138dd10b6616bc2ef869f09fa209c2cf8d85073a15f479c8a3d1332021c2318166858f0074163869f03ee009c27e85cf144d0b1e2b0802709fa07dc68f85dd0b5a0e6c17e8d0119de07442be874505d50a9e16382511a9a2932062ca5f1031009e15380c50ace009a163c251146908b60ba830a838f071c43c822d10e9071e0e38876845b11f443f40c586d60a9c0628373003903161bb80c5147a0e72062c36b1a02074c0e886a71a0603142b281f7073a0d7411687df01b202bc677839b144e3c04396422d818a07dc153836b0aca15843538f7706ee0bf41b8839d06ba2f4468081d1039e0a24677839b144e15f42bf872d045a0b1c29e437186d6340c062856503ee0e741ae84211c1625f4677422d8e8a237c55e857d045a0dc4449437989121254473413b827619ca1b8c3f102a9071e244847110f503161bb801d018a2b0c1ce40c586e20a9c1bb8c7506d6340c2b2856105fa00740628367001a33bc6c2857f038e3e0a062c46f0956026c1c387c501a203121bbc36b054e0dce6518cee86e33ddc1b5c027054f07dc153836d06d6158c2b48b1e86df0a246af8dcc86d707dc30c800109fe0bec0c482a38546280a153c36b0ad2158c153436b83ee0dac1b6c5650ac2179a1b5c49d0f2e00044cc8a3d12a20a220bfc17f13ae27cc24789c682ff05fc4e18485139905fe241848913b9059e0bf81670af10b3627f81f70c220fe406385171b09084e1098b94816702cc4c240bb817611120cdc19b15c909a61628268836706cc1cb89f308f2279a13cc4710912288a121c48308ee123c515424184820b32004c3bf001100b6016827883ab19140ea40078486001a1a0c7df0b6d070633e81c086430c9c6ed430f8d5a244a180c20715b90b760fb808b1059066e1e0819a859f035425142cd8b2e1fea165c47b0b350aa61018b8c8013101400442798a1e0d020eac4f109910706342830e82cf24040b3852e836711cc4eb419d86721ddc19b418d86720cdc3408d68817707540ec80ba830306040e0412785a2049c167417f833a24fa094c79f1cfe0abc740411584ae0e72053c4d70bfe3baa02cc9170b060a92013c02700b209e400084ff0ad6151c2a18d3103da01247ac89bd014e0a1456186ab0ee610640c686b4814f009c02c8279000213fc2b585470a8622640f6804919363d644de819303ee0b64144867f01ae26642008129036606fc65c817f030204541908967014d04561ff83791a95029e58880a7006a35cc38186d9027204540898b68836710640d9412984f2000402c84ff0ad6151c01385431a6226f43748e1502520e8417b8a0284f32adc0134059865e009a019c393073a017c5f740278066009c51e85010739009e019802700b2000427f856b1132151c1448dc90fbe011c2f2836b15fa261a02cc033004e31d42aa805914921f8a013cc75004e3dca135c4910a2900ce63a855503e6000401382f709fe1ba44de856b0a86151c094863d04d609641428e1b0742000c4238a6b006509ae63a81f3004e000427f856b0a8e26f437482f70a8604a431e88991eb201240fb82891b921f7c4cc804700ce00941d88785075602ac3ed81fd066a129c4d08b6106022db20f9cf550005022620a891f0111067e2d08a7082530b4416582ce804f00040138a3d1c3609e412c82f70e8207440ee83a10d3a158c0fb84ff033e112c0b08129189d067e00187db0d2a12dc3bf8771033e17c41b4839a825b048c1664027804e04b450141c78b46) (q (ReplayFast.packedGroup 6 0xee20d2c23b003902063d484410aea02020cfc5fd1811060e35b83a082cf096455b40ef81de3d4a0a1cd7b09022e7a077c14303061084214819f042e2c64021828102ce09dc2dc80ee83070714021828102860a140fb8f53035606c40678d0d04160cbc4ac839914ce2f7c5f08b950c9226fa0b3c2f7156e27e450e812785ee060c17140ef850209dc1428143033e085c0fb80431ea606ac0d880cf1a1a082c607813b02ce19f4340812709ca154c077854c8287067c1408c75042e010c097809b1b1606dc21d824d181e0cbc17682590cfe19f4720839d02863cac166419f8502067c7a986e3156d067e0fb819f1ea609dc1408043019e303c49d867f0cfa0bac6988210833f0a0413b8eef099a0f840c48a3d148e0f4c14281f700860f9c7a981b7035606c409d8c0f065e2ff46c5867d07a20dc463a801d033e06940cd82791449067e0cf840904a2090c4a9437198ea1e446b8840906e2123c50b43e188760ce40ce8a1d0cfe3baa1eec7d314cd0f4e1408d031ea50d96214836484e736c413941a189260bac0698e58823b01740d040f981f20fea086c0eb021903ce0798d2e811b047404643cb850e34421e2c04f04c1062e0c58c8887873bd446243c18712272c79543bf8116009a1dcc05f0722024a1c2c27b05490dde12c801c86e316342cb800117d10dbe12c804e86d7193c5f84313850a3d6a180c1170c290b7e33f8738849b035c1b3423d89ea0b7a118c3770a0a2c520dcc6710cde0ddc282862c834b283c43882b11299068612d801c823708ec00e8a4880a73654365855e807b020c00e402199ba0daa00cc32b003a045c01e801912c63c9a00cc1f106560cf4351867f003a008401e801915fe046c08f80eb05fa0bac5da8c051495008600e810f06020074199831d06de12b40d2824d007a04bc0f882ed01f602f40da861d186e0a0404d8c1f0042047409080eb06e2068417c823106260e7414387bb085238b43b0823d18a2014a0d0c4ad011606e444681e711721ed425b88cb039206821b8c6cd134e0bf2180c1f1021a045c1b784ad034a00f40f881d701ce03a407580ed12c60c04090833d017619f418b86ec86df06946ae8930821b007408641b983721a5c75a41b992be1a4c4b0416983ce12f40b441a588da093409782ed06de0c7473081b9003a109461a839d0116223c4a48947034a231a1b7c24d007a07c41b7836b036e026c09f8c1f1c16109408d80eb020a0cf433f82eb11be0e64492436f83e21c5417e424d863200741c381f114b21334126838c86d700740874319803a3caa189c08b111e252449c8947029e222a01ec03d0086043a172cee505ca16cc272421f8a22087a170c68119650b3645189b9137e26dc6fe89b4824f19fc2f9404f809e043a07ec68905c23c22027c04f050a0c6412e82cd0735013e07e804f019a03544758c390242049c1cd8313042e31d46888e79174a2c6405d811086270974166c51b06dd049e02780d50136100407e82cd04a6013413b83131a220dac09342cd8086035470588eb051607c419e8c1106de19f426a83171b6903f602781b5013630e44fc8121023a046c14083231c5a0ccc0f88e3118220bdc200823b04ba0dbc63f8c7d0176109479580fc80a729fc592805305990db61df8baa809f338417b804f047607c46088f07103613341cd8363071a0db21b7c1f105ee3044783436d869a03f218cc08b112200020fec4ff0001061e2cb82b6809f043c142804e824f2e2459b802d14c1013e1dc810f04a6013c0f8833d0cfa19fc6888c75008a080406a821704ee0434093831906c6258c475839b02b2061c0fe8f6102210c6668881f1067a19f44758319073a0dae7958d7a830f03a407683851bed049e07d836e809f0ee40878253047607c46a782f71586080413b80fb18ea344406a84ab02fe15240f8833d0cfa0dc445483c1063237cc31e818713860aec093895709b6013c54483c306da388c1b586bd14850f0e75988e113ae000c21b89dc878323844d1831f13b90dc6045815106e20c542cb83d887730a04087421f852a015c10f436d947e2b141b68ada876327644ee855913850eae4df89bb0ab226c21d4c6810d0a19aa1cbc4cf13090bc608b850905e10e0e3348b16832328dc0c8438184a609dc150437d87a62c721bcc20300d200921b2c50306c90dde26688c286e32ebc57a436f96ae2e84531824116710db61208ac086d70e3c2cb8a3b0e1628e2153c36b06f20a9a1b5c9cd1886271a1aecb01052a2bea19ac3c507710b3662087d709ea2fd2163c4ef09d613a459742a791da122c4f942a3866a239c4f3847f138d088e2c78640838b06dc7a941ad836a3d4a0cdcb9717ce2f945b6826716c106465398a69078628c20acc01b07da105207ccced0fcd03161118c2e81771534232408d835a04fa024c6871d7e0bac0ac8f82806702a407c4027804e0cb40138283006602ec06280491cde2a5c7ac861904c202343fe823b050e1e4c0cd40bb80660124013827d050602ec27e8191000226f4374889904c202341c981c5085a20243a881d91efa1b3441341c5804e0a0c019804903220004374825b08a232320c8c04903ee158457780c580660bec02440bb809202ec000861881770124033c1f706d9012602480c5098901260f980c5098a03140008f59004e09f4141832b0092) (ReplayFast.packedGroup 6 0xb766cb84cd1b350b3e3548c49004d0b2e02380d903421e72156c7671d1108d601d803f05210476026804180820474049423393ea0b220c4c53f043d050e2558af0826b1ae4703411b826a121c16e40a7847600740538a1905f211740c48a4906460f4a053cf87014e08ec08d86270612331208dc0a7023616147c3823b155a1a8c72f833c823708ec7c380a707fa08ca053c11b05f2029c11d801d18d23e1a08dc1430235018619f833903a601820a1c23b147a029c00e8f8702860ab450c8234855b28f400e89eb0a62117411a4143947a007440740a7814e166c313823b02863e1c00e82ad00f228f453389bb05622162156c2f90fd60a0416741438476007435186ef067e0ce40e98a49147a09d411d801d1f0e08441568142814f029c11d801d0d460b2c19c828314910b2e11d8001147a292a053c23b0aca1584677857f1f0e1b8417c80a685430e2439b838c83d707dc2cc40a78bf6185c04581f707ae0b2c63385b3014d06065f2864517cd04f632a865d0d11032e0f58d0d022e032c0e1813d0301036e06d86f284fb09f4641406184ea0a82019c06100650dd6421801886df190c11e436d805610e21b5c2f700390d9e5a48b5f17c235245544355991e2ed20ddc2930376160a05dc0bb01dd0b8e32883b502222bc216ec6971d521aea143c2e305b9019e57b806709fa1a7c04581f706aa0684013827f050e2a5c5138c81113a15ec2e78dbf078231d441189b1095635ec5b243558d3e184408584fd011607dc2e689550a950cd664587d2861309d44ed4301875a0d9a171c33506da2efa16ec36b17790b3e6228cc4858b022c7098001050e18ea048c48d01210ab673782a4852f155404842058d1e35420f8c22f1ab5068e1dc81a315e6101457541d98b8219c20b8c48d03c61e9c62a81a682231044088416983be3a6a007c00f00360262084c00f02e103ae277846081231df4629877b0e7607640d3401980320814048819302d203541564019840a00647168091028e27ac6ab88a5131a000c4e6899f0c4a022c4e4868f052e098c0f880eb11ba04242c58c75138d0a5e2f7801901d6320c150856d043a12fa084c205003227ac4cf8e2d139a23740ba8091028e355c45281df0886263400182f30c4a053c0f880eb04c609ec18481090f861cfa102c01913d60814195832d10b62f1c4e6899f1026204446e89c71052165c36d4205914a081463a89c70122127400c89eb028e079c14b8c2f1d3a1dec162832f11ba216c4c6899f138205d43e442c583ce3a743bd8697000626344cf89c1139a17bc6a04297812212740018091043a00640a38ea1131909a62eb861882e3006c0b8421180f2299a04cc0991269081610289c88123007400c8c11124e0244102c6a70dd60062048c85b0562272200cc2050032022c42d8091124d081610280190b1a0b7400182fb0b31081600c86a70c12007c2cf415b85ee3dca00cc7f3003208140ad816981aa0cac0b481670511056e0ad88dc840b056c00c801d04d208440b4c32b0601056e28688a51aae000c4e48c35138e38b44e681df03e203ec24687a712e2204c3bd877d0e76314c02a898d05ee0cdc191899f052e33cc0d387f9029605340ad40558f4e1dfc3d785730f061dec246869305e610dc2f7814f1d4235f460c872502d2143c291862100a9006610282c5055a0844716832b181a10ec00c82ce855b355c156832f0bbe0cac21d836f05110b16102826901aa0ab66ab888711e223e471688fb0b8a026c2ef8ef715e509a606a8211855a2322102ce2d0326081404d81f104222bcc7b48d4f0a1908460f885df1eda353c1f482331f0e249a102c8a5026a270a008c011058a0b8a0ecccc719e5019e04580668343009c709417d803a292a0a1c23b04220ac41aa4121840a09bc01240e986ea08a407440078e221ca40034111881e2bca076c38b1e6903a6138826f13f5039e3ce86cf052101c605d8201008a258c0ec81d303ae01c46c0835f05f61d045404071808a0a041008105009e307451e80d5099a133c6fb839d009e074c038896301d203b4073806314ce1fac6368e2d18ea044417e867d02fa129c1348142817708040228963023e041407381d307ca02ec0278c1d0502133403881118fd631b417e867f034102ee022820112c6048407680e703a6075c21380d5097602ec3a0811087cb074c140833687870f0c44643e18bde183a1edcca30b390d6e1ad8da887a736040088d7884cf2f8c5af8b6b17c2099c5ca43b98346104c2038bec876b19445fb841117e50dee0e4877d18a60ca21b8c25500390d663ce80d8821b1da47ae4071821a01c20c5c117031505660088158833f138c0cf4327864e3dd20fec56503f909f6045827c8627206c130420b8086082a168c6910c45016635680588303045c0c0419f89ae067a166c2850626098214bc1750d1e308414b81cc8513022c148827d05110aae492896f05562162059c3b501660eba13ec54704fa38b42b581fd0c7509e60fe856a84a3300c272822b05a1093607587fe8487384c00040f18b0a19ec5fd80f119de280a078c58519de16141ef80f107b60dec33d835917f6093428d84d5048609747a580930fca0104000424384b2090c0268000849b0d642c2867b07b6146c1bd880d04bd090e738804d1e5626ea108c86f13060aac4a441c58082)))) (q (q (ReplayFast.packedGroup 6 0x9e41878a02809301d45ef400b802a002a00bc0170b36159407a8cef0d0215fc0b781b10355005e2cd856501ea005c1b1800d02ca33ba00bc59b01ea005c40a8cee802f3e1c2cd85650ace03d41eb808b03ee163400b869f113a289c61e8bd908be36ec0a140178b3603d400e81af0aca15841eb808b03ee0bf43538cef00922a942be8e3b1e4a27d40068017011106ae2cd81b504fe1f2c0d541b5803a166c07a808b14d621040d9c0f5054106ae2cd816f01ea384c0d541b187ae237c1aa800d06c606ae1c4892482df00742cd856507ae3e1c3538355001a307452541698a0a3bba0a1c14302d20f0a0a1c169178e09ac0a14169904624ca0a2cb93051904ee06a8056822f18b434e8c4a82230a1c00c40f5804e005607a808f0736023c088804f022e07f4045889904fa237c0ef8f590cf600641678369147a08fc498888d121624dc03a80151251045e04783cb021d04461a1808b0f6d03d60478cdb0c75032e17981688177044457a407d83c2030c05b407580ea0cbc2368d5d00fa24da019c1ed030a125c01981be80fb1224498407580ea05bc498407589162312021cf53006706d40a281170066033c105403380660bdc0da81b1036e051468681170356010c03a8c0b12b20cf406580931e1a057c33f8345072501d61cd800b01de00cc0a2813b04b900ce0da8117008606c40db81451a1a076c4b18a0901ea00cc054820b0176088c00e81ef06960bf400182d503662f8c5918a7d169208fc5e583e309f201d403e85331a4224c20edc1b1035606d408b804303b6087c1184223836206ac0da80430446076c1a5811704630bf4067893a844705142148a47036200740da81b71a1a045c02180a9141203d44b1820b00660e54666421f836a0d2a0a2c0431b1605120d9c23f16462e5453e8bdf17c6016c5ed802b0c8d05160da8043022e06dc0d981450cfa303a0d9c1ef036e0cbc0d98bde80cf019c2cd42079ae212146f78677077503ae075801c807300ac618401b80720db2008c01b0021067e268819e8403080c12841b9840206e2102c61903e506b61008230831316541114159905e030c441415789123cea0aac4870d760dec258413580ea38bc49241238b3615846778ca305f62bba05bc5590409020e00e8057016e0bb46f88107010604140918956816f033400e805705da37c401d80b712760b9c33f8ee2816f082400e805705da096c05b808304720bb46788835067603ce4b98002816f015c1768107020a0e12032c03b015e0d0404781050106041c0758df104b6009464e80651bbe1d540568a5302ae03ca032c33500ca22f4152406580ca135426d82a9072e02da032c025076623d477f815500c903ae08382070781015e02b8159068102b613d883c80af05643678057003230a40138ed280af03ac09a80570116023c2cb89ba80af015c0758537003a08ec367809d015a07145c08bcb16be095c10f8b48826b00ec1c38da1070e04d2075c0eb038a0e4409a40eb81d60566047813580162e02075c05717021b3c056809d0342007411d8257179a2d2c0c48b6280af007411d8209052e04d40ac86cf034202b45e48b7f16ba095c1658b47035a015c14a8ae1006a03aa0acc08f1c262f5a09ac03b07220b741b087b3099a134c4e5815901ee071433d8135003d056602f803b015a3a9c06c89c502b10a5e01d8297015a036413d808f01610a5e00e8b8116b608ec12b8f670df6001c5a242898b861e1a0efc3bf000105b66ef891082cb15f471d41459c8205141e841359cae16042c28a87161d01c60388d2a8163002c31d40918d023ca2005c00b012202c40388c4c8163002c0878091803a020c635400b812202c463a89b902da04d400540b1801605b409a816d00060c8c18e800b02ca1a3c14b8289012238b404588db133a26e40ef80b105ee262c2f789b10f620eac66487c10f7202f46be8dab0ae226ca0b6cd57012230d4053893082cb024471681650d4227ca0b2c00b1c5a26fc09ac5270005002e716808b13ee0a5c048808b13de0bbc144808b05da31d47bc89bb104220744748003063a26ac0ef868d0c4a05d417c893305ee265c0a785ef11fa0af415f85210a4a272424a83e50b82013c035816d026a059436e81330e621cec6be8d4519e614ec00586f087cb1a343df864c85f314ac00142ef8116355c053893285130cac1444297811622c414b8d57014e223214bc0911c5a02c417b88af18ea30347bc88a5063a22d400185590d1e2284442889f092a17bc1f98cc904c61ee46be856d0ae6320c44b410b821609e2048c08b01220a5c00188a30a4e22c214bc091052e12b40458003137614a449282f713163aec42242978122000c14b80191daa1dfc39a85270122022c05882f7132e2eb46748d448163022c05842979c5a022c04880030a4e27da144c0d5051102460488d57014e2492048c7eb0646088417c8d571c5a022c04888b5110a22843d3848d1642078c14b409183ce0f9474e877f083a0f9c1f482ef0122155459042ef926e0bbc4cd43e991ae0bbc46243e792460bbc4c443e591d226ac4fb8b21091a0a5c3d343c19236041409143b98c761e5c5d38128876b1cdc0004385867e0cdc3408384875b077c0f0883087171cac28f84ca80ef3af4259407580ee01d2042c1f7010a37743ef42db85b60552184c44d1511) (q (ReplayFast.packedGroup 6 0x1c4274083800e217203fc00710cd01f6003885a80f3001c41c4075800e218a038c25d067623ba034c00703ed019624d803280bf24cc49389371076231403e8922809b350c234403f807e001c049805f001203cc1c4404b832e06b2024c0050b3500f62b7871a800b03d40048005036500c61cc8008800b005c07a8031000a33ba018c0f50002097c67c807880430dc41084009800e002415580210d4e00c40008c3a806300843538f771aea074c5e282188043002435940159ee60cb46388001051e074c14582a5008a388470840098012005417d81ea802b0dcc004c009004200c401e8014801300840a382f7153a0022018cf7913d6002200ac0211372228c0108015136621644dd899d000600c44c580e10cae07942b8869311b6301c4df40218042005436f88a313d6079c024814f136621644dd899d0006038473485710d2e17bc3bf877b0e6a1be435c8305141501260a3898a8043228c17d87971a9e077434d80150dbe21f419189b310b2267446d8147137e03840ba898b05121e9a00ac021002a00f60fa89b8802b008436f89db04c630bc10e89e3018a00c44dc898b1146267400188db0cae35144df80150e6500c660689b880431b7c4ed8263185e08744f180c5095a2114110887d0d31005639e8cf28013281c43682af1301001e003806b021e01245918007048e0824003806b00120054010825d1cf601e2010c00700d60024104801500422ec407d84fb01da2f2a00ac08b1266001c035801519b639c2010cd6f0789005600480b0800f006400380091762005453e87371166008420c82f480432ec40048d970a0622cc015842f176200240268b231762002402687371b2e133c28184e711661004015824b02ca083c57287010f1e2f6c5f18f63021a137436b844d0c7e064c1d78dab094d00560038a7d1762002406a804d01062c8a003c35114fa006400a803b020e0074082803d01aa033401880070406095412b8025024a0192003c351034a00540188021019a03ac00e80fb0bda02b4025825b05da04ec57d835d16022c9c003818680970054024c009009500c601080d500120074018804900970a0405840498706042c12d40318042035400e825501060e0a010c0090589005600a8351077a00841ea81448043151448c40158012012c1a8876e8013023c53e808f073a0084069808f00d2002400a85030cea107c0248261011e23ac77480cd01a60e6c12e83790062146c1af82db049a08e2024c021050201c431d401580d2002400a835102ca023c1c380fb0092222403f8a7b0d7d00261a887930012012431d406986a205940458933002b0054738405d894e2a241ba405b8aa6210c31b84a680a7165c09a404f894a1754255404b850602c2024c08f009d00e67008b6e805700245d8816506ca08141b2800115b210942008421172a00ac0798be300920b1c5918bdb0dee0832015c0390056013412e4039947a00041b28ad90802109401c8b9480931d5c0c0403997c62c8c5f08bdf00ea0752015c039005600042cd8043800239c44994039805600041e38365009e386c021829080570d9430c836503e500265d88165001201241b2802b17c62b64200842508422f7c5ed85a51eaa00e47098be10b8e1eac382828117c62f842788f4280732f8c5ed85a5155200e41d38b2280730a0c13a80a280570d945f1800117c213c41e38a7d1c362c8c3a9802b1ce200e41c686ff062203dc391829304f629ac15b40499762059400483870092000470d83c7164629f43c9802b97c600ac5f084e90b3639c401c86fd0d5e14b426184c70c120dbc11e8bdf0c7e35c421283b080932ec43c9820480630174034839a80132ec4004879317c500265d8816502de000400480f3050209d45a48be114fa29ac1208b5e8013012c024875300022d245b58b2317c213ac28786c317b60d1c2d385c117be016c321800909e638645e787a500621d8c37a8aa91ba614d4184404b8ea60004025811f03822d245918bdb17c213ac0fd850f011a1b0c09f861d08ce2f7c0c98aa905ea190c0048031179e014c5af830d06b505be2e0820481472f8c5ef8be11552028c5af41659762383c31341438a9e1a2204fc09f13a2391a09ac9ab11d227dc0b889ee8247371c003c0070e3d042e176805681e7141c6eb8b8102161864079410b8a0e375c70e8c73021609d4140828306cd042e7b98f77093a0ce419d874f0cfe0b941dc8b8081f326ac69489e88047008c00c40c7956e042c200809b0246051c063863b18f20ce419b8e830cfe0744173813501f212ac0d14135838a0c4a091c853018d042e5c0861918f23dcc2008003186630b42558778818f100467f82e318f210047418ab7095502561658290811317340dd894080530cbc25240278eaa0442005c02913ae002c24e80268017217c110832311c2268c4ec8697063a05d40054029953a0bec013c0a7125500362f782f30c1d002e01489c280030004006808b03ee048a000c00b004e0002024c1f903fe2c1a000c3b5001a0bec00580011c26000c53588670a4e2162006c00b004e002c0448017000202540638a4b048607f465f836314b20064200800d0a32042c0248d610425042e19683330215022604480170016009c1da4089802e031c11f800b01120cbc00c80270486231409a883b018628ca044c0170016) (ReplayFast.packedGroup 6 0x12419b81d1059204a45c0404f850231d400c804f005603bc2178043080209dc140828500a6042c183405388760bdc3d48033010e066a027c0490086013c02982f7050231d413b82850056020460781b10d16386c00c846d06a208ec05e84af0efa1d641e780bb8b2e02165f08b4902462d7a040c4010216129c040826680a70a0463a802b0832011421d83390216129c33e8084809f010c13b828101b9010e0b4802b04ee0a0414280430802099a021c01704ee0a0477784d1008500ae015804f065e08842ef404f805614140228281050a036405480ab009e02742f085b10b5e31dc63a8894809f2b0c63a84ab022100ae0278285050209dc05f80db01c631d4063804901de02f456184ab02a20c540298071005602ea027c285050202fc33883a905be31d402740e38092276406e8975055e034a06ec3a104a6067206dc049024a03bc51e834c817f012400c8ac3065e0a145d880bf00120d4c1d88be0817f2b0c1ce8377087502de4bf80b1055e27da051c0b1014601e40e680cc809734cc025809d1a3502a605780d8814f0074531409f8516011406c400f891a2ae43be87a118a61dec39d87870d22178c5d48175034e18940e680bf0c9a169c40b800f0d72037404f409d90fa00c2005c049001500861c38020812f001408b4091800a198a000c00117f102260008be080e300045df4069800a3d1a033c0051e89007e00f801680c7078c0aa4041800a0c6a015c351195d006e4fb881d104223a441489aa800b006c01880010036186407a800504c20854655804c800b000400d80f5007e01040d28e6f01c6186427e80050e86006200dc001003613f40f9401b81ea0024031802b000a00040338f731ace1f4c1c480890035018e07a801d000a00ac0008009002e3dcc37489bd0632006c1fe80630c5500ae000802b09fa0812015c069005601c400e838c80e3000407a802b00d2019c114838903660e32015c06901ea0004122802b00ce27c41158311196a315c615812b046616f42a28c47031900ae07a8001003a3cac1a881a100562aa40b2888908760564452406981ea0022033c25b007e097a021c9eb074238540ce4017802e043a018c049021e0124053804300621a8c19f81d31cde114448e40319436007430c803108a2140c3518e6f0c3608dc13681068063299c0184057924624dc46281711261009e0518bad0159004e75888b0801f037c3734007800e004c007804504ee0cbc082818a801f004c318800700020cbc0db81af020a03ec11a82ff0516015c12e800f062e20f40eb806701fa19741ef802680cf097417f82e11e26106c61140578092000400982ff021d00d600c800917620e3c3ca401380260cbc07d8d79020a001c000869d006a0bec17b8057008a09dc129821701b202bc00f80670d06154c0a24067827a1a240b08d6f0221015e073879d051609cc12e4035800205a47c7879d051602440a14013806a0cbc07d800700021a7463881d103a6004c1c080e7035e097408a804d9e560022009cf8f05fa3df400985d308922a940344035865e03ec6bc86051d7e0574117869d002a09b414f813b0baa025c223401b87360e3400440078656001a007cdeb0ab9001e1968281001e00ec003825d05ee00d413d839d07ba0022007c32301b2001c007833105ee057c786400f800e0bec06c80af015600d4140810500020bb403380570036177c038800f0d0a01340888bc7094d006e1768057006a04fc00d800705f602bc054801904760a0418e80bd00020df410786ff0e460cc417b8f0d025a05241ed809d016e042408840b781b606b405b40db80f20abc46940b781b6033405b80b081b70abc4b680b712fd02761be801b047602f415c8e8b01be23a404e81ad01b50276236809c81b7036c0ba89aa8213003c08486870d0a16fc0cf83eb0951042600085090ffd027621982e313b1019e06c8281000200d400c80af070500d6003813f050209ec08280bd00020bb40da804700ce0cc4199832d06460bdc17d8f0d02be00d400f809d04ba015c5e38e63026902766d2823901fa13340d58c7c806b06d404e810b04760a4c084825702fa000401a8b2b09de392c37d871103761e8c5eb41bb80022d9a01ac0350eca06ec1328b028377165c0dd40358b2e00d4124417d821600040be8597159214e413281bb8e261c8415a417d948a2afc5708acb1bd236ba033c0070002019c1ed400782fa005c1968323000d05f6140817c80bf005c4994007800e017a08ec007038d010600380408113001c08e406980d2022204ac007012906de0038358836b001c7ab4159800e05620d9c0071cf9002e003800a8363001c3ed411780d2045a0d7c007059506b600383ac810b001c04241ab80d20c02073c00701cd03a603480e88343001c0d041a5800e0b32059c069016503be00380ee8253001c09441a3800e0d020c3c00706fd0606003878a82c301a40b0414580d21362071c06901c504fe0038f52827701a41a74125800e1e4208fc0070ebd043e0038a02821b001c56a410b800e3bca083c0691409041600387de81f7001c6e440f780d225a2076c069127903ae034862c81b3001c06c40e1800e1f5206ac0070fa1034e003885e819b001c42b40b1800e21aa056c00710a9028e00388648127001c418402580d20092047c0071075023603484e48117))) (q (ReplayFast.packedGroup 6 0x4a00dc03b090e064c2008013000a026c00e84ab003625c427b897f0ab22bd200ec007013a000a00dc01b0326100401d81e30026121c637877d0eb2314c25580190186007445a89eb065205d44d7401d800a030c2ac83cf079a0d441cf82868037001c0018193002601f404e89eb016215640c04007805a006c00c802d005600ec0f18013090e31bc3bf876b0326100401a800708021294317869d065a0cf402081cf0b8200a423583e30a520f0c20b40078d3a182401d81e3032600145c0832d00d2008402081b9003a18bc6ef85c10046034405a8007125900d60ad80130076227c05680c3023500b601d8609090e064c2008013000a12ac00c80350802064c255802b002602c44cd82af12fe051c01640358ab20122016c013005a24dc15880b0805b182420085df0ef200ea015c03b0c12004c24381930802001401585df095600b4306859717e900b6015803b03c639d44e680b10186018c45a402b8076078c009848718de1dfc3d7801b07c217040c984010d3a0cb4020401b85da3dca009c03b009a00e402d802b003612740098002803700dc01a804306460cac023882900a5004e01d804d0086001401f8e690f021b4c02f801b005a0114009402d8076013401c805b005600fc021805f0036014c734877d18a608ec01a806b020201bc0368e1f035235540168163026205cc0c7875d057610dc02782f7161600241e4405f8076013401c805b005600fc734877f0e6a1e1c348804303d200dc01a819308760bb417b86b1009e004c03b814f05ae03fc037806d00ca1ed43738113005a05e436a402b806e00d4021805f002e27ac023882900a60cac015803e80b70c74038800300b600fa038c49d0061016e002831d0042013401d804303d239a43bf8787083a1cd403f806b01fe01cc02f808900a6016c03889eb04e20cdc19c89ad039e074433f867d009e0c5c53b82e900223ab4100408988760bb417b804f029e0b5c2e182bb06060c94023407f807639a43c086d30ef61dd439d877f083a001418e802104c6013401c8037006a010c009804500b6011c0c9843b03da0b6431282ed05ee19fc00e8ca902d6072c0a481c9029a052c0978103061602f401782bb038606f414882eb08da061470d807f073e02840c880c8808b008402189eb008a005c06f82f702060ce405e867f052229dc0088085842a0482026c03b008607a47b9809d065e0bb4001803f00a61a54734877f0f021e1c20e86d3009a01c4675816b039606640814071808603fc039805f05ee013c06581950b8501361978053007e0274001832d008600ec038804d0202387c01680818c5e1264034404d813a000c1968f7314c60dac009404b800617bc3498c2f043a351439a85930f1100ee01d80051ce1008e1488ac300450086010828e8093177c6b88bf4805701cc053401b803600ea014c32f00522c140d1839d009900a604e86610cca197432a8029093201240cb845b0522141402585e10b6600aa024c0b9051d00ae45e8f188053377c3328661013a00a40cb84a100560a3a014cbc7009217640144049978e195432e80290ba204ec55280b2805702bc015401b8092006a009c049002501fe02480f880ef01244ec4071809201da02ec049030d016e02483d880b301240924053809223a2027c049132d011e02489aa808b01244bd4043809201fa01fc049116100ee02489ee807301244fb40378092207201ac049104100b602489e88057027c147401f865a007a010c0090515007e00f80470076013400f804700760e7200fc00500120cbc0db4009805a0cbc07d8021002e0a040228277015200ac1428009003d0086016802b04ee01143a880f71c21007e04e8217003e016478f8098803f007c01a85d1012d00260168281008a09dc1978105031603ec054801900560a1407784cd09ae142c0788059002e08ec1698043076e00642008037001200fc0108080806f0064200838717622ba401b84ed06ae1d2c3a687110d5e14b42cb8b6300722f4a021c045099a0cbc07d84d700b2005c11d80f30f660e6c28d8e71010900d60758553011900b61408043093a00d400c804f008601141408285005a0bdc08f80af076d00b602e8019050a0a040158401009e00d4021805b04a6096453180530ab208ec13b8b37005a048c5a9405b80b6012402e80350032013c015804505020a140448e7f0ab22e6202ec049006a0064027802b008a0a04142807100ba022479f8e7e811322fc1a4849b015101760248035009e010c015840105020a1402e4071809200d4027804300561004140828500b60176129825914c638d4029405b806a0064027804304ee0114140828518ea037408f843b003e02bc02d805c80a701c40168b3c806b013c021802b04ee0114140828500a6033c63a818302ce047c6078065006a012405b4035809219f469881b1003202f42448035073e3b54024877b0efa1dd43ac83cd0ab203e201ac39d006902065d8876d005a2852029c0450152013c021802b04ee0a041428053010200fc01a408180920114142828100860ce433f833703a202a400c804f073a09543cc83b9049d014e02280d9015603ec129825905ee18d40248045015200642008bb10f2a0f640168f88809f010c13b828101ba010c1408217009e1274787874f00a602240228e21047609dc14280ba80a7) (q (ReplayFast.packedGroup 6 0x8403a809304c611d45c8877f0ef6107439d8775001e03343148ccf045a3b740cc80cb11720ab2007c009017a001c00080d3000a0c84193802908462a6403e400d8002002c03c8009017a0384009803b000a02c400689eb0646022c00b849d00420a4410b82150006024c1378055015a0bdc0748126801b00040588013007601e43d3877b0e7612340f1800901c2035434b80cd0c4a028c0ba831f164214e448781570aae16446be802f175216a46d981130d8a319466986f48013004c000800d00060024294808e8013000400380d3001202c404080750076004c34b800b00f22e443bd877508ea003c4f580cd1a520a4c049878702ee003400181e30476051c15980ad004e01f438f8ea10b86014467183a501c9003e00080090162024c01d80130d2e002c03c800701a6020403a8b910f0e05dc006800303c6022c00b815b015a3a8414c85c280130034001803b0002002c03c80e1002600140b880cd13d60c8c0458529011e0084137809300aa02b417b83390cfe004453b801b004a002411a8c86801b00ec000800b00f20274058817100460332005c221002600ec0018001012639a43be87a10ef61dd439d81e70016001c06989eb065610ec066832f00ca02c408e80750c4a12d403e821b0a52020c04780c5009600da005c003000e000406980130076022c2b9809303ce14a404781ed08760cac3a082f700ca02c405680750bde0b42000c01d001e0004009803b000a25fc04e832d0006225c1588e6912161dfc0ad87af12d6002c006846d03b1003e0008017000200ec0098697001e000c110849d063a0c8c00e8801100a225c469896d091a05d401e8131121d003e000803b03d2004c007843b002a39a44d6877b0efa1cec62982af100220144b588d3091a00644b6831f00550066002832300420ce4137867f14ee0044012801b046a212a00ac00100b9003e00082f700ba00ec000801d001612244b8400b8002001c009803b002a25aa000c00108da002c21d832b065e00cc043400b88da0a9c151862f00d100060008451005a27ac00f800b00020b5401d801315721df43d0877b0eea1cec0028003006a1fc43f68923126e189425a888d001e10ec1958065004224bc131817b1dba34a40188018801f24dc49187ed0fe200ec0098ab90efa314c0f48057118a03043fc831f0262003a016c00b000e016200fc00b000e004c00f82b11255007e005801f000200144f5832d0d3a02440108c71147a09b40e8802d014a05b2016c13b07a607c2005c1470003001c002800b132200b44cd832f013a0cb434e8f7318e20bf40e9803900ce0a6c1138253000206bc17840398bb217443ff402d8076004c55c800b10161df43d08c530ef61dd439d829303d21a5c44f802d000627ac4c48625096a00dc46b8039034e178c0e685eb0bd21c6a01bc9eb1312189401d80031016201c003899100261a5c002843b06560194010899304c605ec22a8453131a00c618585ab02320e8c1c582c0805b002c01680310d36235a018c03b00262ae4005802d1016201c3be8c5303d227ac24e8989063a1fe4098803c805b004c15889208017002c0168031013a0bf47b9403180260ac449b402d80161c9c009802d05622312016c00b13d600ec0098293000e00b41588922805b2ae43be87a118a61dec39d81e90d2e18940d385e30ff207345d4831f0f7a321406081131c8e0afc38c87170db21e3c09b85c9002b00b4750400b8076004c55c877f0e6a00dc0f4877b0efa314c3d08031002a000c003800b05f6353c0e98268807b2ae43be8c5303d2003c09987f8802b089401d80050bde3a843ee801503da0cac21d82d900420bb40008a55053a054c06b80ed1155005600980070c12309c4f5883f044e0a4c01d8005109a00e460b832d0d3a3dcc00a825304da04ec04a82f080731cec34b81a70c4a2ea42f18d7d063e073425a8c850b4e00f2018c0370076004c55c877b006200e40014031807617bc7508030806f087401b80398d460bec030825a806f087401d801315721dec1498007000617bc0168031985e27ac003803b00261a5c00288a11152229c2b88d7d0df222d4314832d05363c6c456402d8bde2ae43be87a10efe1ebc39a841d0ef61a5c1798a0b0aee3b3400685a7022601bc2918e090e1e1c3436c878f0e5604e42e582c30312178a015cba90ff2044c0d3802f001d006e01080850521001e0168003006200ac003801b11a627ac46c802d0006027447686250076004c03c849d05f60c740b78140805b00ec003802b110a00b4009807915721dfc3d7801b11a60ac4462814711ae213403d82f307c2087447685c100ce0a6a015c32f005a006c009803b006e088421d800305da3a643bf877b083a1cd43d7875b005607a400c8039116a0ac43058937028e266c60b88cd043a3abc6178e2913a500e62ac8206805700ec0098221000614a401540378656006c01d808b12fe07a401a890b093a10ec00182ed05ee39d44b540358562004a016c03b0906001c20088dd065e05fa00dc013000e006c15780788037004c00d8003007614a4157802b83da023c049843b0e82079c17682f7016239d4056401b800e00741108078800f001c001809d0036004c157802b0076121c0f1801318de1df46298193080202c4066810d0ff100ae003800300470c8c038401d855e) (ReplayFast.packedGroup 1 0x178e00041768f730019000600480070002034c01d80130d2e00140058079001a027419680810006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22981 : (runProg 6 (evenMask 217) (s22981,get4 s22981 0) p22981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h44 h76 h86 h88 h90 h96 h102 h104 h108 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6633 u40 40) u44 44) u104 104) u108 108)
  have u95 := (R (R (R (R Z6634 u40 40) u44 44) u104 104) u108 108)
  have u47 := (R (R (R (R Z6635 u40 40) u44 44) u104 104) u108 108)
  have u111 := (R (R (R (R Z6636 u40 40) u44 44) u104 104) u108 108)
  have u24 := (R (R (R (R (R Z7547 u40 40) u44 44) u88 88) u104 104) u108 108)
  have u52 := (R (R (R (R (R Z7824 u40 40) u44 44) u104 104) u108 108) u116 116)
  have good : Claims4 f s22981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4313 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5759 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2136,(R u127 Z3061 127)⟩,⟨⟨Z167,Z4901,Z167,Z167⟩,⟨(R u86 Z1119 86),Z6870,(R u86 Z1119 86),(R u86 Z1119 86)⟩,Z2358,(R u127 Z3250 127)⟩,⟨⟨(R u24 Z365 24),Z5177,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1452,(R (R Z7195 u40 40) u104 104),Z1452,Z1452⟩,(R u113 Z2574 113),Z3493⟩,⟨⟨(R u79 Z646 79),Z5469,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1814,(R (R (R (R Z7668 u40 40) u44 44) u104 104) u108 108),Z1814,Z1814⟩,(R u127 Z2846 127),Z3761⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4411 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,Z5843,Z941,Z941⟩,Z2171,(R u63 Z3126 63)⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z7009 u40 40) u104 104),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,Z2393,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5222 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R Z7272 u40 40) u104 104),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,(R u52 Z2655 52),Z3546⟩,⟨⟨Z692,(R (R Z5524 u26 26) u90 90),Z692,Z692⟩,⟨Z1873,(R (R Z7725 u44 44) u108 108),Z1873,Z1873⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z976 24),(R (R Z6743 u44 44) u108 108),(R u24 Z976 24),(R u24 Z976 24)⟩,Z2235,Z3182⟩,⟨⟨Z258,(R Z5054 u76 76),Z258,Z258⟩,⟨(R Z1259 u26 26),Z7058,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R (R (R Z2505 u104 104) u108 108) u111 111),Z3357⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5255,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7357 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2727 113),Z3595⟩,⟨⟨Z721,(R (R (R Z5551 u26 26) u90 90) u102 102),Z721,Z721⟩,⟨Z1933,(R (R Z7762 u44 44) u108 108),Z1933,Z1933⟩,Z2965,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4820 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R Z6832 u40 40) u104 104),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,Z2340,Z3220⟩,⟨⟨(R u15 Z309 15),(R (R Z5108 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1376,Z7150,Z1376,Z1376⟩,(R u113 Z2537 113),Z3434⟩,⟨⟨Z567,Z5308,Z567,Z567⟩,⟨(R Z1760 u102 102),(R (R Z7470 u40 40) u104 104),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u86 Z2783 86),Z3686⟩,⟨⟨(R u15 Z760 15),(R (R Z5574 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R (R (R Z7825 u40 40) u44 44) u104 104) u108 108),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R Z3015 u90 90),(R Z4111 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4370 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,Z5785,Z864,Z864⟩,Z2144,Z3071⟩,⟨⟨Z179,(R Z4918 u76 76),Z179,Z179⟩,⟨(R (R u86 Z1123 86) u88 88),Z6880,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,Z2362,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R Z400 u88 88),Z5189,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1471 u31 31),(R (R Z7222 u44 44) u108 108),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R Z2593 u116 116),Z3500⟩,⟨⟨(R u79 Z657 79),(R (R Z5509 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u52 Z1821 52),(R (R Z7690 u40 40) u104 104),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u127 Z2852 127),Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4416 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z951,Z5863,Z951,Z951⟩,Z2182,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1181 u95 95),(R (R (R (R Z7017 u40 40) u44 44) u104 104) u108 108),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R Z2399 u102 102),(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5227 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1535 86),(R (R Z7283 u44 44) u108 108),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u52 Z2665 52),Z3557⟩,⟨⟨Z697,(R (R Z5528 u26 26) u90 90),Z697,Z697⟩,⟨Z1911,(R (R Z7741 u40 40) u104 104),Z1911,Z1911⟩,(R u49 Z2927 49),Z3848⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4780,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u52 (R u24 Z983 24) 52),Z6752,(R u52 (R u24 Z983 24) 52),(R u52 (R u24 Z983 24) 52)⟩,(R (R Z2240 u108 108) u111 111),Z3197⟩,⟨⟨(R Z272 u22 22),(R Z5064 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1277,(R (R Z7077 u44 44) u108 108),Z1277,Z1277⟩,(R u49 Z2518 49),Z3378⟩,⟨⟨Z512,Z5274,Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z7378 u40 40) u44 44) u104 104) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2738 113),Z3620⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5556 u26 26) u90 90) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1943,Z7774,Z1943,Z1943⟩,(R Z2989 u26 26),Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4824 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1051 86),Z6840,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R Z2345 u111 111),Z3224⟩,⟨⟨(R u79 Z331 79),(R (R Z5112 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1392 u95 95),(R (R Z7156 u40 40) u104 104),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u52 (R u49 Z2542 49) 52),Z3451⟩,⟨⟨(R Z588 u44 44),Z5312,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1765,(R (R Z7612 u40 40) u104 104),Z1765,Z1765⟩,(R u86 Z2797 86),Z3706⟩,⟨⟨(R u15 Z767 15),(R (R Z5578 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2110,(R (R Z7832 u40 40) u104 104),Z2110,Z2110⟩,(R u63 Z3019 63),(R (R Z4135 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4385 u26 26) u90 90) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z888 u26 26),(R Z5800 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,Z2154,Z3101⟩,⟨⟨(R Z188 u76 76),(R Z4933 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u86 Z1128 86) u88 88),Z6971,(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,Z2366,(R u63 Z3267 63)⟩,⟨⟨Z406,(R Z5213 u102 102),Z406,Z406⟩,⟨Z1490,(R (R Z7241 u40 40) u104 104),Z1490,Z1490⟩,(R u49 Z2610 49),Z3517⟩,⟨⟨Z669,(R (R Z5514 u26 26) u90 90),Z669,Z669⟩,⟨Z1848,Z7708,Z1848,Z1848⟩,(R u24 Z2863 24),Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z964,Z6721,Z964,Z964⟩,(R Z2186 u108 108),(R u127 Z3154 127)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1201 24),(R (R Z7027 u44 44) u108 108),(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R (R (R Z2476 u40 40) u44 44) u47 47),Z3321⟩,⟨⟨Z460,(R (R Z5231 u26 26) u90 90),Z460,Z460⟩,⟨(R u96 Z1644 96),(R (R Z7300 u40 40) u104 104),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u52 Z2672 52),Z3572⟩,⟨⟨Z708,(R (R (R Z5542 u26 26) u90 90) u102 102),Z708,Z708⟩,⟨(R Z1919 u102 102),(R (R (R (R Z7749 u40 40) u44 44) u104 104) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u113 Z2946 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4803,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u52 (R u24 Z989 24) 52),Z6769,(R u52 (R u24 Z989 24) 52),(R u52 (R u24 Z989 24) 52)⟩,(R Z2317 u47 47),Z3203⟩,⟨⟨Z284,Z5072,Z284,Z284⟩,⟨(R Z1285 u90 90),(R (R Z7123 u44 44) u108 108),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2527 113),Z3394⟩,⟨⟨(R u15 Z519 15),(R Z5283 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1712,(R (R Z7429 u44 44) u108 108),Z1712,Z1712⟩,(R u113 Z2745 113),Z3641⟩,⟨⟨(R u79 Z743 79),(R (R Z5564 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z7799 u40 40) u104 104),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,Z2997,(R (R Z3993 u26 26) u90 90)⟩⟩,⟨⟨⟨Z155,(R Z4869 u102 102),Z155,Z155⟩,⟨(R u86 Z1058 86),Z6844,(R u86 Z1058 86),(R u86 Z1058 86)⟩,Z2350,Z3228⟩,⟨⟨(R u79 Z341 79),(R Z5158 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1403,(R (R Z7163 u44 44) u108 108),Z1403,Z1403⟩,(R u49 Z2546 49),Z3460⟩,⟨⟨Z618,(R (R (R Z5422 u26 26) u90 90) u102 102),Z618,Z618⟩,⟨Z1796,Z7633,Z1796,Z1796⟩,(R u63 Z2814 63),Z3719⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5582 u26 26) u90 90),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2119,(R (R Z7844 u44 44) u108 108),Z2119,Z2119⟩,(R u63 Z3036 63),(R (R Z4199 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4398 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z909 86),(R Z5810 u102 102),(R u86 Z909 86),(R u86 Z909 86)⟩,Z2167,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R Z192 u76 76),(R Z4958 u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1135 24),(R (R Z6994 u40 40) u104 104),(R u24 Z1135 24),(R u24 Z1135 24)⟩,Z2380,(R u127 Z3291 127)⟩,⟨⟨(R u1 Z426 1),Z5218,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1497 u95 95),(R (R Z7252 u44 44) u108 108),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2635 113),Z3524⟩,⟨⟨Z688,(R (R Z5519 u26 26) u90 90),Z688,Z688⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z7716 u40 40) u104 104),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R (R Z2907 u88 88) u116 116),Z3810⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4754 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z6732,Z969,Z969⟩,(R (R Z2212 u44 44) u47 47),(R u127 Z3165 127)⟩,⟨⟨(R u65 Z239 65),(R Z5018 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u24 (R Z1208 u22 22) 24) u32 32),Z7042,(R (R u24 (R Z1208 u22 22) 24) u32 32),(R (R u24 (R Z1208 u22 22) 24) u32 32)⟩,(R (R (R Z2501 u104 104) u108 108) u111 111),Z3327⟩,⟨⟨(R Z484 u26 26),Z5237,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R (R Z7348 u44 44) u108 108),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,(R u49 Z2707 49),Z3579⟩,⟨⟨Z716,(R (R Z5547 u26 26) u90 90),Z716,Z716⟩,⟨Z1929,Z7755,Z1929,Z1929⟩,(R u113 Z2955 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4816 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1010,Z6817,Z1010,Z1010⟩,Z2328,Z3211⟩,⟨⟨(R Z295 u102 102),(R (R Z5103 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1366 u31 31),Z7133,(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u113 Z2532 113),Z3418⟩,⟨⟨(R u79 Z555 79),Z5294,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1737,Z7440,Z1737,Z1737⟩,Z2767,Z3672⟩,⟨⟨(R u79 Z751 79),(R (R Z5569 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2022,Z7813,Z2022,Z2022⟩,Z3008,(R (R (R Z4065 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z161,Z4894,Z161,Z161⟩,⟨(R u86 Z1109 86),(R (R Z6858 u44 44) u108 108),(R u86 Z1109 86),(R u86 Z1109 86)⟩,Z2354,(R u63 Z3241 63)⟩,⟨⟨Z349,(R Z5163 u102 102),Z349,Z349⟩,⟨(R u96 Z1427 96),Z7176,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u49 Z2550 49),Z3467⟩,⟨⟨(R u15 Z633 15),(R (R Z5427 u26 26) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1800,(R (R Z7645 u40 40) u104 104),Z1800,Z1800⟩,(R u127 Z2834 127),Z3756⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5586 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2128,(R u127 Z3050 127),Z4222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4314 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5773,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2141,(R u127 Z3062 127)⟩,⟨⟨Z173,(R Z4904 u76 76),Z173,Z173⟩,⟨(R u86 Z1120 86),Z6873,(R u86 Z1120 86),(R u86 Z1120 86)⟩,Z2359,(R u127 Z3253 127)⟩,⟨⟨(R Z375 u40 40),Z5183,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1453,(R (R Z7197 u44 44) u108 108),Z1453,Z1453⟩,(R u113 Z2575 113),Z3495⟩,⟨⟨(R u79 Z647 79),Z5470,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1815,(R (R Z7671 u40 40) u104 104),Z1815,Z1815⟩,(R u127 Z2847 127),Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4413 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z948,Z5846,Z948,Z948⟩,Z2179,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4969 u26 26) u76 76) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z7011 u44 44) u108 108),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R Z2395 u102 102),(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5223 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R (R (R Z7273 u40 40) u44 44) u104 104) u108 108),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,(R u52 Z2658 52),Z3547⟩,⟨⟨Z693,(R (R Z5525 u26 26) u90 90),Z693,Z693⟩,⟨Z1879,(R (R Z7726 u44 44) u108 108),Z1879,Z1879⟩,(R u49 Z2917 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4775 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u52 (R u24 Z977 24) 52),Z6744,(R u52 (R u24 Z977 24) 52),(R u52 (R u24 Z977 24) 52)⟩,(R (R Z2236 u108 108) u111 111),Z3194⟩,⟨⟨Z262,Z5058,Z262,Z262⟩,⟨(R Z1260 u26 26),(R (R Z7063 u44 44) u108 108),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2509 49),Z3359⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5268 u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7363 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2731 113),Z3596⟩,⟨⟨Z722,(R (R (R Z5552 u26 26) u90 90) u102 102),Z722,Z722⟩,⟨Z1934,Z7764,Z1934,Z1934⟩,Z2976,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4821 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,(R (R Z6834 u44 44) u108 108),Z1023,Z1023⟩,(R Z2342 u111 111),Z3221⟩,⟨⟨(R u15 Z320 15),(R (R Z5109 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1388 u95 95),(R (R Z7152 u40 40) u104 104),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u113 Z2538 113),Z3437⟩,⟨⟨Z579,Z5309,Z579,Z579⟩,⟨(R Z1761 u102 102),(R (R Z7472 u40 40) u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u86 Z2788 86),Z3697⟩,⟨⟨(R u15 Z762 15),(R (R Z5575 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,(R (R (R (R Z7826 u40 40) u44 44) u104 104) u108 108),Z2083,Z2083⟩,(R Z3016 u90 90),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4371 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5797 u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,Z2145,(R u52 Z3073 52)⟩,⟨⟨Z180,(R Z4922 u76 76),Z180,Z180⟩,⟨(R (R u86 Z1124 86) u88 88),(R (R Z6894 u40 40) u104 104),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,Z2363,Z3264⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5208 u26 26) u90 90),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1473 u31 31),Z7227,(R Z1473 u31 31),(R Z1473 u31 31)⟩,Z2594,Z3501⟩,⟨⟨(R u79 Z658 79),(R (R Z5511 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1822,Z7693,Z1822,Z1822⟩,Z2855,Z3769⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4418 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z952,Z5865,Z952,Z952⟩,(R Z2183 u108 108),(R u127 Z3151 127)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1188 24),(R (R Z7018 u40 40) u104 104),(R u24 Z1188 24),(R u24 Z1188 24)⟩,(R Z2400 u102 102),Z3317⟩,⟨⟨(R u65 Z452 65),(R (R Z5228 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u86 Z1540 86) 96),(R (R Z7285 u44 44) u108 108),(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,(R u52 Z2667 52),Z3559⟩,⟨⟨Z702,(R (R Z5529 u26 26) u90 90),Z702,Z702⟩,⟨Z1913,(R (R Z7743 u44 44) u108 108),Z1913,Z1913⟩,(R u49 Z2932 49),Z3849⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4782,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u52 Z985 52),(R (R Z6757 u40 40) u104 104),(R u52 Z985 52),(R u52 Z985 52)⟩,(R Z2241 u111 111),Z3198⟩,⟨⟨Z275,Z5067,Z275,Z275⟩,⟨Z1280,Z7080,Z1280,Z1280⟩,(R u49 Z2524 49),Z3380⟩,⟨⟨(R u15 Z513 15),Z5275,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7381 u40 40) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2739 113),Z3632⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5557 u26 26) u90 90) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1944,(R (R (R (R Z7777 u40 40) u44 44) u104 104) u108 108),Z1944,Z1944⟩,(R Z2990 u26 26),Z3885⟩⟩,⟨⟨⟨Z141,(R (R Z4825 u26 26) u90 90),Z141,Z141⟩,⟨(R u86 Z1052 86),(R (R Z6841 u40 40) u104 104),(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R Z2347 u111 111),Z3225⟩,⟨⟨(R u79 Z334 79),(R (R Z5113 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1393 u95 95),(R (R Z7158 u44 44) u108 108),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u52 (R u49 Z2543 49) 52),Z3452⟩,⟨⟨(R Z589 u44 44),(R (R Z5418 u26 26) u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1770,(R (R (R (R Z7613 u40 40) u44 44) u104 104) u108 108),Z1770,Z1770⟩,(R Z2800 u102 102),Z3710⟩,⟨⟨(R u79 Z786 79),(R (R Z5579 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2112,(R (R Z7833 u44 44) u108 108),Z2112,Z2112⟩,(R u63 Z3023 63),Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4387 u26 26) u90 90) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5801 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,Z2155,Z3110⟩,⟨⟨(R Z189 u76 76),(R Z4934 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1129,(R (R Z6977 u44 44) u108 108),Z1129,Z1129⟩,Z2367,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z414 1),Z5214,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1494 u95 95),(R (R Z7243 u44 44) u108 108),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u113 Z2632 113),Z3519⟩,⟨⟨Z671,(R (R Z5516 u26 26) u90 90),Z671,Z671⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z7710,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R u52 (R u24 Z2866 24) 52),Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4747 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z965,(R (R Z6724 u40 40) u104 104),Z965,Z965⟩,(R Z2188 u108 108),(R u127 Z3162 127)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u24 (R Z1203 u22 22) 24) u32 32),(R (R Z7029 u44 44) u108 108),(R (R u24 (R Z1203 u22 22) 24) u32 32),(R (R u24 (R Z1203 u22 22) 24) u32 32)⟩,(R (R Z2477 u44 44) u47 47),Z3323⟩,⟨⟨Z470,(R (R Z5232 u26 26) u90 90),Z470,Z470⟩,⟨(R u96 Z1645 96),(R (R Z7325 u40 40) u104 104),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u52 Z2673 52),Z3574⟩,⟨⟨Z711,(R (R Z5543 u26 26) u90 90),Z711,Z711⟩,⟨(R Z1920 u102 102),(R (R Z7750 u40 40) u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u113 Z2947 113),Z3863⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z998,(R (R Z6772 u40 40) u104 104),Z998,Z998⟩,(R Z2318 u47 47),Z3208⟩,⟨⟨(R u86 Z285 86),(R (R Z5088 u26 26) u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1286 u90 90),(R (R Z7130 u40 40) u104 104),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2529 113),Z3395⟩,⟨⟨(R u15 Z531 15),(R Z5284 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1723,Z7434,Z1723,Z1723⟩,Z2750,Z3642⟩,⟨⟨(R u79 Z744 79),(R (R Z5565 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z7801 u40 40) u104 104),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,Z3002,(R (R Z3994 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R Z4871 u102 102),Z158,Z158⟩,⟨Z1075,Z6846,Z1075,Z1075⟩,Z2351,Z3229⟩,⟨⟨(R u79 Z343 79),(R Z5160 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1404,(R (R Z7166 u44 44) u108 108),Z1404,Z1404⟩,(R u49 Z2547 49),Z3462⟩,⟨⟨(R u15 Z620 15),(R (R Z5423 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1797,Z7635,Z1797,Z1797⟩,(R u63 Z2815 63),Z3724⟩,⟨⟨(R u79 Z793 79),(R (R Z5583 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2121,(R (R Z7845 u44 44) u108 108),Z2121,Z2121⟩,(R u63 Z3037 63),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4406 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z914 u90 90),(R Z5811 u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,Z2168,(R (R Z3122 u108 108) u116 116)⟩,⟨⟨(R Z193 u76 76),(R Z4962 u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1155 u31 31),(R (R Z6996 u44 44) u108 108),(R Z1155 u31 31),(R Z1155 u31 31)⟩,Z2381,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z434 65),Z5219,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1499 u95 95),Z7255,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2636 113),Z3525⟩,⟨⟨Z689,(R (R Z5520 u26 26) u90 90),Z689,Z689⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z7717 u40 40) u104 104),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4770 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,Z6733,Z970,Z970⟩,(R (R Z2214 u44 44) u47 47),(R u127 Z3166 127)⟩,⟨⟨Z244,(R Z5033 u76 76),Z244,Z244⟩,⟨Z1235,(R (R Z7046 u40 40) u104 104),Z1235,Z1235⟩,(R (R (R Z2502 u104 104) u108 108) u111 111),Z3351⟩,⟨⟨Z492,Z5241,Z492,Z492⟩,⟨(R u96 (R Z1655 u95 95) 96),Z7349,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,(R u49 Z2713 49),Z3589⟩,⟨⟨Z717,(R (R Z5548 u26 26) u90 90),Z717,Z717⟩,⟨Z1930,Z7758,Z1930,Z1930⟩,(R u113 Z2956 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4817 u26 26) u90 90) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z6818,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,Z2330,Z3214⟩,⟨⟨Z300,(R (R Z5105 u26 26) u90 90),Z300,Z300⟩,⟨Z1369,Z7135,Z1369,Z1369⟩,(R u113 Z2534 113),Z3420⟩,⟨⟨(R u79 Z556 79),Z5299,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1752,(R (R Z7463 u44 44) u108 108),Z1752,Z1752⟩,(R Z2775 u22 22),Z3680⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5570 u26 26) u90 90),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R (R (R Z7818 u40 40) u44 44) u104 104) u108 108),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3012,(R (R (R Z4066 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z164,Z4897,Z164,Z164⟩,⟨(R u86 Z1110 86),Z6861,(R u86 Z1110 86),(R u86 Z1110 86)⟩,Z2355,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z353,(R Z5164 u102 102),Z353,Z353⟩,⟨(R u96 Z1438 96),(R (R Z7181 u40 40) u104 104),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u49 Z2551 49),Z3488⟩,⟨⟨(R u15 Z634 15),(R (R Z5428 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1810,(R (R Z7647 u44 44) u108 108),Z1810,Z1810⟩,(R u127 Z2837 127),Z3758⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5640,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2133,(R u127 Z3051 127),Z4238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4315 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5779,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2142,(R u127 Z3063 127)⟩,⟨⟨Z174,(R (R (R Z4907 u26 26) u76 76) u90 90),Z174,Z174⟩,⟨(R u86 Z1121 86),(R (R Z6874 u44 44) u108 108),(R u86 Z1121 86),(R u86 Z1121 86)⟩,Z2360,(R u127 Z3254 127)⟩,⟨⟨Z380,Z5186,Z380,Z380⟩,⟨Z1466,Z7216,Z1466,Z1466⟩,(R u113 Z2576 113),Z3496⟩,⟨⟨(R u79 Z648 79),Z5484,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,(R (R Z7680 u44 44) u108 108),Z1817,Z1817⟩,(R u127 Z2849 127),Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4414 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z949,Z5849,Z949,Z949⟩,Z2180,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z212 1),(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z7012,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R Z2396 u102 102),(R u127 Z3298 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5225 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1529 96),(R (R Z7274 u40 40) u104 104),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u52 Z2661 52),Z3550⟩,⟨⟨Z694,(R (R Z5526 u26 26) u90 90),Z694,Z694⟩,⟨Z1880,Z7728,Z1880,Z1880⟩,(R u49 Z2920 49),Z3842⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4777,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u52 Z980 52),Z6746,(R u52 Z980 52),(R u52 Z980 52)⟩,(R (R Z2237 u108 108) u111 111),Z3195⟩,⟨⟨(R Z268 u22 22),(R (R Z5059 u26 26) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1273,Z7072,Z1273,Z1273⟩,(R u49 Z2510 49),Z3372⟩,⟨⟨(R Z510 u90 90),Z5270,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7370 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2732 113),Z3602⟩,⟨⟨Z723,(R (R (R Z5554 u26 26) u90 90) u102 102),Z723,Z723⟩,⟨Z1941,Z7765,Z1941,Z1941⟩,Z2977,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4822 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),Z6835,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R Z2343 u111 111),Z3222⟩,⟨⟨Z323,(R (R Z5110 u26 26) u90 90),Z323,Z323⟩,⟨(R Z1389 u95 95),(R (R (R (R Z7153 u40 40) u44 44) u104 104) u108 108),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u113 Z2540 113),Z3439⟩,⟨⟨Z586,Z5310,Z586,Z586⟩,⟨Z1762,(R (R Z7479 u44 44) u108 108),Z1762,Z1762⟩,(R u86 Z2792 86),Z3703⟩,⟨⟨(R u15 Z763 15),(R (R Z5576 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2107,(R (R Z7828 u40 40) u104 104),Z2107,Z2107⟩,(R Z3017 u90 90),(R (R Z4133 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4374 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5798 u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,Z2146,(R u52 Z3086 52)⟩,⟨⟨Z183,(R (R (R Z4923 u26 26) u76 76) u90 90),Z183,Z183⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R Z6896 u44 44) u108 108),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,Z2364,(R u63 Z3265 63)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5209,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1478,(R (R Z7233 u44 44) u108 108),Z1478,Z1478⟩,(R u52 (R u49 Z2597 49) 52),Z3503⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5512 u26 26) u90 90) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u52 Z1828 52),Z7695,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2859,Z3771⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4610 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z960,Z5870,Z960,Z960⟩,(R Z2184 u108 108),(R u127 Z3152 127)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1189 24),(R (R Z7020 u40 40) u104 104),(R u24 Z1189 24),(R u24 Z1189 24)⟩,Z2454,Z3318⟩,⟨⟨Z455,(R (R Z5229 u26 26) u90 90),Z455,Z455⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z7286 u44 44) u108 108),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,(R u52 Z2670 52),Z3560⟩,⟨⟨Z703,(R (R Z5530 u26 26) u90 90),Z703,Z703⟩,⟨Z1917,Z7744,Z1917,Z1917⟩,(R u113 Z2940 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4783,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 Z986 52),(R (R Z6759 u44 44) u108 108),(R u52 Z986 52),(R u52 Z986 52)⟩,Z2295,Z3200⟩,⟨⟨(R u86 Z276 86),Z5069,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1282 u90 90),(R (R Z7100 u40 40) u104 104),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u113 Z2525 113),Z3382⟩,⟨⟨(R u15 Z517 15),(R Z5278 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7388 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2743 113),Z3633⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R Z5558 u26 26) u90 90) u102 102),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R Z1948 u40 40),(R (R Z7780 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2992,Z3886⟩⟩,⟨⟨⟨Z146,Z4864,Z146,Z146⟩,⟨(R u86 Z1053 86),Z6842,(R u86 Z1053 86),(R u86 Z1053 86)⟩,Z2348,Z3226⟩,⟨⟨(R u79 Z335 79),(R (R Z5114 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1394,Z7159,Z1394,Z1394⟩,(R u52 (R u49 Z2544 49) 52),Z3456⟩,⟨⟨(R Z590 u44 44),(R (R Z5419 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1783,(R (R Z7614 u40 40) u104 104),Z1783,Z1783⟩,Z2806,Z3716⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z5580 u26 26) u90 90),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2113,(R (R Z7836 u44 44) u108 108),Z2113,Z2113⟩,(R u63 Z3024 63),(R (R Z4197 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4389 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z902 86),(R Z5807 u102 102),(R u86 Z902 86),(R u86 Z902 86)⟩,Z2156,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨Z190,(R Z4936 u76 76),Z190,Z190⟩,⟨(R u24 Z1130 24),(R (R Z6985 u40 40) u104 104),(R u24 Z1130 24),(R u24 Z1130 24)⟩,Z2368,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z415 1),Z5215,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1495 u95 95),Z7247,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u113 Z2633 113),Z3521⟩,⟨⟨Z677,(R (R Z5517 u26 26) u90 90),Z677,Z677⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R (R (R Z7713 u40 40) u44 44) u104 104) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u52 Z2870 52),Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4748 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z966,(R (R Z6726 u44 44) u108 108),Z966,Z966⟩,Z2189,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u24 (R Z1204 u22 22) 24) u32 32),(R (R Z7030 u44 44) u108 108),(R (R u24 (R Z1204 u22 22) 24) u32 32),(R (R u24 (R Z1204 u22 22) 24) u32 32)⟩,(R (R Z2478 u40 40) u47 47),Z3324⟩,⟨⟨Z472,(R (R Z5233 u26 26) u90 90),Z472,Z472⟩,⟨(R u96 Z1651 96),(R (R Z7338 u44 44) u108 108),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2700,Z3575⟩,⟨⟨Z714,(R (R Z5545 u26 26) u90 90),Z714,Z714⟩,⟨(R Z1922 u102 102),(R (R Z7752 u40 40) u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u113 Z2952 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4813 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,Z6778,Z999,Z999⟩,(R Z2319 u47 47),Z3209⟩,⟨⟨(R u86 Z287 86),(R Z5093 u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1341,Z7131,Z1341,Z1341⟩,(R u113 Z2530 113),Z3412⟩,⟨⟨(R u79 Z550 79),Z5290,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1735,(R (R Z7437 u40 40) u104 104),Z1735,Z1735⟩,Z2753,Z3649⟩,⟨⟨(R u79 Z747 79),(R (R Z5567 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2015,(R (R Z7808 u44 44) u108 108),Z2015,Z2015⟩,Z3003,(R (R Z3995 u26 26) u90 90)⟩⟩,⟨⟨⟨Z159,(R Z4872 u102 102),Z159,Z159⟩,⟨(R u86 Z1107 86),Z6847,(R u86 Z1107 86),(R u86 Z1107 86)⟩,Z2352,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z344 79),(R Z5161 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1414,Z7168,Z1414,Z1414⟩,(R u49 Z2548 49),Z3463⟩,⟨⟨(R u15 Z621 15),(R (R Z5424 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1798,Z7639,Z1798,Z1798⟩,(R u63 Z2824 63),Z3733⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5584 u26 26) u90 90),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2122,Z7851,Z2122,Z2122⟩,(R u127 Z3045 127),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4409 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z5815 u102 102),Z917,Z917⟩,Z2169,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z194,(R Z4963 u76 76),Z194,Z194⟩,⟨Z1167,Z6997,Z1167,Z1167⟩,Z2386,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u65 Z437 65),Z5220,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,Z7256,Z1500,Z1500⟩,(R Z2645 u116 116),Z3536⟩,⟨⟨Z690,(R (R Z5522 u26 26) u90 90),Z690,Z690⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z7718 u44 44) u108 108),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R (R Z2909 u88 88) u104 104),Z3814⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,Z6737,Z973,Z973⟩,Z2229,Z3175⟩,⟨⟨Z247,(R Z5044 u76 76),Z247,Z247⟩,⟨Z1247,(R (R Z7048 u44 44) u108 108),Z1247,Z1247⟩,(R (R Z2503 u108 108) u111 111),Z3352⟩,⟨⟨Z503,Z5243,Z503,Z503⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z7351,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,(R u49 Z2717 49),Z3591⟩,⟨⟨Z718,(R (R Z5549 u26 26) u90 90),Z718,Z718⟩,⟨Z1931,(R (R Z7759 u44 44) u108 108),Z1931,Z1931⟩,(R u113 Z2958 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4818 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z6824 u44 44) u108 108),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,Z2331,Z3215⟩,⟨⟨(R u15 Z305 15),(R (R (R Z5106 u26 26) u90 90) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1371,Z7136,Z1371,Z1371⟩,(R u113 Z2535 113),Z3432⟩,⟨⟨(R u79 Z557 79),Z5300,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1753,Z7466,Z1753,Z1753⟩,(R Z2776 u22 22),Z3682⟩,⟨⟨Z758,(R (R Z5571 u26 26) u90 90),Z758,Z758⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7819 u40 40) u104 104),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R Z3013 u90 90),(R (R (R Z4067 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z165,Z4898,Z165,Z165⟩,⟨(R u86 Z1111 86),(R (R (R (R Z6864 u40 40) u44 44) u104 104) u108 108),(R u86 Z1111 86),(R u86 Z1111 86)⟩,Z2356,(R u127 Z3248 127)⟩,⟨⟨(R u24 Z356 24),Z5173,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z7183 u44 44) u108 108),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u113 Z2572 113),Z3489⟩,⟨⟨Z643,(R (R Z5429 u26 26) u90 90),Z643,Z643⟩,⟨Z1812,(R (R Z7660 u40 40) u104 104),Z1812,Z1812⟩,(R u127 Z2840 127),Z3759⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5650,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2134,(R u127 Z3056 127),Z4242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4369 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5783,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2143,Z3068⟩,⟨⟨Z177,(R (R Z4912 u76 76) u102 102),Z177,Z177⟩,⟨(R u86 Z1122 86),(R (R Z6876 u44 44) u108 108),(R u86 Z1122 86),(R u86 Z1122 86)⟩,Z2361,(R u127 Z3257 127)⟩,⟨⟨Z390,Z5187,Z390,Z390⟩,⟨(R Z1470 u31 31),(R (R Z7220 u40 40) u104 104),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u113 Z2577 113),Z3498⟩,⟨⟨(R u79 Z656 79),Z5506,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1818,Z7689,Z1818,Z1818⟩,(R u127 Z2850 127),Z3764⟩⟩,⟨⟨⟨Z35,(R (R Z4415 u26 26) u90 90),Z35,Z35⟩,⟨Z950,Z5860,Z950,Z950⟩,Z2181,(R u63 Z3139 63)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1180 u88 88) u95 95),Z7014,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R Z2398 u102 102),(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5226 u26 26) u90 90) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1530 96),(R (R Z7276 u40 40) u104 104),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u52 Z2664 52),Z3553⟩,⟨⟨Z695,(R (R Z5527 u26 26) u90 90),Z695,Z695⟩,⟨Z1896,(R (R Z7734 u40 40) u104 104),Z1896,Z1896⟩,(R u49 Z2921 49),Z3847⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z982 24),Z6747,(R u24 Z982 24),(R u24 Z982 24)⟩,(R (R Z2238 u108 108) u111 111),Z3196⟩,⟨⟨(R Z270 u22 22),Z5063,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1274,(R (R Z7075 u40 40) u104 104),Z1274,Z1274⟩,(R u49 Z2514 49),Z3375⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5273,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7375,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2733 113),Z3613⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5555 u26 26) u90 90) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1942,Z7768,Z1942,Z1942⟩,Z2986,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4823 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1048 u22 22),Z6839,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R Z2344 u111 111),Z3223⟩,⟨⟨(R u79 Z328 79),(R (R Z5111 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1390 u95 95),(R (R Z7154 u40 40) u104 104),(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2541,Z3449⟩,⟨⟨(R Z587 u44 44),Z5311,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1763 u102 102),(R (R Z7481 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u86 Z2794 86),Z3704⟩,⟨⟨(R u15 Z765 15),(R (R Z5577 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2108,(R (R Z7829 u40 40) u104 104),Z2108,Z2108⟩,Z3018,(R (R Z4134 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4384 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z887 u22 22),(R Z5799 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,Z2153,(R Z3094 u44 44)⟩,⟨⟨Z186,(R Z4927 u76 76),Z186,Z186⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z6910 u40 40) u104 104),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,Z2365,(R u63 Z3266 63)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5210,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1480,Z7238,Z1480,Z1480⟩,(R u52 (R u49 Z2598 49) 52),Z3505⟩,⟨⟨(R u79 Z660 79),(R (R Z5513 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u52 Z1834 52),(R (R Z7705 u40 40) u104 104),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u52 Z2860 52),Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4734 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z5872,Z961,Z961⟩,(R Z2185 u108 108),(R u127 Z3153 127)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1192 24),(R (R Z7022 u44 44) u108 108),(R u24 Z1192 24),(R u24 Z1192 24)⟩,(R (R (R Z2475 u40 40) u44 44) u47 47),Z3320⟩,⟨⟨Z459,(R (R Z5230 u26 26) u90 90),Z459,Z459⟩,⟨(R u96 Z1542 96),Z7292,(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u52 Z2671 52),Z3561⟩,⟨⟨Z705,(R (R Z5531 u26 26) u90 90),Z705,Z705⟩,⟨(R Z1918 u102 102),Z7746,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u113 Z2943 113),Z3860⟩⟩,⟨⟨⟨Z88,(R (R Z4799 u26 26) u90 90),Z88,Z88⟩,⟨(R u52 (R u24 Z988 24) 52),Z6760,(R u52 (R u24 Z988 24) 52),(R u52 (R u24 Z988 24) 52)⟩,Z2300,Z3201⟩,⟨⟨(R u86 Z281 86),Z5070,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1283 u90 90),(R (R Z7121 u40 40) u104 104),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 Z2526 113),Z3392⟩,⟨⟨(R u15 Z518 15),(R Z5282 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7391 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2744 113),Z3639⟩,⟨⟨(R u79 Z742 79),(R (R Z5562 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1950 u40 40),(R (R (R (R Z7798 u40 40) u44 44) u104 104) u108 108),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2994,(R (R Z3919 u26 26) u90 90)⟩⟩,⟨⟨⟨Z152,Z4865,Z152,Z152⟩,⟨(R u86 Z1057 86),(R (R Z6843 u44 44) u108 108),(R u86 Z1057 86),(R u86 Z1057 86)⟩,Z2349,Z3227⟩,⟨⟨(R u79 Z340 79),Z5153,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1402,Z7162,Z1402,Z1402⟩,(R u52 (R u49 Z2545 49) 52),Z3458⟩,⟨⟨(R Z591 u44 44),(R (R Z5421 u26 26) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1789,(R (R Z7616 u40 40) u104 104),Z1789,Z1789⟩,(R u63 Z2811 63),Z3718⟩,⟨⟨(R u79 Z788 79),(R (R Z5581 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2116,Z7839,Z2116,Z2116⟩,(R u63 Z3025 63),(R (R Z4198 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4391 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z903 86),(R Z5808 u102 102),(R u86 Z903 86),(R u86 Z903 86)⟩,(R Z2159 u44 44),(R Z3119 u116 116)⟩,⟨⟨(R Z191 u76 76),(R (R (R Z4952 u26 26) u76 76) u90 90),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1132 24),Z6993,(R u24 Z1132 24),(R u24 Z1132 24)⟩,Z2377,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z423 1),Z5216,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1496 u95 95),(R (R Z7250 u40 40) u104 104),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2634 113),Z3522⟩,⟨⟨Z679,(R (R Z5518 u26 26) u90 90),Z679,Z679⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z7714 u40 40) u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u52 (R u24 Z2872 24) 52),Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4751,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z967,Z6729,Z967,Z967⟩,(R (R Z2211 u44 44) u47 47),(R u127 Z3164 127)⟩,⟨⟨(R u65 Z238 65),(R Z4988 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z7032,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,(R (R (R Z2479 u40 40) u44 44) u47 47),Z3325⟩,⟨⟨(R Z483 u26 26),(R (R Z5234 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z7346 u40 40) u104 104),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,(R u49 Z2706 49),Z3578⟩,⟨⟨Z715,(R (R Z5546 u26 26) u90 90),Z715,Z715⟩,⟨Z1923,(R (R Z7754 u44 44) u108 108),Z1923,Z1923⟩,(R u113 Z2953 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4814 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1004,Z6807,Z1004,Z1004⟩,Z2326,Z3210⟩,⟨⟨(R u86 Z290 86),(R (R Z5102 u26 26) u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1364 u31 31),(R (R Z7132 u44 44) u108 108),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u113 Z2531 113),Z3417⟩,⟨⟨(R u79 Z551 79),Z5291,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1736,(R (R Z7439 u44 44) u108 108),Z1736,Z1736⟩,Z2764,Z3665⟩,⟨⟨(R u79 Z748 79),(R (R Z5568 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2016,(R (R Z7810 u44 44) u108 108),Z2016,Z2016⟩,Z3005,(R Z4054 u76 76)⟩⟩,⟨⟨⟨Z160,(R Z4875 u102 102),Z160,Z160⟩,⟨(R u86 Z1108 86),(R (R Z6849 u40 40) u104 104),(R u86 Z1108 86),(R u86 Z1108 86)⟩,Z2353,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z346 79),(R Z5162 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 Z1425 96),Z7169,(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u49 Z2549 49),Z3465⟩,⟨⟨(R u15 Z622 15),(R (R Z5425 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1799,Z7641,Z1799,Z1799⟩,(R u63 Z2826 63),Z3735⟩,⟨⟨Z811,(R (R Z5585 u26 26) u90 90),Z811,Z811⟩,Z2125,(R u127 Z3049 127),(R Z4218 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4410 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,Z5835,Z940,Z940⟩,Z2170,(R u63 Z3125 63)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,Z6999,Z1168,Z1168⟩,Z2390,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z440 65),Z5221,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1510,(R (R Z7265 u40 40) u104 104),Z1510,Z1510⟩,(R u52 Z2652 52),Z3545⟩,⟨⟨Z691,(R (R (R Z5523 u26 26) u90 90) u102 102),Z691,Z691⟩,⟨Z1871,(R (R Z7723 u44 44) u108 108),Z1871,Z1871⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4772,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 Z974 52),Z6738,(R u52 Z974 52),(R u52 Z974 52)⟩,Z2230,Z3177⟩,⟨⟨Z249,(R Z5051 u76 76),Z249,Z249⟩,⟨Z1248,Z7051,Z1248,Z1248⟩,(R (R Z2504 u104 104) u111 111),Z3353⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5244,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z7355 u40 40) u104 104),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,(R u49 Z2719 49),Z3593⟩,⟨⟨Z720,(R (R Z5550 u26 26) u90 90),Z720,Z720⟩,⟨Z1932,(R (R Z7761 u44 44) u108 108),Z1932,Z1932⟩,Z2961,Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4819 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z6829,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,Z2339,Z3217⟩,⟨⟨(R u15 Z308 15),(R (R Z5107 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1375,(R (R Z7145 u40 40) u104 104),Z1375,Z1375⟩,(R u113 Z2536 113),Z3433⟩,⟨⟨(R Z562 u76 76),Z5307,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1759 u102 102),(R (R (R (R Z7469 u40 40) u44 44) u104 104) u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R Z2778 u22 22),Z3684⟩,⟨⟨(R u15 Z759 15),(R (R Z5573 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R (R (R Z7823 u40 40) u44 44) u104 104) u108 108),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R Z3014 u90 90),(R Z4109 u76 76)⟩⟩,⟨⟨⟨Z166,Z4900,Z166,Z166⟩,⟨(R u86 Z1112 86),(R (R Z6865 u40 40) u104 104),(R u86 Z1112 86),(R u86 Z1112 86)⟩,Z2357,(R u127 Z3249 127)⟩,⟨⟨(R u24 Z359 24),Z5174,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1447,Z7194,Z1447,Z1447⟩,(R u113 Z2573 113),Z3491⟩,⟨⟨(R u79 Z645 79),(R (R Z5430 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1813,Z7665,Z1813,Z1813⟩,(R u127 Z2841 127),Z3760⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5758 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2135,(R u127 Z3057 127),Z4250⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22981 ok22981)
