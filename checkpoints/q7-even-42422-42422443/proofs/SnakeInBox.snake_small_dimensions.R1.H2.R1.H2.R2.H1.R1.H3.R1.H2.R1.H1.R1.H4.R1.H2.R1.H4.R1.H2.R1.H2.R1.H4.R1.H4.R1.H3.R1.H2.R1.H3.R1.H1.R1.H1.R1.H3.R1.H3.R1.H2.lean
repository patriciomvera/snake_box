import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s34443 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9445859000902036996286) (lf 846766893925957644) (lf 155659)) (node (lf 125356406513826) (lf 4496818220) (lf 9002902918560800620594) (lf 125356406513826)) (node (lf 680003) (lf 981870486713892892) (lf 680003) (lf 680003)) (node (lf 1827035) (lf 9298140915524447191126) (lf 1827035) (lf 1827035))) (node (node (lf 1138699) (lf 3162411) (lf 115454224498700) (lf 1138699)) (node (lf 11745452199) (lf 113260637044800) (lf 9003074060844199149628) (lf 11745452199)) (node (lf 1053962173196812426) (lf 98964099989544) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781959) (lf 134148203995148) (lf 16577781959) (lf 16577781959))) (node (node (lf 83417800140907063963435012) (lf 3490139) (lf 990873288056635412) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 79169132494864) (lf 101716973625493) (lf 101716973625493)) (node (lf 133605361377491) (lf 1008908577555300396) (lf 133605361377491) (lf 133605361377491)) (node (lf 1657395039200706640) (lf 972885278027612228) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 121508719763613) (lf 10939072536) (lf 6936741474914936373286) (lf 121508719763613)) (node (lf 33539064422427) (lf 109955994976280) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287234073) (lf 1008906380142968886) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980599003) (lf 6272640657369000624136) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597587) (lf 3162371) (lf 1098969576328445964) (lf 1597587)) (node (lf 100617059360903) (lf 878301994572759086) (lf 846777890384609336) (lf 100617059360903)) (node (lf 98530627489893313900199942) (lf 7379535384781250838556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564941984) (lf 105013293342740) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 3020136461) (lf 3309875) (lf 6789140490831622602772) (lf 3020136461)) (node (lf 32439284441139) (lf 109964249989192) (lf 990899676335702084) (lf 32439284441139)) (node (lf 6241787917) (lf 8053588008) (lf 6241787917) (lf 6241787917)) (node (lf 7449960491) (lf 882810541331480612) (lf 7449960491) (lf 7449960491))) (node (node (lf 14429905047) (lf 3342701) (lf 8707610890496253411364) (lf 14429905047)) (node (lf 65424633258023) (lf 927820693310537744) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241853509) (lf 1008919572671741996) (lf 6241853509) (lf 6241853509)) (node (lf 16443662547) (lf 118753631862864) (lf 16443662547) (lf 16443662547))) (node (node (lf 778263) (lf 119859854393368) (lf 846767994779959334) (lf 778263)) (node (lf 9224227823600260169882) (lf 1135007169977434136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439131) (lf 981897974504865856) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672121417788) (lf 7969822176946659196936) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 882795696851320965) (lf 3440913) (lf 846777889042399244) (lf 882795696851320965)) (node (lf 58827831894059) (lf 819754099167117364) (lf 972878680488017976) (lf 58827831894059)) (node (lf 44535120453701) (lf 8855337961075482624028) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892515) (lf 74773166686216) (lf 1892515) (lf 1892515))) (node (node (lf 13892968591) (lf 3522881) (lf 6936777493816350752788) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 1080981571400237142) (lf 945866977925791818) (lf 8929061901273685835922)) (node (lf 131405532717255) (lf 1080983764853276712) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194605) (lf 1062954526560845862) (lf 7584194605) (lf 7584194605))) (node (node (lf 1946378251) (lf 3506553) (lf 6936804524210208047140) (lf 1946378251)) (node (lf 9076653868811560468630) (lf 963849493148254224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 1135039055815114796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 1098997064119607384) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1318945) (lf 900827138327379996) (lf 9002983976757023670310) (lf 1318945)) (node (lf 33538661785629) (lf 1008919572671741976) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555816989) (lf 8265069196502723313736) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527037) (lf 8707745983091911983112) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 22541666230281) (lf 3522845) (lf 909834881834975244) (lf 22541666230281)) (node (lf 33538124898317) (lf 100066497855542) (lf 8707746011679214305340) (lf 33538124898317)) (node (lf 13490512009) (lf 95660598984744) (lf 13490512009) (lf 13490512009)) (node (lf 1876165) (lf 108864469516300) (lf 1876165) (lf 1876165))) (node (node (lf 5570453523) (lf 3440975) (lf 7969840197942238478356) (lf 5570453523)) (node (lf 64325524299813) (lf 138551552344184) (lf 1062970465587003472) (lf 64325524299813)) (node (lf 62128917192783) (lf 819754091852234796) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 972882535221231672) (lf 7449731119) (lf 7449731119))) (node (node (lf 33537319477269) (lf 123156241842243) (lf 9002893903664964468772) (lf 33537319477269)) (node (lf 66524279119913) (lf 2953117720) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510288983) (lf 8265105214304626065460) (lf 6510288983) (lf 6510288983)) (node (lf 66528440393785) (lf 6051198663690790535176) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 303139) (lf 10939269160) (lf 7748515309948968140842) (lf 303139)) (node (lf 1564735) (lf 85766202261532) (lf 1564735) (lf 1564735)) (node (lf 139103322218715) (lf 8265105228598277226574) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 9003074032256896827400) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1138821) (lf 8658067553) (lf 90165322481676) (lf 1138821)) (node (lf 1368103) (lf 113260637044780) (lf 945853783786258482) (lf 1368103)) (node (lf 1728707) (lf 1134992876326191132) (lf 1728707) (lf 1728707)) (node (lf 53332555800657) (lf 1080981566367072342) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 5033517067) (lf 3309867) (lf 134148203872268) (lf 5033517067)) (node (lf 16040452263) (lf 119859854393408) (lf 7969885260326791331908) (lf 16040452263)) (node (lf 7315529803) (lf 1008906378532012072) (lf 7315529803) (lf 7315529803)) (node (lf 16175112393) (lf 882786897200971796) (lf 16175112393) (lf 16175112393))) (node (node (lf 98966516703378) (lf 3408225) (lf 9002956945263654748180) (lf 98966516703378)) (node (lf 134702859460773) (lf 1080943082922639376) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089988771729391762) (lf 109955995140140) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952557) (lf 1098986074036666436) (lf 17248952557) (lf 17248952557))) (node (node (lf 8117414157133615939732) (lf 95668450738200) (lf 6936777503711955402790) (lf 8117414157133615939732)) (node (lf 94905178124558541550600218) (lf 123151745122328) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123159866687688) (lf 1008908577555349562) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846250203) (lf 7969741112153366380552) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 891806189405683724) (lf 2483101701)) (node (lf 1035923583015338118) (lf 900815593925050414) (lf 7453367412465659838520) (lf 1035923583015338118)) (node (lf 118211393167559) (lf 837755300651417628) (lf 118211393167559) (lf 118211393167559)) (node (lf 876647) (lf 107764958093380) (lf 876647) (lf 876647))) (node (node (lf 5301739535) (lf 3473719) (lf 7748371182666264117268) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 981897981551394894) (lf 8117513256112264724548) (lf 92487031301390908245950482)) (node (lf 7315431437) (lf 1080973869248479272) (lf 7315431437) (lf 7315431437)) (node (lf 16846266603) (lf 1062954526426628132) (lf 16846266603) (lf 16846266603))) (node (node (lf 18143619751945) (lf 3441009) (lf 7305676355290286866468) (lf 18143619751945)) (node (lf 101717107957911) (lf 8043681215233716191248) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973254165) (lf 981902372551442476) (lf 5973254165) (lf 5973254165)) (node (lf 16846315731) (lf 134148203995216) (lf 16846315731) (lf 16846315731))) (node (node (lf 1319067) (lf 13087211544) (lf 7748515307749944885286) (lf 1319067)) (node (lf 35738222026781) (lf 117653516058648) (lf 35738222026781) (lf 35738222026781)) (node (lf 120410684874907) (lf 1135020364117164096) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 7231970428395444469768) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4765048839) (lf 3293461) (lf 972878680487821324) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 1008905283517022260) (lf 7969939296925250109496) (lf 90068884532266470469812234)) (node (lf 44535120453641) (lf 8855364982673246896156) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990851) (lf 1062924286098661384) (lf 1990851) (lf 1990851))) (node (node (lf 10035172900632860393480) (lf 3260743) (lf 9002812830075578630164) (lf 10035172900632860393480)) (node (lf 64325255864371) (lf 1008926174237950042) (lf 1098989367538090058) (lf 64325255864371)) (node (lf 1071978770998051014) (lf 123153356161064) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091621) (lf 882798991828877354) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85232590957988797898440714) (lf 3375485) (lf 8117396144929766834212) (lf 85232590957988797898440714)) (node (lf 31339772813337) (lf 981863891657768976) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748119) (lf 9297969756748374245422) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980596) (lf 1099008059235991647) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6509830173) (lf 981891931620196380) (lf 828755795293700138) (lf 6509830173)) (node (lf 95507501207548606221221916) (lf 981902372551442456) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6241869853) (lf 8043744296414825070664) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131196) (lf 9002902895471056437256) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 79790579942186610048679940) (lf 3522847) (lf 990899676335603724) (lf 79790579942186610048679940)) (node (lf 59927477723173) (lf 927843788759089210) (lf 909830484191166524) (lf 59927477723173)) (node (lf 14564270217) (lf 4295327784) (lf 14564270217) (lf 14564270217)) (node (lf 15906676901) (lf 6375997452) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161191059) (lf 3277139) (lf 882786896194338836) (lf 14161191059)) (node (lf 101716973740197) (lf 79169132363792) (lf 8707854110164899299410) (lf 101716973740197)) (node (lf 7583965257) (lf 981883680853491756) (lf 7583965257) (lf 7583965257)) (node (lf 16175194287) (lf 103360469008444) (lf 16175194287) (lf 16175194287))) (node (node (lf 51131384569877) (lf 783715955024183312) (lf 8707773020082839044132) (lf 51131384569877)) (node (lf 66524816023577) (lf 109955994943512) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526963769431) (lf 1008905280631341108) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710259515448) (lf 666607517010395144) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1351843) (lf 13087211560) (lf 8707755008982864412714) (lf 1351843)) (node (lf 516143) (lf 981870486713860124) (lf 516143) (lf 516143)) (node (lf 138553499295962) (lf 8265123242996786741326) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105595) (lf 846758097832804364) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1138823) (lf 8658034753) (lf 1098968476816801804) (lf 1138823)) (node (lf 30239724199943) (lf 119859854393388) (lf 1098976173398556722) (lf 30239724199943)) (node (lf 565253) (lf 6862999529118679597084) (lf 565253) (lf 565253)) (node (lf 106390194929471084095471648) (lf 1008926171352268890) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 13624369291) (lf 3359023) (lf 990910671452045324) (lf 13624369291)) (node (lf 16174669969) (lf 10939727936) (lf 909834882237677636) (lf 16174669969)) (node (lf 5033730061) (lf 102258876825640) (lf 5033730061) (lf 5033730061)) (node (lf 15436906696) (lf 972882532805312532) (lf 15436906696) (lf 15436906696))) (node (node (lf 1237015) (lf 3514795) (lf 9003001981259928535060) (lf 1237015)) (node (lf 9002857885867424759972) (lf 79169132527632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852466259) (lf 123151745286188) (lf 7852466259) (lf 7852466259)) (node (lf 1990771) (lf 111057050402890) (lf 1990771) (lf 1990771))) (node (node (lf 270363) (lf 102265520603160) (lf 7231952430489609371686) (lf 270363)) (node (lf 138001394393259) (lf 98960341893144) (lf 138001394393259) (lf 138001394393259)) (node (lf 123159866687688) (lf 8265042167208377647162) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072701) (lf 7231889363602151653384) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 990885382684229644) (lf 2483200005)) (node (lf 22542605918217) (lf 963877534318641198) (lf 8117450199120411656248) (lf 22542605918217)) (node (lf 127008023109831) (lf 963856087936139292) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 129755190755423) (lf 1892581) (lf 1892581))) (node (node (lf 9731956875) (lf 3178813) (lf 7231871355800711905300) (lf 9731956875)) (node (lf 133602945179827) (lf 113260637388878) (lf 9002983993249698086980) (lf 133602945179827)) (node (lf 12249124504285399777292) (lf 1008919572671741992) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16040943787) (lf 860290894061338662) (lf 16040943787) (lf 16040943787))) (node (node (lf 48932092846089) (lf 3539313) (lf 8117333094534983532580) (lf 48932092846089)) (node (lf 135802102669463) (lf 8043708236831480463376) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852498965) (lf 1135024762163740716) (lf 7852498965) (lf 7852498965)) (node (lf 2007157) (lf 1062964968028889170) (lf 2007157) (lf 2007157))) (node (node (lf 1269911) (lf 107212853051420) (lf 891803991053746214) (lf 1269911)) (node (lf 68723570860077) (lf 138546787123224) (lf 68723570860077) (lf 68723570860077)) (node (lf 8191345281055680184474) (lf 117655797940288) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067049149) (lf 8707709954294892953608) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13355786375) (lf 3473689) (lf 882808885621522444) (lf 13355786375)) (node (lf 837765199679471754) (lf 837769597188259894) (lf 9002983986652628320312) (lf 837765199679471754)) (node (lf 48933166948361) (lf 8265105201110486532124) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 105014500835340) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389081661512712200) (lf 3162443) (lf 7748461254658811691028) (lf 10035389081661512712200)) (node (lf 29140480991253) (lf 1135026965952036954) (lf 8707836091368343273546) (lf 29140480991253)) (node (lf 8781650092016033906830) (lf 138546787581992) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554573168874) (lf 1062954526829281322) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 14698127515) (lf 3506557) (lf 7969840206738331500580) (lf 14698127515)) (node (lf 66524816023607) (lf 85764591550488) (lf 66524816023607) (lf 66524816023607)) (node (lf 118211661586583) (lf 9297978767246163886132) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 765686706262343688) (lf 8121147447) (lf 8121147447))) (node (node (lf 4362346513) (lf 107212853674012) (lf 7231970447087142141994) (lf 4362346513)) (node (lf 103916399665309) (lf 1135024762163740696) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510321693) (lf 8265123239698251857992) (lf 6510321693) (lf 6510321693)) (node (lf 9445872510601273245884) (lf 972852292208951304) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 110510650499207) (lf 3260709) (lf 1062958370958917644) (lf 110510650499207)) (node (lf 11068532865973856059428) (lf 981891933633462330) (lf 990895278289190972) (lf 11068532865973856059428)) (node (lf 99740291233317385788735498) (lf 119852807585832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892455) (lf 118760074313740) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 3359063) (lf 8707745989688981749780) (lf 14161240211)) (node (lf 103915996995733) (lf 79172890460176) (lf 9003074076237361938520) (lf 103915996995733)) (node (lf 7583965201) (lf 1135006070465789996) (lf 7583965201) (lf 7583965201)) (node (lf 16040911023) (lf 891820484734795844) (lf 16040911023) (lf 16040911023))) (node (node (lf 85837127663781805736280076) (lf 927848735286345744) (lf 1062939679261327396) (lf 85837127663781805736280076)) (node (lf 12416630964) (lf 131948911853592) (lf 12416630964) (lf 12416630964)) (node (lf 66526426882073) (lf 1008906378532094006) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872528070710125068344) (lf 8707529810309797806088) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1351717) (lf 98966985670700) (lf 8707836073776157229098) (lf 1351717)) (node (lf 11806208975238779568160) (lf 1134992876326158364) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 138553297944732) (lf 1008919574282502222) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105535) (lf 945837291111350284) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1204363) (lf 17249050865) (lf 882796790993436684) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 10939727916) (lf 9002983983354093436978) (lf 88859811120685952419553314)) (node (lf 1026930679425286276) (lf 9297969746852769595420) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345474209) (lf 1080987063925211232) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 24740957921293) (lf 3506479) (lf 1098999263142838284) (lf 24740957921293)) (node (lf 16107552912) (lf 927851487487967304) (lf 8707773037675025088580) (lf 16107552912)) (node (lf 6241787973) (lf 113254932676648) (lf 6241787973) (lf 6241787973)) (node (lf 7449976939) (lf 1062930883168428052) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159251) (lf 3309923) (lf 6936723459416915230756) (lf 12282159251)) (node (lf 9002857885867424645268) (lf 1080943082922672144) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241804309) (lf 927851479636181036) (lf 6241804309) (lf 6241804309)) (node (lf 8255332403) (lf 990902975072010314) (lf 8255332403) (lf 8255332403))) (node (node (lf 221207) (lf 113260637044760) (lf 8707691956389057855526) (lf 221207)) (node (lf 7010609527555859234970) (lf 927841584031383576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608357357961242) (lf 927851479636181056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 9002812823478508863496) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221568645) (lf 3178765) (lf 882803388063301644) (lf 13221568645)) (node (lf 1333096278779002888) (lf 1080971124630487086) (lf 7969885253729721565240) (lf 1333096278779002888)) (node (lf 8486430125394151096454) (lf 1134992876326354972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876131) (lf 860278797419986952) (lf 1876131) (lf 1876131))) (node (node (lf 11745222795) (lf 3408193) (lf 9002758786880050085908) (lf 11745222795)) (node (lf 6863008549520194945170) (lf 981902377450422358) (lf 7748542346939895201862) (lf 6863008549520194945170)) (node (lf 61028331806791) (lf 1008923970718318632) (lf 61028331806791) (lf 61028331806791)) (node (lf 9224444023324234301610) (lf 945860936248999974) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84628054252196339615170568) (lf 3252619) (lf 7231925407792333471780) (lf 84628054252196339615170568)) (node (lf 7010591510958326464662) (lf 9298086833846011674640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262711091220) (lf 1080987063388209196) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8121131061) (lf 1062968272133914712) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237135) (lf 837759151358033948) (lf 1062940778772955174) (lf 1237135)) (node (lf 68723839311925) (lf 1008916274136809496) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810525) (lf 123153356161088) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 882780299124572168) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 972880879511109644) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 963870386754863158) (lf 7305793462074738245692) (lf 8633913991695749628042)) (node (lf 13490512069) (lf 8265123215508996046876) (lf 13490512069) (lf 13490512069)) (node (lf 7852564517) (lf 105015977410572) (lf 7852564517) (lf 7852564517))) (node (node (lf 1204243) (lf 3457357) (lf 9002839851673342902292) (lf 1204243)) (node (lf 31339638464533) (lf 123158389522528) (lf 1098993765584617552) (lf 31339638464533)) (node (lf 5436465169) (lf 95661806960684) (lf 5436465169) (lf 5436465169)) (node (lf 7584211051) (lf 972882534818578482) (lf 7584211051) (lf 7584211051))) (node (node (lf 14698111115) (lf 3408255) (lf 882795692287361060) (lf 14698111115)) (node (lf 35737953542185) (lf 963856087935844376) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571222) (lf 1135006070465888308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 74772159496200) (lf 16577781975) (lf 16577781975))) (node (node (lf 15100813469) (lf 4496654376) (lf 9002857878166480322602) (lf 15100813469)) (node (lf 103916332548252) (lf 131949449314328) (lf 103916332548252) (lf 103916332548252)) (node (lf 1024093) (lf 8855446071655795523656) (lf 1024093) (lf 1024093)) (node (lf 1056863) (lf 8117513223126915891208) (lf 1056863) (lf 1056863)))) (node (node (node (lf 900799099506311300) (lf 3211559) (lf 972888576092618764) (lf 900799099506311300)) (node (lf 25841409253391) (lf 107214866939962) (lf 8117540273311982485564) (lf 25841409253391)) (node (lf 129207314768011) (lf 138546786959400) (lf 129207314768011) (lf 129207314768011)) (node (lf 1892551) (lf 120952655151116) (lf 1892551) (lf 1892551))) (node (node (lf 29139004497941) (lf 3359067) (lf 909808493958610964) (lf 29139004497941)) (node (lf 134702322573461) (lf 7895909104260166680592) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 1080963973643681836) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723052) (lf 107757508788287) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 121506572230805) (lf 1008913528579162128) (lf 9002983975657512042532) (lf 121506572230805)) (node (lf 1531963) (lf 98959536521240) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 8043708257722201391158) (lf 8120901705) (lf 8120901705)) (node (lf 8389615675) (lf 6936714436824497684488) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274378863047984037892) (lf 102265520603180) (lf 9002857882564526833714) (lf 88255274378863047984037892)) (node (lf 11806492703664705568800) (lf 85766202294300) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 778331) (lf 1135020364117508174) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 1098959680723648524) (lf 2023663) (lf 2023663)))))) (node (node (node (node (node (lf 548875) (lf 2105473) (lf 882795691481792524) (lf 548875)) (node (lf 125355399856260) (lf 13086752812) (lf 909824986633027634) (lf 125355399856260)) (node (lf 1614019) (lf 1008892084880769052) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 8855446079352376918102) (lf 1827031) (lf 1827031))) (node (node (lf 2885787659) (lf 3195179) (lf 118753162035212) (lf 2885787659)) (node (lf 11745452175) (lf 113262784528448) (lf 7453376426261984362564) (lf 11745452175)) (node (lf 8634058124478159274122) (lf 837769590141796392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781927) (lf 860278798225293332) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626131) (lf 3539291) (lf 1062930883168305172) (lf 99516339626131)) (node (lf 134702591025317) (lf 900799095143464976) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410953375891) (lf 1080966172666970156) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194349) (lf 990899676537126980) (lf 16175194349) (lf 16175194349))) (node (node (lf 121508719730837) (lf 13086556184) (lf 7231889380094826070054) (lf 121508719730837)) (node (lf 67624059232299) (lf 113254932512792) (lf 67624059232299) (lf 67624059232299)) (node (lf 66526963769369) (lf 900822184887844922) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980598971) (lf 6936723444023752441864) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 828755793682972684) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 837765199141748782) (lf 7969840217733447778360) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 7896044218846057807900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153045214564909216) (lf 105015306608690) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 80999653353768227677749252) (lf 3326259) (lf 6936714443421567451156) (lf 80999653353768227677749252)) (node (lf 32439284424723) (lf 1135017070347386952) (lf 1062957271447371844) (lf 32439284424723)) (node (lf 7315529741) (lf 138546787123240) (lf 7315529741) (lf 7315529741)) (node (lf 8255266859) (lf 105014366961700) (lf 8255266859) (lf 8255266859))) (node (node (lf 963870385950048390) (lf 3285391) (lf 6789167521225479897124) (lf 963870385950048390)) (node (lf 93696104730989123407855638) (lf 1008885487811166224) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852499033) (lf 1080977167783411756) (lf 7852499033) (lf 7852499033)) (node (lf 16443662515) (lf 122610042732624) (lf 16443662515) (lf 16443662515))) (node (node (lf 516111) (lf 123156241842200) (lf 7969840207837843128358) (lf 516111)) (node (lf 1548349) (lf 102262634922008) (lf 1548349) (lf 1548349)) (node (lf 138003542139083) (lf 1008919572671742016) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852565098911132447113276) (lf 8117396129536604045320) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1105927) (lf 3457297) (lf 882806686598234124) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 98966985769012) (lf 990893079265935416) (lf 90067113590792198824411146)) (node (lf 48933166964805) (lf 7896134290838605381660) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990891) (lf 945830694914506760) (lf 1990891) (lf 1990891))) (node (node (lf 1187857) (lf 3547567) (lf 7231925398996240449556) (lf 1187857)) (node (lf 1482805) (lf 117658683899990) (lf 972888576092667978) (lf 1482805)) (node (lf 113813078204559) (lf 119854821228584) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389500973) (lf 1098983323579875366) (lf 8389500973) (lf 8389500973))) (node (node (lf 3959660571) (lf 3539321) (lf 7231952429390097743908) (lf 3959660571)) (node (lf 1515577) (lf 9298122862643030704144) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 138546787581996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 138554908754148) (lf 1062970465587028060) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 2214830105) (lf 927831143905607708) (lf 801734197529428010) (lf 2214830105)) (node (lf 68723570810925) (lf 1080977167783411736) (lf 68723570810925) (lf 68723570810925)) (node (lf 761947) (lf 8855365006862502707272) (lf 761947) (lf 761947)) (node (lf 139104664395965) (lf 9002893888271801679880) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 40133852274697) (lf 3359007) (lf 107757508788236) (lf 40133852274697)) (node (lf 59927477723179) (lf 107214598504502) (lf 9002893916859104002108) (lf 59927477723179)) (node (lf 14564270277) (lf 98959536521256) (lf 14564270277) (lf 14564270277)) (node (lf 1876133) (lf 111063492804620) (lf 1876133) (lf 1876133))) (node (node (lf 10134659219) (lf 3457359) (lf 8707709960891962720276) (lf 10134659219)) (node (lf 64325524299797) (lf 702640708586242064) (lf 1099008059235991632) (lf 64325524299797)) (node (lf 53331750412305) (lf 837768490630152236) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 1004421476508172344) (lf 16175194347) (lf 16175194347))) (node (node (lf 33537319477261) (lf 734172510832263184) (lf 891802891542118436) (lf 33537319477261)) (node (lf 66524279119897) (lf 98959536488472) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901719) (lf 963869284357554228) (lf 8120901719) (lf 8120901719)) (node (lf 70926621122617) (lf 6789068426640514777096) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 319523) (lf 13086752808) (lf 7969876238833885413418) (lf 319523)) (node (lf 532543) (lf 900805692213231644) (lf 532543) (lf 532543)) (node (lf 123709890977949) (lf 8855401038958056620110) (lf 123709890977949) (lf 123709890977949)) (node (lf 974943) (lf 738671705165299724) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1204357) (lf 8658067521) (lf 972867685371379724) (lf 1204357)) (node (lf 30239724216359) (lf 113262784528428) (lf 972875381953134642) (lf 30239724216359)) (node (lf 1613893) (lf 6641611578635998052380) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095537232) (lf 9298239994716249522262) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 11476787339) (lf 3375405) (lf 990907372917112844) (lf 11476787339)) (node (lf 131403384971431) (lf 123156241842240) (lf 8117459212916736180292) (lf 131403384971431)) (node (lf 5436432397) (lf 1080963973643681832) (lf 5436432397) (lf 5436432397)) (node (lf 131956832239816) (lf 909808494965243924) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 98966046916740) (lf 3440993) (lf 8117540251321749930004) (lf 98966046916740)) (node (lf 134702859460757) (lf 79172890591248) (lf 134702859460757) (lf 134702859460757)) (node (lf 1089990970752647314) (lf 113254932676652) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1974509) (lf 1098986069003329604) (lf 1974509) (lf 1974509))) (node (node (lf 990895282853224602) (lf 98966985670680) (lf 801731998506172454) (lf 990895282853224602)) (node (lf 103916399648939) (lf 131948911886360) (lf 103916399648939) (lf 103916399648939)) (node (lf 123159866687688) (lf 1080966172667019322) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846250171) (lf 8707610875103090622472) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630585349) (lf 3326211) (lf 909820588183601164) (lf 4630585349)) (node (lf 1035927981061849222) (lf 927837191689322542) (lf 882806687403638840) (lf 1035927981061849222)) (node (lf 127007486189767) (lf 9297996768450533867548) (lf 127007486189767) (lf 127007486189767)) (node (lf 942183) (lf 115461539487826) (lf 942183) (lf 942183))) (node (node (lf 5301723147) (lf 3359035) (lf 7969732111551181389844) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 1008919577168183374) (lf 9002956971651933814852) (lf 92487031319405306755432466)) (node (lf 7315628045) (lf 109959216431144) (lf 7315628045) (lf 7315628045)) (node (lf 15906726091) (lf 860280998456541222) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759285257) (lf 3457393) (lf 7453250307880231714852) (lf 31337759285257)) (node (lf 135802102669491) (lf 8265042144118633463824) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852466197) (lf 1008923970718318636) (lf 7852466197) (lf 7852466197)) (node (lf 16846315699) (lf 972892981051457618) (lf 16846315699) (lf 16846315699))) (node (node (lf 1319063) (lf 89620666974236) (lf 7969876236634862157862) (lf 1319063)) (node (lf 68723839311931) (lf 123151745286168) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003407855771) (lf 981902372551442496) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245757) (lf 7305757404690416893960) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 9597689991) (lf 3375385) (lf 990893079265738764) (lf 9597689991)) (node (lf 102816082649227) (lf 98966986227764) (lf 8117513249515194957880) (lf 102816082649227)) (node (lf 48933166964745) (lf 927827293198991388) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990819) (lf 105013292728332) (lf 1990819) (lf 1990819))) (node (node (lf 10035389073414974177288) (lf 3293511) (lf 7231952420594004721684) (lf 10035389073414974177288)) (node (lf 33538661834789) (lf 1008926176385433690) (lf 8117513259410799607882) (lf 33538661834789)) (node (lf 999912930287337614) (lf 1135030259721961512) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135039063399416036) (lf 105014769614890) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537361555) (lf 3391869) (lf 8707691955289546227748) (lf 10537361555)) (node (lf 66524279136309) (lf 9298140877041540218896) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415303) (lf 8265123225404600696878) (lf 135804250415303) (lf 135804250415303)) (node (lf 138554908639412) (lf 666607512983797768) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 2214797329) (lf 1008895937198424092) (lf 7969822195638356869162) (lf 2214797329)) (node (lf 95509714830349899919687724) (lf 1008923970718318616) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 68725718605853) (lf 8265105225299742343240) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 909801896888844296) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 79791760605864921497911300) (lf 3178789) (lf 1062957271447273484) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 927848738104918074) (lf 7748542341442337062972) (lf 59926403915789)) (node (lf 972888033719779464) (lf 109955994976296) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443547845) (lf 14965932044) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013723795) (lf 3342675) (lf 7748515297854340235284) (lf 12013723795)) (node (lf 101716973740181) (lf 927820693310210064) (lf 9003074072938827055186) (lf 101716973740181)) (node (lf 5436416017) (lf 1008905279020367916) (lf 5436416017) (lf 5436416017)) (node (lf 16040943823) (lf 972882535489667132) (lf 16040943823) (lf 16040943823))) (node (node (lf 51131384569869) (lf 878301992559493136) (lf 945846087204864036) (lf 51131384569869)) (node (lf 66524279021593) (lf 113254932480024) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332287348761) (lf 1080962874669400116) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950812216) (lf 7748299118475156291592) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1368227) (lf 95668450738220) (lf 972870983906623530) (lf 1368227)) (node (lf 1564859) (lf 1008892084880736284) (lf 1564859) (lf 1564859)) (node (lf 123160135155868) (lf 981897976518230094) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105591) (lf 882786895388639244) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1204359) (lf 8657969249) (lf 765703198936973324) (lf 1204359)) (node (lf 56628540203047) (lf 123156241842220) (lf 9002956961756329164850) (lf 56628540203047)) (node (lf 125357748953282) (lf 810733699129049116) (lf 125357748953282) (lf 125357748953282)) (node (lf 106390194929471083827036192) (lf 9298167939321234718810) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 13624500363) (lf 3408175) (lf 1062968266563715084) (lf 13624500363)) (node (lf 1425552) (lf 13087211584) (lf 7748542345840383574084) (lf 1425552)) (node (lf 7315628107) (lf 1080966172666970152) (lf 7315628107) (lf 7315628107)) (node (lf 16108011720) (lf 972858889748545556) (lf 16108011720) (lf 16108011720))) (node (node (lf 3691192343) (lf 3539297) (lf 9003074038853966594068) (lf 3691192343)) (node (lf 9002857885867424759956) (lf 900799095143497744) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973368853) (lf 131948912050220) (lf 5973368853) (lf 5973368853)) (node (lf 7852679251) (lf 972888583004946506) (lf 7852679251) (lf 7852679251))) (node (node (lf 270359) (lf 107214866432024) (lf 828753596270444582) (lf 270359)) (node (lf 138001394393243) (lf 1008905279020367896) (lf 138001394393243) (lf 138001394393243)) (node (lf 15034163400) (lf 8043744288718243676218) (lf 15034163400) (lf 15034163400)) (node (lf 68727732019261) (lf 765686708812726280) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 1062942977795899404) (lf 4630814725)) (node (lf 31338833174537) (lf 981891932828155950) (lf 8707746009480191049784) (lf 31338833174537)) (node (lf 118211393151111) (lf 1008892084880932892) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925349) (lf 105012487356424) (lf 1925349) (lf 1925349))) (node (node (lf 9731956871) (lf 3277117) (lf 747678907372978196) (lf 9731956871)) (node (lf 102816485367955) (lf 113262784872526) (lf 8707854102468317904964) (lf 102816485367955)) (node (lf 12249124504285802430476) (lf 1080977167783411752) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16846250187) (lf 882810541465698342) (lf 16846250187) (lf 16846250187))) (node (node (lf 84626873552489231146975240) (lf 3178869) (lf 8707628904894762926116) (lf 84626873552489231146975240)) (node (lf 100617327796375) (lf 8265069165716397735952) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852302357) (lf 1080983764853276716) (lf 7852302357) (lf 7852302357)) (node (lf 8121131123) (lf 1098993765584724050) (lf 8121131123) (lf 8121131123))) (node (node (lf 1269903) (lf 783715955829489692) (lf 909818389563260966) (lf 1269903)) (node (lf 68723570860061) (lf 927851479636181016) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675162) (lf 1135024762163740736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719085) (lf 9002857859474782650376) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 909830483788398604) (lf 11208351879)) (node (lf 1053944579064422562) (lf 100066497396790) (lf 8707854095871248138296) (lf 1053944579064422562)) (node (lf 48933703852041) (lf 8855401011470265925660) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693637) (lf 105014769303564) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956873) (lf 3244363) (lf 7969822183543728963604) (lf 9731956873)) (node (lf 64324987412517) (lf 1080987066810892384) (lf 8707854105766852788298) (lf 64324987412517)) (node (lf 5436465225) (lf 810743593928343596) (lf 5436465225) (lf 5436465225)) (node (lf 138554371817700) (lf 882810542271004722) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12550627475) (lf 3539325) (lf 8707709969688055742500) (lf 12550627475)) (node (lf 31339772715033) (lf 85764859985944) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116066455) (lf 837768494790950964) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 828737101985054728) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509830161) (lf 1134996726765027356) (lf 846770193803214890) (lf 6509830161)) (node (lf 139100906021045) (lf 1008926169741606936) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389402717) (lf 8855419050058031251528) (lf 8389402717) (lf 8389402717)) (node (lf 1056891) (lf 990866690986868744) (lf 1056891) (lf 1056891)))) (node (node (node (lf 110510650499205) (lf 3309861) (lf 1098987168514752524) (lf 110510650499205)) (node (lf 11068532865973856059404) (lf 1008908582051905594) (lf 1062952873400860732) (lf 11068532865973856059404)) (node (lf 129207314800843) (lf 123151745122344) (lf 129207314800843) (lf 129207314800843)) (node (lf 6912794663) (lf 118753631862796) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161436819) (lf 3408215) (lf 9002893894868871446548) (lf 14161436819)) (node (lf 134702859460787) (lf 702640709391581200) (lf 9003074078436385194076) (lf 134702859460787)) (node (lf 62128917192777) (lf 837769590141796396) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040714415) (lf 909834881834975295) (lf 16040714415) (lf 16040714415))) (node (node (lf 85837127663780156267462668) (lf 963877532305375248) (lf 1098968476817162276) (lf 85837127663780156267462668)) (node (lf 12416630964) (lf 8053391384) (lf 12416630964) (lf 12416630964)) (node (lf 6510288969) (lf 1080963973643763766) (lf 6510288969) (lf 6510288969)) (node (lf 2056315) (lf 9002677715489687502856) (lf 2056315) (lf 2056315))) (node (node (lf 29140078370853) (lf 98960543219756) (lf 8707854088174666743850) (lf 29140078370853)) (node (lf 11806492703664705601592) (lf 783712100156801052) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 138553499295900) (lf 9298167932724164952142) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056439) (lf 972858889278226444) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1335435) (lf 17249050849) (lf 91264834125836) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 13087211564) (lf 9003001997752602951730) (lf 88859811084653856798556166)) (node (lf 125357547602052) (lf 6863008536317934354460) (lf 125357547602052) (lf 125357547602052)) (node (lf 1153045214564942040) (lf 9298240000213807661152) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1946296333) (lf 3162419) (lf 1099008059235991564) (lf 1946296333)) (node (lf 16107552912) (lf 981894680869027912) (lf 9002920942854914785348) (lf 16107552912)) (node (lf 7315529797) (lf 117653516058664) (lf 7315529797) (lf 7315529797)) (node (lf 8255283307) (lf 1098959680724262932) (lf 8255283307) (lf 8255283307))) (node (node (lf 14429642899) (lf 3342691) (lf 7231871364596804927524) (lf 14429642899)) (node (lf 1499191) (lf 79172890624016) (lf 1499191) (lf 1499191)) (node (lf 7852417093) (lf 1008916274136809516) (lf 7852417093) (lf 7852417093)) (node (lf 7718199347) (lf 1098989367538212938) (lf 7718199347) (lf 7718199347))) (node (node (lf 221199) (lf 113262784528408) (lf 9002839861568947552294) (lf 221199)) (node (lf 9224227824150620029098) (lf 1008906378532012056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357895706) (lf 981894675969933376) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 6936804508817045258248) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11074183301) (lf 3293453) (lf 97861903990796) (lf 11074183301)) (node (lf 1400875) (lf 95668451344430) (lf 909828285167910968) (lf 1400875)) (node (lf 8486466154191170060422) (lf 7600959364060951412764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 860290892048072712) (lf 1925351) (lf 1925351))) (node (node (lf 13892706443) (lf 3440961) (lf 6936741465019331723284) (lf 13892706443)) (node (lf 8929061901273753084066) (lf 981902379597906006) (lf 972886377069412422) (lf 8929061901273753084066)) (node (lf 61028197556295) (lf 117655797940264) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 972882534013272102) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252200188107210760) (lf 3375481) (lf 801730898994544676) (lf 84628054252200188107210760)) (node (lf 9076653869361651925158) (lf 8043744265628499492880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 123153356161068) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1062968266563772504) (lf 8389566517) (lf 8389566517))) (node (node (lf 1564823) (lf 878304192388087836) (lf 1098969576328790054) (lf 1564823)) (node (lf 35738221912093) (lf 109959216431128) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321755) (lf 131949449314368) (lf 6510321755) (lf 6510321755)) (node (lf 141304224653501) (lf 7748515291257270468616) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13356032135) (lf 3440925) (lf 990895278289027084) (lf 13356032135)) (node (lf 33538124898341) (lf 981891933365026870) (lf 7453367414664683094076) (lf 33538124898341)) (node (lf 110514274869385) (lf 9298140883638609985564) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 103360468844556) (lf 6778560549) (lf 6778560549))) (node (node (lf 3422724115) (lf 3490125) (lf 7231970434992514236436) (lf 3422724115)) (node (lf 64325255864357) (lf 1135030262339436640) (lf 990910671452045392) (lf 64325255864357)) (node (lf 53331750412361) (lf 900815587817930796) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211047) (lf 1062947375842844722) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698373275) (lf 3441023) (lf 7748515306650433257508) (lf 14698373275)) (node (lf 35737953542169) (lf 1008892084880637976) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061472918) (lf 900818889574252596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 972852292208394248) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100813457) (lf 95668450738216) (lf 7305793452179133595690) (lf 15100813457)) (node (lf 138551150198964) (lf 85764860084252) (lf 138551150198964) (lf 138551150198964)) (node (lf 761885) (lf 1008916275747618888) (lf 761885) (lf 761885)) (node (lf 1007735) (lf 9002956938666584981512) (lf 1007735) (lf 1007735)))) (node (node (node (lf 109960357789828) (lf 3309863) (lf 990902974870536204) (lf 109960357789828)) (node (lf 61026049810471) (lf 1135009371618508858) (lf 8707836083671761879100) (lf 61026049810471)) (node (lf 1053962173398212802) (lf 98960341893160) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1892519) (lf 129755190755340) (lf 1892519) (lf 1892519))) (node (node (lf 1946361877) (lf 3391835) (lf 7748542319452104507412) (lf 1946361877)) (node (lf 103916265447589) (lf 8264843985735028801552) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 100063611633708) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792662171728) (lf 107758515519556) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 121508719730843) (lf 1080971122617221136) (lf 8707854084876131860516) (lf 121508719730843)) (node (lf 33539064487979) (lf 100059182366744) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 8265069186607118663734) (lf 5973286937) (lf 5973286937)) (node (lf 8255135803) (lf 738665111048454152) (lf 8255135803) (lf 8255135803))) (node (node (lf 88255274414891845003001860) (lf 107214866432044) (lf 882803388868755506) (lf 88255274414891845003001860)) (node (lf 565315) (lf 900805692213264412) (lf 565315) (lf 565315)) (node (lf 778327) (lf 8265123247394833252438) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 747687700647411724) (lf 2023615) (lf 2023615)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8658067577) (lf 891802890870751244) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 109962102112300) (lf 7969903264829696196658) (lf 1026919682161262724)) (node (lf 1630403) (lf 1080949679992438812) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 1008923972329013334) (lf 1827023) (lf 1827023))) (node (node (lf 5033271307) (lf 3244331) (lf 120952453726220) (lf 5033271307)) (node (lf 16040452267) (lf 117658683621440) (lf 891820483728162884) (lf 16040452267)) (node (lf 5436432453) (lf 100059853537320) (lf 5436432453) (lf 5436432453)) (node (lf 15503777959) (lf 846758100181942292) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339626117) (lf 3318163) (lf 1098959680724140052) (lf 99516339626117)) (node (lf 134702591025301) (lf 927820693310341136) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089990970954113218) (lf 102262634922028) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194349) (lf 1062957277017636932) (lf 16175194349) (lf 16175194349))) (node (node (lf 846764701413228692) (lf 10939105304) (lf 765703201487142950) (lf 846764701413228692)) (node (lf 32439015923739) (lf 117653515894808) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426767385) (lf 927843783054721082) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846315739) (lf 7231871349203642138632) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 872488965) (lf 3260675) (lf 846770192460890124) (lf 872488965)) (node (lf 819750800901554310) (lf 95668450885678) (lf 8707709980683172020280) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 8264979100320919928860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843877) (lf 105015709261880) (lf 843877) (lf 843877))) (node (node (lf 1171471) (lf 3359031) (lf 7231862348601457147924) (lf 1171471)) (node (lf 92484965266054652776169490) (lf 963883583041880142) (lf 1098986069003206724) (lf 92484965266054652776169490)) (node (lf 7315628101) (lf 981894675969933352) (lf 7315628101) (lf 7315628101)) (node (lf 7181262891) (lf 90166329475108) (lf 7181262891) (lf 7181262891))) (node (node (lf 31337759301653) (lf 3375473) (lf 6936741473815424745508) (lf 31337759301653)) (node (lf 93696104730989123407757334) (lf 79172890787856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241853461) (lf 113257751363628) (lf 6241853461) (lf 6241853461)) (node (lf 16577880275) (lf 120952655151184) (lf 16577880275) (lf 16577880275))) (node (node (lf 778255) (lf 123158389325848) (lf 8707709970787567370278) (lf 778255)) (node (lf 35738222026805) (lf 109955995140120) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733373595) (lf 1080977167783411776) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792886373586534460) (lf 8707691939896383438856) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2617319431) (lf 3490065) (lf 909828284765110284) (lf 2617319431)) (node (lf 90068884532267570048622626) (lf 107214463828020) (lf 1062950674377605176) (lf 90068884532267570048622626)) (node (lf 40136939708425) (lf 8043708243428550230044) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 972882532000006152) (lf 1925315) (lf 1925315))) (node (node (lf 44531361898509) (lf 3162439) (lf 801722102901522452) (lf 44531361898509)) (node (lf 31339638579237) (lf 117660831383638) (lf 990902974870585418) (lf 31339638579237)) (node (lf 131405532717199) (lf 1135026961187029032) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824881924623630630956) (lf 846770194809847850) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 6107144219) (lf 3187075) (lf 828752496758816804) (lf 6107144219)) (node (lf 35737953558581) (lf 8265123208911926280208) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748167) (lf 6715425586424339398702) (lf 119311441748167) (lf 119311441748167)) (node (lf 138554908754100) (lf 1098999263142862940) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 2214830097) (lf 927848736091652124) (lf 6936804527508742930474) (lf 2214830097)) (node (lf 68723570810909) (lf 113257751363608) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241869853) (lf 927851482454802504) (lf 6241869853) (lf 6241869853)) (node (lf 139104127525053) (lf 891787498379329544) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 40134926016521) (lf 3408159) (lf 945863679390810124) (lf 40134926016521)) (node (lf 59926403964941) (lf 102265520652346) (lf 891816085681651772) (lf 59926403964941)) (node (lf 119310502109321) (lf 100059182366760) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 111057050353676) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403094675) (lf 3490127) (lf 9002857866071852417044) (lf 10403094675)) (node (lf 64324987297813) (lf 79167521751056) (lf 8707836095766389784658) (lf 64324987297813)) (node (lf 62127843434513) (lf 98960341893164) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 882810542942093372) (lf 16175194343) (lf 16175194343))) (node (node (lf 33537050976269) (lf 878287698908119056) (lf 8707755005684329529380) (lf 33537050976269)) (node (lf 35737953443865) (lf 100059182333976) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973401625) (lf 8265123228703135580212) (lf 5973401625) (lf 5973401625)) (node (lf 66528305946681) (lf 6936642379230459625480) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 352291) (lf 117658683621416) (lf 8117450191423830261802) (lf 352291)) (node (lf 516155) (lf 927827290380107804) (lf 516155) (lf 516155)) (node (lf 139103053766813) (lf 963883578008715342) (lf 139103053766813) (lf 139103053766813)) (node (lf 909407) (lf 765693303332175884) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1335429) (lf 8658034801) (lf 990882084149297164) (lf 1335429)) (node (lf 25841275035655) (lf 117658683621420) (lf 990889780731052082) (lf 25841275035655)) (node (lf 598085) (lf 6862972507520915324956) (lf 598085) (lf 598085)) (node (lf 106389051217826615441096736) (lf 1135024762164019286) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 13624270987) (lf 3391789) (lf 1062964968028782604) (lf 13624270987)) (node (lf 131403384971407) (lf 123158389325888) (lf 8707755023276515573828) (lf 131403384971407)) (node (lf 6241738821) (lf 100063611633704) (lf 6241738821) (lf 6241738821)) (node (lf 16108011748) (lf 81370236452884) (lf 16108011748) (lf 16108011748))) (node (node (lf 810733704834072708) (lf 3473761) (lf 8707836061681529323540) (lf 810733704834072708)) (node (lf 134702322458773) (lf 810727101253910544) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929206034056095482002) (lf 117653516058668) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248952557) (lf 972886383981690950) (lf 17248952557) (lf 17248952557))) (node (node (lf 990895282651873428) (lf 100066497314840) (lf 9002812839971183280166) (lf 990895282651873428)) (node (lf 103916399648923) (lf 8053424152) (lf 103916399648923) (lf 103916399648923)) (node (lf 15034163414) (lf 102262634971194) (lf 15034163414) (lf 15034163414)) (node (lf 16846119099) (lf 6789167505832317108232) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 93463857414156) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 927848737299611694) (lf 7748515317645549535288) (lf 8486322024707295297670)) (node (lf 113812943986823) (lf 900805692213428252) (lf 113812943986823) (lf 113812943986823)) (node (lf 942187) (lf 118760074371160) (lf 942187) (lf 942187))) (node (node (lf 5301723143) (lf 3391803) (lf 8707601874500905631764) (lf 5301723143)) (node (lf 102816619602099) (lf 1008919579315667022) (lf 8117540277710028996676) (lf 102816619602099)) (node (lf 12249052440094292082700) (lf 1135017065582231592) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 15906726059) (lf 860285396503117862) (lf 15906726059) (lf 15906726059))) (node (node (lf 48929945329673) (lf 3482023) (lf 765702101975515172) (lf 48929945329673)) (node (lf 101717107859607) (lf 8855337954478412857360) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852499013) (lf 1080981565829988396) (lf 7852499013) (lf 7852499013)) (node (lf 16309182643) (lf 972892974609006674) (lf 16309182643) (lf 16309182643))) (node (node (lf 1319055) (lf 107212853018652) (lf 8707745999584586399782) (lf 1319055)) (node (lf 33539064504349) (lf 131948912050200) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003407790235) (lf 1008923970718318656) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180253) (lf 846751502105542664) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10134560903) (lf 3408153) (lf 1062950674377408524) (lf 10134560903)) (node (lf 129205167055019) (lf 107214464286772) (lf 9002956965054864048184) (lf 129205167055019)) (node (lf 48933703852101) (lf 9298086840443081441308) (lf 48933703852101) (lf 48933703852101)) (node (lf 8929278100447367282850) (lf 81370235961356) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035389081661512728588) (lf 3342663) (lf 7453313349478921994260) (lf 10035389081661512728588)) (node (lf 33538661834773) (lf 1080983770423492698) (lf 9002956974950468698186) (lf 33538661834773)) (node (lf 1071978770998050958) (lf 131949449314344) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135039063399416036) (lf 972882534281707562) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537361547) (lf 3416479) (lf 9002839860469435924516) (lf 10537361547)) (node (lf 35737953558569) (lf 8855446040869469945872) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441649815) (lf 6863008549512073887796) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 738665108095467528) (lf 2023543) (lf 2023543))) (node (node (lf 4362346521) (lf 1008913529384468508) (lf 8707691958588081111082) (lf 4362346521)) (node (lf 95509714816837451367415836) (lf 1080981565829988376) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 794717) (lf 963880279473832008) (lf 794717) (lf 794717)) (node (lf 9445872513899808129212) (lf 8707773004689676255240) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 79791760605869319544422404) (lf 3195173) (lf 1098986069003108364) (lf 79791760605869319544422404)) (node (lf 59927477723149) (lf 963872585778118714) (lf 8707773033276978577468) (lf 59927477723149)) (node (lf 1663051) (lf 113254932512808) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 115461539381260) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161207443) (lf 3391829) (lf 7969876226739257507860) (lf 14161207443)) (node (lf 134702591025331) (lf 963849490866044944) (lf 8707854113463434182744) (lf 134702591025331)) (node (lf 7584096337) (lf 1080962874132037676) (lf 7584096337) (lf 7584096337)) (node (lf 16040943791) (lf 990895278490615868) (lf 16040943791) (lf 16040943791))) (node (node (lf 85837127537679366701088780) (lf 837759150552727568) (lf 972867685371740196) (lf 85837127537679366701088780)) (node (lf 12416630964) (lf 117653515862040) (lf 12416630964) (lf 12416630964)) (node (lf 66526426882121) (lf 1135006070466347060) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543863466033208) (lf 7969660047360073564168) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1400995) (lf 95662008287276) (lf 1062942977796210730) (lf 1400995)) (node (lf 1564855) (lf 1080949679992406044) (lf 1564855) (lf 1564855)) (node (lf 1135030266232520860) (lf 9298140911126400680014) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 909808493555515404) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1335431) (lf 8657969217) (lf 828753594659684364) (lf 1335431)) (node (lf 56628540137479) (lf 123158389325868) (lf 8117540267814424346674) (lf 56628540137479)) (node (lf 109964384813188) (lf 8855247889082935050268) (lf 109964384813188) (lf 109964384813188)) (node (lf 141302345474265) (lf 1080983765390327898) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 909820593553129611) (lf 3440943) (lf 1098997064119549964) (lf 909820593553129611)) (node (lf 1966254) (lf 138549404860480) (lf 7969903274725300846660) (lf 1966254)) (node (lf 6241738765) (lf 102262634922024) (lf 6241738765) (lf 6241738765)) (node (lf 16107995336) (lf 990873288258060308) (lf 16107995336) (lf 16107995336))) (node (node (lf 5838675991) (lf 3162467) (lf 6272640672762163413028) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 927820693310373904) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241804357) (lf 8053588012) (lf 6241804357) (lf 6241804357)) (node (lf 7852679219) (lf 972888576562495562) (lf 7852679219) (lf 7852679219))) (node (node (lf 270351) (lf 10939269144) (lf 7969822193439333613606) (lf 270351)) (node (lf 102816351084699) (lf 98964099989528) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 8265105217603160948794) (lf 1794139) (lf 1794139)) (node (lf 70926889558077) (lf 8707628889501600137224) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 1098971775351734284) (lf 10000343173)) (node (lf 31338833158153) (lf 1008901984982138926) (lf 9002893914660080746552) (lf 31338833158153)) (node (lf 8486466157489772093634) (lf 1080949679992602652) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990885) (lf 74773166129160) (lf 1990885) (lf 1990885))) (node (node (lf 11745239183) (lf 3350935) (lf 7748380189865518874644) (lf 11745239183)) (node (lf 133603213615283) (lf 1135020366734786638) (lf 9003002007648207601732) (lf 133603213615283)) (node (lf 1695823) (lf 113257751363624) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 882796792805621798) (lf 16846250155) (lf 16846250155))) (node (node (lf 84628054144109948558278664) (lf 3277173) (lf 9002776810074652622884) (lf 84628054144109948558278664)) (node (lf 135801968418983) (lf 8855364976076177129488) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544200349672228290580) (lf 119854821228588) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 8389599349) (lf 990910678095855704) (lf 8389599349) (lf 8389599349))) (node (node (lf 1564827) (lf 878297595318222876) (lf 945847186716491814) (lf 1564827)) (node (lf 35738221977645) (lf 963880277192015896) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956933029609626) (lf 1008926169741606976) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 7305793433487435923464) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355835527) (lf 3277083) (lf 103359462211596) (lf 13355835527)) (node (lf 1053937981793255562) (lf 107214598045750) (lf 9003002001051137835064) (lf 1053937981793255562)) (node (lf 12101460473106039078920) (lf 963856090218020892) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7315693605) (lf 105015306240012) (lf 7315693605) (lf 7315693605))) (node (node (lf 10805715081) (lf 3375437) (lf 8117396136133673811988) (lf 10805715081)) (node (lf 64324987412501) (lf 1080987068958376032) (lf 9003002010946742485066) (lf 64324987412501)) (node (lf 6510223439) (lf 819750793317302316) (lf 6510223439) (lf 6510223439)) (node (lf 138554573168868) (lf 882803389875388466) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 14698111123) (lf 3359103) (lf 9002857874867945439268) (lf 14698111123)) (node (lf 66524279136297) (lf 85766202163224) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061571270) (lf 9297996781644673400884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 846751500762972168) (lf 16577880279) (lf 16577880279))) (node (node (lf 6510092321) (lf 1135014318951071772) (lf 7969840210036866383914) (lf 6510092321)) (node (lf 139100906021021) (lf 1080987063388209176) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321693) (lf 981894677983346760) (lf 6510321693) (lf 6510321693)) (node (lf 1056887) (lf 1062924286098538504) (lf 1056887) (lf 1056887)))) (node (node (node (lf 79174032212100) (lf 3326245) (lf 111056043720716) (lf 79174032212100)) (node (lf 11068532865973856010252) (lf 1008913531397734458) (lf 1098981670956695612) (lf 11068532865973856010252)) (node (lf 120410416439435) (lf 131948911886376) (lf 120410416439435) (lf 120410416439435)) (node (lf 1958119) (lf 122610042732556) (lf 1958119) (lf 1958119))) (node (node (lf 7748434236364146507923) (lf 3424599) (lf 891794095449096212) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 702640709660016656) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843385361) (lf 100059853537324) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 909834889686761540) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663781805736230924) (lf 981891930814890000) (lf 9002956954059747770404) (lf 85837127663781805736230924)) (node (lf 1515702) (lf 138546786926616) (lf 1515702) (lf 1515702)) (node (lf 8120967257) (lf 100063611715638) (lf 8120967257) (lf 8120967257)) (node (lf 8389615723) (lf 6272631650169745866760) (lf 8389615723) (lf 8389615723))) (node (node (lf 88253503491431971867082756) (lf 100066497314860) (lf 9003074050948594499626) (lf 88253503491431971867082756)) (node (lf 96718788228421268288241696) (lf 810733698323677212) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1826911) (lf 1080977168320561230) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 990873288056143884) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1597579) (lf 17248952545) (lf 972868784883023884) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 138549404860460) (lf 9003074055346641010738) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 7896026204447548293148) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764448) (lf 1135030259722158176) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 3020038157) (lf 3227955) (lf 6272631656766815633428) (lf 3020038157)) (node (lf 1966224) (lf 1008916278633300040) (lf 945863679390908484) (lf 1966224)) (node (lf 5436383245) (lf 123151745286184) (lf 5436383245) (lf 5436383245)) (node (lf 7315742795) (lf 860278799299035172) (lf 7315742795) (lf 7315742795))) (node (node (lf 12282159239) (lf 3178861) (lf 747687703466000420) (lf 12282159239)) (node (lf 31339772796967) (lf 810727105817378832) (lf 31339772796967) (lf 31339772796967)) (node (lf 5570600981) (lf 109959216431148) (lf 5570600981) (lf 5570600981)) (node (lf 16577896691) (lf 115455096930384) (lf 16577896691) (lf 16577896691))) (node (node (lf 778267) (lf 117658683621400) (lf 7231970444888118886438) (lf 778267)) (node (lf 9224227824150620029082) (lf 1080963973643681816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439179) (lf 109959216431168) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 7231952413996934955016) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13221666949) (lf 3326221) (lf 1062947375842476044) (lf 13221666949)) (node (lf 32438747504683) (lf 107214061633582) (lf 8117477220718175928376) (lf 32438747504683)) (node (lf 8486466157489704943750) (lf 8043681221830785957916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990887) (lf 882780300131205128) (lf 1990887) (lf 1990887))) (node (node (lf 11745222791) (lf 3473729) (lf 765693305882492948) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 1008923975214694486) (lf 1062958370958999622) (lf 8929043885775664726162)) (node (lf 100949364644900102929465358) (lf 1135024762163740712) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 972868785353195558) (lf 8389533805) (lf 8389533805))) (node (node (lf 84628054252200188107194376) (lf 3424633) (lf 7969795170742057713700) (lf 84628054252200188107194376)) (node (lf 9076653869361651925142) (lf 8265105194513416765456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 1135030259721961516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 112434676557187077582389300) (lf 1062972122102333528) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1564815) (lf 89620667170844) (lf 9002956955159259398182) (lf 1564815)) (node (lf 68723839311917) (lf 963883575726948376) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510321755) (lf 1135039055815114816) (lf 6510321755) (lf 6510321755)) (node (lf 141304224522429) (lf 7969876220142187741192) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 7305658333200028598407) (lf 3473693) (lf 1062952873400696844) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 1008906383028650038) (lf 882808886426894396) (lf 24741897609229)) (node (lf 14564270279) (lf 8855446047466539712540) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 107764957872140) (lf 1941733) (lf 1941733))) (node (node (lf 5570207763) (lf 3359055) (lf 7453331363877431509012) (lf 5570207763)) (node (lf 64325255864341) (lf 1135030264486920288) (lf 1062968266563715152) (lf 64325255864341)) (node (lf 62127843434569) (lf 1008901980485435436) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 882810542673657912) (lf 7584211023) (lf 7584211023))) (node (node (lf 8043618171440365453450) (lf 3473791) (lf 7969876235535350530084) (lf 8043618171440365453450)) (node (lf 66524816023605) (lf 85769960259608) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798001593970114710) (lf 927840487338524724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 1062924286097981448) (lf 16577650871) (lf 16577650871))) (node (node (lf 123156108116112) (lf 100066497314856) (lf 7453367404769078444074) (lf 123156108116112)) (node (lf 138551150198940) (lf 810733698323644444) (lf 138551150198940) (lf 138551150198940)) (node (lf 8389369885) (lf 9298167929425630068808) (lf 8389369885) (lf 8389369885)) (node (lf 1007727) (lf 8707836055084459556872) (lf 1007727) (lf 1007727)))) (node (node (node (lf 109960827576454) (lf 3424553) (lf 1062960569982205964) (lf 109960827576454)) (node (lf 11142328850567594852366) (lf 1135014320964337722) (lf 9002983988851651575868) (lf 11142328850567594852366)) (node (lf 981897982089117834) (lf 1008905279020367912) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911047) (lf 129749620613132) (lf 16040911047) (lf 16040911047))) (node (node (lf 3556974613) (lf 3440987) (lf 9002920916466635718676) (lf 3556974613)) (node (lf 103916265447573) (lf 702640714760290320) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586579) (lf 102258876825644) (lf 6107586579) (lf 6107586579)) (node (lf 13577380161132323242064) (lf 945863686705791044) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 103914654638229) (lf 107212048367632) (lf 9003074047650059616292) (lf 103914654638229)) (node (lf 33539064487963) (lf 102258474057752) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901657) (lf 927841586850152502) (lf 8120901657) (lf 8120901657)) (node (lf 16980599027) (lf 7969732104954111623176) (lf 16980599027) (lf 16980599027))) (node (node (lf 88255274414894044026257412) (lf 4295327779) (lf 8707746006181656166450) (lf 88255274414894044026257412)) (node (lf 581699) (lf 927827290380140572) (lf 581699) (lf 581699)) (node (lf 778319) (lf 8855419057754612645974) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 765702099425329164) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 1106053) (lf 8658067569) (lf 909817289648668684) (lf 1106053)) (node (lf 1026919682161262724) (lf 109964249595948) (lf 9002920932959310135346) (lf 1026919682161262724)) (node (lf 1663171) (lf 85769960390684) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 9298167937122211463254) (lf 1843297) (lf 1843297))) (node (node (lf 2885902347) (lf 3260715) (lf 129749620490252) (lf 2885902347)) (node (lf 11745419407) (lf 117660831105088) (lf 7748524331441874059332) (lf 11745419407)) (node (lf 6241787979) (lf 927841584031383592) (lf 6241787979) (lf 6241787979)) (node (lf 16175128777) (lf 882810540257738772) (lf 16175128777) (lf 16175128777))) (node (node (lf 85771907383428) (lf 3375457) (lf 7969939277134040809492) (lf 85771907383428)) (node (lf 103915996881045) (lf 1008885487810969616) (lf 103915996881045) (lf 103915996881045)) (node (lf 981902380672499858) (lf 1135009369000722476) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974511) (lf 1062957271447494724) (lf 1974511) (lf 1974511))) (node (node (lf 990879889489084564) (lf 13086588952) (lf 8707628905994274553894) (lf 990879889489084564)) (node (lf 94905178124558541550665754) (lf 119852807585816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622509769) (lf 963872580610555962) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846315707) (lf 747672310303211528) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 882798990016725004) (lf 1409359877)) (node (lf 1035927981531652258) (lf 107214061174830) (lf 9002857885863061717048) (lf 1035927981531652258)) (node (lf 98531217821735768159698950) (lf 8855274910680699322396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876645) (lf 105015977697340) (lf 876645) (lf 876645))) (node (node (lf 3154255887) (lf 3424567) (lf 738671708118220820) (lf 3154255887)) (node (lf 92487031319406406334308386) (lf 981897979403911246) (lf 7969939303522319876164) (lf 92487031319406406334308386)) (node (lf 6241689613) (lf 1008916274136809512) (lf 6241689613) (lf 6241689613)) (node (lf 16040960235) (lf 972882533879054372) (lf 16040960235) (lf 16040960235))) (node (node (lf 48929945346069) (lf 3408241) (lf 7231889378995314442276) (lf 48929945346069)) (node (lf 101717107957927) (lf 7600959357463881646096) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852466245) (lf 1135020364117164076) (lf 7852466245) (lf 7852466245)) (node (lf 16577880243) (lf 129749620613200) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572614215221262) (lf 10939727896) (lf 882796791798988838) (lf 86441664369572614215221262)) (node (lf 35738222026797) (lf 113254932676632) (lf 35738222026797) (lf 35738222026797)) (node (lf 138003407855819) (lf 113257751363648) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 9002839845076273135624) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4764803079) (lf 3522833) (lf 101160438923276) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 927840490224205876) (lf 1098979471933440056) (lf 90068884478223274941366282)) (node (lf 48933703852103) (lf 8265069172313467502620) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925283) (lf 972852292678778888) (lf 1925283) (lf 1925283))) (node (node (lf 44531361882121) (lf 3227975) (lf 7969795161945964691476) (lf 44531361882121)) (node (lf 31339638579221) (lf 1135024766928781398) (lf 1062960569982255178) (lf 31339638579221)) (node (lf 131405532684431) (lf 1080987063388209192) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091627) (lf 882810541734133802) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 6107389979) (lf 3219847) (lf 7969822192339821985828) (lf 6107389979)) (node (lf 31339772813353) (lf 8855419019271705673744) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415315) (lf 810743598491795502) (lf 135804250415315) (lf 135804250415315)) (node (lf 134706416615604) (lf 1099008064269221996) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 4362346525) (lf 963877533110681628) (lf 7231952432688632627242) (lf 4362346525)) (node (lf 68723570745373) (lf 1135020364117164056) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389369947) (lf 9298086864632337252424) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131228) (lf 7969885227341442498568) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 40134926082057) (lf 3490079) (lf 972885277557686284) (lf 40134926082057)) (node (lf 33538124849165) (lf 107214866481210) (lf 8707755018878469062716) (lf 33538124849165)) (node (lf 13490495625) (lf 102258474057768) (lf 13490495625) (lf 13490495625)) (node (lf 15906676933) (lf 12818448396) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013707411) (lf 3539279) (lf 7453367392674450538516) (lf 12013707411)) (node (lf 103916265447603) (lf 79167790186512) (lf 9002984000946279481426) (lf 103916265447603)) (node (lf 6510223433) (lf 963869282075574316) (lf 6510223433) (lf 6510223433)) (node (lf 16175194319) (lf 882808887433527356) (lf 16175194319) (lf 16175194319))) (node (node (lf 51129237020685) (lf 89619861700624) (lf 909817290051633188) (lf 51129237020685)) (node (lf 66524816023593) (lf 4295295000) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332287348809) (lf 981883682867068980) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872528070710259515480) (lf 7231790284410349322248) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 417827) (lf 123156241842216) (lf 8707746001783609655338) (lf 417827)) (node (lf 516151) (lf 963856087935942684) (lf 516151) (lf 516151)) (node (lf 139103322218653) (lf 9298122896727891165262) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 828743699054886924) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1597573) (lf 8658034785) (lf 1062939679260966924) (lf 1597573)) (node (lf 30239321546759) (lf 119857706909740) (lf 1062947375842721842) (lf 30239321546759)) (node (lf 827461) (lf 6715425576528734748700) (lf 827461) (lf 827461)) (node (lf 106390194929471084095537184) (lf 8855446081551400173658) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 11476885643) (lf 3457325) (lf 1098993765584617484) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 131954482479168) (lf 9002902928456405270596) (lf 8781505959233624260750)) (node (lf 7315480645) (lf 1135007169977434152) (lf 7315480645) (lf 7315480645)) (node (lf 131956832239816) (lf 945837291984273428) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 98966516703364) (lf 3490145) (lf 9002983966861419020308) (lf 98966516703364)) (node (lf 6936804533563976614036) (lf 837748699420786704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973368901) (lf 119852807749676) (lf 5973368901) (lf 5973368901)) (node (lf 2105585) (lf 972886377539240006) (lf 2105585) (lf 2105585))) (node (node (lf 990895282853224596) (lf 107214597963800) (lf 6936804525309719674918) (lf 990895282853224596)) (node (lf 138001394393267) (lf 138546786959384) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564376776) (lf 1135009369000771642) (lf 14564376776) (lf 14564376776)) (node (lf 9298289549712696230074) (lf 6936741458422261956616) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 972870983906312204) (lf 4630618117)) (node (lf 31338833174565) (lf 963865988708352046) (lf 7969876246530466807864) (lf 31338833174565)) (node (lf 127008023060679) (lf 927827290380304412) (lf 127008023060679) (lf 127008023060679)) (node (lf 106994141370981130044981282) (lf 120959097626716) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5301985295) (lf 3506491) (lf 9002749779680795328532) (lf 5301985295)) (node (lf 100617462112403) (lf 1080977173353726030) (lf 8707836088069808390212) (lf 100617462112403)) (node (lf 12249124504285802479628) (lf 963883575726948392) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16040943819) (lf 860288695038050342) (lf 16040943819) (lf 16040943819))) (node (node (lf 48932092846101) (lf 3506545) (lf 7969759141945038684196) (lf 48932092846101)) (node (lf 135802102669479) (lf 7896134284241535614992) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241689621) (lf 117655797940268) (lf 6241689621) (lf 6241689621)) (node (lf 9224480056519836713138) (lf 990907373118521426) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1564833) (lf 89620667007004) (lf 9002893904764476096550) (lf 1564833)) (node (lf 33539064438813) (lf 8053587992) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029675210) (lf 1080981565829988416) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180221) (lf 7969840191345168711688) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11208302727) (lf 3424537) (lf 1098979471933243404) (lf 11208302727)) (node (lf 129204361715851) (lf 1135006070465912884) (lf 8707836081472738623544) (lf 129204361715851)) (node (lf 44535120437257) (lf 8043744272225569259548) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 105014366601228) (lf 1876069) (lf 1876069))) (node (node (lf 10035389081661512728584) (lf 3424585) (lf 828743700665794580) (lf 10035389081661512728584)) (node (lf 64325524299827) (lf 119859854639194) (lf 8117540281008563880010) (lf 64325524299827)) (node (lf 1071978770998018190) (lf 1135039055815114792) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 131957302051044) (lf 972870984376451114) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12550643867) (lf 3441021) (lf 846766895268331556) (lf 12550643867)) (node (lf 35737953558553) (lf 1008885489422041104) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 819754092523339828) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 747672307484426248) (lf 8121147479) (lf 8121147479))) (node (node (lf 6509830169) (lf 1080971123422527516) (lf 9002839863767970807850) (lf 6509830169)) (node (lf 95509714830349899516968988) (lf 117655797940248) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8389402717) (lf 9298122893429356281928) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 945830694042075144) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 79791760605869320014209028) (lf 3227941) (lf 108857020432396) (lf 79791760605869320014209028)) (node (lf 11068316684945203691532) (lf 981886984287633466) (lf 972880879511273532) (lf 11068316684945203691532)) (node (lf 6107553867) (lf 117653515894824) (lf 6107553867) (lf 6107553867)) (node (lf 15369543845) (lf 115455096930316) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013756563) (lf 3424597) (lf 8117450179329202356244) (lf 12013756563)) (node (lf 103915996995749) (lf 1008885487810838544) (lf 9003002018643323879512) (lf 103915996995749)) (node (lf 6510223377) (lf 98964099989548) (lf 6510223377) (lf 6510223377)) (node (lf 16040911055) (lf 1062952873400983612) (lf 16040911055) (lf 16040911055))) (node (node (lf 85837127663781805736280084) (lf 107212047908880) (lf 990882084149657636) (lf 85837127663781805736280084)) (node (lf 12416630964) (lf 123151745089560) (lf 12416630964) (lf 12416630964)) (node (lf 48934106505241) (lf 927841584031465526) (lf 48934106505241) (lf 48934106505241)) (node (lf 13872528070710259286072) (lf 8117233999950018412552) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1466531) (lf 107214061027372) (lf 1098971775352045610) (lf 1466531)) (node (lf 1564847) (lf 85769960357916) (lf 1564847) (lf 1564847)) (node (lf 1135030266232520860) (lf 8855446074954330406990) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 81369229328396) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1597575) (lf 8657838145) (lf 846767993437601804) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 131952334995500) (lf 8707836078174203740210) (lf 88858040197222780681601030)) (node (lf 1026930679425286276) (lf 810733702887145500) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890961569) (lf 9298239996915272777818) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1946263563) (lf 3457327) (lf 1062970465587003404) (lf 1946263563)) (node (lf 16107552912) (lf 138551552344128) (lf 8117477227315245695044) (lf 16107552912)) (node (lf 7315480589) (lf 109955995140136) (lf 7315480589) (lf 7315480589)) (node (lf 1925227) (lf 1062954525352886292) (lf 1925227) (lf 1925227))) (node (node (lf 5838921751) (lf 3260771) (lf 6789149506826970382372) (lf 5838921751)) (node (lf 9002857884217955877012) (lf 1008885487811002384) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852499027) (lf 138546787123244) (lf 7852499027) (lf 7852499027)) (node (lf 7986896947) (lf 1004421477716131914) (lf 7986896947) (lf 7986896947))) (node (node (lf 778273) (lf 13086752792) (lf 8117396146029278461990) (lf 778273)) (node (lf 138001260044443) (lf 100059853537304) (lf 138001260044443) (lf 138001260044443)) (node (lf 104576584825608357357961290) (lf 8855446063959214129210) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 70926889492541) (lf 7231925392399170682888) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 846774590507466764) (lf 11074084997)) (node (lf 1333096278779019272) (lf 1008913530592428078) (lf 891813886658396216) (lf 1333096278779019272)) (node (lf 7896134315035445444742) (lf 85769960554524) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876163) (lf 666607518017028104) (lf 1876163) (lf 1876163))) (node (node (lf 13892722831) (lf 3375425) (lf 7969741118750436147220) (lf 13892722831)) (node (lf 102816619585683) (lf 1135020368882270286) (lf 9003074065242245660740) (lf 102816619585683)) (node (lf 44535523139655) (lf 1135020364117164072) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 105014501179430) (lf 15772246187) (lf 15772246187))) (node (node (lf 84628054252200188107210772) (lf 3309941) (lf 6936777502612443775012) (lf 84628054252200188107210772)) (node (lf 135801968320663) (lf 927820696129224720) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262711205908) (lf 1135026961187029036) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8121131109) (lf 990910671653404760) (lf 8121131109) (lf 8121131109))) (node (node (lf 1826971) (lf 878301993364799516) (lf 972868784883367974) (lf 1826971)) (node (lf 35738221977629) (lf 981894675969933336) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956382669815962) (lf 1080987063388209216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719037) (lf 7453367386077380771848) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 945859281344233484) (lf 11208417415)) (node (lf 1053944578863022218) (lf 927848737836482614) (lf 9003074058645175894072) (lf 1053944578863022218)) (node (lf 119310502125765) (lf 9298122869240100470812) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564549) (lf 105015708942348) (lf 7852564549) (lf 7852564549))) (node (node (lf 87970662170760) (lf 3391821) (lf 8707691946493453205524) (lf 87970662170760)) (node (lf 33538930286629) (lf 123156242038880) (lf 1062964968028782672) (lf 33538930286629)) (node (lf 7583965263) (lf 837765192095219756) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 97862910869554) (lf 1957999) (lf 1957999))) (node (node (lf 12550627467) (lf 3383707) (lf 7453367401470543560740) (lf 12550627467)) (node (lf 66524279136281) (lf 927827290380009496) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191327264458147414166) (lf 98964100087860) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880247) (lf 882780298318807048) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805813393) (lf 10939105320) (lf 8707709972986590625834) (lf 10805813393)) (node (lf 139100905971869) (lf 123153356161048) (lf 139100905971869) (lf 139100905971869)) (node (lf 68725987057693) (lf 9298140907827865796680) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 1098953083654373384) (lf 1056879) (lf 1056879)))) (node (node (node (lf 900799099506311300) (lf 3162407) (lf 945866977925742604) (lf 900799099506311300)) (node (lf 1433647) (lf 102265521111098) (lf 9002956967253887303740) (lf 1433647)) (node (lf 129206509461643) (lf 8053424168) (lf 129206509461643) (lf 129206509461643)) (node (lf 2023655) (lf 120959097602060) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 3490135) (lf 9002902902068126203924) (lf 1220629)) (node (lf 134702322573477) (lf 702640711002193936) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192721) (lf 1008906378532012076) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 909834883244310596) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 103914386186389) (lf 1008895936393117712) (lf 8707836070477622345764) (lf 103914386186389)) (node (lf 1515700) (lf 95660598984728) (lf 1515700) (lf 1515700)) (node (lf 6510288921) (lf 1135007169977516086) (lf 6510288921) (lf 6510288921)) (node (lf 8389615707) (lf 6789140484234552836104) (lf 8389615707) (lf 8389615707))) (node (node (lf 88255274414894044227608610) (lf 100060054863916) (lf 828760193340211250) (lf 88255274414894044227608610)) (node (lf 11806492703664705601568) (lf 819740897712635932) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 794719) (lf 9298239990318203011150) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 1062930883167813644) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1335443) (lf 141304157569248) (lf 1062940778772611084) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 810743601377476654) (lf 7231970454783723536440) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 837755296893321244) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445746397716005191840) (lf 12818571276) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1946263557) (lf 3277107) (lf 6567779561946705330196) (lf 1946263557)) (node (lf 1466419) (lf 1080973874818842696) (lf 972885277557784644) (lf 1466419)) (node (lf 7315628113) (lf 131948912050216) (lf 7315628113) (lf 7315628113)) (node (lf 7315742763) (lf 860290893927120932) (lf 7315742763) (lf 7315742763))) (node (node (lf 14429642887) (lf 3244397) (lf 7969741127546529169444) (lf 14429642887)) (node (lf 30239992635415) (lf 8264979093723850162192) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852417045) (lf 1135017065582231596) (lf 7852417045) (lf 7852417045)) (node (lf 16846332147) (lf 118760074313808) (lf 16846332147) (lf 16846332147))) (node (node (lf 188431) (lf 117660831105048) (lf 7453331373773036159014) (lf 188431)) (node (lf 9224227824150619963546) (lf 100063611633688) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139091) (lf 963883575726948416) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658288700) (lf 828737103596027912) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221798021) (lf 3375377) (lf 1098976173398310924) (lf 13221798021)) (node (lf 32438747488267) (lf 1135002774548742190) (lf 8707773031077955321912) (lf 32438747488267)) (node (lf 1646665) (lf 8265042150715703230492) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 891787499385962504) (lf 1892547) (lf 1892547))) (node (node (lf 13892706439) (lf 3506497) (lf 8707628896098669903892) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 1008923977362178134) (lf 1098987168514834502) (lf 8929061900174174208146)) (node (lf 100949364644900102929432590) (lf 1008926169741606952) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 990896932522786854) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1269787) (lf 3449251) (lf 9002812838871671652388) (lf 1269787)) (node (lf 9076653869361651826838) (lf 8855401004873196158992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103366625961301253300994070) (lf 131949449314348) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576181) (lf 1098997069152944216) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191210140627507527822) (lf 107212853215260) (lf 8707836071577133973542) (lf 8191210140627507527822)) (node (lf 68723839311901) (lf 981897974504865816) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057755) (lf 7896134315027861192776) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 8117450172732132589576) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1122313) (lf 3490077) (lf 1098981670956531724) (lf 1122313)) (node (lf 59926403964965) (lf 1008913531129298998) (lf 7969876248729490063420) (lf 59926403964965)) (node (lf 119310502125705) (lf 9298167905236374257692) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007269) (lf 107758515421196) (lf 2007269) (lf 2007269))) (node (node (lf 3422773267) (lf 3408207) (lf 846758099175309332) (lf 3422773267)) (node (lf 33538661720085) (lf 131954482544752) (lf 1098997064119550032) (lf 33538661720085)) (node (lf 44535523123217) (lf 95665565057068) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584210991) (lf 101161445752888) (lf 7584210991) (lf 7584210991))) (node (node (lf 1286173) (lf 3506559) (lf 8707745998485074772004) (lf 1286173)) (node (lf 31339638497305) (lf 1134992876326060056) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777753) (lf 8043744285419708792884) (lf 1777753) (lf 1777753)) (node (lf 1112522164304265398) (lf 1098953083653816328) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1335331) (lf 102265520603176) (lf 882798990822244394) (lf 1335331)) (node (lf 138551150149788) (lf 837755296490520604) (lf 138551150149788) (lf 138551150149788)) (node (lf 8389369885) (lf 8043744299713359953998) (lf 8389369885) (lf 8389369885)) (node (lf 1007711) (lf 9002983960264349253640) (lf 1007711) (lf 1007711)))) (node (node (node (lf 109960827576452) (lf 3457321) (lf 1098989367538040844) (lf 109960827576452)) (node (lf 11142328850567594819598) (lf 109964249595968) (lf 8707854098070271393852) (lf 11142328850567594819598)) (node (lf 1053955576127045770) (lf 1080962874132037672) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911015) (lf 134153237331980) (lf 16040911015) (lf 16040911015))) (node (node (lf 3557007381) (lf 3473755) (lf 972858889278717972) (lf 3557007381)) (node (lf 134702859493557) (lf 79167790317584) (lf 134702859493557) (lf 134702859493557)) (node (lf 102158438020456222074355730) (lf 900822184887795756) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200723024) (lf 945863680263340100) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 121506840682645) (lf 107212852920344) (lf 6789167522324991524902) (lf 121506840682645)) (node (lf 67624059232307) (lf 4295327768) (lf 67624059232307) (lf 67624059232307)) (node (lf 66526963769417) (lf 8265123229802647207990) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980599019) (lf 8707601867903835865096) (lf 16980599019) (lf 16980599019))) (node (node (lf 98967120789636) (lf 10939269164) (lf 9002893911361545863218) (lf 98967120789636)) (node (lf 614467) (lf 963856087935975452) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 981902374564741206) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 828752495148040204) (lf 1958079) (lf 1958079)))))))
set_option maxRecDepth 524288 in
private def p34443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c1cd46138bee184a20cc0390831503e33d8690a81b15f42ba85631795502e37286e30c9950260a58022a80f17dc40793a90ecf1d9c642c90b127b24fc49e4b978bee07242e8860e96cb2e5c6428b6706a22d92642c36906ae32125cbc36b06aa0d9c5cb4983a80e260c1b489e2a80f0dac1b38996a80b19ec3465403809e500601a8074a7ff0a0412953fd8c9a1a349be9356a7630a243838294a55719bc9d84d8da1e64ac428992aa991b1fac3f987c68a131cb42844b9f991a2e7a614cd8d186e30a41d38c06a7f7180c3ac842f0ab546f685c91bd0a3a46ba93bd0e524ee1474931450981e614225d1cbaf17460e9c5c649e993d22a4c1b289a8a7f3415c7f4851d20a14fde2fb88170c1e4d7c1fb53f595260ea453c53f3880e1adc3264d8d9b1a34541d48d049aeb2f5c6648061169d0e761f5839c991b35d41b2834f191935d665083531ae92e7e5cf8b73069a2eba9f8c0e90a154fbe007801700e94fb601a810727d7004c03a53e98c0617fc2c653e7809e08aa9f2c6830cfe2002154c1e7055136361d783bb1b194f8e69784fb1a694f8620480e90a114f7e3c1839ca6af20649ab53dd881214229edc669040520d64828834a7b300d403d53d7880a117433c8438a0e741cc83f84b721114f56947929b096e4a929e9c1eb0cf6089a9e8c0a704fd0e7e1f5839ea79f0fac3c1839ea79b053c0c553cb8d6e024c12b424383ca020c12153c98de21bb432653c783ca020c1244623903a188a9e2c5851b9515be2b8856b0ade376a9e1cb5d15e202645c653c1a78204c40968fe6a78341240958ff2a77f35ac6b393a11ad94ef69de93bf20d2123c84b53bfa77a4efc246906aa77f124c9ded07d20f6129483053bb894212742459296a773125424892b2a76f07940448248840b19bc01f82049093241442453b58e1e1c1c40053b38f860d2a9d8c03f04054ebe31d863d0f1d4eb631986350f1d1d2e342874aa75703fc0b753a98aea183a266c5ff016e13329d3c6df274b24349d1c92d12561bfa9d0c8070eee1af42e387a10dfa252c4a68926a73f1b7c35f86fca73b202c1fa539b8bee204c27b8610a32307a41869190a6971944014934aa733195434f81e501064d0c1239397910221aa9cac28f011a030423f489b928a226a9c9c6c10d7a34f28c8c03b0409450e05b80d6a237450c11a82332235450e8c8823122854e469c886590caa4ada9c8d15f0ca24582191c3e706454d761f1935ca71f101402a80c10879470e0f281e7238508a60f5805b051208a29c6c3270e954e2e94f84a525b54e2694f84a921054e1e0a8814d08f94e1645b889192ae22429c1c1af037a035a9c0c5f70c2205b49bfc90910b3253442c5317a62e23729bec77f0efa19329bdc1eb04511d2e0f5874aa6f34de4951936b25214de69bc8491091e421a9bcd2c7095241d29bbc6b308fe11ec00d87850c994dd611891709f973ee47ea848f1f954dce32f868ca6e3066c066536f8f0217943e6536d828a166a9b5c497091e418a3e8c60501821f429b4cfb91faa12a47ac5367a6ce4a8c2539086a6cf12942559062a6cb421497084a925414d8e32e86ab0d9d4d862fb81d526ba18449afc8bf121f2444487535d83aa0fe29adc3e704161b7c13f819f06494d661f5878b26af1b8c40053558c020fac3c68800882f00f420b418f8e5a03cc15e418d831a06a40c753538ce60124212535184624d3e0fc934d80d6251e4368833928e20ca9a5c1e126930b8413481fca68f1984917865d267e493a9a2c78310014d0e0f0802d04d607f248fc939123d4d0631c863304a94cfe24d9240a67b1d74090833ca67709ac82440798022002403c5339803a002420c47098e121c0c40053378cb20b940fe53358eba04842ac5333822a1d3c998c13b265f1dbc996c85312222502995c46900f94ca61f381130ea20c943b788a512ae24ea087c7810b650426331820080ff043c005810880fb01fc003807ca64f17fc3115323880e4c8a992c67b065a015c11553238d6e024c23f532182621d94578531f8806118c20c40e581ca038c0df47d18de6133220ac40308291f3e3e787e90fa14c760f782f926094c6e30284cc9197241446553198fce1bfc4aa931792ae2492468c94511a12316201841a9047208c46248d9925a2362441c403110522064a2888091d30bf41bb4827904e23a244fc827113d07fe0f4830103fd4c562018418910719ac20d487990f2251c441420383d2080a43bc94510ed4c4e0f4866304054c4644e888592722212103c1e9040d4c3e0f48663040d4c36068930b921a210e49688428dab046c08f80228da31b5431986d0a613047408c8022905f1e040a885b2905b1b0c04e84ae8e97016c11541a38346066c3bc83890f4222ac4ab894887ef0f8c1fb47458dbe13b440985f9014e074c3088907121a20bc41688f9108624ac2cd80cd092e1bf21a5c74b0c6a1d121a2c34526120d8c1a58b96a6130d146ba8349175d0d161ae834506b62e7a983c5770aea15845e7530581ce1c8c15e523d835606c40c55229a45248c4248923ca45312542539228a60705340a884808fdf1fc43f7817902fe06fa980c1ad0366062a97fc52d0a2a493297ec32706e107e60f081f8965b37642778b2ca5f7139c27584d316654be627484ed09ae370297bc05300ae06fa97ac1d507e9) (ReplayFast.packedGroup 6 0x12448ac5447a88e2e52a25c13b022a358aa23cd57288e0f7aa24c9231211511e6ad8c81288a35a46b685cf0746202c0e68c8106ca0fd445f890f282551161d18d6d101607341b283f5117e22d445d884f03b24ffca20855f0b0e358c08a813b00be018458e86210bc6450c6b38d5d0eee13eca21c46f0b2d51060ec9326a87f35b41d191490bc6060c7ff8d6721420d2c3bb914d0f42147c24b8596a83700ec98754198ac2358aa09c5772841501e0a88d66a61b20ac483404d83a613bc04e930d0c21012e025804d037d4ffe2dc8620a7a3197434653b989ee4c349cd53a9834e24629cfc84712614e7637384cea733066c0b853958cba50129c0c4290ab54dde3bb8910a6db02a4067536b806e4c3a9b3c80926cb175c307536181e61cb415f5357800e004c08647458b7a1d128e0c1eb23814d463a79418a66f15d4a03533383924e02994c40727294bd601493509b1b15c49994b9fa1d636325b2c80f275127a6403939e93070d5c994495f87c64d824aed36726c9256e300941a92b317e4a094957892e4ee24aac77f26ad25364c189e8929707ac9ff441b880e106a4a2c3e927a124fe5b28b9e92730f8c9ce492d84d64e62488c5f926d924160189336920312249b543f9880e4dda152c1e7054907d60f081f484fb0f8c1fc424587d209f20f2c1e5048909260f28248848f0794123447187fe11c2308c5f70c2110961fe8424864b0f9c192421d83c6087210cc1e30431086e0f1821a842f078c10b421f83c6087a13fc3e904fd07ee0f081fa83ef07840fb41fd83c207f2155c1e705550a9e0f382a691870f8c97a43f587c60fd21f9c3e307e50fc61f183f088430ff4210442387fa108a213c3fd084d13fe20084fe8b3717e42cd44bd8bfa12f22cbc5f90b2d215646188549183230c46048479186211a0d3c911034d217e488885e91b7244446d48e59222239245ac91112012116488884490a724444294005916a001243ac8b510e920f645a883c906f22d441b48a3916a228a414c905105120ee482883a925724b449548e3925a238a44bc92d112d223e496888e90ff24b443f48ef927e23ba47ac93f11e9233e49f88ce924725344a548fb929a23ea476c94d11d9235e4a688d6915b2534456488d929a223248ac957122920ae4ab882a91f3255c47c48f192ae23c246ec95711b922ae4ab88aa914b255c45241499246052249ac923126922ce49188b291a724e44694869928a21a2410c94510411f9e4ae87e6923725643f3491992be1f9a48bc95b0fcd24564aa87e68c5f245c3174869922a18ba433c91b0c5d218e48c862e834f219c0d3485590d2069a415c863034d052642a8148800b20ac002482990520012412c825000920864108004a69307843289348a87b00f4462438787ca0e1a1c4c3e5071116662fc85988a7b17ec29e45418bf6150229fc5fb0a7d150e2fd8542897f17f425f460f8bee183a305c5f70c1518362fb860ca85f07b4a17542d880650b2a14c601285150860ea9420a8230faca08441988061062087c601021d188e2ff8622a7cf07ac9f353f383da4fca9efc3eb27bd4fc620493f0a71b1a149c6539b83a64e6aa1dc81726b94ede35293b6a70f101c9c353438caa4d0a084c1e902114d4e1fe9352882f100c20b531f8cc24c7a417c5e5105d07fe01d81fe851f0fbc147420183d20802268c60509a109460f6825084ab07b412a425383da094a2d7c6010b5d104e20184128907101c241447d880e11f223dc40708f54c160f793048997181426544c98c0a1322267c605099d0cee1f6833a867f0fb419f434187da0d02282c4090a090e861f583a087370fac1cd439987d60e62115c1eb0455089e0f58226845b07ac116425783da095a15cc1ef05710af60f782bc8a1b102428645078812141a112c1eb044910ee202843a8abb180c2ae455b8c06156a2acc6030ab10ce61f68338867b0fb419e42c183de0b0215dc1ef05750afe0f782be84b307b412c443d880a10f221cc405087110d62028434886f101421b447f880e11fa240c4070901142e204850a8aab180c2aa45578c06155a30fc5ff0c3d16de30085b68b6718042d945b18c0216c22dac6010b694c0e20393028c3b17fc30e461b8bfe186a310c5ff0c41509e2029426a79707b49e551918cda4642102c1e904094cd63019334831f07bc0c7533d87da4cf2992c1eb264950e601e8882a86f060c03f5435826e50ce485884f927e213aa18c5cf1ad1470633d822a84531a14114486590ca069a85bd0b72172470429491ae90fb24fc43e48f7922223da453c93f114d46f61de8ceea16b42d48de542f8506022c12a542d8cce106aa15c6c70d921932a14c159021d509e02d8685087902f605e80b9004550960078637040550862fb88170c1d441e40b85770ba203ec5cb937f283943ae88385110a56149c87552a787525082883d1070a3e146c8765107a20e14cc95351a98f0217943e545098812142285bd1a9235614cc85b51a98a56149c85850b5a84a42d429991a8a84b147c28d90b0a8470eeca10c5d127ed507e0f4867b2626001c115541d838e0ea40a1816ea837056405881bea833203c2fd941309f623e447d8957129a241c47993a903261502a0bc65d0d21505640785750ba22e5c0e4891302de21864618860a7ef07549fb5413828e1dec27d8598a823)) (q (ReplayFast.packedGroup 6 0x530640e8620a97f1ab412954bd881a4a42a5dc80b29730fdca5bc7a1296b248c45c54b383a20274a3e54b183aa51aaa57c1d5074651aaa2fd45f0df952b63099433027552ae0cd947ca9534c2c30954a7912220faa52c77b08de166aa51d44702755286984833e897f02bc25f548b838e175ca45549f8f1a16daa4dc0fb026d522e27b946aa8fb0fdca2b80cca8eb1af440385df028a1ddc23787a12916166a432c85910c951ce4308952a83309ac8164701a05e09ac8f844558e02526c22a8d69074650641ea8d5703aa51d40ea947111722234a398d5b19de354c27784d5163a357414886e7016e133c6a38429047a358ca3e849f094209caa3ec56127ed506622a8d690746305c0e485d5283251f2a27d44f0199506622a8d69182e175438083a309ce13bc26a8d5b163a357437380b7099e355c214941927ed52760a3859aa93735b422a8d690b9e0e8c22a8d691aae4fdc22a93bf1ad151162149418a73319ec7b15371885619327b1c04f26f5233e9b88170871306441c444558e0232041d1881d1ec65114a4e8d5708aa2c744678d5b00ca526a467c701103a52746408d5728b64e6222acd57103a3204a2d8c17038e076c9ff8621264e356c2dc85e10abe359c2068cef028a02840b8885b10b2233c45c83f1046a1152a4ecc811aae0f7c0ec8d6d0e02207431085e31ace1ddc2dc880b074633bc36187a112a623045ca836507e5526e5ca837700fa0d947cf54658cf64deaa2ec667082523f63bc855f0b0e2e546b1811511f9512e40583f6a88b1c0440e944528b6355ca228701103a17fc64093991ab613ac2698b1d1aba076c37384cd016e188499384cf0f62178433c83d90d220fac31988010902152c008843aa733305c0e383a327fe2c7404d8b9528ba512c03088bf108a217c9cc54459ada1c0440e85ff19020e8c6ab880b07be0764310932702f651146ad84eb09a62c746ae86e7099a02dc23684cf19de0f6c36183eb291a06fc2a68d62a88b51145ca5399a732032247ec4fb12b223f447c88f5129215043ea87a0826b519409a54998cd20802a4bc1510b69525636e84bca9271a1421d54818366035aa1fc1450b961ddc2cd4803982e355c6408b9506ee01fc1b280fb0bba4352380cd6b0746520438088031ad60e8c40d8d6d1aae1af4a1f8b1d03a213c41fb88b9117a248c49586fd0fba17643d0543f9ad61c0440d8d571ada1af41d1943f0df624c4460947b292307345ca548fa91a358aa1fcc811ad61c0440187ed103650fc6b686bd1aae0e8c26b84e91aba356c05b931b099e11b42148d63291a2e541bb83650bb21b44929548d8b72178c6b3877709f61e842cb948b916a2542a1fcd571ada1af41d18c170bbe520c45c88bd124624aca1f87a0a9134efc9fb543f8fba1be24f4c5cf28d524963bc89e90dbe08f44928891115650fc12241a38ef21e840d1894911220912099c19f0265521e0ad878d0b6951e607d816ea86310a426787f90ab54efe2bb8b948e030e8ca188d5b277e1c0460b8d5728e6516c6b447019ad6356c27483a31aae520c45e892b0df61b0467746fb8e021f5c37d53bf9ad650c46ad84e91ada201c35e8701125e243c9df8d690ba651e29dfd4311ab635ac2748d6d0d7a201c380892f11b6249c4919487182e0e8c36885d90f421f749df85e325c1521e6b58d6d0d7a13a42ef8cef01421034259548583921842a41c1c728f550c66b583a3286252066b484ed1aae51fe0ea9474a8fb51ac6ab54798c22073c5ca54319ad63204a3c943128b6305aa18c3a327fe2c740e2809b09e250c442188bd1aae51ee40a83f6a86303440308b94a7ff076c9ff9431172951e664083df172a51146ab54778bc61882a2bc845117d3d8e7b194571aae33bc1ea8d530746516c6b481d504de08f46a39477163a13bca3a5477852251da137c1d5102e0fdc45c888d04de09c425584a328d551de6ab81d51ad613b4a3ac5cd28d551ce0ea881707ee22fc48784e70ae6184aa2dc5e728b551c640b83f6a8df00dc103546da6fe05c2a35c81707ee51a69af8610a8cf197c3485457a8ae35a460b85d128ce2e546408d5706ee0d940849148a8cf2e54a2b8d690b720e8c2bb93f71aad51864608930a8af305c64083a3172a515ca338b1d00c2512c03e8d5706ee0d94a308f52a89701842dc81c31aae0d94a2e88bb109e186c2af85872895519e2dc946383b61882a2bcb95182e32041d194631ab6019ca3394571639518604c8ceea8af070ca30885d09d6026ca2b546799023d8c0ed862100ce0e8ca3383651aad519e0e185e11ace03ec2bd8145027a05bca32c8591099518e60b8b9503863d8c64083a328622c746ab945d117e217ca30c1c301f6026c0ba545d86ca0fc2a18c1c303b64c9c310855f0b0e17846b18d6701f604540a284fb02de216c42b88f511f215043ed85989ec735b47b1945d2861517ea2a8612a8bb3d8c2dc83df28b70764310544790a622faa1fc19b07113d8e5ca94471ada32041d18f631ad220240e785810c1e244c4608d5706ca230a7b1d44719022e5403383df1ada0e8c6ab837710160d940e68939117e22e445a8923287e0814100930f0cda00dc01d8fa71f3a14cc7b1545989f61662a2bc84301a15156487892ea8a71b8413f53e78cf64f9aa28c6790d214e7e067939f0dfd513e421885ca89b) (ReplayFast.packedGroup 6 0x222e0ea947084e708f41d382731116223c44888bd048a1f5c1fb4b2789aa13bc2738b26a62f053c9ef530d8e461d1a34ac1450b8a4eaa349c6930c621a52467c1c5108a217c46753018bee15ac08a930d0c2535ae6b5815505714a06022821ca4fb018c09d4d6b831e35ac15d51bd8d6a095a6b6c7770f412196432816e9ad71cac2d94d6982320ce26b3c4bd1ac7238c4864d5d822a069a5cac5cf039e2e526adc0e70571355e090855a972b15dc30794490f3d068e11e81a2963b102420385b0949b21544734a4b8fd21fb42da88af83664c6a444d47302e1219642f88ae900751cc3cf4597828a166229ec1b30b6911564148888829b045443240a5814a200c29e859711fa35a422a8a4d14962c746ab8d5d0dce139c6ad80b703ae450c0c6923d031600d40da814d1729355e40181d7014a14f42cb88fd1ad211545268a4b09b6356c4a8c18d2602062c4a880d6963b0294401853d0b2e23f46b484ef16392e5630284cf037e10b4a0448fd83b253022cbcd6b0a7a200c2cb8b1d03ae23f46ae80b7172a35a4310861d0fda133c6ab845f2285355e47e8d5d016e200c0eb853d172a35a431087ed099e11548a1818d00a24f625cac8fd1aba200c0eb853d014a11545268a4b09e6356c8a1818d0316254601a807129d523f640181d70a7a029422a84e11ad2518c2ff87f1031a4c04072931701ad165e27880a48a7b200c05285b911fa2c744a88d57172a46f46b6945b0bca35a46b384e709aa075440b8d5b1aba02dc373931b099e11b420e84291ac613ec2b0860f1216241c47a88f90a7a1f6c2cb4b9591fa2c744a88d570b72200c0528b951ada516c6b484e709aa4fdc2b08d5b1aba358c677c0b70dce10a42674b9592a223f458e8cef1aae200c0eb85b9014a202c3618b951aba02dc37384cf24fa35a427393f7288a356a93ec8031aae202c67786c30b72178c6b3877729212e5605284d309aa356c6b485e30c46359c2c3846f291d254640180a51ad613b46b4945b1ada46f405288031ad613b46b4945b1ada178c6b387770d7a201c1a588fd163a135c6ae80b709d2356c2dc84550f4225444a988b511821b449408b9524f6355c28883f7032216625cad45b1ada178c6b387770b721e844a788f50abe161c5ca8d6309f60454a46853f08da107426548fd900602942778d6928b635b48de88fc9aa7528c13e48fd814a13bc6b484eb1ab613c46b5880303b2188c2c38d630bc6359c27d945b1ada13646ae86e70bfe20742dc845519de1b0c04e88fd1aa6053c733850520ad46f68de8d569ccf0faca684c81806a012c0114c17a4fa4384299925e9007399c9a08c171ad2076c310881b100635b260bcc170ba2355c40b8c80a683305c6ab8e6726824efc6b594331ad253140ed8819014a11549ff8d5b09a610346ae914319de0284828946b80721052a19cd57182e53142dc94891aad4efe9a08e671aae305c05284ed09d235a46ad94c528d54d7642788bb04f9320660b8d57038e4efc307891311824d74a738c80a6834d046b654078d0210ea9a0cc171aae0efc22a8b9500fe03ec7f480a119dd399e6ab8c17298a2c7460b809b08aa2e5403f80fb1fd1351e7d891a50462454a4f4c1c90aee03eca198b96814b355c6778e6729ba075c22a80a51ad60a446a389e9279a062c6a9814d074e08f412891d293d332046ab94dd13d2516c6b488170b72539c4af40a59aae53744f4945b1ad233bc73381d708aa02949e68d53074e501ca5840a593d202946ab94dd28b635a46778e6703ae11542dc94b1074e354c0a793df030a039c98bc035021527a66ab8cef1cce53740eb84551ada202c1de905513d235a4a7e8d670eee4c5c6b58291103a4d0431085b929235244a5c53179ada355c67783bd08aa1bd435f86d124e527a66ab8cef03aa27a2052d4dd28b635a44098cef1cce075c22a80d7228602949808d5d0bca359c3609316a9ff096c80454fd82a2178c0c554f982b60e72a6eccef182e02845ca807f01f63fbaa35c81b27fd50ae3368200a68309ac132914f23a64c3c100800926814c1621684ce9cd7097c8e94e6788aa53e46778d5729ba41541d38d53029e53f43c18a4b149a51ac0c68e6b1cce0e7414e88190f961f3439193050e0a50ac3ad8800a9bb2c7404e8ceea8d753e4a7e945b1ad2205c58e81d319de11542dc85e528d618441d3890d013a354c42194dd029e1e0c1cf80cd1a8e093412580a909021f446ae54fd99de35b46ab83bd163a115404e9054a9f7197c3a354f999de2c7460b809908aa355c1dd9054a9ef03ec0b6530ba616530aa7ac8fb121153ce1fb817129e3217c45f54ef81520332a2dc81b28b553b647889070c250ade11082b7004553ae0a5814d0045501e22a85b90b7a501aa74c6c10df9539e1b28b94a9cb044c09d54e3874e52caa70c72127c10cce0df8333051d4c5e36e846f0dfa4c5c25e54df91f6237aa6ec1d308aa029c066883f1086224448686110fae20241228d6d047608f46a993cf829e4f3aa19d43302791d160a3877b0e89536e3f587f30f99536646e84bca9af1d5440054d588de534e37084bca9a31e1c1ce87278e4e2002a67c6e10489533601d820693d30ef44f454cb8e2a21a2a03d407031553263c085e10f99531e0a183a902e1512e1df944aa98b0eec67754c3814e0332a45c3bf2915))) (q (q (ReplayFast.packedGroup 6 0x1a6022812b00d14c7698e8e5caac7084c1208868aabf1a7c362531d87da4c74aa48e6d0a3639faaaec6350c7a1a42aabc26b03f1554672e825d1d8d553e7298e9d1cc554d639093dcaa67020c0428ec71d3a3bd2431c8cb10c554561ab836919e94bee31d86d29d87060c1ee4ebf81c2208275dc6650e86190c3654eb987d60fb407382c09d6f0454a388eb3a65a04da758c6650f7e1d0a757c59d0a093ab63e095269d570fac1f68f092a663b4a74ec3eb07de0b1e35b809304b101be163806e9d070fb449f4e51800e231271cc5710b062cf25a7cb4115e215ac5a74947928e07e2593c5fd015e069a327c82910e50f3e59392fb1b82136459542c787da0fbc9e9406f80de3acc75b849d1ca101be0378e83040f1984a1e406f80de553c761406faaa254d474e8031040e0b0c755806f1d7e14bc2928eb31d7619ac163951510e62124aae810080df3aacaa895351d3a00c41e782070586193c435887311362124080865f00de0bfc1768eb11d5a0ea415587112ac61d0a20cc051087501be75780f72a6a081c0378eb30a3a3ae4aa4830f0f86555a037c4190c9e21cc41a8eab2a6a3a7401882c700de394220cd551040e0b0c75595351d3a00c432788731092040441a8ebb0a523acc3358e5102ca3ac417f8eaf083201be71c823500de104a755ceab2a470fb41ba4eab81ee54d41038eaf025604bc71c8ebb08ca3acc297851d1d7e3ae47559549061d3aae3e195228c9f3aaca9a8e9d0062081c16181fd0c9e196c75984192a2b38e4a9a8e9d040e0b0c1f68eab2a2a08d41ba8eaeaa4b118c3494eabaa6a3a74a928eab04ba3942aacc7c307b9554e1f583ef0d5a50b40048258aa630ecc67e4ec190e224d439e43cfaa6a3a741f783cf2a4a3aac12f95431d815496a9a8e9d297e54921e7d5351d3a0f3c32a8ec10cb23b0ca9895532ab21efc3e08ebf02d23ac2aacc15f2a6a3a7432c8ec32a621fc40d7955d1d7e556499385f2aabb059c7285553aa6a3a741e786591d8654c4aa9952316fd554ea9a8e9d079e195476086591d8654c407b81af036a1efc3e0818917f10f3ea9a8e9d2a6200c410382c303fa21c445995531d86557caae9563079e3ac41eb8bf8aac7558c75881651ca1558e3e185db1d7d557e3c8955daaa6557c76155578cbe1474aae55238cbe548caab8ebaaac3118c2095523825a14a4a918e38aabf197ca9895591d76144caaeceb92ab71c843a15559aa62197caabc7430c7a1c8475c851d1d6655562318690aaa7553ca98555181ba036c75c95491d59553e29585331d763accaa6c4632a971984209554987d60fb4aa3c0f30e5a0b02aa2c6ab0d9510662338418aa633a0ca9883ef2a871c2c14a531f807a4c7aa98cec12a623942aa0c91f0d8954fe2ce85f0aa6312a475986612a6154e612982512a6f18cc0048202aa6b081ca9a83071d060c24a9b8ec286ab345467a835518d154d67288eb12a6a54e475781af036a0fb4a9e8e83030a05945fb8bf9069a2f6aa9ec03b262554d613682612a6954ee68a834f19f554e6103830306023b0c74195378a664aac75955359d823aaca5fc3eb07de52faa99c723057554c6254943d1d6554be1bd869f278d54b63df834aaa571c843df874880df10fc03780c71d6d54a60c28165182630441d58c18aa4f0fac1ed4425808e1092a8ec54527c1506e2a2845d1a8b19e421d44658cd60b1e2328418840f35147568207058d3516a0d8e9d07da5474163c3ed07de0b1c6a283eb1a9a506c74e8ce1047a3aac12986ad2a4b3b041358e50a83750ac1028eb31d86506c2998e82aa473acc1b6c46728d50b1e1f6836d058d54863e083da858f0b1c7579521069a0d4c5c8552196c60d3c63d551f87da0db2163c2071d5a0fb41638e9d2a3b0b14a8e42c7840e3ab41f682c71d860b24a8e42c7840e3ab41f691911d060b1ca8ec36d1d5d081e1f583ed05760ae46ad86350e46002c74182071d860b9474e546d8ae251b2a8dc3e50ef22452a3ec1d128f9546627d846f0b864b2a393c72b0e4d1e863bc87a0aa2f433c92382e52289545601881f4aa27026c0e28170aa232074a31550f83b6188aa86c60f190a1dc2a85c1b10b6d534e05794d2a6e34c6c267847326e1359e0e980a91ace184aa84c1d70315541e01482350cb20b6c036894703f54cbe9978136aa0b056c3c685b2aa0702c40598022a8af515c13e4141812e05040b8550182861de41c354e78eb60d02a72c5bd08de135496254dd83b2187aa68c1db264d53160e984e329dd52b63a98117064951b608a874f0a814e4e7d2812d21ad15be2b793931a714f16a36860e9c370d5c0898751064915be9c986c31c3515b62b78bd7177215b45e5456f8ade4f1470254899a76346c2c28b888ae715d42b98bba976b52245da4ff382d205ac7f954a3a79607b42db808f02aa095c3228022a9131604a44549182421572a47c1cf295952360e7813a976b52346e68583176952362b4856b177552262bf8567179d51c63a7876aa5a74ef44ab929709524b4a076c0f101da06faa24d2d1212612449574c5b8ba617542de8c5aa88b053c1e88184a86707341dc880b06b60fd2a04d409169e135459b540989de13646f853ff90161ddc2e394b8a79f0fac0a781bea60b02fc3739304a77f018ca7253ab8de603042675341a70a0912447c3d5279d) (ReplayFast.packedGroup 6 0x4a262c0928880d308cc0344b65900a2d926b3c4e31acd2e564048b94a77f072c9df4925876224929a8c56926a14ca61f79328a81b19d4b055307a81a4c1aa76c56929d9555e0169556a68b0fac9a24b2787d22c9aa97c2632a5d535605794d4a94b051ca52561984ca5862b11c3bb290554061d99500aa3f0c14a8f547783b251daa25c1c7289553f60ec94fc920b078448248c3902e230ab10c0372625587e05b939c905f1804417561dac3a587c53d83a913a5587e1d583bf137158765328a95076626f2b0dc14f07415866041869f048d585e2ce8480a82716eca09495183ae2542b0ac05108be4f626abc75d1aad584e33a86771001584639182ed0e8d39fe33d8e7e96cb15d45b243238ea20c8ab07c5e311f958360a885b2a91b076430e528980ce0d4ca464fc79f8e113c22492889f8f3f1c2208fbcac171a9c32e864cac1301540df560789ce13ac2748b4cac0b075c05981beac073e4c7ac8fd5125a3dea72cce5905a20b949084e599cb24412b00c727057d57fe30280b7037d57f60e68136933f07ac202868526f926764ce899f0c992b8e0e381d1039a2b8a561cac30ad62b5a702c5f70bf63812983d30717ae4c1c2b28e04abf71adc04985e5090157e6375864cabef18840d481ad0b6a1fd498d495f902e257aafac6bf100e1bf2af9c7230e8557c604885a5090157be3c182ad07a60e740d88338abdb075c8a155eb839205baaf4c1c902e1531e0e394c6abcf0d441a78bd6abcb071c04c80a9289e531aaf1c913118250eaaf0c715055153b640781cf29da51b2336c66d06120802aefc8f11275577617f8376ab7f19b4adf55db8cda576601b8202ab1b226c0f3886905561a5cac655d7864e0aea9dcc1d32771575601d8202aba700640048106a5eb011497a55bd896e56f2ae8c18305fa01faae7c71b063a0aa2ae6c03b060e4c3aae5c2fd07bd57263568256ab8f00ec9ed41498e460be40a455c583aa205c13e935f2841293652684bca953138c05481d32952033aae1c6ad0d995156a2a86fcab831c8c07382f9057d324632d8c90922f24f448b55bf86060802adec0490ce6108aaddc5831bc956e60e795b7901e183c642cc850edd56d61b58d8ca5f718c497d55b38cce50f2ad8c0930d6e120aad7c723057d2f0e2768bc2815b1f5c30840ab815602b441055ad87160f62ad5c7cd05fe1f1aad4cb870b7e2e3aa67c0af299d569e0e495a5a74a18429a0c0af0dc24d029d1d3a304f9568e40a83f2a7474e8c45e55a1a96a1e7aacfc0e90a0d567601b93daab370b940fd54cd8cd25332accc669060e5332a79c6ab08f5537640d85e729b952ae2ef84f10136071440383bf295653caacbc74f102256561b4827d2b2722ecac8c93d0edd563e3c6815b073d52e640587772971524e02d949296cb17dc2e7873516ca32143b553df87a64f7a9a2c8192689520607693dc9c7306a4a404b4f9c722d3aac6c37904ad562e024821a9f2b09747ca55898cf210e2ac3c2e104ce07f2ac2c7810b5d553e1e98256aa431ab436754918eb219329d9c6ab08fd4c3635b84809cff0a049bd4e7b8f02200273bc00904a939b62f481510be5398e0a885b69cc320449d44e5985a6431272bc15f0be1395634f8265278d394e3f987eb1c971d043e44e338eba5242648c03303f91e5e07082cb055608fe11f81fc8f270be498647498b3a4fc2315c3eb05fe5482043c0871cb908fe44d886a843301bc11795231db9021e0438e4f263a01bc019865b1caa392c16880db0432394c11f8e57063a08bc0fd886b10ee226c154862b0e221c6c10e8e6d008601140248e331cc21d242948e708e930fac1f7845f0a8a10ec9ee863b0032096211fc52f0a6639dc11f8e7e854b20ac45b421981b60b4432d80330a3a14bc29485331cda39dc7388e7f0e42086472b823f85fe4eca10cc06f063a08bc0fd886b10ee226c46882a9054a18b43158219043a08fc0218045009238cc730845f0a8a10dc28284b50b2a16742388e628e2f071ca794087810e39620a4c7bf0cca1d22043ce4f263a06bc0da8e5d1caa392c0c280330cb60b2c06d814903fa21ac439887110de226c42488b3123e1c5c18783170f260aac38880871cf6199475887431cee1e440b483cc810f226c4408e1f010e123caa7479386f6553c28e852f1cda39dc3908eb1091e39ea0b0c06f03c60fac1f781608e2f01bc607831d2a3e395a0b0c2130422219c4108697010209620a4c25b04d2394ca5f8e7a810f22cc1a180db00de0f841bd869f02c20aac15281e504921e5c3c98717063e082c13d8279010e246464881a70386052238cc12d00d9058606d806f07c20dec34f81e504920aac1e583cd054a1b1413d8279010e1c5c38c881502c20c7c9d4400180020aaaac1c6ab0da505261bd88b307920734405827d117e22dc0d3891501be021c3bb814899230b0c1f58c91020154ae332952aab0323044a14c1b8556228c43348b1913622c25efcc1b04162f7aabfc8112afb1dacabdc943118209f2abcc81104f955de6798cd799ae082c6334d07877e341aabac59d08f955ce0748106aae318cc6a7c6430e85303e1f583ed1a9a353c1d48c0eaadf197c3a1556d8e161b3aab5c3eb07da1c8c17b82baaad321dc10d556787d60fb417a8d5aaacb118421d4c91877e324298ed31d1c963974aa4851d1cd9)) (q (ReplayFast.packedGroup 6 0x2bdaba8c1d50c25543639885b92a195d3e491879c990b203c3a78569190903ce079850aae9b17843e3574ba54a4afc2228fd6acf759ec993494783521882036c94700d915ee2be857aae930ac439757478b1e543ab8bc9412e2d5b2e3fa87f92d954dfe0a1937e931f358c1a8898e94c72a4c1a78a62ae8b04842c7574390220fd2b3ad6752e8a5d0c5ea57458b0615c470157438ad22f32ba0c0b709955be639c96f8ae7f203c4088db6acc72044b31405d81660172b9ec047269f00a49a7566590225992b9dc029269a07d2b91c0572e454aee0ea81c9039e2d527e3cfc71fa24a7c22292baae73355c2b657378cbe5bbab9ac67d08692ed6059811d00b915b65da856cada75b7cb6957339566134c550573194fe134c541572f9756070c6194da59b4a13b426b8da2ae5b1974b77572b8b6e17c2b91c7ff0fea1ff43f69722ae531abc23f4b0589de135458257278d620952b92c08f037d5c8e9f2822cae430ab49ef81b1067915ee2bb857b1bb55c7e54684d515055c7609096dd06815c6e2be881106d25c42b8cc5e72a215c5e398876cae2b0da4b8a5593ab26212ab8ac57d2e155be627d96f8ae271ac41295711877603ec2ed9676ae1f135c23792c6ae1b24ecb76563d87a20ad4b1e56fd8ba25bf26b1c99706ae295234ac3b70d29281e1589706940b281c502864c897f223c633441f89b6107c3098d63097d24e60e389389293201439a8948ab270514415493990220efcac98938adef17f4a52877b2ded59de0e1967707e95c2e07d81cd077e177449c9677917622fc427885f2ced5c261ad80a4916322c41e654f9856a53e2b83c33d067604749bd54738bba51ca3b8c771171a15dc69d570581f63acab81c6a70d995c060a783d1055a0e72b7fc1eb03de0ceab7ec1c30c1e242c484884f10b259deb3b8136adf71fd43f683d70f915be62be946d0a6e23b44794949aa361de41d989490f3d5bde47d891aadeb0bbc3e456f38cea1a32b78c5dd10cb54041d9814310c95bbe33a868aabf31bbcafc56ed900a1cd43b556eb878a2fe2b74c15b07b94cb699695fcadcf5b9c68e857b17195b9e2be857917014cfe927933f245d5b9618187c8adc70bf43e456e18ab2155408f8438adbf10242028554aa775454a9d56dd83de1024396864c930f26144c3864cadb7286450d864c942b284c50a864cadb30ac419e513d85aa44f2a1ac577039e03eca1a8b96adaf01641a054ed8aee0454a7694710a3e592ab6ad6b116f203fc5a956d38daa156a3b8c57d0aea2e223b6c7710faa1db2b67c8092d9d531e05094c6ada30eac3bc87350f3d5b3e2e9860aa6ff4dfc30656a58ab65a942aa56cd81160952a6fd4a529be5352b65c5b703621572944c113251151ce3cf947302dd5b16b6284e709a63482b64d6c906d20d745bc56c996fe0d8c67256c7877e300ab62cd1b09aa3462b60c0a1078e03ecb604b95839e2d9439a87db17295b0e07d8172a92f1794a4b4eb39d661daab60c6c30bbe05cca3987a4ad7f203c30956bd8b0e188ab5dd4350c195ae6156933cad6f04841a056b58baa026c84256b3822e150260ac0fb01fa305275bc0fb0e6a3adab58c0fb01fa2fd2af4c80f1999396672c9173214e0b5489d537fa6fe57a2b57c8090b9e183ab56cd5706e95aae31081a90b655aa627d8540ad4f175c1df9648ad4b046c28556a3881a176c83456998b0a0454b4c56a1855a4f7ab4fc2ad27be5a760d88340a8d316d42d7815527b9230e40b9469118538666fa84d51c315a6ea2395fcad33107cb4bc74f0a855a564098612ad27044c09b56919026182aa0ac3af28295a3e2f085b4864b229c1924d6d927252d46b6568d8ea20d5c3b7568ba65a04eab44c0db0c9d5a1e09d932d0ed55a16090833ead0700cc0fd5569aad221aab40c01300ed59fe2bc87350ee159f61ea87ccaa835504437558b8ce6562ab3dc1ab0ab559e60d59326acab16144c14e4bacaa21e21c6c0ef0719064e2708c72832311a403d417587160c520b9c173032205d209ec7f50fda392a09cc13d032604e2a0ac143282959de0cc816eaceb38645ec856b1c112c265848b052ce71384583567186d62eb2b37c057045559b65b88c9f069e322a8b4d15f201e12448b45639ac72457c24e900eacd713eca765661acc22f642bb8e189b4b36dc26a8da4acd32ebc2bb8db8accf056c1d0565380b64dea5a6c0572ca52cd659a84d5169959960e69663ab260fd2b30c57d0aea2f52b2fc0590a9a10ea1b9c34106e50e361c682be8ae715dc2b94323839e160c3a88113101e184c485884f114e24f4191813705aa1daab2ec5831a71596e004801100f5596640781cf0b06184ab2bcb890ad22e12b2ac5830ae234aa43ccb8d1a7615ac697421b90f2086a43dc87b11964d4ab29c32d0455594624b84bcac9f0d445bd564d8afe2e02b25d4350c255926a10935f1185591e076850c990b3214309564598e62d842b58c6eac871d443b7564188c20144ac4563f8b022dfab1ec14f073958ee2708d0a922f245c3b75007a00e455c24b9002a00f12a42479006ac73126cb1bc4a3200558d65ed963383ae0612b18c051087158be38a80db055558b665183c717c158ae06d95e0ac5331e45ed83bf18d1589e9bd9625802209523cbc71b0f2d3ade2b88eb6a603073c98042b783de0adab05c6af0901) (q (ReplayFast.packedGroup 6 0x5f16136826304d23ff27bacf752002097c8124f7584d63dd2b1dcb891a72300cbe28d108af75714b1d857a995332a42768ca6ae3b5c7499a4395811e0e54077815cafcb4a7cbf1c4a721055f861568c20afbf10a46ab5109973e43ac294850f22115f7687f929f0a664b7abedc4e9198d5f6627484e709a637babebc13b288e0fc2beac48d20e9312604885a902b931066248c40af6711a4883577d84ba474a0c9c19318e945d628f9064a15342a48ba90aea153146c29990a8843f012410f457f8afe5df2380c7012f655f06be09778adc71fd43f683052dc55ec6bd88374a20f1c1c8834bd786ce2f5abe9d41923d95ec63fa87ed0ff25ec41a082e70f9150a6a3493b300324f74a1457d185d20d02620cc3b09ae3102be7c1db22855f3607d97cb88de43ee27d90faaf635ddc1ba467f8cfe089a8d1d7b12ed935ce6b9835317593ebe8d18faf04624542be4d18f1f3608c48a04b69992e32ac1b48b68aed75dacbb657c7855a5042a2ac81328aa1842be2c8152ced5f0e719858caf83448c1328ffea8335f0412f9418af834024132912ca20f441c34957b784ce40cabbbc2ed0681441ebdf9106acef03ecb3b56bbaf5e1b04890cc6916c20da463b5107a2425aec06187f50ff238e4bbd82952f760e7c13b80b501ae076c0eb9797087e0b0c88391932eee3ddc7a9892d1f195ddebe0972709464052883c43f0586441cbbb8f50a20f31a46398b6117b6441c6335777aeee5edcbe0c4a31ffd5efe33196f2af733f047b885331fc1448689086f12d765dec95597b92f7b4134922849d24655bd63fa87ed05ee5bd2890d1212f770a1414a5121ad761bc4bbd82950de602d4bdd97bd1f173e2c8a591211efd3e2ebdf9121045e3e2abdfcfa504624662bdec0d703b61bc4bdc8c7503264912bddd6bb0de25decbdc9778a24308d41199120aef35de48a557b98ff25e5abbcd04d04ba4732897c26b225d5dde1359778adcb1fd43f682fb2dc93dd6132826d22493d467ba8f50a25f08c4bbb47018e0244bc132900aa6eb46e49ba8fd4af6f5edc132826b22595edebbc90089eeb09941358f748327064c63657a384ca09acbd19126af6b2404251849b20c15ece8f8909304ba45dabc8c4a3091241e2b5dd77b0de21fe4b5d813d2de55cee022973aad775d74173979099ff073cb5d4c25984a33fabd8d4610df15e5ebae9796a8f75daca3d57af999a327c1b48b70aed75184bb54fdfaf5e3db67b68f730a523f7a7b6c5330a4e3db2bd7cfbd1f865eb62958f66af57309c68954818ffe1ff4a4057a9846642d2bd3c53124691bc614a86f127a15e9631a868ca33708d4118919aaf375e6c1ba57a3a26a14cc84e49e7930227942b589e6af431ffc3fa87fd0ff24ed2bcfd0cb21b2146c868576986325da4188579d86325e6e1938316a54f31a45ed8c73254e319a7e6cfcb090a126c7e657998cfe0a249bd524daf3214cc28e924caf3348d428f922ca2ff466412f917e9fb73f6c7b38f6b0a363dca7edd7990a6614747ed57999f86147c7dd51758a3a45d2bbac2312ee95e5e19f893ea2b7456c852851f22c15c9e1189726af2b056c9ef57938cba1a3abc8c34106e95e3e0838316af1b3e848a3823123295e2e3798294af131fd43f687c9027a1cfca054db7875236dabc3c4e709d22b4aad2c8132b495e167e8916d046246da8c9d1932f035e14bc08f7aaf0b08cc11a911ca327464c8a282311f3d5e0e1ba82e72d6d5e061178f869b8713546e1457faf0215fc2c08b72af032dbc2c28cc8aeff1974367577d995615d4653577b85120a527a8cf5104be3d32bbcd7272eef097c8094f959eba3e547bf5775808a4baa380c25f0e015c9e022977485170a2cb9357758caa4baa9a6d0ab0256451a975c029269a07ea972d2e50a1e149c97552e5a5e2146c97257738e261cf2079c72d01e55dc60188f66aedf19540fd572f861e1f0c18a46538ca64e4267fccff1865360e0238045236130b61a8895e984330846168d09075e360a9ded3bd2e5d593e3fa87ed0f9204f4b2755ab8fea1fb4ad5564f8e7e57e2a0ac8132749312627484d31891362644894ce99ff36241d78d10984330841dd83a919fd30865fd83a7184136de0a187168af736ec6db857b282954eea9d964f171948fe826848b247d0e7e1e9839ea8bf204ca2f5669839a0da4bb64d63acd215f46b1572fa5765cba8a9d05d23ae09748a95759a10e49cc13091ecabcf2044bac827c9a071d3cb314c279a0630141d38c26a8bf13b4360945e9b034be46ec4b9b839a268a531d5e71b020da45cd498f931e298a2bdcbad01f630d22b9c5730af62ee42bc8bd6aedb205413e4d638aea2eaa4c7c98f06d2358abb5c8150df95da60738106a82b344c61a94151b155d9e71c9508aecb070ca7b575f83aa4d7e40b861326be222a612d75f184a0e9c60146f9902a1be2bb1cb8d0b023472bb0c8150df25184a3d4d0387760ea4681575f87760ea4680575d835606e406b575b87760ea45be564da912160cb2653bda57607340e38b5a9b03579c6c04a6394c626a24abd3bd25a6255c25584a725315d66ac0876ca77f16149df575788de41d210ec04904395a2e08a968b28e151e62ee9478a6cb20142c1936491531af43d04897912e22a2baac5c32ded5d4e26c8deeae1b15742c74915922a5c3257bc1cd0386) (ReplayFast.packedGroup 6 0x209c2a498310bea06fc04696169baf375c39a8dd4904f209c7404e6f8dce5bba4c1c54d098606fa4b0c5331d1d232628d8e2a83bf3a040ef859d104f127428d8e6e8e6737cc39a8df083bf168c2ce9831080e605c74085f52ac238a477f851f1d12077c2c386150bc65fb4ae9847f0dce2004a488713801a007c08341df8b3a077c39981df302e1674ab09831080e1c4c2c94737af0e2a72389c429087e605c74085fd0bf217ec77f8ef108d21c4c71e80470842232441384ff01c23b540f794910aba06e4b7984ce8e6760c420398170bfa17dc5558def25f213c4599846908ba5244bae855c83bf168cc18855f302e3a042c99837087e16942d1859d080e1f642fd85f7085238cc9d5939d037215743aa875927e6193400681df03de2b5c4b089a3146a297420d83a10e6e1ccc4c18ec91de229cc10993530482218ac1bd81708fe002420d8e29080e17f42fa85f71556397ca4884a30e123c1ac1ac3691b4560c63559831302e5584c19cf07093a39f26f6cdeb0e6a37b2c18d8170936128cab08e5eb05f15142ce96170c861412c16c281235560ae24f84a31cf138de723852b1c6d60a674a852b1e6d609e29185311d256096355864c8d4b128473e40898bfa17e404486a508e1608e2fe85f90bf617dc6fd84291bd1608640d94d0b03f1b9c26654918eaa5242c0bc6611e65390e21a96311c8e151472158158026041a7a0c58729193cce7a0865d1e6555ce0c182f100fd3d2600480749e8b00d4ab94f418936127432e8e7c9e673c1c78dc4a31cbd3c2e28f8e889d37146c7984e819d0260547854e81b02e3a6c3308e811e363cccab085131e813c6e251848b09423d2478d8f450d56585c00488c4b03b1984462581b86d23acac0cc81d0c35605e74098151e16128cad98f48b02b127474058138e360aa2c08c02500d5569e36e85d109c2569ac07c8130c2160363cc86510d89230e0ea88c2ab6b072c03095b4b0171614b46530d81264c32c03c05b300d60261eb87cea5ef20743738621035a133a89cd2f70459430e89c82e505a6430ac03c68508714e5e9cb81fcb00b1d642ad51bd872246f289cd0a505aa44e2c01c63b0c661a42c00c72705751c96394872510015ffe17d8108affb1c7c38e8800aff71e0c1d057f9877a0fdabfbc103020a02f2bfac1d1074e0fdaa29ce0707563652771c0af28a53b867718ee1037d5fc6291852b02e53aa613e819f1176213c7544f4783a23d1ab4bc74f0ae21dbaaafc4292702515e0dc84cea4fb07440308f47a8ae033a768c1150e9e204413e88bb109e23d449e95fd28da147c3b54ecb822a15c4b4b4ea9839649f274ec8131d393a8e21493aa8dff1f8437f4e9d83a613dc3094e9786d250ea490d62101ad20f63e2818680a302dcb0f95ed00a25fc4373931b0c0a206437a80c30e1619e420c883d27b2519c4904e4f80361202490c1d71d2e24840c38e4f0f8d3a5eb1987c91c9f1dfc98149218f6205ec4008553037d20f6b10836d0f22057c3fb8e9d1c9e519c3e387c90306021c41e8ecb09463b4241ec087005a097404180a3107a20ec49088731d2e194caaf4e979d2e24147a34e4f9c9e3a8c2518ea8afe7075c06b57f1816e587c0eb846101ad5fbe3408800afdb584c345473b8e721cea337c66f26291cee052873b19a15fae0f5828e886f015421b57d38dbe5f4abf3c1d107ed5f4e40686feae7f1c84282572d886a10ec02a931aadf71acc23d56f58d0e1a249be56d9a8b613b45a256bba99e534c4728898a6834d0444556958e161a4ab47c67908c21a3ab42c65d0c761a32b2bc1e104620114b29c64f03e9569e40995a68cfb101433e4d85985e36141d98da89b7b204c4048dbc80d3009c03453518b764d42329c6bb0ca50e7e3c1839e95ef072c57b563d901a5cfaaabc7812d1d53e63ab96d8a92f1e34a7c54158caa555a9fec7872c794c5e3c09496a54f1d74b4251ab8d0a594a883c3d5262d29362fe8a4c9837079c60d433387de0cca4a6c7f50fda19d44a68d630f91411637986e70529392e0e395e690f321e438386929ac71d043484a07a82a5a524a6c7032e5921e6883846702791bc62518489208915ee43c8e4b2cad04f6883857b2fa624fc37880710ff204f4b7a9799067504f63fc857b2fa624fcb7f894d0ffe1ff433a8a072f6615ecbe9893f0de21fe4b9087ed29a21b5c3a08689027a5bec1d1937927964ec46b196bb23561dc43609660a3574e2424d91ab045e45726b1d3bd254e358cbb09660a54f45dc38092a7045e46fa503d6f327fa1ba4503467d8cfa1932be9c6f10af65ef29bcd3792f6b5ed4bf357bdaf7a5eeebdd849b0946410abddd047095248aabd8c26523915e861359122a59f4ab48488491259d1bc638286f0af17002c009807a8af75e842bd577badca2b0c4d356e5adca268c2b88abcadcb160c2b4899ca2a73dd48a956e3a8325f4c843825d22e115ee349978b0af558ee3268987142a15ac506457ba20e119c2bd5127ac7609ac1329126ac77409c12f9002ab574bc4a40d2af0a6644322bdc7f50fda1bc433a93730f920f4c1d196fb2ef65ecca6895ab0b725b8cb7283430ff25bccbc197b10c6a06ac0dc94812f7615ec98390eb25bd15ee98387010af658eabe2cac109f62b327bad7c51ee95fa6357847aafcf5f9c245849d25315f9e835848520f9))))) (q (q (q (ReplayFast.packedGroup 6 0x13c45a29741016e133c3fc86af0ab61204b918009118a32fc1058ebd0a4e3ad229ed8230bfa17e42fb8de90bf637ec373939d099206e404684811c224e0435986ab0e6a1ce43f58e131aca32343e483d70bd504d62fe85f90bf617dc09a85890a7a37ec6f487d1104e151426497410dce0a5a413c1350b1217f42fc85f70a7a37a43e88827263602dc14949619b22258477f4d918a363c2a413c5f90bee162429e81350bf637ec2fe8de918ba608c3739817104d317626484cb0ff22bee0dc855c8a7b04d46e7853d15f6117426484cb0fea30fe0d985b695f7373c09a8afb099204d46e78afb2e8210242c498170bee1b9c2c58501177357e456984f112ed162e2fd85f70b16380a57dc45d0a79162e2fd85f72e8213c459e453d9b9e04d42c4853d0b161b9c20498170bee2bec46487371b7d2bee09a8dcf0b1214f42c586e70bf617dc2a28dcb09d2380a2c5c5fb0bee4c6c26480b70a8a2cf42758dca8a7b14f46e78589026a605c2fb858b2d96101457d931b2f6606cc56d8b1f8f0216da57dcdcf10cb605c737458b8bf617dc7038dcb0f0216dc0d984e926361b9c701453d8b12162c09a9331302e16246e785f72d96101429e931b2f6602dc397ca9d09d625da29ec1351b9e4cc4b65854b080a3c642c49817032e17dc3fa8e630a7a2a7461f8d912bf21cbc5dc829f01f65bc229ed8170b12373c09a853d0b724cc478c96cb080a152c3fa8e6310ca16dc37384f515f606a4b47914290cb1b9c3fa81970bee2b4c6cb8c5d2bf221945ea4afb8fea065c2fb897715f62c7cafc8aef10cb1cbc07d8864a663605c09a85891b9e17dc204858b0a8a140426497410dce57e454e897709ea2b4a29ec8af0a7a15142c5453d8992132c3fa853c915f16bc2d887f5115d373e2c48e810bfa17dc6e787329e33056ca4f4dcf8b1204d46e74e5f9cca397a6e7c5f70bfa4c5c62385f70bfa157c5e080fb2db237c26e6c5f70bf205b465f4dbf8a0257e22c4d7ed0abe3a042fc85fb0b1237fc5e487351c02516c62780fb25f20da46d54b2f8bfa17ec99849479036251a2c4c589026a2cbc2318dbf1dee126478c4dbf890a121c7814b2f8b125fb409a98171d024f642f08e652ac204d4c0b8ef708ba12242648f070dce5c0a2c4d7ed026a162430a8b2f0bc2373474087351b7d37362fe85fb1bca3734bc384eb099a2d026dfce810bfa17ec6e78de709d65e1c2668708965f17e42fd8dc90bf617e42fe8ddf09d213ac6fe981f16751626bf68589026a2cbc52595f6965f5fb42fe85fb165e36fac1ac81d0d1537b62fe85f91bd95fb62c3981708265fb24a3c5e1128e555abf6c1351cca5fb2c18c4891e0d399624e84851cc95fb609a8e5e90cb0a7c43257b389924c6c2a2843103661e142db4e5f9dee122c72f4dc59b8a1cd46e356cbad9613223c2c7850f121932bc3d8170bea1fd43ff9786ab2b1b9c98d4c97a5f20dac1b48c969cfb1af47a14135826a126424f84a11cbe39f4231945c826b605cab081351e06127473c4de38bf617dc6d687e3032e1f64aca4c9b8bf64be41b5836919352cbe2fd85f70bfa378427484eb1bc6544459756ef86d24be2b6cd83525f14cbe29985311e054be63f1819703421f64997416d80ce05b278dc0b7099d209e2fb85f91ba217f46f496ef1c1d16262fd85f91b56157c7408dff0bf217dc2fd8dfb0fc606843ec87351c02516c5e48c4f01f60da4996876e83bf1cd46ff413583be3a042c488271e3611749ec961f0b1a16e42af85fb0bc2178c38481350e6a32f45e8806102db0dac97c4135833a065c0d085fb18aa2f3c65d80fb013605b40308134a7b317f42fd85f71bc21784998cde50e6a379a78dd817104e1674ab08f1b1dfe126c9b18f309e373a0441398172ac2168c0ef85f50a3638a434696130c2a1632413c58903be3a042fe85f90bf6377c6ff87350e7238046af88271bfa13c459d8e9b816e5ecc22e84ce904f077c2c4845d0bf617e42fe8ddf2756587c149458983be17f42fc85fb0b1223244138ddf1b9213a42758dfd2c3e2cea464c5fd0bf617dc6f08dcb09d213ac701961f1679209e2d2859d0b12077cc0b8e810bfa17d42fd86170826209c6df840d1c523bc477f84490a3e38f4744804b27b1209e0ef85890b3a605c2098e810bc211cc41386e70d9623244c1c49b1e35232674d8f06904f17ec26780b70e1213ac6e787351b991c265a18735168116260ef87090b1216942ce81df302e3a042fa86170826209c26186792cbe06fc4648e28904f19e421a470983be17e42fd8dc909d62cec2fd85f90bfa377c2fb8dfb2f9e17be33c841883bf101cc0b8e810bf217d42fb983103be209c998847b0902002400d808d2db24c547148e5f29225fb426789830c2e374427484eb0946383c5a28f0703ae1c243d685eeafdb17d43f687f52f0f1b9cbf656d98bf217dc2c38429273a17ac2f48e11099e383c39c84f12db221e46b256ef89ea2d1405b96eea663077cc189330addf5bbc3458679099d3b26c0b84310d21209e0ef98311d92209c998c09109013b260ef85fd0bf217dc0d581ad0c2e37a47648ed5099e608c2c952f98fc6065c0d087d926613b563fc84c10ab93b260ef85fd0bf217dc30b8de9035a151426786e71c1e17a42f584f103ae5b62413c1df306211ec41385451d9206f43ff84ce9d93) (ReplayFast.packedGroup 6 0x1cd46fa4a9d8fca17f40cb87350d7a369c62583bf2ec1258659c8735166d231e09a808909f2206c74085fd118e3714469cd912c823592463d817082513e609a842109f21cce3f687eb2abd13e6c0b8135034a10843f596df099a60d404444cd8c7a19042188d96884302240d28135302e3a042fe85fb09f210843f6881d103637947068e0909e21af45a081db099a18742ce95451e62144479d4421826a02240d28e810c3617845978089026a4c9c0d681a50c361784c0b8e810842162498d86eb0dce1b2c2c5ce6530623bda210c4130842116426544f98112069409a98171d0217f42fd858b0e6a13e430d93270bc206b46f38709263513e674087350b1602240d28135302e17f42fd881d1036379c27c84cd0e1310842c4458b8112069409a8e810bf61fb430d94d10bc22cbc37384f98e6a1c2423cc4f11c15022604485fb0bee13e423c84291796381404484f908f210a42be8de288f302247408135034a11e42c484f90992132c3fc86e703724e042c5447988f23a04c0b8135034a0224210840309f21164264974109961fe439981b92702022437385fb0bee13c470147338bf617dc4bb8b3d085214046cb44799d02605c09a811ba87a046a210c8c5007a609cc14859d0237046c295851f1e59046e74985111d1d022627c81350236258439984f908b217f42fb9817026a06942fd8de115562ab408d8479087e1e1454e85010c9a2d1c7878e471e2a011c21088c711a602242448ecf0d5a3cea5a3ce810a56605c3998479287a39342458e8a953b16dc0d884590aad23260aa802288f3605c399811b0bfa17dc5568aab0bf6378427c81a5026a3a0446489611ca211e24b0c5fb0bee17f46f093fb2eba2f046f88cb1166615f40308e4691933a04c0b84f90e66116408d85fd0bee17ec6f081350aae5d745e08b331be250f42be8e37018e39ca23cc5030a0216743268479004600f4c1398288e67069409a8e811cbe16262c485270a461444781859d1dfd1626780851b0a5a3cb42ce8f3682373a04c0b8135034a13e423385fd0bee2ab455585fb1bc217d4b2087330b12155c2aa8961036206ac0dd811b292216dc23c8c808b133a0427c85fd0bee04d423385fb1bc2355c6bd8bc10b124cbc6f883570a791cce2fe85f70f021cca2c4c1a509f2119c2ce8e5e89f304d4c0b85fd0bee16246e084f91b251d56280875489f319e427c47558eaa5b8227cc5f70bfa16246e08135302e3a0421c800709f237c42fb85fd1b824c542bc8f2d0a363c0227cc439000e58c409a981709f24c546948e43089e3c022c4c1a5026a605c74085f70b12102446485011af22a74afc8d970a9e10c43268473263606f405b8b2b168e36fe2788dd8968f17d42fb8955168d365eafc84c9099e11cc0dc98050c9935e609a98171af2364e2098d919b223c042208f0e9b23111c2268ef09af33b24464c5fb0bee23222c4c5fb0bee1624464cdcb119219e409a98170876106400393151acb34a4780844f1c8d34a6229844d1c79325ea858558968f376c39a8ddc8b1304d4764839e83bf06cc26185b6834b17dc0ef85f9026a06942fd8dfb0bfa37a41cf98231d910e7e2ab855503721fe426741df8bf217ec1cf858903be38022c4c39f026a605c7408b471bda10a4218868b0c4620740ec8588987b52dc1fa4b49aa2653c41fa4b319c9e19322a8c4eb16910e7e09a81a5302e3a04a2d881b0c36534499385b903560e7c99a8b470ab21d642a884290d2115462fe85f91b4231145df8d791bd603ec1a7853d8afa4be21cfc1ad0352069409a8e810bfa17e40ce81970fb217ec6ef8dab189e2cec5e484eb09e2026c6e48dfd29ee4e743738859263622e4986853d00fe0e7c69497f51b2514f622c90ea834b04d42fc85fb0a7a06942a88e0128b6206c2838c4f29a203a459d8bc9154f03ec04d8e4c8aa317ec2fc81a503bf077c740442b8bf617e46d59441189e0efc21588591172512a215c5f90bf62f240ce819728f1069609a853d0aa23a045a384291bda17e42fe85511d02605c09a853d08562d1c2148aa71b42153c27c84090bea06740cb81a50fb2516c40d937d188a186ca6893270b722cc40d78801177e026cbf480fb29ee399442d885d10b223bc42188b90a6a0324098827c968f17f42fc8b47035606b40ec855b0ff2133c6d08deb177e31145a5c0fb0afa5bba5a3d3270fd61fb440d855b28ae37b2215c63d08564c9c3f58505085e5a92215c5fd0bf217ec0d581ad27f6377c21586ef099d209e1df873981361c5a2c4c5f10c3515462fc8e81026a14f45a585510e7251045a385f91d0204d429e8b4b0aa2162439c9327035e605c41385fd0bf213ac59848278bea1b9c3928826968f17e46ea8c3d176e15f407d8c968b132d1c2c48dd2968f13ac2748b468aa317d4a6881db0fda1fc440d861d01da37b42f885070a16133426786430aa24c0c0df4739903a206c39c8dd6969704d474085f9035a4c9c40e881b1bae37b405b87398e7213d470a87351c2d1ce65a48735169516262788b288a7b16242fc85f70a7a374409a98171d0213a47078739104f10349f884131e0214ac74447398bf217dc6e88e110bf217dc2fa87350af2384c71688190e4916262fc85f70a7a17f44328de88a7b17dc2fc85fd1bd2608c9d58d4b026a17ec6fd8d571afe605c740853d1c1e)) (q (ReplayFast.packedGroup 6 0x3ac432186650da52296044865f01120eb43a185f70bf6046c2fa85f3114a231401c95ed167a13c470186e72ffa1f940de84ce914b17e42fb85fb023637ec04487210e3e398c1d68e071536231c3738e030d7a16340d243ad8bf217dc2fd811b1bf602242fa8781127622943df83ad026a25dc98d84c9037a077cbfe93dd0016268e462937892ef17ec2fb85f91bf6179462880890f7e24ec55e8abf2c9e358407f895328724de21d6c0890cbe0eb24b0c0ff00fe254a1d6c5f90bee17ec08d8dfb011224ec45285a50bca31443df878112c2254ca1c8793073a36544bb8d61075a3b9c24d8eee92ef17e42fb85fb1bf611cc3c08abd157e022439f89770c9925862fc85f70bf6046c6fd8089127622942f2896118a125de2fa8a9b2c25254e74c84a31c9922962fc85f70bf637ec3c08abd157e17d4452847312a631442ed8eed12ee54146ca83a91b5925de2fb85fb29c23a544b0c0fb1795254e3c087cd0cca0544417872129c21934afc8189035a06bcbf784ce927702243e187c1115f60ac352c6a51e852296a348721115d1c4e0ad878d073915e62bc89530ddf23041fb458b9e62147478344f9823613e470245798bb21e7a27cc11b09f202222a8cdff179e36c462a85e1027a383227cc5f90bf637fc5e7947718aa176c07d84f90bc2188474a81a929c2043a27cc5fb18aa2f3c39887d91c1a5b0469742998f02178440081af0c4104f61df8802823717e408d81ad016e04f414c8345264e161c2a88dd4898f1b9c45243458bf217dc7084299827a17e42fb8299068a15f45e943458bee17e408d813d05320d146e88429016e2d1404487310fc617e40cb81a10fb217dc5e984f91afe0d5c26344f98e6238cc079933d0686131eb438061197d0d1609e82990af217e42fb8dcd17a50a6608d81ad01124c9c2c387090532046c0d693270abe161c09e80b7068a131c27c844100fa38fa27cc07d1c79131e22784491de10d1604487310fc617e40cb81a10fb22edc59486ef2d0e01846524299823606b49938621037a02242fa84c70a965ff440087a92add04f608d81bd035a02242fa813d2ffa0a6431085e12add0a6608d813d053213e42a38345099216743ac81bd0bea0224bfe85f70a02162c389476984fa1cbeac087688e27101c044893b1b2d162e56b857d1345140679b84a11ce513e609e811b05320d142648473080e1d640de85f501125ff405b85f7302e1d0c326882f12ee268c4e58713154d10c66df8b2a868b1fcc2a781de853302dc0de81b90bea200414c8405086210a404485f70e5e197c3c242998aba169c264413d8ff2046c0dc84c70aba022439084090ab6131437380b7027a161cb9b413d8dce17dc09a8bb882370a641a284f90236164c2c580890bee10a4265939d099e140400686390c962b4c462874709e204f44bb4501880e02242808ed50e421674afc893b884219ac43245018f0202240d885490b661efc2318465930660ca14cc3450236022428084292756132c9ce84cf1d7624ec232866b0e861c8476a975d053124ee2fb856f306521964b08f0309363d0a1a2c11b011217d42c38709127621942678545068a231c54dce29093638c2401c5dd100651e249dc4f90236161c2f086210352043c2a2893a92c3126424f8f069277219426743458cca1d0cbfe8e2b1c5214741a248c7811217d4452d7fd2add1c26335841289f313e498d84cb0dce10a4b9b808889f313e408d80890bf217dc20385010b0e10a45648589099d1bbe1b48d9a8cfb516cab7458b8dde10c4267450190ca3b2426744f98236022439887e30bf21f642fb872109f255721a2c7210e461c442fc85fb07da01bc7158e231c42038427f951f11d6389445183452b9d13e62af858708522f4c70893ab273a38cc6a58e0f1afe0d5c3b5893b112222949ad8cbe823702242fc85f7023614043fc86e709f21c841cf8559085206ac9938dd109d2383a27cc7f92dbe1bac04496a5085210cc27c866b262a003433e44f9811213e42c4c65f2bf1140604484cf085210c4a3344f98bf217dc0068a9b15923594a6880768843101c3329824823702242fa85f702364c6c267840708e610a42189817082610840d284f90c9a140438587368a033ac430d44f9affa1c8427c44218236605c044849b084113e638e81bb0ab110862678429082610c42fa8e292ffa1d1c6b18742834b3c1c79d850f0a423cc42ce8f42826b0224332866b0b15046e37386ef26e602267409817026a0694044842109f24c9c0d6811b0e124c6c26584291cdd046e044813509f2069430d85e10b725104a6884211d0217f408d8d5712c214046d48df9189a2d2c5e345018bfa06740cb87d90e6a369c6258bc51afa0efc1a78b48823716247409817026a069404484f90c36046c99381af035606a42f094d1084217f42fa840512c213ac6e293fb153a1e142db85010a9e231a54ecab10e6a2ad2463d40b10011626044813509f2069430d85e129a23a042fe85888fcb1164209458992c213c4597411b8b3a046c2c444f9884202240d281351d021fac3f488c709f218740d481ab0b6a156c22c858889f3022427c881b103a3a042fe8b2f0fca1af43608d268fcb17f47408089103613e440e8b2f153a36a46fc8cb70fca065c1b391a2953b17f47408089103613e40d2881d165e178c54e4b2f9bee) (q (ReplayFast.packedGroup 6 0x2aac04487850c9a1c8473189830da613e22bcc5f7023617f42fc8de9034a1794c0b8d4f011110ae2fe85f7023602242fc8de9034a179421544cd8236234a23ac55f086217f42fb811b0bf237a40d285e51be616e4c0b85fb1bc2022439887e30fbe1f646f895f31782260c3ce894f127a1dac1a18357267a35ea218c11b0bfa17e42fb8de9034a1794c0b8089118a00243a186430e3e1c8423f8e628843254c21084a31c6a04b473944219e7604b472441dfb036368a0d2c089034a50e42fe85f7023617e46f49817115e24ec0a88aad1556077c31d8430834b022408d85fd0bf217dc6f4893b02a2605c5568aab0bf637842fa886503be18ec3ac8421031606bc0eb8b3309e237bca0581a51cf61d0a218c18d08431f0436943459dda3b9c2978e8483bf1e1421085b4826b22243cf411bb02e15e408d87eb026a5b7c3998475068a077c3f685f7099a1a9439b864d08e64c6c05b960708611a9608d81df034a0222345c7b50e8504d609a85fb08ea17dc55e8abf068a077c08d87ed0112069470184f109d22cf46e580b726e1069640c8742826b11d42fd85f702360224332866b068a15e443287b51c0e04d435281a48af3022408d8475068a077c3f687eb0af220643a1866b0cca04d434588648d4b1b0c69545798112046c23a834503be1fb43f585790f6a1d0c09a868b8b3a16262c9858d085216222bcc34502360224525857910ca19943d995448af3046c0ef80890cd660ac3a187b30d4915461b48578868b046c2a883448b174cf40799334868b17dc2fc83450b1636d41b38cbe8b1711d41a285f90bee36d42bcc0890e621f8c0cb87d90ed1154640d81df085602221a2c34508eb077c08d8089103610aec0b874283bf077c21584748a031e7ca5a974288eb17ec2fc8dff1b562f2454d857d01121cc43f181970fb255f2215c11b0856207404487210c6a18f43f687eb0b1210a4345442b8bee077c2fc811b0fd61fb404487210bf637ec2c484291ba213a43878e0e83bf0224390811b0fd21fac2fd85f708ea16ccb0681b103be10ac2ac850118a2176c79785130a1e3a54a1c8f028857046c3f487ed01121c8423a85b30366133c321847910ca1ecc386842a83bf046c3f487ed01121c840ef84750b6606a40d984cf0c6a207440d861d2a8a11e443244c78c7a18d4345447988ae1c2223ac11b01121ed43ef81970fb217ec2fb847508f217cc7038731098d11e608d861508f1131e1a58dad27fa514c2bc41df8992077c98d447988ea046c04487b50b721c8431a86430fda06743ec85fb103a178c36584c70992133c05b84790aa236bc6298827167d154604486bd09f111e623c8b42898f046c04487b5103a11d439087ed0fd2077c98d86430c6a1b2c2f180890e421cc43ef85f9033a065c3ec85fb0aa213e432186350d96022439087310b16131c2be849b1e01131e2fd8bd1098e2d622c5c6350fc913e60d28f3b1e6250e42898e9888eb046c04487210c96192431a863d0fda1fa43f585890852077c98d847509f2156436a983501121c243da85f30e420d2c2b981051e5a3c0428e8e9289f3185427c458995f6133a27cc4290b2510ae33286ca875b10a41cf411b811217e42fd811b09f20eb4215945b0b12313c2f0946318622be45ac84f106d2314c373865f1145162608d84f9075a10ac2c580890e62250c3fa89610c4206a44bb8b1d0b661c849ee801f0b1125de3f185f9032e06843ec85fb15365c145e4496192860eb4215945b023602242fc85fb0bc21efc3e18abb1572593c4b08d5e928710ac1d684f9023617e42fd8943154e17844bb4aa782360eb430d8621035a133c54ec45d0b1d2a6e2fc85fb12ef36ac1b48bc89287605c451c42b075a046c04485f90bea17ec4518dab150e2a142f08947053211cc310871d0c9a06b434084ce91471f8c27c87d901121cc408d83ad0856162c3b589431182065c13e458b8bf217ec2af857d0c3617845e4442b8bf610ac08d83ad0bf23804a3b8c5709f2022439887e3032e06843ec8bd10afa03ec75983691b6510ae04484f9302e1d0c38e87210e3e1c44af9834b05860eb408d87310fc61f7c2fc87d90bf610aca3b858b0bb225dc373970318a61af4278879d1e623b6c57c894f01c2534449e84ff0abe2d643b588eb06ae228cc094977a8ee1f8c2fa87d90bf620049aa83ed035e308c6188c1d264e5b441a8855f129e24f4b76458b8112605c3a1871d0e421c7c38895f306960b0c2fc85f50bf6162c400806f1c56388c07084ff11d6228c15482ab063a0ecc71282ff1c4d162e1d684f9023617ec373858b29a225dc2be80fb193525de5e684f115d9162e08d858b0b1d22961a889388b1710ac37398172e06022427c87430e420d2c08d87310fbe06740cb87d90bf6162cb8a880307460ecca4b8d868b1702243988463098d10ae04498170e86190c1d6811b0bf217ec2c58709118a10ac004803908ae1204be784c916761b9c2788dfc8b17046c04498170e861c7438f85f50b161b9c4008e29093a387a2c5c5f90bf602246fe8ebb0d7a60ca263c7df033a065c3ec85fb17522f341df86bd0b1651ca1d6c11b011217e42fd85f71bf60eb445284c718a224ec3a1866b0cca219249dc71f0e425832263c5fb0bee381c2fa85dd1c5e131c2fd85f71c0e380c75d8e7c914b0eb404488a5118f) (ReplayFast.packedGroup 6 0x543ca2d86d10bea118436547dfa45e492428e90d28fb34e24251849b20cd1e561b396708ed32f641b28dba8eab24fcbde46cb8bea076499387ed2a1e1b5436547378e6e5e44961849721051cde96e909309164b42388c63b0c661a32365c4671e361b2c058829526f24c3423d828f0c665012365c4671e3619be23e93788c5718fc31b868c8c4f190431c868c8c4b191431b86ca8c3b0a3c14a45f5aa1e1a4a2a8c1ed2fd50f266ab91ab254d0a861578338843319843f24211902204549969696841f53ac0c241f5a24e479c8af825d20d503761e680a307921e540e893a8810f154475083ed0bea18740438e5d2a6600b41088e8703ea3b4c75582e501ba33820fac06f07da0b440fa820f19c108462a88ea11cba00b4a99861d010e17d403783eb07da356c76981f5041e338416982c51e12547c76e420f83c60a8c150820b042227ccb2941f587da0fbc66982a119a9021e72e82c30aa23a841f780872686550c782408783ea3b4c10780db1d0e08641f6808703ea3b4c2fa85511d4201bc1bd8ee505fa3b7417cc22f18c9083e43585511d4200b4a9983ed010e27dc1f78cd500de078c410820d18c9021e0fa8ed30bea1544750806f07de0a8c18e8edd05f23b9417e82ff1d0e021c78480312a662414435820f13da150610589d8841f01bc0f183ef104208441078c6085f317d41bd82199d8e52fc2a08f0483eb0b0c2fa85511d4201bc0f183eb07da0fbcaa3931d1dfa00b420082191d0e0bac1788eb905f23b7477287110c863c2411782530cb207d4763886b10e224d431286272ac63362313c3ab06a21cf2312c2c307da33d41d5873d2a2a2dea10cc3ed05860374632855104323a8206ec5511d4208641f683eb2a8e3bf420085511d4201bc98e802d2a6603740f183ef03ea21ac410821118c117d62fa806f07d60fbc66b861d8c3a39722fac55107d60fb4679861d263a021c2fa8ed28c3b1544750826b2aa252fc78245f587da0fac67985f51dca1544750806f0c3a0bf476e822f190518761f683eb19e617d477285511d42353416282d31dba3c2472e862b04d63c122fac5511d4209a412d8f05297e3b1a2cbc06f07d60fb45ef4579859a05946084551837a06bc1f78921052515061f593cb1dea125c72e453d8816257424e8499212d13e60e681d115dd1336ace80d6807f00fc337447589da3482232c0111e9110c627b8cb0868b118ca0742998d5a091e32e956c8437197438586cc834b1efc3e0905a8343020c0d0415582aa03d20d0c1a10c4e189410d8246834307e40ce886b0c522204123419daad207e20cbc1d90c4505b60a881d90bc6062209ec5c50b2d04de3ea87d309f615042cc88fb11e504d6ac98136823707249e240898bfa133409e81a50112046c0ec945b02a20d2ca7e830b030d046e09e81a5026a046c04485f502da206c3c089470c42101c0d485b30e42065c0ce88650cca1f04a1493b30d56161c2a3801b0c9a0a641a286e51882176c74a81651cf10676390866b118a1c24005858727b9065e03f95d306164ecc3e6416d827a069409a811b01121cc43ef85fd033a065c3ec85fb08ca1c2443286651d761d0c40e871f0e425aaa09ec089034a17ec3ec8197033a17f43ef8731023604d42f185e108ca157c09e8c3b16ae312c0b68be4827b069409a85e30bc211d404485fb0fb2065c0ce85fd0fbe1f8c398811b08ca1c242af8f332be604f45e38bc5174e24e44528343267a2e6209ec089034a17842fd87d90342065c0ce85fd0fbe1f8c398811b026a178c23287091e661d0c1a58431027a200c1d194971b0910c66fc8da906d210c223ac0890bf61f640cb819d0bfa1f7c08d853c88cb161c27c4135834a02242328551026a1086352866b0c3a06a4aad8474826b06942a886d5023617f42fd81350af2310a09ac08908ca19ac0d28551118a002408d8135264e077c3f587e90c861c8423f8c96826b1194044866b034a15444628039001a002438485b928721b54352840302361cc43ef85fd033a065c3ec81a90356076c9fd813508421e149d985b70d171c84758413596ae2bac5d38bc7077e026c09a446588ca15462fe84cd823617e46d08bbf0aa237aa232c0890cbe069436a84cd023602242fe85fb08ca18f40ef81ab0d16310c9fd8c3a8d170694352811b01121cc43ef85fd033a065c3ec857927f6371c6cc813d176515e60d286a50236022439887df0bfa06740cb87d90bf615e2232c1a50daa1a9408d80890fbe17f40ce81970fb217ec34584650a7b367c29e8c428dab178ca46453d9bce1cc429e446581121c7439081a50d4a046c2ac875503565af475d84648d17069434586a59036178430d468b8e8602222bccd9f1bce14f609e8bbc89f3367c6f38bbd027a310a23ac5b30fd2186a215c5e1021d077e993868b0c39069608d80890bfa17dcc0b81a503be11d422e8bc10bfa17dc62385fd0bee37c42fd8de10e621f8c0cb81a10fb203ec218857d068610ac7498d7b0f264cf20acc159119111d60ef981728a110c607d857d1d65077e2fb811b0bfa069462380890e621f8c0cb81a10fb210c42af8df1178203ec0ef4431823617f42fb81a50bf637846ab8d7b178210ac2fe85f71782311c07d853d1be110ae1a98cb0834b069431e842a834b15e423a84310bfa17dc08d85f91bd206942f29817155a)))) (q (q (ReplayFast.packedGroup 6 0x1940318b6085f331ac589806117010b7e3ae96b685971f8c8b042c78b3a03ca155c4291e350a9e92b89f7209d085625484a3042a47ea151c6b30b461202128c0930d6e0952121c7250a1509062d196fa842b085425182072189085610a800b3039085612084970956090c12884a3042a19ac908851f24110946aa69205040a4852121c2410946125c25585130486483410292028487128c90442418946125c25586430c6a231400482410a2648349019617241109062518215aac2482a109c721040b167428541f785a60b8417290c0837b06f416882df23f106f687282cb219106be161873a82c7158c3b7416182860ecc0b840df8dce10cc26740dd9ce2037479c84a31e3d037606f80dd010e058c0b08eeb01be3ab40b08eeb01be06bc59e8f34835f3cfc0de8659297e3b3406f806f03c60fac3f881af07da16e430f8205048633ac67189f319c216f41208213041633a40fb8d6b10d6532c76c420581be52fc76683ef042a334a0dec0df07d60fb457d4161835e06d41d181611d2206140de81651ce106f606f81bd181e01bc1f78c0b04162f720dec1bd02c23a4416f82cd1d4e55ac76c41bd82c23a4479f82e3037a1fdc1d187f10f9205847488f3f05c6037c06e808707d606bc0da8e71030a0594608851f1e56552476c955306f63b320dec1611d220e8c06f83eb035e06d4a948e7082c3037c06e808702c2058e1028ea682c30374043943901ba021c79f865907d6037c1f68d5b1db21c5416583a30fee1fc41f795b31e721f2473887991aaa00b445e8b39149e35446a482a310d621d40b08ecc81bf058c79f80df1db2552479580dd010e147c7488eb90c6a50f20b1c0df1db2037404383eb07da19ac39182c1001650b420d816281bf037c75380dd2556021a06fc3eb07de037c76694bf058e058e79c8f1309123c7a06fc0df1dd6058c03783eb07da0fbc1bd957682c709a412d883b1e71037e03781bb037a06bc0da80df1d4e058c17e8ee1063a08bc1288f39166e09ac738425181be3a9c03781af036a06ec0de816305fa3b84117831d166e090ea5f8ecd042b0974738416381ba021c73882151e72199c0b183ff1e261aac36987c51e3e128479a41639ce2037c75382151e7252fc766825d0106037404386671d22036c01882c300de078cb2b8e450072058c17f8f3f120a21ac41080491e1a116c98a42159ce2037c7538e9100620b0c03783eb07de4d0c135865510d6090c76682c704a60944789869701020ffc0b1821505fe3cfa121c0df1d4e0b0c738934310d6226c32a826b1d22036c018806f010624b434f816305fe3cfc10a85412bc1058e753806f037606f40d781b507da3b8418e82f881bf06ec0de81af036a0fb417d824281bb037406f8e9102c60a9c18485331e7d0a9e59d8ed901be3a447388b2f1e7252fc76683eb035e06d41f78eeb030a05941bd85971819090e49f8ee082c7037c06e840b02c63b64ab5954921d63cfa0b1cb2f1e72037c1218eeb297e3b341bd816284870fac0d781b507b220f41ed416381be3a4473883eb035e06d477581850af1037e5978f3901ba53347388b2f1e720374a5f8ecd2b323bac13095671db20dec03781bb07d606f40d781b507da0c04770831d19e503767388b2f1e72037c06e84910f821994ac18f1281bf03747538b3b1db200cc32d8b2f1e723bac73880df10760b2c13381fd10d6226c440808306f609243cb93b70c5a3cac78982ab0e42167406c850a81bf129c79a40dd9d4e2cec76c80330cb62cbc79c8e2d00de0f8479f82d30e2a39c459f8eeb04ce22f443588711102226c49a88b301ba1e4439e883b0e2a0dec15393c704860aac1e683cb063e0c8435086a304f2037c0b18e6081bb2cbc79c80dd107752fc76640dd806622f4439852d1e6a21c4459883b10d6226c440826716763b6438a82d31c5a01bc1f0808306f60a9c9e38243276e0aac18f83210d421a8c13c8f1301be037457c8e56967f3cfc5978f3907d614b479a87c50a663b0c7484b3d8f8a549a59dd5491e562cec28d8f3e9677552479583eb2b8214747484b39aa5e0b2c440886b26852cde1f68c64965f12a473842159136078c38a80db10d2208410a95e09653190c2854afb85ca0b4c7488d5b1db12be628d852d1e56167479a4aeb8c06535a56bc7270581166e237877b028e52942cd88ff032a238c25e4ad3850e4dea45ec6592b0d034605b975d2861032e065819501a11bfe40688bb117a24f449586ff0edd2b261f3811310a92af655c8bd509ae2f0255cc4d517852ad60d8839c954f202c0a285cb0e2d2a6e2de846f0b350ac63ab833f06820ac41bb459b8c2253d42cd4a4b84661dba454c807115109d605086c304e927de13291ce93db09440459724854f1c541bd82a68ffb1fd43fe87ed2c264dca4ecc5810c25260e36f88131d3a13dc9d249778b3e14124b0d24d2f3d254e10596549147228c84d906d093642224a7c0f31c65250e31e97a4927713eca364939827207349ae4921880618949bc48f38942127c83548d381c2604a464c8c9289a459a464c48b093a455a457c4690be9228e451849d114b12a497148a3a56e128c9524889839a3b42432c6470c721b4a413d00f04b640ca29ec49b0a79200e1368ffe8fcb0dd43aa4355aa760d523f1c1f1218647fc16890f28d97127425491708beb) (ReplayFast.packedGroup 6 0x102458f44ad895a12f4546453f8abe442225ec96f097a074c0568a27080e1024501809d298614fc41f823d11ba299ca6a8b36895b058454b8807095a2a0a25ec4f709c62a3c0d1c8071505058625e8611151a1e845478161137e068c58e8a89080e201ca728a82834718443c881a30b2a17a20d1ca89015a289c0b089bf080e102473187f5080a132454186e11e32299c0568611151a174c4048a2714060ec40d147a18c222a343c880ad144e101420384090dea238c2dc88470f425d0454186252e1e2a245018f19124a299a471c6f50c222a340b089bf0f222c7454485bf108e1e8431292e08f43101420384e10f41211e0568a270dbe25bc0e984f728a918463c888d902c226fc4738a8903b21e443248637080e10244038a8308de2684b5e8a8715261d0c27d8735259912be20284091c662954089899682c32a4c0b08791124218944038a8311c610242038f1914ce02b451386e10bfa177c257894882c31e444908625080a101c57c8a8d039220242ef80ad144e101c2048a832e3e1844483890911ba216449194d529a62a2478c8a6702c2125c42348e39512177c0af8791015a289c237937711fe238ca6a84d909ae25bc54785f12a21201e202840715f11e86ba08a82815b201c3d08a97138e26dc0568a8f165e2a0c31b8645080a101c50183dd0d9a1afc933926d096e49ca4e3c9b7100e1e8454b80ad151e2cbc54189bf080e102478c9475151126de3d08807152e26fc1e38a02815b0a4405648078f4226fc5978a83015a008400784070812201c40d8927151211bc4d094d10b0e265c0838a8701f643ea4d0c403080e29fcb9894bc924f17841674807951a1e844df8b2f150602b414895a7151d1e8605682911406268454b8a8f165e2a0c31b86450d9a101c20487a11e322a2435f84072e1d1e865018a97151e201c36e8a670762135cafa93a1124e2a244918b1d0b721e824d0c0ad080e4c5c5448a03165e2a0c1488a8f03ee1b04b8741f78c6e191436741bd83ee06f24b9c32f045525ae4d08f191325251e52f8e33157d2486201840726f1236620389208f431afc3d048d592d638cc4b9482d905a2b644098ade905b20344078ad48f3b101c55b8ad129ca2b7225dc9b71c66271a167c40708125612067c4ef09b22ab2056cb2f150625bc203840909b202b45338f19151211bc46a840720e902b60568a8d12de2cbc54184d9019e251c54b40cf859e02b4546896f165e2a0c26c80cf11fa26fc04d85df21090b3e0568a8d12de2cbc54184ad152e2cfc16744ad92de13644a342cf8b722cbc54184d901520b3c4df809b289e2912167c5b9165e2a0c26c88e7151211bca5288ff11b220b450140ad92de2cbc54184d90c9218dc2018405080e10240e98b430b720b3c5448f1914ce02b42568a9710121de430889091246278c25d8a930e861cd43ce848f251d291604d816093c72d0c2dc896f165e2a0c26c81d3095a2a5c4048611120e102420382cf15123c6453385fd2a3612bc54944bd8d86280a257c40508121d443a78a551c662a1a256c409080e0b3c5448f1914ce20bc4df8a93101e15d408d8a02815b2d0c2dc896f03a62cbc54184d90152101c20480ad095e12b44f187d7097a2374483860d0a1e41da4f1c96f165e2a0c26c8b430b72074c2578b3d0c2112be46a896e859f2d0c2dc896f03a62cbc54184d9015211bc16786bb015a12bc46ac09d140502b646a88d911ba243405684bc859f2cbc541846f12de00743228403080e280c4f19425013a0b3c83e81f304d2097c3618a4520a640acaa78a9696872cbc541896f09b2101ca728a89163a5ad44df4b3d921a210ca6249c18aae2a1a4a3c96f080e516c4a389bf1512026cbab48e78bc62c72067cb2f15062a3c36e896f09ca02a40678a97100e270459f939e908f0ecc3d040cf951e25bc0678a8913822cf2067c96f13822a3c5978a8309ca02a4237949511ce211c0678b3f8396265a59ec40708124c5c3c089bf0b5e16e42f08a8d01364ee259dc6bd0df92cbe3798b2e966f3c645444b2f880a101c06084d0831306c40d58188938325bc4cb806113c5146628f90ee80ef008400b8403001e544447e8965165e270403b897f020e018c59b85191f7e14747b745198a3214547b34b37880610247b58fd90a5e3eea597d51112ca20744bf861b039626fc2af858713a2565c4e34b1d82a22c7257dc5d90b862b4257cc6e7099114fea6294a7299d043ead7936101de043a171c115109e23d4afe85190a7d05d60ba8318859f401c8b442cd859a0b840de42cd859a42bc167909e859b0b34171913e949f20042d3824293ef1ee43d6880093e70ab41bb46818d021d7420c411b828617541d780a1023521ce23b93788d530eac3d042cba1860b2a353c6a70d52200222dc45b2fca1284833483d86c631ea41dc75d2e391fde88790ab05a6431a3f8ccb309c6331a3f1c7210a15022e045808d0d7110ce05d84328e7759745c546a3982e1a8c86d852721c91a8e294852b24c51a861f780b9012206fa316d0f30a4643ba2e0c5c1221a149c88945c18a5214cc97845a3830604322cbc4a3203115e626c8da28a8313646584477816e02c423f445b89325f8a000c37b00020922219c47726350f8605b9594879707242e0861086434d1c34642f983a65afa032c2f900ca2bfc0338ae680cb)) (q (ReplayFast.packedGroup 6 0x182c487859b140624622cdc74f0ea226fc3a288d48abb187c5658a33130625d20cac82d0c3e100c0ca80ad0aba1b7426b83cb159625d42e681d31ace2404a2a4195905a187c0ca83cb15962b344ba85cd09aa182c0ea8d67121a51544218a8c8abb2b545668a39034713540d1429b853605342ae859b0dba1b8451c459b905a187c1e58acb159a173426a9691121a24aca748a108abb02b414d814d105a187c0ca83cb15962b340ea945f14210f2e1e585bd09aa166a1e5c3e50236251cbaa41958fba1b7456a8acd03aa13540a38a9a829b20b41f2811b0c3e2ab45578aa90bee4d4427685bb0ef6271c3058751121e246436f8a2d185a02b208dc11b11b229e208dc6a9029a101c2048f19023617a4312411b8812101c78c8acf0c3e053456c86a915be13b42e69691120e23742ae811b07962acc2379495032a517c50d43cb965e0f2a46cc61f029a2b643548adf09da1734b48890711f2046c4be840711b22b8498b8acf294a26a246cc61f029a2b643548adf09da1734b48890d125615744168b3a8d53046c4be814d15b2173430f8405080e1024b0f8ab309aa23645678f19105e29e457088092d9e242449189d10d5205824e8c11b08122364567882f15c2192431b86450c7e1b0cb6d48d9829a2b64202897d2c3e2acc26a85cd0c3e0584a10890711ba535452b411b92fa053456c8405080e046c2f58acf11b2587ca728ab291b3274408d8acf028a28f40a68ad90b9a2b7c41684ed11b24cca08dc9d1029a2b6430f86490c6e191431f840708123c6453c8a83105a046a541ca79147a053456c89d1039225f42e6861f080a587c55984d527ea4dfa51ec9d10c9218dc322863f01425b6a08dc11b2db525f64be8a83029a2b6427785cd0c3e074c306890d10860274a618a3d165e531455945af880e10242db8e6d0b5d2a3624b94c49507192431b86450c7e5b6a4d4c29b156526862018409253a14cc96c48d981f626a20a6c8d9100e2acc20384091342543c541840d1542161c562814d11ce2b3c23784fb2582127483b414d91b22684a878a83081a2a842c38ac51352201c5598021001e101c20489d1020e03ec0a689272f962b3a0a6c8d91506103455089a913a2070c4d09511080e102457085f11e3229e41d9814302992a0e5418acf124e28820a6c8d9100e2acc1488a3d015e0fa4a8785fd0b0e26a4562814d28f12a0e46c89a12a1e201c5598403080e1024237929125265ccc27d8a82934323644038ab312fa13642038409151a2684960849121012a3646c8807156625f426c8403080e4a442378acf11ce2744543c09b20c5268646c8649004218dc007840d0a36147455089a10b0e2b1427d8acf124e583c3a18a67820e441246cc6490806101c2048adf14ce2364570945b13a22a1c4be84f101364de484090631d622a2628d9088950f23645708927159e206c56f8403080a101c204974129a22acc26b846f25224b0420684fb15422a0e2c38ac494ff146c96b48d98f222362533cadf0c4a206c493945b28c62b3c4e8897d0b86026c27890848c4b192431b87430c49297e20384092a31189656f840308122b8431285d90d7a4ba4959851b25e5295e1488a3c94ab578cba84a45822a57f2518c35f06d6029220fc6e1083d251e20284090e9e1d444a3496b880e10244b54a218c6e191420184070da64de24e3c4050812295c7198aa491ab101420488d4937f10142048a211c6628c24dbc40508121d3c3a884ba92df5d3c484461f938e157c2028409136e155c0d5896f2dbe1fac30f89a50afa2b624dbc6490c6e191431f89b7137d289e1df8aa6938f15dc4e34a038dae13224e0c6dd0dbe2ab45978a3692df26dc4b749a188061014a8789a0936f158c4db49978fd64c9a4b7c9c1132e157c20284090aae06c420396df0fe616dc4b749978abe265c4e049e3852225e24b7c5e912de26944e3c5751351270632486370c8a18fc4dfc99d0afa2b124dbc565135126869f7846a932f5b7c3f58405081259e42ab496f880a157c20485570372101cb6f87f909a206c43f985b70fd60084007857d0aee2b3c5598ad929ba534408389d112fa03ec04d846f1fd925260e3814502dd249604c8716836f06dc400491184d645422d1c30b0b4523fe133904891c71c2c38048df8cb65a0a423c14f07310b5e16b8c908f4351243d09295092e419a246d2cf091a4a5424a90668f43123c3d041a1805a0682246c48d094e41e23d0c4a920f11846156833b06721fcc55a45a38042003c2d14561839a579a2aec6df0dba2acc5978a3c843b19cc10e44afa21e147497344ad8fe61f22092c6490c6e191431f840508120444092855d13390f2e00e864504aa223a0d1c5bd29bd05860d1816105371014203974082c30a6c54685f702c22a5c0568a2707d21024541971f015e0f2c544882f059e12f44df85b9027e0724256860d120e20ac2578a87022a265a256c161152e12f40d8829b151a1014204855f0ac227021e5c29b2e3e2a0c5468161152e02b451385bd08de5354a6f88df11ba299c47d8907079626fc447823b2d750f2e48887d307950a6e0d18161152e00840078405080e102440d892715120a6c53f94d10b0e5d04a2d8997020e2a1c54197cd137d0a6e0b08a97124e2a240d18405080e10fcba08a8308de26820d1c0ad053612b40d144bd880e) (q (ReplayFast.packedGroup 6 0x41fc20384090a3641da086c403080e1024949929b0e6a2adc56884d309f6053455140ad803a18ac00b86490c6e1d0c403811b0c8a100c2428489015a1cd436992b680ef100c20393bb02c201da067c01d032a192431b87430c56005c40381250236100c203840907ca3c642f4879d00ee1cd424292b4803b18ac00b8807024a101c204810d06a20f9478c85eb111e033c00e8645052209521f2ca7509aa29aa1e5c49d07c90d4608680170c92100c203840906a20f2c24e97b520ee3ac41f2c51b20fd0f2e00b8403080e5ed4203840306a21024949945b021a1924010800f1d624a6c28f810721cd0d4600b945b021a19240108403001e101c204848509165ed48328eb120da147c0838fea821b043400b8403080e0b3e9dd907b02c31214834410d8b7217342e18161059e2b2a03bc403080e102494b92cb0a364b5200bc017024a192431b8403080e102494892c100ee103c208851d0a2a4b2487c92c50e8e1d0c3c9830d0b461efc901916724d24b1c134879680ef100c20384092522146c9604017824a046c32480210c6e100c00784070812005c03b8f19124e239c3a18a7d0e6a4a9496c851d14cd01de31588070236192431b80770e8602b439a8403097612e2056cad108de2ada03bc1250c56005c40380ad0c9201dc2f3892106a23ac423789c9021a28421a8c62b100e179c4e2864912423ac4505810d814212e2056ca7108de29aa03bc62b02c20084201800f080e23f424792d300ee0f4c3e0810d0b36146c28c407782c218aca88848f0c3e100c203848d0f06207440387cb00ee02b423784fb12e22a9404d85872d462a62056c01d0c8a25d450883510136095482d83bb0159058631585b90bb601da00bc0170b720f941678194802f049408d861f080e10240b08f1914ea203c305890910b20f2c41784bd137604fc0e48017092253dc4c940178812101c78c8125105e26ec0e484bd027e1e0408d880f0c3e182c48488d710b210242038f191376005c201800f13f6528c05090270966098c0b843cb82360494204840702c23c6453a880f0c3e192431b84030e8616bc53e87730e6a0f2c952459ba56a124484c41f7813a53120b0c62b024a201c0b0899b08de25aa0b0c11b0c56201c2e4880f0c3e182c485893d0b360584237966b138d058608d84050812296c7198abb03ee05822e4cacb08de2ab22cdc11b0c3e203c305890b127a5a322aec40708124b3424292d88977124495244b9880610240d241958bb617640ca89d486a3223c16789c90bb618dca0881610236192420184070e8e5844be38a5b06a248a4825448f8806101c20492cb2552124484543f58fe61f2a1f2c5cd0b862b2a1e5c5d3090a123c4b796ce824b049451041f783aa203c1b494ec832b16e458e8afa829b161c56341258236049449384bd027e0b3c2dc814d0c3e192431b86450c7e058440883a90e2e4fdc0508a14829b049416785b9097a06cc204882f124e0f9408d89cd032a05344d64195880a101c26a84cb13890536407861f0c16242c489893d101e26dc09f861f12fe073c0a6836b033e1dacb2587310a3e26820a6c5f7080a10249808ac90975033e067897909aa25c20a3c1cd2ed904960ca814d10361014203945b024a1884a3181ad0996051c4e289650b8611bc26c92c4828f05841d485c90236187c32486370c8a18fc1fa813d133a297c4cd413d90220da4b3b412583ee16e40a6945b032a1dec2fc83e5023610142038409024a2cbc0568811027a273c55783f508de529456097c5116a1d3c95c92c10972246209ec11b024a02b44088b2f0b720534a2d81950c92100c203829126f21f14758813d138a25944d884d90152538a09ec11b015a20440e383a9027a22fc1fb412583ee16e40a6945b032a049451c89b5100e28b4a52890310c20584a6389ee824b07dc2dc814d28b606541f2811b024a273c4db8807138a1b841e596f6824b07dc2dc814d032a051c2fc881b07ca046c0b08811038e0ea42ae880707ea166c55294a50dc202bc48196f710aa2184460874d02de0494ba1459b90222564377890287eb05841d481c7023620440a38405081238cc4c783f5117e217c45a816f294a03ec4cd455d82c20ea4408814707ca1014203855d29a25d0455786e129be5bdc269874f153e161c560455d82c21ce44bd43cb902205820fbc6f50c5506968318a89210104f61d4877b0806102442f88b5283a04f407b851f24ed0656201840726f207dc0a6811b1422201c5548403080a101ca2d89c902860ebc2ed80a126f2069483981950f8a0584a888811124a25d20cac4030812414428d9056829b046c0a6819515962844407861f0b9a0f2c4ba84ef03a615743098a33122602b446097f487971014b0f8aa902c213541d394b0832b05341e5819502c1157627781d305f2027498541958b76187ca10890711f25294403811b0c3e4d440ca43cb829a058408d88110b86192431b86450c7e201c55694a50796240c37088c1146e2854bfa89e285534c44154429b89f65aca0cac9c706a257120a6c29b023610142038409032a05342ae8ad5159a4d4462e8ac08abb06540a68b2f105a0f9408d855d0bf21dec2cd8947146e27044bc87e71236170c05384f1108624ac47d86fd293a125c06681cb1349166e3bd85f9165e20b41f2811b0c3e101420385bd09da) (ReplayFast.packedGroup 6 0xb7c215882b048a17ec7628a6d047a2832415c82b04e6211e5068115130909ce0e282e3014e07a40f680991eea09ca415c27b03de07b4a088a6d022a2642215c27b03de07b4a08864b003e10aa122c2e3014e0fa441581a7116e2264bf387d71022091453b823d143110ae09f8143085629ba416c81b2991201e0f781ed04f6504453282e313fe1bbe11e86ee8fcf1f9c1d483af13fd1f9e0f781ed04f650442e48a648f3f022476b471791164e1413f42798e2e09e425ec1ef03da09eca0885c913fd09e638b8a13135e07240f781ed04f650444fc8143097a09e40f5800d2342405c251849d234a50b48ce427993fe275c4458279117d1c5e25e87c503de07b413d941105c608f44dc83bb14c912f625e81ef03da09eca0882e304ee07ac4ff8a1313ae0a4c14a85c9102e46043ce8717041622dc7c789f511220b7ca67879f2c3e282225ec1ef03da09eca0884bd0f9729942e487c4897b12f41d787c585c609dc14a877b83da07a43859152897b12f44e582e30ef607bc0f6827b28220b8c31c8641137a172444588b7112226aca67871713863e3cb0f84610d2112f625e86ef13791e8e0f481ed2f6e44ca377c1ed075e028481244bd83de07b413d94110b9240948e980a1139613bc4b1427b8dde1e8c13d81ef03da0ef41e384bd108e26f23d1c27b03de07b454a86ef074e0eec53d884713a51bbe377827a854b0a941f8474581123ba213dc74504f611b417182770f2e0a5450783e108de28223cbc2e304ee0a4a3a2c9ff05c609dc14a827b08da1d141718277143a27e4149886510160eac1f08a090f2e121c245848909aa36dc93f8a130bc626ba3cbd273092e415213dc27b0f2e1d144ff8a1d135e27e41d581ef03d60b8c4eb87a3041627d416f8a0d04ee0a54007864b003e18e43238641103a51dc2858b31141e13ec93547a3801e0b8c13b864b0c72191c0f58641233e0a54b078b3084f71e5c3a282e304ee192c0f786390c8e07ac32089ff143a275c4d789f91426202c1d5888b117622dc42788910c4e0a4c13d8ee31412587c3d182df085227d43d2ca052512261a3d1d5ed0f3f0054320956484f7224417181ef002a07ac32081ed041627d416f827b0e2e533c7c78a092aca587a13dc1ef03d60b8c10589f505be283450985f70c9618e4323864104f6546c3a796da8f3b0fdc4458b9a8f2f1d140af961d143a1e740f781e913fe27e4509880b28961de40a185d7117e22dc45c885f1156248caf587972a011e7650e874502be5874171827703de07a44ff89f91016512c3bc88bf116e22e442f88ab1246540431382932a2216e4a0e87978f3e03dc16a8731062e27c213cc2e307d207bc0f5820b04f227d416f8a0d130a17ec6ae477b84ee0a523b5c23120011d1650e81ef03da0e640a789af0e8a0efc4ff474585c61d143b5820b13ad1d163a289f48ed707ac0f4911903de46240f691810732053c1cd877302c20de44ff89d7141e26bc1a685cb038e2a9c1f294b9005a0b4c32c93971ca91d160f781eb03da0e6c1cc87f32d391ce60f481ed1f1e3de412f870b1f611c5e0f481eb03da460411891248df3192c31c86470c82261a377c1e90c8e07b410d91528ddb08cc88f46d385be1632354c1ef03d60b7c32586390c8e1904bbd464981860a72322c1e903da0984133912c8c7f5fec1ec463786da4de2315ca8b132a15ac54246258df25184ad1461f83de07b4b0d460b839a0d9408d45c98b9226bc1d489f88b930e9c1dd89b88b6307a40f680208b470b7c2c744bd93fe2a541d88a6488574f7421542e385c6123e24785a3097916be31c86410d21168e323801b0b3711fc31c800d118a100a2aed0151ffe08c47a9453f83720a3a25ec48f097914661179778897b191c31c86cf003611fc00689a2895f0d9493e448f81821bcc2a842e3852a1c2c4f584bd001e27ac512864b0c72191c32082e310ca12bc51a881709de13544b48a2b07c2014459889b302c2028424744af90ca27ac512945b13662624b8d8a3a85c727ac0f4863903da00341718a29262a10340fa42e385c628d44c484af0abe543c14944af944a07344f581e903da1c042c38a2f2b2e28ea171c4af144a13bc44584e709aa25a445d8a291456587c4ed841d085226241b28a2f0ad60b8c9fb44bd83d207b4b7144bbaefa415225cc1ed03d2454a257c9eb144a0e9c1de83b5144628fc2578a1e8967018409c416182b60582257c1ef03da0f4ca08448f946a26cc51185d51b6d1236376828e889720447a344478f4a1f4c3d14443901e590a099c65b089e5dd2064c1cb02660322208c1d509c21b7408d440fad2e577c76544098ad62912203c281052910168758b9f0a7e12ba1f2c80b2b420fca1a8cfc707ca0d4422684431f89100e385937887cb0d447da84471f710d46225845308a24a1214dc5c50bba17447094195a0aa49c40b390de82c307bc0f6878d074105362db85b10f0217ca09ac5931aad049657183f0823720549d1410d9c720612067c81714a902b63a9829a80ef1efc36940219ea23e5200ec8090c1d005e2fc80fb0269003e092811b0c92008431b8403001e101420384090c56005c403801d0e86033c03b8f1911ce29f4535873527aa12142ae851d020e43f203bc62b002e192431b801d0e8606540678077103a201c08d84070be25104056810d093a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x263411e83652245146617182770a320a4a415c1e903d607b47c5825f105608c411a917e905707ac0f68f8d045e3e0228cc84705c609dc43088550a3216c441582a50529211e17182772a8514660f581ed10ca146412f826b204608bc809451983d207b428c884690cb07ac0f787e6908f07ac0f6884690ab07ac0f6885490c307ac0f686270e1606442d88855846244bc423d18704ba407a415c2e304ee0a54315c1e903da1c2c38086a90c5620ac1ba807a86bf211c4c6835f1481211e1a98347131520ae4c68a590ad62972403c1cd2fad1ffe171827703de07ac32081ed06725c1c0d887f3074229dc1b589908ffb07a40f697c0848b0ce4b8381b10fe60e8203dc2e303d207ac0f6820b069a01ea08bc2e303d207ac0f68a53132a082c1a9807ba2fe445a00fc00d002a045c03d8245003e006c323886508c2119cb0f847f2f691f9e16f8374836f06d40db4117822e16ba166c3a305991f2e0e789d88f8b1ffc3fe430b861650da3d2c72912ed037e05f80de8f4700b445e44f983aa13e2150c11905411e7640b8dbc8ef70f4cbe344338dd610ca044c0891d191d4e0448efa8e730224720471781123c92377c0891dbd1a560448ea48c8b0224734461f81123c9a2e4c0891e2116f60448f1c8b370224794459581123c8205ec00f04ee0b8c05e456788163f3225ed7d91b0112e61b49664883f159c20f442b900a59fa1c4c1c326c90c961ab93be8647071c34a427b86c60c8a08bc27b048a045c00f80a707460c941c4888b116e224430382e303de07a432381eb03da57b410d870108562ac44d38ac31dc60b7c1058a608857181c171864b03de18e432381eb0c82160cb72899905be3b8c105898c871307a432381ed04362a444ca85830e010c9622e961f0856157c05383a327ee118c0f4864703da086c24c81f484f7003c00f864b0c72191c320827b11fa543c2f18865166255349bc42a5aa1e064600a800d032109ee08b81d7003e029c17181ef03d62b6c545827b117622dc43e8891054a2aaca678ee3047a082c5398a5d0c3e0f443f98a4906820d640f9975d00be08e2152c015001a587c8a1846100f509ee05383a310161e72137d18504623e4a122c117003e07a432381ed04365b8a08bc01f022e003c32586390c8e19040068a132c1e21944628b3126f1045e05383a3022e091444589fe848b0b8c0f781eb05be27d4105864b0c72191c32088bb116e213c4488ee314121b9c15587a4822f091405383a305c628344fa820b022e1d4c4ff888b069a0c9445d424593fe181c00f80a70746222c45f890f04de0754b578a1c803f029c1d182e3003e1e5cb8c8051048a08f44ff8a131412075444588170dc202bc45f8717121e082c4fa826f09aa184a137c00f03de07ac16f864b0c72191c320963a848b1e5c028971903de441c05383a305c607ac5328a7314d2075437080af0e2e082c52882df14da09149af856b132109160f7910700a25c642ca401f85c609dc14981ef220e029c1eb83a305c65c64028824504de007c4ff93411411007e05381ef220e5c6402883d7048a09bc17181e903d607b40f991150416007a137c0a707460b8c5398a8b15560d64a678893112222b445b879d07e21f4c1c4401f80a2029c1d182e30c9607bc00f801503d2006c32381eb0c8207b41378a5315020b7ca67843d112644a444682710d765b8c25b912b097a120a137c0a7074609ba122c0a707460b8c5248a432682291a053c2a50c4e1dec13d8627014e09140288796848b09ec0538647003611fc98b84b905c6282450781a3048912f69ee882e8973189c0f781ed04f650444fc84b912da0a9400a800d13be01d44c880610e7112e60f781ed04f6504425e82a50c72191c4fc86cf097112f60f781ed04f6504415280a70036191cb8c805114e611fc2ca8a65262e29bc2de94b08857135454042a5897a0b8c053827b054a516c3cb81ef03da504431380510b2a08f4385842a8b2b29cc26a8a68897b029c13d82a528b6284c3cb84ed09aa285c0288a088797085481c42a58796191c31c82a50dea1b3c0f781ed04f650444fc84bd06f6483c10a903a897b191c31c82a50dea1b3c0f6800d23da40b425488c523bd10ae0f481ed1eea1e8a1e5c1e903da1914a7f902c854b07a431c864703da0a9450b86cf2dc50a96323801b04f61e5c05380510b3509e605b931a84e707bc0f58113022a277416f89e4848b516c50940a7814e26f412280a70f8a26ba122c1ef03da09eca0885c8814f003c13c81ef03da09eca0882e30c96007c31c86470c820034053827313f212f43139511118a16e42f08b31141e142c1f09379048a2822139c27b03de07b4a0881e91eea1f2c17186390c8e07b411e83af23ae1dec36742458f7e11bca6f925b079649aa053c0a703de07b413d941105c6259c377896c814f003c3f381ef03da09eca08864b03d218e43238641001a029c2ca824513f202648a98b3120aa414ca16848520a1091605388070fce09cc0a285f9038a07bc0f6827b282209140f781eb105627d416f8846814f201c3f3827908560a9413980a713ea20ae0898984854b09ec0f781ed282229bc4fc85e10132176c82d40a7900e09cc0a1842b05c61f9c0e280a707d207bc0f589f5013640dc80b8e5b063a0a92215c8070fce071413c81ef03da09eca0882e303d6) (ReplayFast.packedGroup 6 0x3d6a505c51d0a66423a504c0ed27b928167f58ff90a363fc2501c7bd100127fe9e08f5293f706044fcc61703b927de4fb852f2f4d27de918853324a927d629690d493e314cc29892ac93df14a42958525256927b63ad875700f525465a7895093cb13b44f249eb8d6620024f2c4ef1669048e00c812293c715f407e813893bf0b4c81d49c39386277c7d584411f51277e224844f24b127761ab8baa93b70f1c5d8455390f25c0a02cc0590aa52766953859093af30d41d78d8a93ab4c8c9bc49d3810256324e8cfe920a214cc82f49cf814e20644e6c62b0f9125ce3418972939704c4095910c829b05342f548378456191c0c881be8c9b20dc32649c985b2429a4e3d79b06ed2716b1683bb077a2fc203bc66500ed270e9328fad088a49724e0c7b3130926fe1588374937b191c0df49bb833216624dcc00f09050e461f583d30722207c4be45b382b216ca4dbc7af12f90b6616c82dd22e526d6348837706ea19dcbbb49b38cb200c4acd49b18caa196488942bd8e4e0af24d5c9ab136241c412e91e89363097c135902889071acc24145ab8b5606da4d7c269135b099c84942d18fee0b941689218935740148b28265225126a6898900d04ca45ea0a9c15702a6008a2a9c553280d046608c80f4934f0e9cbaf486590ca5962430c1d712ed06f60de88612145269632596d289a311cc3c48c3f09a1268e2bb80fd06b6205c1db96fc924f02f414742c98592249a02bc05700a606fa4d0c1b3270e4c0c37584ce88eb135c23a499d85aa58aa4cdc6e726361f44b66499981824e724cbc57d293526561b5876c915b22b44c9c993026204b485049939eee04bc7b048ada69a3df22ffc5ff115926462ff98008d4317fc35046a78bfe1a9a4c7c5ff149d090e2ff8242931b17fc4fb498b8bfe27b24c4c5ff15ad261e2ff96008e4b17fc39249858bfe5ff24c1c5ff227125fe2ff960492fb17fcb09497b8bfe4ed24bcc5ff26891c9e2ff872692ef17fc9e740ed8bfe03b2199c5ff066525d62ff8e66809717fc02549558bfe25524b8c5ff27c925be2ff935881cb17fc07248018bfe20020dfc5ff037d07b60e383b703d925b62ff87252c8d10e62ff88ad087125ae3a393df0e851b3e33988688bff4fa42ff4605839e1d3cadb46018e161c4436745ff8bfe3c8c73a86010c0a128c2458f3d29e63c5a4b4c46b0cf21a324b3c2ef02112596a02834092c719e423549598c7a1d1a4a8caef15da15a457849478e161b42493c31d11a5249633d868e8c071c2c9e845ff8bfe180c983492181ae0a7248dc575172d246620a8413000e18c421c49038bc2518a480d09b04ba47d247dc8fb0aea15dc5b948fb96de15f4664483b9076239e8d58d568ad715ac5e28569177915ae2b595ba91bb21acbb748d989de174ca5848d784ca45f246ac6bd2ed522f600f89d6915b0164b0448a790265212449c09b119d222e323818690f702a40e8809d296611bc3ebc0cd0fae536441f48659226230474b4863865e1d7a430d15505aa44da42ac0bf0045211e1dd94b09057202c36183bd1ad91ffe8d587d1300d139627296728ffb218c21147859fba4abc22792dc8e331e043e446f981fa0d6c2b281152d360fc2354c87b043919360138718801f003c3c2464b801e52420acc00f02b1083e007820e8c8f003ca754641801e5fda31cc00f294118ae00796f48b97003cbc445b1801e57e228cc00f12a10d7e007940c868f003ca814323801e4f2215bc00f056d0a96007940a848b003c9be4191801e4c22011c00f004501ee007864c803f0b8c13b8293054a01ec32586390c8e190400f8353130d058622e868e803f01ec0c8832302c20a9405383a305c609dc31c8641052a27fc00f8245135e21e40e383f1117622dc4538891295a3b8c5068a0905561a420b0c0a707460f441e98161135e287450789ff038e512c2e58a27297222fc45a8497287d0c8e152807b014e0e8c171827713e20d1c14a829313fe007c1ec89af02c2071c50781ed87e207b445f42a580f607ac0f789f505be283417182770df22864313829300f60dac2b8801f135e27fc0e18ed0848b029c00f83dc83db217c191419180f607ac0f782e3041627d416f8a0d04ee19044c281912e0e28643a68571014e01ec50c83a3097227fa0c8c07b03d607bc171820b13ea0b7c5068985014e0e8c13b8343052a0a4c4ff8a19048a0734681407b85c609dcaa187970322157c03d837705c609dc0f78641054a03540f69707132e1aa20f6c2e303d607b41af87fd03e645fc1058a40854b01ec1bb81e903d63e2c41581ed0b621ff4119823d9ff6099488a419180f60b8c13b80a703de07a40f68295003e1c2c1ec83df0e025fec0c88e3880f7029c1718277108e146414a829300f60bf417f862b05c607a431c864103da0a94380823d22663ff434884632f4518ae1228374854b029c1d181ef03d207ac0f6870103225d7471c837506821d343f983a10c5509162af950f0d51045e06d8715183501ee28c884705c607a40f581ed048a445c88a823d0ffe045c03d8365131909161718519108e082c1528245022e26341b287fc848b0b8c13b81ef03d619040f68244854b0b8c10582770526146442381ef03d6215416f8339054a5d72315c99114ca12e453b42a585c609dc149829503220a94315485585c607a40f6811714a2)) (q (ReplayFast.packedGroup 6 0x51944458a1984a24de2445d75d06ea28743f982b105be38e450c8a2f03ae222c06b83471d5e0462551c291155211ac8d5950f0e160bfc17382fd00760dd416f8aa295570dd471c975d2bda28743f98a2e95530bfc17e870b00760dd423484612a1e355c551c57b154518162bd8d111a1a34543028b7e954f02440114aa5954234446858b7f09aa523a550d5c515412a8e45187d929012a864038b88875f0ebc5d2836717752a7e4f983749537076c06b48ffa44623fc8a34a998782304c1de8c18952f328c1a98d7689432dbc64e834f1911121e25084870932418254ac20b1dc52a4e2e885cf17e12a469bd8e3900ad10f6008843c951f26143a147af87ba0d869aa85f086b328c43d7835906c22eba3d7c0a506d60d9c5c8470d87da1c3438286c70f5d00ee385803a951b3ecc7d485331ec92a2ebe8837495130cfc1a082e906ed2a16318863b1cee080a541c3dd07be0ab41d049f3867e27cc1a04827a2a6209c130826722652a06843917104ce49ca53ecb6b196a0da464c49afa01626bc82c415382a60f7253dd00904d24152539d02304c6410252ec6310c7a1d0a521d78306ed28661ba8a2d143927460ad85ea935747b412d927290e744b4131914e90770dac1b28c368b5f14ac8b044358c964c1a0c8c19106e90ebe1b583651b39094e1ef83dd05ce28aa02cc3a722a500ee387829104a6016495581092c424c4cbae8e39000e00eca3284350b5e5ffc1748303073258cc1a087f30f920e9c4e8883b075e5d6241dc2652176474429991d88b5f4c4c01d96211c725d7408492ab067e0ce43f982f705de0ab43e496330b5e5d641d387e5a0ba0ebe24e9260874f0ebc1d38c1f076230e22d7c4830b5e126c828863784c6409a2d7c26504da12748e84483890609b4131902c8907415413291d2886b016495587e4826748cc8218265238d016631b8a1900b24e0c3878707052210d4343868908ba118cb0f85af026607aca32832f00222004007848326f104ce2d783770586094c02c8021143210d423181f52dc6030c09945af84a601640108a19086a11744d5804708c607d43448687087e18dc18d93832dc61c3c38382910186295c2d781eb14e64de424e849b0d66403c40082350cb64bac19a82c5207916be010802b008e08f4035849b106221dc10e849d203d10d631b8a1904a601640108e392eba5b8c14885af043219e48d581f5089e10d43ae92a705be287441d8376886b1644be784348b5f16bcc0186371432094c02c80211c725d74b7189ab089221cc330931f0d22503c4f694e7067e28741bb91532c665f82439d8030b26076c43980d68c6f094c31b4a1984a6016431b96e300421c04229950f1c725d7414880c31432290c52e821914f529761bb82c300425b8c0fa846b235604ce24e849b201e04cc80f4a438522094ca8787010c6e0f24983423d94ae008411a8233047a3e2a50cc7010ada297450c875d06ee46ac50e834110770ab48a982eb1485016606a82532dc61c3c383863707da20ec23498032cb60db40fa93790a7a11fcaf882a32c3e0164400483b84a618dca8787011076118453dcd57260d29ce1f6807b13da1c9cb83483b8ae61c0231bc93f06ea295a129c29104a60944955937884a718dc539829104a20f84129883b08c64de241dc29104a20f84539863704a61a24343870f0e0e543c41d8a7494f33d64118901a90770fb43ae883b0d6a20024d6d27b135a45da52cc9ff14b2272a53bd16d25ba09ac8414a75a60e1cda524cbd7175527667ea823522e1094e128980304a60954b66801101ae39fcac481db14321cdc4ec8a490b2129ce1488251127e0dd4538ca6b0de31bc491f46378522094431b4a6f84ce4132536c26904d64102535d145208e09ac9224a69811e008a4ecc37713b1299e3ae812114cd296ea9c81ff00761844101863114b5299e19f82e905bd2996532826d04c24732532d22504ca4712530c201261e18cc004847e94bf11eca9b847c94bb1c041e4856c94b718ccb13439787da04843ae81bf072e20021aec35d16c5296613588ac86bb2d9c1ae8b7294af5de452b82652f41295e7ff825f204529569278a53a676451a528c2ef05f60cf2527c00728c92926090875d055a0d02523c6770ebd291619c893e874f0e9c1de8c2a875f0eec1e383af1b1d290eb198c20941b20643e443c3930a1c9c18b43c1876a0f041e18c3893931b1c364824514450b664e482d905b644124ffca0d13fd29063a695b8947f27b41a04a3d81f2029235cc6b900f528ee3c283dc945f0f7c51783dc9473023c12b49b78da226dc9e84a3792fa4dca51ad40f29cd20de33d8057106d195e406876e8ca7195c32d865322f928ce4f79110942704ac881496f855a0f723fdc67930091e161f5880112de284a0ddc7fb0376156a228c6b90c9511363c284511f8211347ea445188a2114c9514a2d8fe628b2517c2e7074128b635c89ec94571e34b3341238022048a514c72527b9016602c84c3037d28962ff843a94071ec450147af8d921ebc511c9ed100128863f9838f0679287e1ee887907b1287619f834105ce0dda50dc34f191d28662af9738942f25c41154a15865e2002509c78700f51fde575875900f50b463fb82d1227a45e24eecd7113ba36e2508c1cf15d1283e62d96489397272c7b8812f1fb928369e08f4b025e) (ReplayFast.packedGroup 6 0x2e2469589c3102207343a7827d117622dc47a893d11223b2c525841d1dc6587c6904a8baeb62d4a4e1cd3b171234ac40881cd022a354a455c3b9077e202c1d58ceb180624e42218d00906f02bc08a80168bdf2e3c1df8b52888703dca2243f391223b8a1c3cd1f077e2fea1a0c3b9076e30220b1d63f1a11050e5cb96af181102ce5c18a9516f5017601d80b300ba1c1c221413f8e9e20441f9958102c501760598343007631a463b8341116e224454888ab117624f4408805d16c20dd41bb9697154231bc3b781210eba0b7c3ed89f3053e0bac6338387027e050cb1a40b3906e02cc02e8291007628ec7cd870b244a262c955866104324504118918f27a6503c23185ee9317488424d921e906f02cc01d8a3b0e160db4bde45ef9aae2aa491144b9897208d4119911889733de41178f8282bb49cc82a84a924b902ce059815d06860174148803b097208248d5940f2c3e19844e18ab2897302cc08c980302ba017425c8faf300612e41ba8377007622f42c9858f03b60b7c15782eb01ae0d1caa5804089730ddc1ba803b117a198cbae89ed1515046601d855f2a1e225a059c15d023200ec45e82910d12082403793d3065e25ec315805d06ee0a44a328007262602cc0098011041201bc9e9870f0e0e00ec45e8a8f2f3a041c0eb8e39106d04662f7815d02324aac235975d1c7207fc02e963302120c0c955870b06862a2c3a687f3141a157c385803b0971046602e815d155e17bc3438689007622f41ba81190eba0b7c719897b001e03ca08cc15d0d1217bcb0f805d155e2adc2318375176a04621a0c81107e5046638787070e1638e4bae837706ea157c1a1805d007622f4148858d03b6035c058811905d60c141a0874d0fe60e74506898b145a12e4a7e847c8973228c55d87351a2e12e45c74abb9a2a2e34603970b1a8504660ed80d70162010401182af062e0464547882d2e7d2ade02e815d0bde3ebc01d950f156911463f98450956b0dd46ab857a8bdf017422e8219156a543c01d877082bb0a4406a80d30e0e1c3c9cc8ab702ba2aeca9183750b1e1d7416f81211c6606fc2d580f282bb2adcc01955d05224e6406980d52c8219e42f783e11576548cb2f854b037e0dd4b2d978b12f627cc2d6878f00a2057255dcab706da017401d950f112e2ad255bc36d00ba11a423083751aae2aa455ad26f20b2127492f4ab39a3a342466d8d1910223b8c9c283f29563126c2519050955f01bc71d82311d3d2a4601d829115223182550c03b0abe160c5504aab8076157c2c08aa1aa1e31ca31fc63f07bd017602e803b0e0e2a84221cb61007631dc6348811052231841b483f3117622dc49e88912d2e31bc2218c6b301631949538a91841246ac771961f18d9110e01d8c7718d20da4408969718de0a446308a91055631cc63685831dc6110c10492a718c92a86555954b15412aae55084632a1e1c2c02e803b052228ec55583c915522ab6920924f09464122555ca3b08c60db495593d30ee25e32552d11b1f392a86385805d007628ecbde4a91aa1e076cb5e803b18ee31a42af8b6111130da44444a3b947634541b28b8c94770d9c1b58b7e92e3337c7718d24911331a463b8b61111231ba0a9c64702a5225eb26976329111c36aa081fc892708d41178f8888b7225c771423f80de25c202ec37700ba21e401d88bd06ea1c341f682e705f60bf424995dd047e116c3ae897b140618aca88859288b7163c40c837507da157c1a1803b117a11a4231862b10021d5c22d81db1206141408c445ba77a116a3e3cd15180e07b469a47af99ce158c0524493847e543c9de805d10320d0c01d88bd05220ddc1ba95dd10f20b9c1f6870d11ce2aa422d87f30c561dfc3d887810f5e587cb62847b25ba4b6c24992c28f5f46ac33c96d70875116e3e388010b721d3430296632b8a34ea11fc05d07ae0dda02eca3b06ea0fb41bb845b00ba0a4411f8aa12a22076c40e858f0eba5e0c54886e50f5d046671c80d7008204641a34aa180ba116c2c9823f86ea0c6c1bb82e705f60bf416195dd052200eca8788e70ada08fc14883e12c3e09448d58aaa94770ddc17382fb05fa0b0caee837508b601745508a3b0eba5e0c14881d707da19ec5484aa18522543c473856d2a1e0c6c01d95ed047f5b148b692df1fa243fc90586592c5600a411f49a196fe019c634445b88b60174a35445b80ba0a444d083df05ce0dd422d858f27320b7a4d0c0d301aa0174148845b06ee0dd417383ed1476048416f81bf23563d8c4d092fb26f128eeba385908d0306fc0c381110b7228ea22dc05d06860a4401d950f06ee0dd417388e70ada116cb0f870b0fb25b1496e445baa1e15b401d805f08b60a448d58681143a04445508aa287cb34f45c48d3b2e2a300a02ec05d08c60ddc173837505220f94473c8e705bd0f96a87837705ce1c2c552803b117a0a4455487070e1e1a2434383e507ba1e143f98e390e6e09441d043e595522a9401d8e3906ee0f440eb82fd0686061c2dc86052b8a34f469d8d010e6a1de41f24aa98076157ca87857a954b0db402e4aa39a2234545bf8b951a2d1be60e686f894772a945508d111012345a02ec3770e160bf417d82e715521a243438aa308ba0172445c00f12f501761ba83ed0e1e1c1c01d88bd008238e4bae888b00ba25fc1978a3a91171c1c01d88bd0522))) (q (q (ReplayFast.packedGroup 6 0x31945b0834f0aee2afa04fc23b1b11025e1d48d0680cf0efc5fa401d80ba0e8c01d88bd05221c2c387801d2a22543c2dc855f00ce2dfc4fe8a0119b202cc48185e71a1e2fe451d8d15028a03ec0588d091342103409c884d10a22164476887f2eca14e429a8239046e1e8c04b809f09fa083432740b18abe18ac0589717141902ce148803b00ce33645bf801d2a1e5444387870700ba345c51d8d15100a02cc5fc81c3076633f408c8d091342254c6c68cf51a1a1d741b04119838620142c38eb71a1902ce01d8d152a1e157c385954d0e6a1db44a080b12aba19f445140b18b0e214c6864067803a543c2af95110b721c3c383870b00ba0e8c01d88bd0162240c2f38a3b0232600c2c780b3039a04d403381431022579c13e89390e6222ec45f8a0d109e22d43b9813b033203ec28f85991801050e1d18c290f8e02944bc8e530c9504d61d18d1d1842116caf340b387462a2c22d80b2823300ec45e805d07461c2ca87855f2a22179c387890307c60a44315845d0b0e2834b0f873101660734af3883681672d4c7258b8c81630074a87855f00ba0e8c01d8a3b149602c405983870bde019c0e6893904fa03dc45d884f10fa24f409d8239046e04440f8820915765ac455b876d0ede1cc43a68a9f063102ce00e803b147602c4aae8a4b2a1e157ca8885b903b61c3c385805d28ee552c33e80b3039a09f445d88bf109e24f445a81191a3e350c69b80670eda1dbc49c813b0fb6147c4dd4119839a09f445d893d07460eac08c8067127203dc09a814f030904d62158d0482331e6c68e40b3971e2e3439a88a2816300ec525950f0abe54442dc805d052211742c3961f016217bc54a8abb039a55ecb4b40b19496583c48a81cd04fa22ec45f893d116a1ddcaf396970e6a34c200ec70f0e1601741d1803b117a02cc5bf8d11003a345c0588d09134228ec68a880f023227a45fc4119807602cc00e8d171a2222f402e83a30e161c1c38780b11a2a203c1488cd91a122dfc4a98cf507da073c4d08a3b1b1a34343ae897b0f02343c4bc8cfd00a2068c68540b196fe073c3158a3b1a2a1f345068583101e543200ec03b016634445bf870f0e0e017445e801d17f2175c1d98cfd016234240b1820b06ea18143ae8121071102c65bf86890d0e28ec68a87850b06290200ec03b147600ec05980b11a122684688816303ae20245bf81cf0522336468a801d12a6363467a8d0d07da04844bf95ff2b1204d2058c1d7007602cc02e83a3117a1b842df837506ee0fb409089bd016102ce387870b00ba0e8c01d80b3036a28ec13f93bd023210242dc95c50286309422dc731083f1e0c506440987461f343e787830e62579c614427f836a0144387870b00ba0e8c9b780b300760a4408c8aa1039a09fc66e8d1b1a76270c033881112a6579c67b8731141a04d4b7d82192d8a59047e5427fad8a033a0dac0b300ba00ec0da8387155e17bc2c083652b8a09fc06741b5807628ec0eb80b300ba00ec08c8899036a346c03388aa836b00ec525805d016604640da427f89ce174c68f40b38e1e1c2c02e83a3007622f451d80b30c561f3450685b90e621dc40a1d5c51712158469d40b38076017413f8aaf028600ec51d827f00ba2abc52593bd04fa22ec427893d081217bc20f829108b602cc4738376881300ec02e85ef15522a5420495c484ff00ec51d805d074622f426d827f0ee223da13fc6870d121c3c383805d007622f413f8d3d06ea0eac3ae87851a01136e01d8a3b00ba0e8c45e89c3155223da20fc03b14761c1c02e82ab13862aa4a1d95c51176213c49e8abf0bde102454a43f386ca033a1e2c0cf1a75082e0e782910076336402e83a310124d9c1e283b30416242c6728cfd1a16213cb0f92892356184467a420b839e136c20f87cb1a1a241c10583f295432e245c08b8309b6033a0dac3a32b8a16e4bb39509247a06d4550489987462e2455995c5029e16e4a844853822a214a41bccdf1a5e349460388371a691e6e39a876c8eef350c6928d3527c61ddca214605807628ec30245bf80762dfc68881cf1a2a203c2c1829119b201741d188bd0dc233bc685820b1dc6226448785bf0c1d082e104820b254e33d2370c03b16fe34440e78d15147634343a78b64828700ec51d943b117e243c0ea88170285102640b840902d2301c604879b28e1050e01d814284ff00ec51d82911a7633745c489c310220734677827d1a4222dc37080af112209fc104820b254e33da560c4d517052afe02e83a3007622f447b49718ba62e3a22dc03b14760a442af857b079233bc0598d3b19ba2e2467b8d210416116c70d40b3a87622dc44889710b0602cc5bb497199be33ec105897091ef57142dfc5b90a3100760e781511a1e16fc00e890b127a10aa429c8f710a651b427d8d0f2c1e2fe44cbc1c3132d0e26148803b19b22dfc68a805d07120ecc4838cfd112227cc10491ab1dc6587c6854ab7985203ec2158c0895672e3c1d58b7c955f5b1c69e4aa183ae0e8c02f80d3037e054445595c50b7256a40c680f7127122ae5c488ab1a79239e2af88e7055a30942c18c28937b075c069807100e626f254acbff077e34c2058d75d1c72035c0c2897f01622a4608181050045292e408880b1a8524561f18b8516ee2e345c18b8f170e17ec3a788110dc21ddc48a49c395520a4401d8d3b19ba) (ReplayFast.packedGroup 6 0x484085c8af0215083e13689108217163453a409f950229ec135826d229d016606a80d3003a01cc03887c6803b01cc03880d501a6016410780e50216187404a80d3014e01c403980590c8e035410789bd0222005c14a846105d60e641ba8121065a0a3c43c846909f616e4039807101aa083c07b8017052a4eac1a1805f0bea2ad400e849f25ba33fc2b740959eea209a02cc377002e0a5403980d501a603ac1ba805910f2027c147405981a60354075861d08c211a41ba807300e2029c0118017052a03540698059264e1fb414795d32f3901661ba8d57052a4eac1a1805f012a02443508329062e0e6407b8059093e2ad496e926f23d645b48418b392415025604a815700b22ad439b461d8c3a005c3cd837707ae1b423fbd2a505a647ea3cdc61d014e13ec4de837506ee0cc43cd47efa2d6146c8b9461d8fde18723f8c27705c60f740a983a1037e1fd4196828e8fdf005c250461d80e601c406a80d30c3a1f1e053837506ee1f1c075978e8c3b01cc06980d506ee03ac1ba8017020e5e7430e80170da1187643c861c8fd33fa424590dc893f127c6d2963d102a3862166c017052903ae07280eb062d06f616681bc8d9758e4365449f893e369449c8abc8fb31ecc3d3876c8f9736944038abc8f8f0ca40758a69037d1eee98384428ad7129cbea456189c615aa0c0c1b10ac105ee0c0817b037d1b3627397da89cb534498344a18e2219744db87bb0d990d3e250966d09c20d3a24fd675157a139426b849f1be103be26a8d2281d703ac07747a3984e275cbd5445fa66a117c719479b802e193c36847958d5e11ea2d5d6170c8608120ccc5ab03311e2e35784808d97456436590088eef2e9c5d684e117551abe35789ea8a0f1674283435da0c61254948435986b20d743bb83692e111dde41e8ca0878f0f1c1dd8d588bcf179c1284773a7da51043f7948c8edf1f74a5d41bb8376050a3b6c3ed14451da6938908502ca440239dc365069a2e82375d3ab13a91b8615697948d735a94983467da1220594885464f90f2263231cd3dd080918d6b42977e8417082c106462d8b1a4cf41638e328c235ebc3ca87688c0b4adc29590f08bdf250cab745e7a7564c8a2e9c31912de0c521a7cb6b190e0d3c64c44e589c215aa218cb090fe22c2427284308b9716c426743af875e2da21cec2ad073a1fcc4f945bf80164faa2ccd55b2669160639d8d3e8ac306ac0c2455389b221ea27ec5c71055068612e81a0841f029c10743c1839a13f209ac3c1026914e629589f08a6f0d8c4f14535802e154a13ac3c704e908461b4821089a31bac26845219036240a28cc80f1235143e2ce86330902006431a850a8a031b2436380170f2e01ea11fc209047d13f62b18ed0827b15f409e42118ae2084227dc0a70a31136e05385ca897f5ba454144a589b213bca048bc1093f15c46f0448786d62c9222dd33d04465b72221c7d9255e424c24e92dc885728ec89043e98a420fa2204c40913de18b2204d2ad256214c4876434187c2432c289922c84730d0411c41a3802e1e5c0d143e98a4e28ca1f2d2af253e127c95643e18a1e14a486842d985b2545a1c3d27524ba14cc86f4381870e0e021edc2cf258a421424892a0859f121c16743b3946a1a421a0c3410932127c91943a586d22f821cbc01126f50e261b3836517890e1e524836506d636e21c0cc9d19920da45b74361900a14021a3d6ff0c710d06922922b094a490a148ca6313b909fe4c592248473494c918849b248503be07781be846f029c1a3420d952e2ec2105ca1b16e906d64058c3c82e753c40b941a3854a1ae20ccc0ed0485058eb648b8d2e1234520a7c2a51001050e3fb880080cf33c40338ce4827320641e98783141a1f3417689d127bd04d61a096eb1a2d046626a80ce803b2dfc5c48ab3003902ce8d0914f04623eb2058c09108f902be344807a815b2a8cb2483e4813f041cbce405d8bde2dfa028c3df10c20f6a01dc59f0bd100764b88ac11185005e00b803b003a31a402e8b61015a31e440c805117b60ea41db8c6718c61decb508879035206cc1cb8c7715522222028c01d007602b463c8c690522318402e971900a231cc63680af18c60e941ad8c672876223c04f88b6815f00ec00e8c69015a31e4b8c8c73015e3a5c63b40af803a00ec0568c7910f25c64639881918d2073400b83ed117e22dc487889101660454637875d10021e04a098c70815b005c01d801d18d20a44630805d07460ee41df83ab18c62f6c63381d7029e5c0415687e90fea1e343c5839918e250bc11d8251072e51149e6897707c231bc07b8a5b0b72044463684fb0aca533c44a884f11de57f429b83430e620c4200bc01d007631941488c6107d231a402e8b61039a0d3c08980b12a22543c40e855f023231e448185e718e22f6c1d483b7002e03ec6338c63015e57f443c8c6d109625e4b0f88f10a9602b46374119aa1e157c0ed811300760074634834f039a01741dc83bf10160eac6318bdb04fa319c45d884f088657f2058c01d007631945b0811318d20d3c0e68c73102e50ec45f88b7112202c4059943517b502ce01d8291003a318402e805118da533c593823b070212fa058c03b003a31cc6328b6118d20d3c05980b118d502ce01d801d18d231e4a1d88bf121e073455596ae8163007401d8c6900ba31e41df8bdb18e6)) (q (ReplayFast.packedGroup 6 0xf2498982f700121a0438889430d1a095c33b86790e261ae21e4c3c902870fa432f8133014e0b3430487112f7e050c36844a5a086487c136923287d31a4c09984a501fe15e418c42a78a4e14a486c413381fe1aa42da92ab2626198c184800902661c441f4868c826704cc29382a68b6b1aa41e4c4a511f6295c2038f8b0aba09ac85083c90a522a921e4c8fb003e16d41e486610e22250c10c942f2326172c55c46a9859a1282340ca6514e64132252d53d0c120f6ca9e8609079223ec52b84070aba1294552849d2325129631387110cc2086401e9307094a26940c195d287b71a041ed8a6f22951a864b486928c1319741e488fb059a1b449e896f3280a19dc4c684a48b6b15dc1e444a5a3261824252914887931a4c1e48579a556198c4b443e98722095a1e4c3c90bde0f2432f868d0cf219dca0296f312861a4c16693072d4a4fec3c081b1037225f43da85b5053a0a4c1559323051d0f261f4835f0af20e045ea86c1079119be140811e87d30d7c1f4866f2cc21a8435f83c902623f842938fc08d4315f470e468187b629b4401466f86be23ec33094050ade3e2a1f4c38107d1160612b809487d30d7c2bc85810d260fa4235461dacde156a1f4c8fb012a0f6cc1683e88b034c1c1af87110d2623ec07f83d707a6119c2c0846a88cf119c262458185e2574c99e82570e9608f22bcc6930cc21a34983857927f50d7e34993d10cf20d7c955846a86bf03fc16687110c4e1b4432e894306be050c9e88677131a19e425085810d25050e3d387b302864c1a2c0c46b063200f49839769247a4fea262c9cb2725119e456826b13fd0f2692b8527246507ce13b829281ff0f2407f801703e6058c2338fa10b02490430e84c502c61a040f8870b249e4904bc680170cde135626a8b148cdf4904343930509364dec9178459275518765c48061162d16060f9816308ce3e8407f801715fe4904262c0c72091119e3b881f383e603fc1ac846684f7138c5e241f386b2160413d80ff021223ec2ba801717262bbc0f984c48b03029413d8b7303e603fc00b8af1021213167bb9145018e3ffa13dc35904f603fc233c68106431c2c262427b86b215f447d80ff0212005c05281f31eee15dc6ba40ff81fe058c13d81f10ee21a0213dc0ff02c609ec1908b6084f703fc0b1827b0b0219bc63a427b81fe058c1e4843f04f60c8633780ff0ee109ee63b8c6318e6073c2c1934706425bcca028679232a48e4233827b190a1aa2233cc73032613dc78d8afe81ff04241ac861d0cde03fc2338b930aea0292233c1090c3a28c4233866fa68e5014bc6446781fe15f405240ff86b2042430e81f30d02119c337829d0cca01fc850857501fe2d6a337c61d03e61a04233866f21420a7414980b501fe5fcc5ae4681a68e08048a3446788ce1872337c07f053a199614980b52fe518761ac88fb268e08048a393472092097413591cb2a42493a2fad1c9248a097c8a245b197b6569c636449396f2018458643ef89260fba2bcc1ab037224822b5cfa70a7b466c8a64467853a07cc0848293016a119c4c944fb816a0a4a233d7f300fd0f261ac846706b20f22272d3350e9615542ab86832cdd131699d924e894b3e8c1189196893f1c7c4bd43c98ae6127a08fc3c9044a46ac113811f3009127e9a38201281e5e32233c57f08ce5a5492744678afe3e8422f93470402294a22fc1eb00c90fbe3768f7c80a30a4c05a975d00a10fa62ae826d1f150f6e820914104d648921aec6af08fe16a426281be865316c426442cf999213dc585401dac420074166c3ef05270b34149429587d21022139d3cb0fa1007600e824b80fa07ae00b8692803b0db4230801d03d6005c149824b04e61ba49d584650e1e261414a98192ade1784337420f935a083c4d7429586ea09cc6ab87ba84e7005c995424b8e1607ae00e8461053a07ac1b6837506ee0a54aee80a70dd6199435695c30a6a1f620f5c29d01a6007414a81eb0f8a0a3a0f5c01d06ea0a541119372803b00741bb410b92ba01c629e810a803b01c41ba801d08c24cac6ab419989e25d4a0acc53322e501c600e829300e21c1c38786890d0e11a42338375003a16fc0cc93270c3606ac0d6815905621dcc31c419980e21c2c23484670f7505663cb832f050e0cb4a01979d0f0a280c0bd83dc82a7054c27784d51641054e2bc8b22822312944a8410b91e64acc251906881d742a48ad4073859e0f6c2b5835c80e30a7400ec37701d600741d1807300e20354069846106860dd40888d570b0e048422f810b037e03b4553411186ea007417e80eb07461874039807101aa034c00b84610686017c14a827727560b8c0ac932302a606fc088832d051e1fb43fa88792fd228bca3b86810f965b8a0acc017052a09dc171837500e601c406a80d30abe4c8c0a981bf065a0a3c3f684e482a7056405840eb81d60dda085c05f03d607bc00f89e113020b7c13989e7100d03ae0698461003a187406a82e706ea054c1eb80eb0215054e1ba801d05ce034c039807101aa005c14a815308d2187423083751aae608453a415384ee0b8c3f883dd02a6092c0c881be81d701c400b8d570b0e1d74090845f05be207c0df97990331023e04785630aca2eba047cdb10afa2ea202cc57d16d900761bb801d014e1874039807101aa034c0758023011e024c0df805906ea) (q (ReplayFast.packedGroup 6 0xb3433088c50be2001c004800b001e063c51485b70bce11fc556958f0c861ebc15f81bc831f0c24955831908b208cc2ab8d57031e47040de84c518c5068e06e8309103a081c3438707046622f4215845905264eac16686612556220c547898500121a94315847d03460a0439b84c50de22d847cf812d219d0fa61d7829c827f2e345bf813f170905d62e9831502ea0ad42288a46861308cc127c42b2f7909369f9897527950836a68829c8417083439d820a846708cc12682cd093d093606e8293049a0a740ed80b507d1093606e8293059a08cc40e8707264e06b4126824f2626198c004940f0d220a3c8de897c849f093412796e30042295c2298700849f0934c0180dd103a4c9c0d5829304ee0b8c1198281049e24fc50e833913da0e2c33093cb26f1093e126954b2f79093606e881d264e06b40d598190e0e0a4c13b82e304661a2412692ab021254f4184824f051e507c5288a2d29f21d747578404849f0934955810904660bbc06e881d264e06ac149828106721d52126c0dd103a4c9c0d698190e0e0a4c1668233049a280c127802114ae0a3c380813106b224fc19a875d2e5e153c1038b73046a1b2a127c2cd0e0e08cc06e9819049a280c352881d264e06aca20801705260a0498687d1094224fc19c875d0e6e093c233854f16e62bc45e284d92f01128606e824d0d4a4c34538424d8d0e1a2406e881d264e06a4a208707052609dc171823307ba1e143f984a10d12037440e8707052609dc1718687288208cc1ee878507be0934354807b0e3a05d410397bc89432a0c49f8a56893f1c2c25043e98c462482119c23301ba0f8614983af816a2a6a119c0dd0466065c14e4233893e037414e856d0e1617841198a0d0efe1e0c1d7953d2ba616021d7c0a70e162834315954b0fe6037440d932703560b341f08359127e0ebc18c8a8906a2198c4cf43e18e160f6c1f081088467037424f881b053a4c9c0d5870b0526197c119953d0f2602541ed8281148908ce06e849f0ada0a74383881b059a2614a7d87a912f64c9c0d485e10e160f8449f96a10eba141411992ab08860fa42a78ba30949153e04783670ac62db2252d3c327f108ce119820f14b22db42b18b7287c31c1c38583db25564c4c252800b0a9e090c1f0449f928e037424f953d053a0a4c2b6881d264e06a40d5807f012a0f6c140893f073a4a9c19f82b127964f843f9972a8adb606414e449f853a127c084835907b5127e06e881d0c361c1c166849f06260c6439392ab2626002c20188a3040a43aa24fc65f0e86250c38e849e846708cc13d809488631f0c2f9422184420a4a119c23307b50bc633c8a24849f0bc4ad64143849e0a3a06ec681053a1a042b693d10cf21974b7993950d2610c406e8f1b085611ac92092ab0286064a340c70b0ad919be385829c8b6331cc2d88c748af34eac149456d886203742158aac817f133c05f94648ac347244969046854f0a9c865852b246910c606e877087df25f403d414387de5e32099c6612809047e36e8c9881ff028404e8af281bb04cc34985790266047c06e80ff0cc2501434686770286128447f97970539050e09980ff0cc21a3433b94050432189c4a18711023e1c0453b942f0b9629541f79797086103fe0998693028604cc349843f023e03fc161870104f60a7406185610ada3f748df92af0cb65dd22b6c26b0caa3d6cbba901c8ac345748bb84a92015116e379845a86432c0c2778ca6826704cc95583208abb15742b091f104c249ea2b0c26d04ca47522aed02f2126098c82c454f8e164124927922f21a609b491183090a664942099c11f026609ec471445b81820a3a21acae516160da45804133823e04cc1f780170e160c8410c8a7705260e044cc8b0486431c2c08f844282670c848a3411f823e4c4c00392ab02660b3421a941f28ca4c1c331870f09ca1d7422d86af080510d69838133059a047c989800b2a7a198c95592a7086a15cc343846b080a1c1c38780170f2e090c2a7888a886b04cc385811f01fe0c2421a893f0d0110d6099811f086a1c2c95586790dd62a1221ac70f0e0e0b344c2866325564fcc201411f823e4c1a13dc2810525047e099870f023e0b3438389850cbe005c3cb827b0d0e01ec547855d0e3e255213dc1330e16047c32f857f0ada503c262423d8ac20e0208fc133086a15b447d93070cde1c2c00b80212dc608f40988235023e0f247518765264209ec1c0456d826615b4376866f8cde1dce953893e8e3f1d7449f46ed8e160084b71845388a60eba354c689002e1e5c343807b0d5218ac3c383dc8d531c1c38780170f2e1db449f443582661c2c383870f002e1e5c52b8a6b0ae61a24343855d086a1e149e586f08abb1c2c5358a570d6e1bc221ac797086913162ae919309463e2a1f4c131025e13144ff826d1ec90d7e0039814826704cc07f83e90cbe5014346867706be0bdc354435f81fe23ec099835f07d21bb432f940504651bb632f868d0cee501417986a9867624fa1f4c3e902661aa449f46b993da0cea354d2a7260d0fa647d813306be5014330866307d116d673f82812c490fa620383e884673e2c25c85b504da3d341198ffa87d307d4010823507d118162e086048c130a4c14e80b5051d16d6117823504d63d3a1f4c5270793404446b91348287258c9e84133826603fc1f4865f0286) (ReplayFast.packedGroup 6 0x9ac8a240d381aa034c1b6801d2f7903b68d385972359034e06980d5802e18d2069c8b506da0354069810b26f222dc19993990cbe0d0c00b869312861c443138e830d1a5bcc2e595f108fe03b433b838d048206fc09188010d721ed4af943338cbe4de40858343002e09dc9d586eb05c61694388893f2de6501419986b8916f0db445a829327561bacb1093790216005c3888611085611ec0fa86c10b3a4b9245ac01708d21a4a124c69f049122be7f28ff704be3f8a456c87711b922ae9c592dc913301f406e40ed81da084a432c80106562642036c02900d9200e356899a85ab0b54b1744cd8e1619bca4c93db0012572417486692b864f7c0d981a909991dfe17e880281eb06cc07a4227865e089a35ac7150efd09566348c7716c2219463942378d6a0952081c1d70316040c08282368cfb22647f9867c9133438482c816724f1173e28185f0815b173c056410d83ae043244ad2e1210a09ac8b743c5878a3452445c5db180922262a48a0890ff54c468b487d82ca41aa40fc26b237108de0c1823702fd1f7e3f687f50f910d061a087de8ffb206c3e445678ace1ff22d6c7bd103d06de04885ad036d21ee4b090b5045e03aa139c2730c3917764a7933c8b9f17742e885cf1811194e32993908bbb34f42ee8c0290d347bc12f917290c709b47bc45ad8b5a1202430c63112b104d61448a1480cf04d403343c79a8a0d42033c3c700cd16962d280b08d9b524c147845b2e6913e63668ca888eb13ec06b411998ee31bc08c856918e503be23a80ef1a710af627c82bc90a313e442881cb164503d60dc80f50175114e3c2845290ab097c81a48538e1e1aba428c4f9057a2eaa426c3ed0f2a11f423d832f0171120e24197588fcb2ac43f2484b89363d7231bc63720d5202e843910302ca49ca404d1e7010641aa3fecfc11f6e125c7ab43c7878e2a62194c42906511ca6804908905ca3fba15ec1d314210ae615c82bc8c972b9c26c8b828b8f2b8c5aa41bb8c961ca40dd45579526155c665429b8536316c62f85c718b11d6604685ca8db300f4bb446b187da1b6214ac55f052912f6bec84bc87830da41e0438d8eb20e320a1c80b2ff102e605c8142851b1ac414647f78b72042a3b4c65f13691b6e1fe87fc8db320644e446478ae25a2a08bc2d5022d155636c86db10d110b621687f689670dac259450b8c8e062a0b4c1690ed112ee97f923487730ee491340cf96fe033c5c4428781e6141428582df050e03b2217c42f0aaa12ea146c28d2d991556133825b205910be804912d04c2453a02cc059197615945b940598ac601621c6c42f0aa906569c79427051d05f61c6818682ef581c404416982d20652025c17d02ee012a41ec00b2d011ca63948554906f0cac1c788008fef02ec26743eb8fee456215cc3eb057120ae0d6932682d7158c576416982d205ac7f748278f4e1ecc51b45d799a233242eb8bee90132cb427884ed1655201e282840490070bac38947f180fe1a8a159c2b306dd1f666658ca319a221945ba47cb82fe0d7a25ec4bd09da370a3e3ca3f06e91bb62e686ec833327940cc4185836606b40c244e589ca218a0ccc1991666135c59a40bb817621521fac7eb07e91f163a8957e8f5f0fb4143832d02ff05fc0bc81be8f3745648d382311f711e1e1188f908eff196476081fc8b47168c1ba43fb87f6100494e477392fa4f4237fc6ff028d1d9e39293e08e77176c2ec8bf08e3f27b44b246818d025db238ec375266a4c1a376c5c30bb63162369c6d306e91aa68b08fc3046246ba078c0f118911a06a3086fa805f00bc804461da7561d2c22d438986ce2d7217cc3891b4e0dac17c45b7801e16da2ffca050b03282c8ba906c8aaf17745f544398bfe06fc21c80bb00451036275840d150d139e27384eb162d121e12f90bc88a7039c4c3443d887a155c5aa443d8776276a21ac00b145110ce219843c817b1c2c05e43098936420428e8fee85430c2421a40bd817a198cbde8487103a005c06e842b06b224fcaea937905424a9c2c7845d0216179c30b85070e0e0a4c229828f27560bdc17781b3094216040c289c501fe4fe205ed7bd01ba10ac1ac893f26f20a84953858f08ba042c2f387070526114c1478095017a55cc02045d38a8e263a2c0c9612f523f6a2b6d3dd12c1155e1de8b5e8a9f31cc0678c68888311047e4402180425b8a2a0c009262514fe4fb90cb13ea4362262c08d0901126627584e7160d00860fa844f00410f961f2849909364bb2252c49b1fed128650687192df5127e5fc809b162104666348c73023231b2229c93f08a60a4a243c45101ba119e3b9858c88a714fc19c44518e165ef21f4c8c50016090a1efc9852add0c261848365090d0c26574836715e10be61c48ba6856b203c3b382f88467355c30e41a3960a1504583418faa8207e206ec0dd02eb1c2c31a413f86ca342206ec0dd04661a4c00b806508565b9c7d040dd81ba0a4c1f480dd061208cc45e842b08b20a4c9d582cd0cc24aac40e87070d0e188cc0c94410356081c0d1818f074605d435288c50012002c23e82430aae04fc4ff87370de24e4c0dec497247505d633083df07ba174c18a8785056a0acc0ba875f040a155a0c7c1a301ba207411988bd139a0c2495580dd3032081c0d18319103a510431181ab03521a1c3838233117a10ac22c82932756))))) (q (q (q (ReplayFast.packedGroup 6 0x100435c41478b8a051a216c7572e91005600a842c81a3034c068475990361d622e5c7f90b951ab60298ad2857b214430382bc829f005c356406f802e1e5c104806f1032053a1aec7f906b90a1e1f6828689cb1a0c27245d38ba628a2184c4a90611128640c84a0885b001c216450b814e142a21ec6792e59017621e805c8eb31e04ba640ff81fe018404d8afe8dff12043ac847a8dfb070c0e281c715d11ab6356977e897312e4be446f389c235ba32bc65701b9199e33395828c9321a49714031805200c47b44603a20a180c37e90f28c071f9437f8f73100a10fc22c910521ee011c40386490c0642e47fc80c7302220c441186f28c93444c40386ff1ee6201422c90f7008e10fc3f292ab215e26c43bb8649269d203e23180dc900f1bfc7b992ab215e08c430190b8900b1a4c3f2c70b220a444c2518ff88c073fe433d86032226128c882478790a61c423bbc26b1ff11bfe1b690f3220a1bf624e8ff88de710fc9b1845921fa56f487b46cd893e026c1d48b0e82d305a40304437a926116c21b86cc8d73079c75f4517abb202f208ec11d067112ee28b84bb24a9145e28b924b0a3648c228bd2ff0a2e48b226ad4050e221ae21d2c3a517dd132e14e82930dd20a3a264c4c909aa2c5a264c4d909de3482146c4c9051a132a36bc787230519f643e90f08c9b19341358269202d19368d28267203d18d600b8c74837b1bc492281bd208d189e2ec88a88647138417c423f802e1dda05cc07b064602e20aec7e502b9089e3f987eb047e089a2e5c7eb06560ae221ac7bf118d0d9e21a88c482a750240a983670345137e0b28060890b198ca0244178d26503c05e4215842a105c9004215842a463426f8f99008a189c89f82310052121490884490b9647fc31a806b106621b4ad9921d282a40fa31ac4df1f3219349084417882e18d2326c0c7207d105e242866108b2105a26fc5cb09bd121686484851f32034c1b691ff0a524cac90c4485a192121490385cb23fe1984aa588c508c6002400592190a4a144c90d85ab24251216908864d090a47fa326c215231a0114313913f04624324908954b043210fc23192012b7a486432688cc8caf034c14e464783e6562a31ad21123fe127481f42158cf6180c10a46278b964aac8ff45cba07e1274908459781a64caa2c5d2ab017915a6086806089ef118c01f4215a07e085490e44f58cc619e422e869089bf0db48ff44dd81a619ba1e6d52f06f6221c45983cc89831e2c00c8242895f157c2c59306895b1fac256446f86ee5a841ba444b8f6a1ea44be868c87df1ed43d4898507dd109eb528806881f109c02380491f0903ae7ed80eb046242d2036c045046201b2206c07d01790fce48c98070179063e32a818e82fb1e0cb3e417182fa0632062c19b018a05c20c5cd11014230ca0c3c18705fa062a1c6c18d0cfa018213ec8190cbe1e9c363870313820fba0e5c5cb081d02de27a80b6828f0514a2c413baa96103203bc01700f901865a98061180615dc03b8bf907e62f6a03bc59700c3051c57a8bdb00c22fe41b281cd00ee2ffc08a81cb0276213c45d827d1022301a0e5c0770aca2ffa0a3cbf900ee2ffc00b8c05102a2f6c1b28147117624f4b4b8c0680ef301c0e58c05103a01da0e5c38d17f101de0e58bfb0b0e534457a8077081e2ff45fc881109b202a42578bda871b01dc0e58bfb081e2ff42c3838c881f161c21487331056133a1c6c369039a1b741c6846f1812608457a438d8dba135c46a43339fae14cc7b441cb83960ccc00b84eb15e9072e1c681cb15e90e362c28017180a2fe4192c3690dfd072e5fc80b78396018c2c2881106d23aa47a340778dae01dc5fd8c07016e0e3460280170dce1ba457a8bfd17e602a45a9806303964db4420883f109e23d444883252d3225145fb8bff04124a9c1a1844b17f10e3660380b70dae2d4c5fc81cd06d2046a05bc07717f602dc5fe86e7066713a460240b789be137419940778dae2d4c1c680b717fa301c03b8c05101a15f42078c090e6a135c35e86fd125224f44ca8bda881f103c2608af4881f301c5a9838d0fda534443c85870a42103c5fa96b117fe30042dc96f889832d4c1c686d7016e2ff46038077180a2fe4237c0a90396135c1b496692ed622fc42288e52ca2033203bc01715ea2d4c1c686e3180e02dc5fe87f90afa103c26c846f0bc2302439a84c117fe161cb5e92df035601dc2ac859d0e6d130639a8805002e2bd40e58bdb06d60184323446f96a60e3405b8bfd002e2bd426c8c070afa1ba45f98c012fd211bca6a92c311c2161c47a893b17fd103e6038b53071a1fb430d8bf90b0e0f045ff40b78b9602da1c6cc071806160c1c68c050dce18d45fe438d871a2bd427b86270de50e360e786d7002e30146038583071a281a05bcbff0dce02dc601838d180a301c3a7856916a659644858bdb127a0dac32b40b796a61b9c6028bff180e20344078af5016e2f6c1b5840f083a1304265480f901a56d45ed45cb8852172a379cb5317fa1bcc5f986e7180a20349d396588c4f074c407936d0c4e2d4a407c843121a59645a94635802e2bd440794a90c4f01845ed44c1980e13045a985cb17fe0f045fc45cb8fda1fe42c3967a8b2f300c1c6c4ed09de0cce602801715e908de11b88132bd108de663880d1991048e11b880081a7034c23081ea81ab) (ReplayFast.packedGroup 6 0xfa616683e882070b340814637859a2192317c2cd111104d616681348ba70b3441b4453859a114a2e7c2cd0ee5171e16688268b830b343b34581859a1f2a0bfc2cd02fd156616685d287bf0b341ef4439859a10e21aec2cd06b915561668a2885e30b341784537859a1e2a0bdc2cd02f514a616686ae89ab0b3432744cd859a1e521e1c2cd078512f61668a0289130b3450b4057859a015a226c2cd12d9090e1668242884b0b344c44423859a261a200c2cd0e490ffe166898487cf0b344c143cd859a25f21e5c2cd12f50ece166872687630b344ad43a7859a2552072c2cd01c90dfe1668800837f0b340df437d859a20643c0897c825314bc094437b84460a4a04bc3a7012d0c7eac7882d29fa025e030809710fd0c5e25e8017079d0c0e0e19692860340447af823120410bee2e7855885d350cca238536851b149c294860284c70c5c001831284b3000ca374249a756094414640bf8dce4eac05f416580be0372091c2cd1cfe0a0400882270245052e22e8692825314b43014101888a5cf2063c01709aa24fa055c6610cf2116434740a381461f3487140a3a1be1c2c9b187e8810f1bf457b85c6809f013c042c0d32801020685290b10b2e08c47b3403f80064daa002c10900070c0c17d85c1099a21444298005007e0594295800309ee19a2001c851007e020400184cd060219f201fc0810006214c2e084cd007e4aac94684f50a564aba01fd2ab1056011c1fe80050102000c42988510b82009c1e580db03ce133417d82e920d600fc41088251072227c16a83b12546031c051403fa0d62024042871325310016955803f0102000c42988510b8220ac01383cb01b6079c26682fb05d20c04161867d20d6021c389827b253246b41ff8085008a001429588cd255e13d494695bd254500fe21f803f0102000c4159621099a4a8c226844909ea4a32043d1e706f61f1c130863681032114429400390a617049558533079621442e08853010224cc44d82d506fa26741f389371092208c1618663010e1bd4001882b004e036c0f382fb05d2052c12484f50d261a34a02843f0ce2096413190630c02360c94291a7092e040421183fd063e04a40558a4c84c71224251871320c1096681384a323bd092616185c107962144429852b04c5052e0408933058617041e5885110a6198c04386f50006194429585310e2a079c18183010aaa100412484f50765020616185c1079621444298663010e1bd4001882b0ca21e6429580270a621c5406d81e70686147c39e8533101a4aac349868d0e22501421f86710cf209243a9814b01021a6437b86dd1b061b6c942414b8ca20dfc34d811681030924328871503ce0964af0889f0c5e1a74040814a84c70c0c18083b28103011c0f382592bc2228446588290846109404084b50e9e11fc779891684b30f9c3a8891684930ff41ff814b879a476a001c65104c60dec34f82d5113a221412480030d1a19c408b408790a621441e582c3010e098c34f800110c5021e2e08853255614cc16185c10796214c428852b0a620c0c1808087076613d40a5816504da147c24b8259079b4a2c9418833250d09662e0885307962104415804707fa0b0c2e0885310a21e641e587c706f213d4328802701b6079c266891d0d8a1a5c1ba831b2bc2228441480810dd609620a5c5c110a614c40a5906887670f34833414b90a6170426683030a3e052c2c084a32539052e4199378810f021c16185c1079621444298531099a0bec181830123ca409c28f8497079a47848ee859d029617ac2f886150fbe12b4260414b8b3a198c26682fb05d20c0c1808181030a052c0df83750c2e0ecc2c685e914ce273c2424869802e2dc21e6c79902ca09b41e684970a6614ac29c8405252a20cc8f147f98a8a1fe2431c91d3019214e95584cd0606228a350c711280a1a82428c2fb255613340ae48458a661702415c4cd2c4220ac181830125565ee2415d2ab0606588417d882b06022a32420c89b133a20fe18d837490570f2cb1084cd0b820b0c415883f0f3214cc9558f5702ca09b41e685311f223efc4198566907f58841818f5f255612a47e1482b8606588418092ab1fb50f2e955883f10560ba41e5483f8b820ba41818533042920ce2ce930c90570ba41818215099a1704415921709ee14cc8fe482b899a0ba441592ab23f920ae29485c08ff3141c00c982e8f8f22c416a455b8ab64c1a334c66920b11a86bae87c68cdf1e942024669a12a1e648494601a0c6059492e45a9838e55e229cc4090a720a5429792ee8297052c2d48b29260514d60698074899b19a4266866f0a6a005c3fc45c18c021704ace866325561c2c35047e58a6a18222e0c30306021f9430085c1255643c2300c7e5060213dc4158601220612747fb46018cc61802415d0f10e16198cb7994052a4a43c43378807829e18223fcd3950c111f963f284a90ff1201621f86928ff30c043f2849b1fdd1f9618087e525563faa3f2d2ab0602128c8744713a61a1c4c9e540019102226c38a80008f9b1f347f446cf87fa1b3a3e6c4a321bd12de25b869d0db51dde38789428d4f26ac8b84487a206121c85340318062429c0138f7a8b573d344318f7e87db0fb43ae89548a1f01ec12286a70f99132628788c50012002c2d540ef81de005c264422d863608b205cc5e501e5006e00d80b88d73)) (q (ReplayFast.packedGroup 6 0xc869d783cc8627194445790ad04ba42fa188c01701550bde1bf838f08450b362e685d919950af624c832085772714b1442a59fde43a4254910284fb433c7f3827d0946435a13ec70b26c6122c86641738bbe05cca2541618cf2058211ec2bb089e1102111c42f029e027a110c27b150505261a1893f04424a9c0a48597017a118c2c7414986860884387893f254e005c150870b00365104149842b02920374212846127564c1c1c0822305f2138c8db822f22d9088e1c0822309c629f2111d2dd0d861f62110c67b0e1e0d0c1ac893f0e0e005c00d82210d222264111875d2d720dfc9d694770b25088e00b858f11310886387893f052610ac13d801705421c2c110859708c25884a208d570e02266411e96e284431a2433d870f068624fc38380170f2e037422e82210eba0a942ee42218686037423186890e1e10ac13d867b0d5a005c15087070e16006c110960f03b2188422683df013a088c04a95d50bfd088e0c185fe84430d0c0c0c58d01b9047606e8463017904160dc84ca81730454b5440398a060a7200dc01b07ae0d6200dc01b053a00e41ac801b0f2e24fc40c811d01721eb436386c90ed902e601c945b0686179449f84af0b72006c15e842b05420e0404e84ef0c1a243442180cb00be03742c9858d267a177405c810f08ae069201cc35900361e5c49f8343020a0a4c14e88190dd20dfc3be8181301200e43a0833b04460b320c0c1050dd21ac491e8364823b1c1426d4105a9b609f41fa401b86b224fc1a183d7003609f408e810509aa0cd418995c7062104161eb81d707ea08840c681050a15047600b801b10f2201a00dc3d7014e24fc1a1945b067a179425782f7267a163419f833b023a0ce43ad87571ca6060400d8a90867f0f5c19f42f7a8b60f5c00b82f708560e04308827b09da120a19fc42b04f6157217bc93f07ae0d0c19e82f728b6179419f818105ea0d0c953858d095e0d1a17bd45b068624fc1eb833d0bca12bc3ae84ad0b1a0bdc1a3c20f08550cf61eb980929b65c8491e837b06790886003801104420d1a23cc819235209f49b744498b4e1302212d62101b9087e339821e88433a8c14b4409993232d45b583c1195d0fbe7ae8f4d04d23d521c6c2e70fcd0d06855853322f10bce1bf800f0a6d06ee32181ba85af00a4bb842bba54a4a3c2248fc2855b0ae42e98422854b003c1bf401b80360a4a0dec2ed06ed05f6107838c82e31c8c1798746821f00e41ea95c10e460f5c3e18171035a043c15f801902fa582c9e582bb05ae0cd4265417d80720f541eb87c30e460afc005888312ad00e632f803880eb157cbef857280731c8c14e881902fa58443a38039111e0ab4afd893f037900e6391829d103205f43a382f703de0a943d4837f2c221e4c05c83ef00ea0b0440c87a906fe1d740c2936f28b60a4c14795fb0072220c257858d0f4100e6257858d041e03742158039068101d60058013110601d405e43ef866a1a0c1158013084905f60be837bab8206321b2c37b067d0ca6123829284fb171c3e080a704f90c36441800b2a690a16142971286171e9c3d9827d0b9d00360069318834f00340d342d78f6e1eac1bf4295a8b6164a123c13506e9086e14a84090a7204a488541498b222262070c65f07fe01ea044c029046207e2006c6450112187c254800c8113038404485bc81c30ca4345821a8113091c194830b0e8a086c04481490f3e003432285f90bf6038438d84ff11d621d4a968305061a1bbc34a826705ad0c2e10d830b01110ca6006840b06c9091e322800d048e12a430f42478436091c2de87211d6200342978716848f14740064167879a1a42006c2470c8a086c3a98089001a0ca438486450e2e059c10d85fd0bf217ec1f78479188a310c2c3842088f3191438b8167043617e42fd81cb092a313c2e484ab0842187c23c92f726c50fbe0b3821b0cd617dc5ad88c500721ce409684630b290ca610d866b0112220caa6800b0b2a144c2de84c90fc6172419486a52ab50ca610d85f30f7e1242006c21b0cd602242fe85f707de220caa687090016003401c85950e7204b428985bd0e4213243f195350daa0ca45e043ef87de191438b818d07ae125425585c90cce187a1f7c21b07de1654231870887df0224322821b07de1c5c28985bd099254ac2e48491892e187a1f7c5250111091e3a99439043719142cd821b0e2e0fbc2968753263e148c2ca421b8b36086c30f82470b7a125c2e484c909521d4a123c51b0ea6147c2888089263e165210dc59b048e143c3a9864509221724355851b0b7a5dfc10d86871032140438184008a1f091c23185950b3614acad98088894f10042e093f10a8e167c1bf4247a8ba1d4c12384910c89091e12385c887df14c404442478d56091a1b2c6450e2e129c3a94337b0065574053956f0cbe53ec4a683ee86630cdc19880bc81db143c076434d802e35cc00b8365069a2e7234ccfa51f3e128c7a94697a28a3ffc251914a8d1f1fd4151931a8b67117423180bf08d202f2281c1d701a611d2266c0230a0616ca244c37f0f02133202bc057091119f695d93368cd3204439785a88c6f0e2c31b4651915e0994135909c8a1f143c24e84a92371143e80f849b20350b36166850e8c9f0b343c3404b859a012a1b3c2cd06cd0fbe16683ee84fb0b3413e444b859a112a260c2cd0981) (q (ReplayFast.packedGroup 6 0x14bc0fa40b7816e0314a2d85cd0b8632fc0a8882f01fa075c14980b5037e2dbc64e804d11f60f0465c8549024207da07ed317105e516c00d80fd0b7e007414e829310321ba42ac88fb02c903f6a2d8b6f00364c5c417829d05262064374847907ae31f41bb80fd04fa03740748558818b02dc16680c50b720742062c2cd009a17642dc8017016e333c5ba8ca30b8633140628cbd028e3d0465641478afa13a419240c58ae21d3c0e683690422598c07b83a302d902de39d85db0b9a2fac40d85b9009a02dc5f1861b16a2161c5f383c117c102de2e68beb0b862fa45a8852115e613ac05b8bed01fe031205bc04d016e2f82062c017087e018c03e8f58817331cc05c84ef09da18d457f40b98172018463985b918d252c44af83a90576058c63386e106a902e60308c71018a2bfc5b08c73002e31d44098577172e242c48388f511f202e4637814709e6064c63590450555051e215854e818b16e463880c518e631d49cd8061120e23e448588f501862d8405c8c6f0d2610842d840b9828e1f6c05c40c58bda31c40308c73039216e4634881704ba0fdca5893f7117e15d4062425d98d201841db83a918c6319c02685752b8a0d0c1aa82932bde0a043bd423787ae273a0fbc93f06ea05920f7c63b08650756388871e826f0bac07385cb026d074e22e859283a323f414e41cb9352097412f826b2061071e3218a470a5106de6468978835f1ba449341a784da137a0cfc3b7076a01820cdc663000a4aac20b40b98aca02e20b9c1e30d9d057e29481b6821f0f540874037800600da0a2c03305ad050e0028424819706e4065401580260052056c7710159050602f85688277057c366413783de114a098c55f0e39049ebf4884c822b1fb41ae4103820658ca066c43f078d032e0d5862e81530ae419a82f681471064a4980bc81430e3c58d80a115f90136650804d19a2051465080a9009a2dcc0e68ccd19a2028c065404d99420134664945b17de049c650804d1992516c5f781c7014602a4666881507ee22fc42f80cd1616176c44940cd809a3324a2d8bef16e6148407d85db1292330a065c6bd0bb21dbca3d40a38152333405184e91955028e05180cd17de2dcc07d80cb0152028c06683bf16e62fbc07d83a319423334a4188bf10be0f4c64a85db283903361d18ca10152333440a804d1992516c5b98cd1039a0fdc45c8923019a0f443138c94819b01346648b7307463284052835906ee03f437c827d197650dc7a040a39942013466480cd014a028ca2d835906ee33441a581af0771028e0528ca117de0edc03f84e3014503360548ccd009a332406683bf09e2135c5858cb51d366082066cca1009a33245b981cd28b633440548ccd0d7a17643688c77077a4ffc93f85e3198502a60268cc901522fbca2d8cd11942005c58581d118ee1b0c1de93ff2c1e330a054c0a918ed032e1ac8377068d02a600b8b0b1942013466483bb0132050466885db02762dccb61885b10ae216447a88f911725f9c3e987d50152136465a81cb1976016408a81470a86330c20e84d481530eec0e885db01325b0c42c88b907e25f9c42e8843009a33240549085019a032c65a85e10336067c09881cb198604dc65d413b802e2c2c09d8caa815302641dd804d1992154c05495e5198611b464a85e1290d050600b8b0b03a2050c45c8923111a22fc46d885f0132289c1dd86c302e6177c13a94bb088e233c0a089b30eea1364435853311a211c4258404d98ee01345f785d1034e33340268bef0392181c0e98b0b059e02649cd8909121a216442180cd16e6066cbb241d38c0e069c11b8ccd009a2fbc0e481d31226229c27f860e83a72304b118ca0834f005c585804d17de31dc27785d5108e3282026c1d3199a005c58584ef03a6333400b8b0b034e328463b804d19a20ef446c41d38dea00e2026cca103aa205c63b81d30a062c2c14e804d0c26269cbaf890d192a0e8c421810f111e4c3440181f7196901362818b0b03a6330c63b8ca1102e157c06e805f0b7601320e9c50319420a7423c83a328fd069e30388fb06861734ae28ca0828b0ef463b4127877631da062c85f002e2c2c66483e303a605144a480c5034e049c5b943bf99a22fbc28083bf0a17034c1f04501999a3284a558b0a877f33346688ca117de0efc66485d729162c2c9fb94b109ff157c2bf930709c2034465a44e396e628f45f7410fa20e005c087841e8273005c09c841f021e441a26ec0472a0d136e058954a89ab178497b43ef87de16ac13582671f61130699c91bc895f1a9c43982691cd5126632c865525c500de01b80dc892b469c10e928484bb425c12e91f2815f1a1c05742a7854e0592248c6052b5502ee38380e0805f00bc019802d20c500be0179158812302ec011809126350e5e37486e50dce0e5cb9443e58e9a19a21e7c3e511550ab616182ad1cb1024604881be82ef05dc57c83ce891720444068d12889b46ac33f84ce8883179c04a433daa3a18f419e941b00aa1602217c54508ba506c009955d27b90f3633c833c871f026c04e806086f7005c3dc87ad0b9d0d96b6a834780fe09f20b2c1651f420d1c1b6922e868f102c99f816509ba3e821a2c01323810cfe3308344867b1174b2f40b186da203a054c1d101521f5ca3e408b87f202c423e97e9011606fa11ec23d2e950cee60a807f0145) (ReplayFast.packedGroup 6 0x2ce04583770e7e0dd432f9611000a0074aee807d02ea0d0c008873102624cd440d80590c364c9c0b687a903520f2c4b5832f026a02cc6a384a3202e1dac7aa4135811e30a42be856307ca2d62087c6550e19022eaee80a701150386aa580e10cbe1a4433b869302ea0f2c20182410215038632f86910cf215e203ec37705fe01f419b807d0cbe503c18282ff03121da203ec2ff060a06140c681750022197c0b6868700fa190c371819706ea1c3c070810f08b20d9c441939d0e8604c4004847908fa1cda087c293003a1b8c321817508d607bc08789d50329043e00b95950d1e4fcc05440e187da1662054c3290995022e32f8a5d2ae202ec346407d85fe029c05d4073984a19f4614401180221a4c008946710c219ec03982ed0b4501ce00894670cf60382008c45d0af20044087808a8023022c21a807308ba0044054807d0bd21f0c52f844101dd02a6008808b015210d4039845d08c610c407784412b7e054cbde4011811604d41209323002201f404580730be61ed4218816d086a11a4231936909061c1c05c806102761b2c11a82312f7a089c076413ba3220a9440583090c0101f6045816d0d0e02a43cb85e500f90046045816d264602a421a807308d2118c2af87310bd211ec23e87c3074e4da4241801114be1d34365813b046a08c4bde897301d904ee0268c73056a2bfa09ac59d0426006423e408b811617bc343808b01521e5c03e408b81521e5c231830b021501ce231808b00e6022c087c463086a4de2045c58701521e5c234845d08c6197c14993ab02ea0a740878687103a1ba405d861704820f7c1bf81c70bc20cc4045410f88c6042a065ca131fa902a60ba801708c605b4085407daae202ea025d2a32f023ee48ac91a723f600a418e82c5115a1252010c43f019619ec3859467019619ec00b843f0d5a0084992966f2e8a2262010c04b037e02a43e78819095a1f24065843f281e19843838021009601f408780bf09124de2087c43f3006503c330894b0cc602540308017300e1a3c03c815d0276019407c40a9819610fca0786610e0e02a425e810a8153032c010843f0e0e2064025807d002e0a4c3f98c8d015204d40ee8617113102a621f940f0cc25574c01867b27ce47043a582730ebe0d4400885470c2e11fc0a6407d90321e0c4bc828b083e09ec1d08335068a02a2025c0cb087e503c33087073006012c0db95f10805012e40c80cb087e503c3308707300628e40cf804b017e1f4430e94930eba057a010c0cb0cf610fca2d9803281e505c087894b0cc2198c00b843f00fa008403284e726d103862cb87090179032e21f80cb019b005caa5840c819710fcaa5870b087e005c070881901961c64c018403261a131426540cb819603843838819087e0a5425e87b102ce198415585e5055e007417e935706e21d7406642af903210fc3d881670cc2101440c843f0f62059c330859d08050aae3838819087e038406582950f62059c33084bd2aba23a4155875d06e90aae00b843f080a1434009883d01990a56aa588e90435032eaa682b9087e0a54070870b095a206438c82ab0e0e5574065970d0372133c25084028197129c06580f304c60dca14ac2ab002e10fc14a89f9087e1c2c00b80e10572206438c829509ea0f3433c807d30060abcae9848108050abe00b843f00821e5c1bb837504c60abc21c81b3072a132a15cc43f06ee0e342c742ab8e16042a070c43f0e0e005c3cb98032aba1c2c40c865f01c20df433c86ff08264de2145c3d3083d079e0f081e7227509d684489df2011097614697dc844f0dfc1238226844b4cd41978449026905a60c681688423146c7e741f7857a005c27c40bb8e1e02ea0f6c4232bae00648de84ca83a311cc2f84053844a014c226406f8cbe01bca0241cb8b3e0f2a0e4cb5507122d420e1c29d193e21a40e48cc7009a072ca2d8ccf038631fc174805f07c1070e0e88c8b0392331c0e5945b199e184443481cd03da324cb80878d038633020f6c1c9198e01340e5945b199e1cd44348611039a1de41d580b706c107460e48cc7009a072ca2d8ccf0e6a21a42be8611039a1f120e5c869009a15f4408861117da5c4463a41c990d215dc2818bed284631d20e1c4fd18e9067e08585a526f105b632f844b0bdd012e8d580be806b00d429a804b26ad055e1e4826b10a904861b688a2822b2d5c6178c4b0782310a089c3f506f612b207ccf5710964da201ccd3f1a2600e469683c1171500e65c580391a7e03e46a080612e2a344a07ccd3f00c203ec2be80f919f20d5c08a884f117616a468940f982da34e440d8d3f022603e467680610386055c689848b0f46067c1fb85c5117634cc4278120833f309c09e41578f065a84b4f877b06fe055c14541219a7e15f403080fb02da34e440d811301f233b43c0837f10f204820b6cd3f00c2146448988c11d2e344a090c16d163104561ab8302822701843ae8cf91a7e044c1ab8d130b5222ec427899681f3018407c8d391346344a07cc2c301f233e41a4837106c903e607c819f1a2503e6161833b02421d7403f881b00c203e468983d906b61e0c0f6837f1a6617840ad95572a0a045458c838f11163fd208ac1db076204520b6c4b318e9054697e827b0c7e0f6414e83930e1e04d41b74147a2e24024255916e81fb588495580bd149e4c4a062c1cb0626)))) (q (q (ReplayFast.packedGroup 6 0x13c16c8029006a580c11a8560805319848c9940f214e00a4231808280630a4c006806d06ee02248b5817522e2429c01890090096027c24b9167099205a2041c52b22d9012e173913b01b6079c027900902ea45c48b986611ef609dc10c916307fa011c07b912d04f6012c387852b0105022602791730a3e429a041d16d08c613040b3406d82ea0034149806d26ea017c0278277011209bc06c8231010503668dd82e5125a406a044c277009e01b402580170e1e0224374821900be05d424c866103c200c414180f11f0e46c48dd8d8307fa0b94482886b020a048c8c580d90a5619c4aaa978482470ecc173838b03da18da082d01b26ea05a40828497099246ca078c21904623f5c7e2890510d621dc41f821e81b3036c38a89d3104102260ba937504d629e2025c2190cc25494346829d2f0a19dc05a804a80db198403694048107020c7eb406d809e271c10c817505020a24b71870f067e013c0f0803104ee01b47b490bd21ea440c7f783fd008e24b407b80d9055901b61bb8175093200c416182e703fa01b443588810a564b74841961923d5020e17296028053013c014406d83c200c49718fd723de4afc84482151cb2020c1fe80472d124d0a034c7070e1e0bda02fcf69214e08c4859404baeba2a6c2ad403593b24912014d1731fae08d4923400d805200d4006801d2455003600691df00be4564117827b234d00d6014804d009e4a9401a922b0eca165c94f4035803a00a601a80290cf2012a014c05f22b23ee401480352546013c95280690dea1c1c387806d0112469c05e8045052609dc078925d11d243a44d9886b10ee20fc10b40f18cb209a43cc819d0c52063a044c00d04f6477a036cfb9001a477c02f9159046a1e6c091922a80d300348ef805f0d1a18cc2da879b1f7200348ef868d0c6616d48d3804500be456401480352546013c952865900d209dc349804d087e02240ce806d0ce615f40b5408980be4564135906280d300d40068a1923bd012e00691df0492275201ac00d0532477a006c00d02ea4a8a006c03524ba003402f915920c600bc72a888110d64d24025403581123ee4034800d00be45648318e55110221ac9a182c300690226831805f22b200a4006825f0caa3954440886b011207e49a191a7046a0b0c027922b25fa0faa034d0e9001a1a7c02f915904be013c952890510d622040f981e4801b418c006804b809e4a92006c37900be456412f865500d243a402591fb01ce003417585cb057e356c3958327234e00747dc879b008a068413b83cb052e131c061843f269d003602591fb00d243a402f9159005a1a7c12f86550d763be491582db03fa24b4438886f126a247c25592a12ae649741c18799301a1b7c006977302824a72006c7610ec60032025c06921d2020c02f9159005a1a7c12f865503c20b4c59c871503fa24b492e886b10ea09dc44d84ab25425744915804b07f64a7443386b90592234c3388043045a469a025c05f22b20b4c59c925d00d243a425592a10306058c074892d04ee0e1414f83790d7648ac0b6816f03824de42ce80f1040a141c2f885eb0c7a4cf43de932707ce3d143fc804a82db00b412f82d3125a1c5434f86bb10ba24ac0b687912a7e4de20b6c65503fa21c449a810f2fa61cf20b1c05f22b2097c0304141858e4de2034c05f22b20b940f9892c80bf017c0b6817123f60504061805f000a48ac33692a502c6469c18e899d114220d403496211f71058e0b1848482e3259c02f416dab9a43a20a0c163053903de04184552c31017e831925d02c6017c951959d1f7254f4874829d0c0205040a7826123bd017e0b6925d04da042407b81a702d2017c7dc95db254a098c24b851f25220b1c94e405f81ee058c02f810d0539058e002804f0e164a8c831829302c609948ef827b2c42162a0b1d22b254a05c492e95cd21d20b74951816305de47ec38a80db04ee418c9899621000e162c13d867b0456477c18d82a92c3105c6951922b20c654f48748149034d05b6a9e90e882d74a7c22e9284807f05ac01f92ab000607fc7dc942b066505ae0ba801d1ef609ac7ea414d89b253ba09dc28d0b5e4292000c25b000104e6bee825d254a14ac874413585960a3416841318926318a08cc6b70919041685991b50a3e46ea07ac16b15e103862b2857d168102a62358692809f013c054407d85f23262027c07d08060384008806f00fa0374230801708ca1e5c387870707fe02bc38585290d6e050c07a93e7017e0cd4027847d14565ef40a48359061e556408540f58022050c00b87970e1e1c1c1ff80e1015e1adc037807d0e16197c3aa8105067205c404a824e80fb01f4070c01700de004444c40bb869a070a059c11b193902a6008806f0cad022e00880dc80fb01bc058407381ea4e72037c07d002201cc0708623035a2074343801700de05d432f808b08b24e7439b932307f202a2045c01100de05d4221407d802201ccaee80a70cbe250c1bb837505da07540d581de80e70014039865f002e06f406995dd014e1a82039c01102ea01bc221801102ea01f4aee806f06ee0c1414e80e10d0e029c05d817d0b7211641b685f30bd604e41d3874d02ea083c1a1873106ea355c18684d1065e04640398fae80df022c32f96112bba05d4008837706ea1cfc05981311aae0b7c3ae899f00dd04c6983882d0a09) (ReplayFast.packedGroup 6 0x606440e944100ee00b4385801708ca4de423e97290d4a16741ef93ed080900b62d984610c4606b49ce4025805a00947bd4079a2e6011e29990a6804f009c149402f903e4472013c02700f2102c014804708c61c2c00b802f016203fc1a1819711f6020696e916d04d6153a03cc00d009e0204385802f00f212a429392dc81030034017804f00f21c3c374870b0a66146c29684a925c2440c25392d680f31c2c452406981aa4912032c89502d231a4a578c72808f1c2c017804f2a9600349bc810b1146019425496e3008e4c32032c70b009e005c017800d26f2042c45184a93006011c240807900ca4da2023c70b0b3a29fa013c00501fa198c38582772556001428b827b004e120c127402782860014023845d0e16198c955851704f65754b10802f12ce009c00b842b02920a8404c81c910760e92023c0050cc64aaca078516805f048c015c001014a4024398802b05860b6c170872904ea411c82a80e70b9601a2015c02f01523d6439880a5201200ac041840b0a4e14cc29681a521063fbc84295d1208e011c04d402f8e62000438590870dea020c20580a5005e402482a80810d3a1a7c29681a520ea40b441990848153020c2cb80b28003013c000908301524222023c44509b900060a580a5201200ac8378693087e004423490891eb2011ca838001208d029605281228167149c84140a5810654f408b402b805602940599083016e411c3b2812f01e6422205bc0a50cc602cc84181ff04b23fbc0968f58816702cca9e80a481673fbc05285971eb204ac0029046814b00ac2be90830b2e02948238f5902563fbc041802b2012196c205802f014a411c1b5836303f615f484180b7210a21ac43b835700220694074833d20de087480d80b312864e54102937881670cf438580bf02924de4ae99574814b01bc000d089003a3d640ba90872012020c205812111d241549a582e110d6042c9bc81a5058e20cc81d8001205900ae01580b30b2e420a015cf59021e00ac8239009046a0132015c10f2012020c7ac802b0166420c0089089026202941618275009a08c497e901a814b05d48439009014a0bf41759055013e40ec3cc86b4826302cc84180110243422404181178a663fba087c0051eb2411c095953d1fdd03ce8c88fee8167048c054c5270107020c84180a91fde013c29590888153081c83140838022418c04184f72011020e84490630106420498f851f1fdd020e831908900524c7c231836d082a3fbc7ac800b136621ac43b80a90a1203cc3968547010601b480d86710cea4a0418d82c10a624d5484286150b2502a62318415000e506c837889b263e3fbc32c903b02ea1c544ce90870a620c6c84284c920ea1a740b991c12035026e19e906e80bf026c0a6405b87765d7a029d3ab00a5012601481c32b4a02ca010c01d004242dc02d805f27a64704144801300921fac3f98246809319ec202823300921ddc9ee405f84360cbc6ab866f079602a202dc13b1fbe05d424884050436016c34291ab271a1d2c4b98b4d026a08a4356805f002e1c3c1e5859f0486043c08b86a304d204c208bc17b02a1043e202821b0f4a5e7425e817b05f5017e3428b4d0e9646ac202821b0d5a017c4a183772f3a16b430c81bf0b420a1a02fc6850d5a08a45a6805b12e61d2c202821b06fe167c1bb979d097a05ec10685ec8093101410d840106fe167c21340218412017c11881210272008400e8048810309a43cc810e80933ef4bd686a8804305d4329823103c608242cb808101d605143548fc1085e14c47da8fbf001a19cc02480210d26250c21f81170a76151c9a988cd10ea4d245218fa8822f14247578f9702de3eda010c231001a3f04383870f080200847578566804308c4383870f080210bc7da80490ce6078c104853b0a8e0f2c2cf80f31f2e1c5408b837900424eb4190878f0d221acc21f84b71f6d008601087b126a63ea446688752691045e1fe811705aa1a7c34e88a10dae3edc46595b1096a103a09cc12104122584153853f02ce058c0b68aa50e0e1c3c41e816a824304e402f81210462056400e8f6c82b305d4118859702b214cc24d8f7082b3126c7f04121841209f40b38533017a1c2c090413980be08c409c85970665017e104813b0b2e05c40bc815900bd05e60ba849b215a14cc8be417182ea457cb1b800c82df1c5425b416b8aaa090c2a381ca827704ec1a0915c82cf21ec349894302d6059c49f816d854e11a4552416790f605ac49f827d0a66059a0b5d2a70a1235a49ee4167854e14f42348fa682c709f40698aa50a6615aa0a0c533090d04a600685150a5a04a496c951d0479048e0279088820b005c274803881ef31cc35f8cca81e31494291860281b720542458d148113013c3294055ac2a19940448293053a0f3402a817f263e00440a4842f0975015602a80c127ad0226044829306ee0bac36983750f5e05d42c98457021503661e6817e811311740ec808905e20224149827705c60764b0a85870a9a06fc320837701b102260ec81790a16022206cc293016a03041f9829c8113530414e40838cc2503a036c6610d2100c600688e9006100a6014804b840e0032000c69f000100c61b6931f01b900a600692ab0051009e8e1827d1f3e491491b91c9208e47dc01383fd008e036c07b4029801a0db41498277001a00c48c9828102ea)) (q (ReplayFast.packedGroup 6 0xda403e403f81c203d201ac0170f2e18aa017c3c902ae2402014c78d2e0100960148025029e005c32e87e4804b0b0c0148031006a00fc01780d32eba38e40818024805f034c1f780010112010c2278045005e457a022c26904ce41aa021c0d307de030c36597750c9900be136802f200500fe018802901a65d7471c81030086011401286cb0002034c01f8f5d093a3f0201fc0010936034c7c2822f007d00960278024808b010c0228235007d0116014803101a601147c5803e808b00c4069975d1c72040c022804f005e0094801404589460002021c0290062010c069800101860b0c02286990d2e128c8cc8f8b2e7501167a98fff202a5c9c8264043820a000201ac0310052034c01a84b9007f034c1f08017007200042768c72806b00c401483db01a6037423a81db08cd00c601883748067157c00b80390002064c639964509e60344635403181a611d40ed975d005226fc71c839d02ea005c0188095050a4f2c13c89d50e2205d405386612a4a01ec3fd9307041d00c6069847503b65d740148e39073a040c0008031050a4f2c13c80ee8063005c069847503b60d0c3048879012e02b2014c0d32eba38e4081801700521d2c018832702ea46acc168399075e04cc0ae8017012a00e400084ed184900c601491ab01a60ebc0e980dc805300a400b9404805305d4319863101a600042da86ad012a2a6c9d884cf01dd009636c831880370094a0f8109004a006c0ba801710f20f4c14992ab04e627543044025800a034c01880d31536042406982ef267a060200dc0d3004a5d7471c801b05de13ec06b81d707ba00a45108221067100a606984fb01ae070454d8029004a005c1d181f1006616e414980dd06aa082c148855f0f3a183c9fb8909111a00d430e823b04e21afc05d40358522000400b834f047e0d341a986f2806705d4955810a806306b423a402f89360002014c0250cc605d400080d3002e0e8c14980dd08ea0ebc0b0855f03ae4eac1ee80290be63694a438a0f053615bc9294029802e034c06e866302c24eac9898009016a017408c847e804b000c00dc0d300a1000600d8005005e006c0379173000200a4041822311d2011a000c0d308ea0a4c0ba802f0062075c0ed80350502447403c802f01a600c47bd804504ee005c0008025018600cc035883110ee562c0559162806b5b8c05c81468063001400d402f83e200cc205802f0062088c0258168806300bc00d8017006654942858001081600a4037817503e20d0c018806501e20202017c0d30066142c205802903e200bc111804b021a02e2017c5b9002e0004069975d0066102c014801b06220d0c0178293016a0ebc9d5847502f602e40e0826b0d02047c0244033801a006c0698175068600bc00b80010fee4de425487110df611dc49789311536035c48788c10382075cc07976d0315006e00d80170066101c33d9793016e016c04f96e3018d00ce00d8017080e034c06e845d02ea00cc059800d0136196c01a80b7002e030c00096e30952040495e4033806a00fc21f801b01a602cc0068017124a19740348fd4803702cc006809b006a029406980dd013e006c7c380331fa6010c7eb82db11be21ac43b80550c8e3f1202ac0d3067a0842021c0d3011500ce00d8035007e034c06e801101a603740598032803701e400d4033887e034c00b84c70251006e059800d0136196c01a80d301ba027c061801b002246ec16d92eb0a36010c0548d82803702cc006809b0cb600cc01a80a501a6037402d809f005e005c06180452eea4bd403582c306921b04418807f10ee006c02a821d0da24af204dc29301a602cc00680b701ba00448b9809f002e14b43f7842f22de00041d7809b119100d605b80d302ea464c01a80cf1cfe506406540cf8a060d7c05240cb8856027a063c079027e31aa052c05b013e00bc21586c102ea029205bc05b0166003404f801702ea54f403480a480bb005c242405b816e031c281805b0166013ca9e805d070d031e02d809f016e013c08980d32eba198c00b893f280a2a2205bc05b03d2027c3318967018d016e28180d301ba157c04f801705260ebc02d81752326101cb71842a80b72d845a88b6700b62dba059c0d32a9a0372054d41b2369029606980ca813f07ac0ba80b12f764912041c09f052610ac0548b7f014a225c00b80390af62e247518411010502a60548293016615f468a40b3802e00e430586dd0afa349434980d31d460ebc2bd40a98856005c01c804d04aa31a45b081db039a0c9408d855f0b0a15c436e932718d631bc3998c6c813f10ac00b803901b6142c1e280cf064a027c68840a581a60eba04fcd1516fe160cb2c81cf140e242c3f0959080f3005c40240698952000201fc0d3007e013412a8c6b16c231a42be83c11fa2161c637403f805e1b040ba8fd4805f00bc00b8039038618440ba8029007e01a41bb8005095e0bfc0524069802e02a4000403f852602d400b8281007e491403495d90402080c0008a9b001209b4388868d04ae0e44910406981a6464a01fc2930502007c00b801d06ea001438889ed2eba287404f402f802e00e431981c30c2200a432e80010cc65b8c04f80690b6a013c474803f005e08c403c40a9af624912052c4af0bea19244748140813718b449f409981de009a041cd250b062e0a03bc317004d00b61b6807708d2) (q (ReplayFast.packedGroup 6 0xf425f842b04fd001e0078541001e0064530800314be004c955847f0c7618cc32187890406575428b8007001600dc11580110036098c19a83ca8037000c955870b05de4cf400d960f0eb212fa00dc027010215b200cc0150092003a009c00f25564c8c12880150496001414080bc801f003c1ba8018801f006c385801300320254149870f00de009c093802300ee1a24343800f00520f2c380875d00f900a603b806f0e160034231803a80471c2cb07875904a5006e38580130032025414987070e1e009c00a93ab0c3a030422d8437065a1d740af81bf0036553402880708037004c00c87070526116c30e870f002a4eac112843680270064037802d2646179c9e5930d002a130c33c806d2aba00a4009877f06ed004e986878d2646005404980410036004c06f8087004620cc99a82b302a9004e21d80130c7100a633c806d02b6009c38583cd06ee0dd40df80290066185c0384019805a0374006802f01264c8c2f393cb04a20054aa68679017a01040518019056e4cf2017c70b01ba0034008954d007500b6013870b049600549918469009e1c04017801d14ae00b43b2806a804b13ac2698024800300c40004039805a0262018c0610bb6020c1a18053007200c41f8813d117e217c04f96c28063018407d85db006201ecb61885b10ba213c421804d0192342c03180151a11014e37a8042807700ec0fa404d838a017a024c24b0335011e38589ce807b0e8c18f403b862614cc01740198e96014a00ac03b06ee0dd400a80050d121a1c01e80190dce011cc0c8197103a188c0d6959500921d5c1e1804d07b901260e8809a808f0124385803d00760dd4bef87ba802b1a2434386e7002a2064023805d06fe0a4c4b987d101820462024c03d0e1600ec1ba97df06ee01bc0138219273a02fc57c81b3035a06e41588623013611cc98380490bd208dc2f54049830e1bb497684a3212100ee01e804930321a2438586e700764c1c03a83ad08521ccc49f840115f2026c23983e9047100ee01e80493032009c01d8164809302c4373803d0d1203742308af9009e1c3c02d801900920e7c045820480931554202403d8e16005c2d9403b870213bc033400d8e16003200cc70f0e161b9c006801500761a2400c8219007a106c57c40198dce1a24343800d002a021406e81370032002414987d10e2602244b9845a80331b9c0068015010a0374344868705261f4400c81b101c62d3412681ae80331b9c0068015010a03741ba829301821f4423584290d121a1c02481a9049a116c197806500320222032c0150092041c0ec817f260e0f3a024c0e5012100ee474808501b9005e01d801708c6161c40e870708024de4757810a8077005c231858d0a8e0f2c01a803b0215005e1bb801108c6165c00680171fb500ae03980f909463f0200bc70706ea000c2cb800d08c601040088653058611743448687087e009c71997c3103a00ac173801726f21b2c1fc822701da5dd411884d9081100ae001802704c60f0c195809b0c9e5ed2006d31f26f21c3c383800d261a4c8c9e5824900ca4d52006c7070e1e54f400888a30526003405397bc801b4de408595d106ee057400682eb00560e6c12380972652012424640658a962a72015c10b26f21fd41518241011a574c06c84ce801b042c9bc80a5001a1fcc3fa878105465becae9945b0b1100360068003060e0bd4bde87fd0b1a4cf449f400d9146042c9bc80a501521ff450684ad0fbe1624032802b001902a608593792ba20f4cbde93cb014f00ac0fa842a80574de408585330a4e110c05380a50055029e152849d094902962ce87492b3e190c2a49617098a05fcae9402b8a360294015849b21190296254849d25ad01ce07c849d26d10006000864a802f005c03940a1800205da04fc0010141026e00b80ae8123005c048408b802e06ea044c01705e5021e00b84cc8107000404340818002054a03fc001099501f6000811080f7000424f4079802e16da035c001281101a600081a2807f000401f406780020a82032c0010331017600b876c80b700042df4055802e26e2028c00113f5013600b878480970004092400f802e003a024c0170c81011e00b82448087000414e403380020772011c017004500c60008b10804b000458a401f80022c4a00dc191002f123c149400181a619940008017003e070c276801b0086007c01289c50a164ef400b81c3068603dc64e8ccb0c4a1f742ab81b4804b010c00f801b0a160d0c6348c7318f200ccb538060803f010c0698017003e1a4c22e8579004a549400d8e390a1605d4000810b13aa4de40778241145e1102012c0050085007e0218005003e00c4330804301a65d7400b837706ea075417380248063010c037801b0062011cae580670fe100c60188042808f010c17e8024806301bc1a180208037006c02380310085006e02480d32eba010c0ba80170526287c1ec80b50aa20b9c00d93cb0fa20dd40ea866113a9006e021829300920f6417f82fd016a287c00b828f06ea0cbc25e801b0266086a00dc043052602d4147801b05fa142c0ba80010b260cfc22e93ab018a03ba024c0d31c7211bc0214031800600c2023c377008707ac06980dd08ba15e40f580b102ea5ef4023850b0085011e2858001002e0e0419186108087005c0e18001009a0e04270804316d5011617c8a7c8087) (ReplayFast.packedGroup 4 0x86001c344800d0012002c31181a900061a1c00798190e0e1c3c1ba82191aae0d9c03c8377000a065c00e8015004e01bc1a1870b0be2011c01a84bd074610b427280010e6e00fc02c808f09b202740258115060222fc42f97f0801f000c201400d801a000c1038402801b00240028011001e003423180030e1629d2008c009001e003423184592d59003eaa5800d801a009c383800900de000c00780a103ee1ffc21e834300421514075400f804e002403783430e16005403480170041003600e800880171c2c00b4009800e005401380030e161bc403384d90089001e01380030e16552cbda40038006009c00a824b000e1c2c22f8293275608640154003800e009c0128003003e136468c4003800e009c077881d00064c8c38586890d0e005c1fc8623035a0dd4383837f065e01fa001c0070006033401c811c8007001c01c867b072e00240018007004e002c34483f901ba0034008831501de20742c3837f07660cd43af400b81ba01dc027954b0012000c385800d062a002c30b810a80172074a6082410b4a0f2c19a805680130ddc1ac84db08a1000e004800314c1002699180070e164aac52f96212626198c0a18011017a0024a0f867b00aa009c077960f0eb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34443 : (runProg 6 (evenMask 217) (s34443,get4 s34443 0) p34443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h38 h42 h70 h76 h84 h86 h88 h96 h104 h106 h116 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34443 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3263 127),(R Z6906 u70 70),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4271 u86 86) u96 96),Z7604,(R (R Z912 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5083 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5856,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z194,Z3517,(R (R Z7016 u70 70) u104 104),Z194⟩,⟨(R u88 Z1156 88),(R Z4522 u96 96),Z7732,(R u88 Z1156 88)⟩,⟨(R Z1922 u102 102),(R (R Z5233 u84 84) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2634 113),(R Z6099 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z480,Z3739,(R Z7154 u104 104),Z480⟩,⟨Z1328,(R (R Z4773 u84 84) u96 96),Z1328,Z1328⟩,⟨Z2121,(R Z5359 u86 86),Z2121,Z2121⟩,⟨(R (R Z2885 u24 24) u52 52),Z6551,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z713,(R (R Z4054 u76 76) u84 84),Z7296,Z713⟩,⟨Z1455,(R (R Z4942 u76 76) u86 86),Z1455,Z1455⟩,⟨Z2260,(R Z5648 u124 124),Z2260,Z2260⟩,⟨(R u127 Z3153 127),Z6764,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R Z6931 u70 70),(R u65 Z32 65)⟩,⟨Z960,Z4320,(R Z7636 u104 104),Z960⟩,⟨Z1787,Z5128,Z1787,Z1787⟩,⟨(R Z2504 u104 104),Z5883,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u38 Z267 38),Z3560,Z7041,(R u38 Z267 38)⟩,⟨Z1236,(R Z4584 u124 124),(R Z7750 u104 104),Z1236⟩,⟨(R u38 Z1939 38),(R (R (R Z5266 u84 84) u96 96) u124 124),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2713 49),Z6194,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3817,Z7186,(R u79 Z557 79)⟩,⟨Z1356,(R Z4851 u96 96),Z1356,Z1356⟩,⟨(R u42 Z2147 42),(R Z5393 u86 86),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u113 Z2946 113),(R Z6635 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4104 u76 76),(R Z7346 u104 104),(R u15 Z737 15)⟩,⟨Z1499,(R Z4990 u76 76),Z1499,Z1499⟩,⟨Z2328,(R Z5727 u96 96),Z2328,Z2328⟩,⟨Z3201,Z6824,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3394,(R Z6971 u70 70),(R Z87 u70 70)⟩,⟨Z1038,Z4370,(R Z7668 u104 104),Z1038⟩,⟨Z1819,Z5154,Z1819,Z1819⟩,⟨(R u113 Z2533 113),(R Z6003 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3619,Z7096,(R u79 Z346 79)⟩,⟨Z1287,Z4684,(R Z7797 u104 104),Z1287⟩,⟨Z2015,(R Z5304 u84 84),Z2015,Z2015⟩,⟨(R u38 Z2769 38),Z6286,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u15 Z620 15),Z3863,Z7227,(R u15 Z620 15)⟩,⟨Z1393,(R Z4892 u124 124),Z1393,Z1393⟩,⟨Z2212,(R Z5416 u86 86),Z2212,Z2212⟩,⟨Z3009,Z6687,Z3009,Z3009⟩⟩,⟨⟨Z758,Z4152,Z7391,Z758⟩,⟨Z1517,(R Z5032 u76 76),Z1517,Z1517⟩,⟨Z2352,Z5764,Z2352,Z2352⟩,⟨Z3221,Z6846,Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z158,Z3458,(R Z6993 u70 70),Z158⟩,⟨Z1084,(R Z4462 u124 124),Z7695,Z1084⟩,⟨(R u116 Z1854 116),(R (R Z5193 u84 84) u86 86),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6066 u70 70),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u1 Z426 1),Z3683,Z7123,(R u1 Z426 1)⟩,⟨Z1306,(R Z4732 u124 124),(R Z7828 u104 104),Z1306⟩,⟨Z2038,(R Z5327 u86 86),Z2038,Z2038⟩,⟨(R u63 Z2826 63),Z6474,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z683,Z3959,Z7256,Z683⟩,⟨Z1409,(R (R (R Z4921 u76 76) u84 84) u86 86),Z1409,Z1409⟩,⟨(R u42 Z2243 42),Z5573,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3075,Z6731,Z3075,Z3075⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4210 u84 84) u96 96),Z7447,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1553,(R (R Z5062 u84 84) u96 96),Z1553,Z1553⟩,⟨Z2377,Z5824,Z2377,Z2377⟩,⟨(R u63 Z3241 63),Z6883,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3267 63),(R (R Z6910 u70 70) u104 104),(R u65 Z20 65)⟩,⟨Z917,(R Z4282 u86 86),(R Z7612 u104 104),Z917⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5087 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2465,(R Z5860 u124 124),Z2465,Z2465⟩⟩,⟨⟨(R u1 Z213 1),Z3524,(R (R Z7021 u70 70) u104 104),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R Z4536 u96 96),Z7736,(R u88 Z1162 88)⟩,⟨(R u38 Z1927 38),(R Z5243 u84 84),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u116 Z2685 116),Z6131,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3759,Z7162,(R (R Z508 u76 76) u106 106)⟩,⟨Z1332,(R Z4781 u84 84),Z1332,Z1332⟩,⟨(R Z2133 u106 106),(R (R Z5363 u86 86) u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u116 Z2896 116),Z6566,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z720,(R Z4062 u76 76),Z7321,Z720⟩,⟨Z1471,(R (R Z4948 u76 76) u86 86),Z1471,Z1471⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5659 u96 96),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3164 127),Z6774,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,(R Z6937 u70 70),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),Z4330,Z7644,(R Z966 u84 84)⟩,⟨Z1796,(R Z5136 u124 124),Z1796,Z1796⟩,⟨(R u49 Z2514 49),Z5915,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3577,Z7047,(R u15 Z309 15)⟩,⟨Z1259,Z4632,Z7755,Z1259⟩,⟨(R u38 Z1943 38),(R Z5274 u84 84),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2731 113),Z6226,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z576,Z3828,Z7193,Z576⟩,⟨Z1370,Z4863,Z1370,Z1370⟩,⟨(R u42 Z2151 42),(R Z5403 u86 86),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u113 Z2955 113),(R Z6651 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4116 u76 76) u124 124),Z7356,(R u79 Z742 79)⟩,⟨Z1503,(R (R Z5006 u76 76) u96 96),Z1503,Z1503⟩,⟨Z2339,(R Z5731 u96 96),Z2339,Z2339⟩,⟨Z3209,Z6829,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3418,(R Z6977 u70 70),(R u1 Z104 1)⟩,⟨Z1048,Z4406,Z7673,Z1048⟩,⟨Z1825,Z5169,Z1825,Z1825⟩,⟨(R u113 Z2537 113),Z6023,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3647,Z7106,(R Z374 u24 24)⟩,⟨Z1292,Z4694,(R Z7802 u104 104),Z1292⟩,⟨(R Z2024 u104 104),(R (R Z5308 u84 84) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2790,Z6311,Z2790,Z2790⟩⟩,⟨⟨Z643,Z3873,Z7234,Z643⟩,⟨Z1397,(R Z4896 u124 124),Z1397,Z1397⟩,⟨Z2219,Z5430,Z2219,Z2219⟩,⟨(R Z3016 u106 106),Z6711,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z762 15),Z4172,(R Z7427 u104 104),(R u15 Z762 15)⟩,⟨Z1521,(R Z5042 u76 76),Z1521,Z1521⟩,⟨(R u38 Z2357 38),Z5774,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3225,Z6855,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z162,Z3467,(R Z6997 u70 70),Z162⟩,⟨Z1094,Z4482,(R Z7705 u104 104),Z1094⟩,⟨(R u116 Z1864 116),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2574 113),(R (R Z6075 u70 70) u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3703,(R Z7130 u104 104),(R u65 Z441 65)⟩,⟨Z1316,(R (R Z4740 u76 76) u96 96),Z7838,Z1316⟩,⟨(R u38 Z2042 38),(R Z5335 u86 86),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2841 127),(R Z6507 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z690,Z3990,Z7270,Z690⟩,⟨Z1413,(R (R Z4927 u76 76) u84 84),Z1413,Z1413⟩,⟨Z2248,(R Z5582 u124 124),Z2248,Z2248⟩,⟨(R Z3093 u52 52),(R Z6741 u104 104),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4248 u84 84) u124 124),Z7459,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5068 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2395 u102 102) u106 106),Z5828,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),(R Z6890 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3271 63),(R Z6916 u70 70),(R u65 Z24 65)⟩,⟨Z934,(R Z4296 u86 86),(R Z7617 u104 104),Z934⟩,⟨(R u42 (R u38 Z1730 38) 42),Z5103,(R u42 (R u38 Z1730 38) 42),(R u42 (R u38 Z1730 38) 42)⟩,⟨Z2478,(R Z5864 u124 124),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z238 65),Z3536,(R Z7027 u70 70),(R u65 Z238 65)⟩,⟨(R u88 Z1218 88),(R (R Z4546 u96 96) u124 124),(R Z7741 u104 104),(R u88 Z1218 88)⟩,⟨(R u38 Z1931 38),(R (R Z5247 u84 84) u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),Z6150,(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩⟩,⟨⟨Z512,Z3763,Z7169,Z512⟩,⟨Z1336,(R (R Z4788 u86 86) u96 96),Z1336,Z1336⟩,⟨(R u42 Z2139 42),(R (R Z5369 u86 86) u96 96),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z2912,(R Z6603 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z726 15),(R Z4074 u76 76),Z7333,(R u15 Z726 15)⟩,⟨Z1482,(R (R Z4968 u76 76) u96 96),Z1482,Z1482⟩,⟨(R (R Z2293 u76 76) u124 124),Z5668,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3177,Z6783,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R Z6942 u70 70),(R u1 Z43 1)⟩,⟨Z973,Z4348,Z7648,Z973⟩,⟨Z1808,(R Z5142 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2525 113),Z5947,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3598,Z7058,(R u79 Z328 79)⟩,⟨Z1265,(R Z4642 u124 124),Z7762,Z1265⟩,⟨(R u38 Z1949 38),(R Z5288 u84 84),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u113 Z2739 113),Z6250,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z585,Z3832,Z7198,Z585⟩,⟨Z1377,Z4878,Z1377,Z1377⟩,⟨(R u42 Z2155 42),(R Z5407 u86 86),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z2965,Z6667,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z747 79),(R Z4128 u86 86),(R Z7363 u104 104),(R u79 Z747 79)⟩,⟨Z1509,(R (R Z5011 u76 76) u96 96),Z1509,Z1509⟩,⟨Z2343,(R (R Z5741 u96 96) u124 124),Z2343,Z2343⟩,⟨Z3213,Z6837,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3436,(R Z6982 u70 70),(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),Z4422,Z7681,(R Z1070 u86 86)⟩,⟨Z1833,Z5179,Z1833,Z1833⟩,⟨(R u49 Z2546 49),(R Z6038 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z379 u24 24),Z3661,Z7112,(R Z379 u24 24)⟩,⟨Z1296,Z4708,Z7810,Z1296⟩,⟨Z2029,(R (R Z5312 u84 84) u124 124),Z2029,Z2029⟩,⟨(R (R Z2803 u86 86) u102 102),Z6342,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z648 79),Z3878,Z7243,(R u79 Z648 79)⟩,⟨Z1401,(R (R Z4904 u76 76) u84 84),Z1401,Z1401⟩,⟨Z2230,Z5520,Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R Z6716 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4184 u124 124),Z7434,(R u15 Z766 15)⟩,⟨Z1532,(R Z5046 u76 76),Z1532,Z1532⟩,⟨(R u42 Z2361 42),Z5779,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3229,(R Z6864 u104 104),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z174,Z3493,(R Z7007 u70 70),Z174⟩,⟨(R Z1098 u24 24),Z4496,(R Z7714 u104 104),(R Z1098 u24 24)⟩,⟨Z1897,(R (R Z5203 u84 84) u86 86),Z1897,Z1897⟩,⟨Z2594,(R Z6082 u70 70),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z450 65),Z3716,Z7135,(R u65 Z450 65)⟩,⟨Z1320,(R (R Z4749 u76 76) u124 124),Z7848,Z1320⟩,⟨(R u38 Z2046 38),(R Z5339 u86 86),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2850 127),Z6535,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z695,Z4020,(R Z7276 u104 104),Z695⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z4934 u76 76) u84 84),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2252,(R Z5604 u96 96),Z2252,Z2252⟩,⟨(R Z3097 u52 52),Z6746,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z864,(R Z4258 u86 86),Z7481,Z864⟩,⟨(R Z1627 u24 24),(R Z5072 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5833 u124 124),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3252 127),(R Z6895 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3292 127),(R Z6922 u70 70),(R u65 Z28 65)⟩,⟨Z939,(R (R Z4306 u86 86) u124 124),Z7626,Z939⟩,⟨(R Z1762 u106 106),Z5114,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2496,(R Z5869 u124 124),Z2496,Z2496⟩⟩,⟨⟨Z261,Z3542,(R Z7033 u70 70),Z261⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4560,Z7746,(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u38 Z1935 38),(R (R Z5260 u84 84) u96 96),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2701 49),Z6163,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3773,Z7177,(R u79 Z550 79)⟩,⟨Z1340,(R Z4796 u86 86),Z1340,Z1340⟩,⟨(R u42 Z2143 42),(R Z5374 u86 86),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u49 Z2930 49),Z6615,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4090 u76 76),Z7341,(R u15 Z731 15)⟩,⟨Z1494,(R Z4983 u76 76),Z1494,Z1494⟩,⟨Z2318,(R Z5709 u96 96),Z2318,Z2318⟩,⟨Z3195,Z6817,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3372,(R Z6961 u70 70),(R u65 Z65 65)⟩,⟨(R (R Z996 u24 24) u52 52),Z4360,Z7655,(R (R Z996 u24 24) u52 52)⟩,⟨Z1814,(R Z5147 u96 96),Z1814,Z1814⟩,⟨(R u113 Z2529 113),Z5966,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3615,Z7067,(R u79 Z340 79)⟩,⟨Z1282,Z4674,Z7770,Z1282⟩,⟨Z1983,(R Z5299 u84 84),Z1983,Z1983⟩,⟨Z2750,Z6270,Z2750,Z2750⟩⟩,⟨⟨Z589,Z3854,Z7217,Z589⟩,⟨Z1388,Z4882,Z1388,Z1388⟩,⟨(R u42 Z2162 42),(R Z5412 u86 86),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u42 Z2981 42),Z6682,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u79 Z751 79),Z4142,(R Z7381 u104 104),(R u79 Z751 79)⟩,⟨Z1513,(R Z5017 u76 76),Z1513,Z1513⟩,⟨Z2348,(R (R Z5748 u96 96) u124 124),Z2348,Z2348⟩,⟨Z3217,(R Z6841 u104 104),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,(R Z6987 u70 70),(R u65 Z129 65)⟩,⟨Z1075,Z4446,Z7688,Z1075⟩,⟨(R u116 Z1847 116),Z5183,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2550 49),(R Z6058 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z406,Z3675,Z7117,Z406⟩,⟨Z1302,(R Z4716 u124 124),(R Z7822 u104 104),Z1302⟩,⟨(R u38 Z2034 38),(R (R Z5316 u86 86) u96 96),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z2808 63),Z6430,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z659 79),Z3882,(R Z7250 u104 104),(R u79 Z659 79)⟩,⟨Z1405,(R Z4915 u76 76),Z1405,Z1405⟩,⟨Z2238,(R Z5541 u96 96),Z2238,Z2238⟩,⟨(R u127 Z3061 127),(R (R Z6724 u70 70) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4191 u84 84) u86 86),Z7443,(R u79 Z788 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5054 u76 76) u124 124),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u42 (R u38 Z2365 38) 42),Z5783,(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,⟨(R u63 Z3235 63),Z6870,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3500,(R Z7011 u70 70),(R Z190 u84 84)⟩,⟨Z1141,(R Z4508 u124 124),Z7723,Z1141⟩,⟨Z1917,(R (R Z5207 u84 84) u86 86),Z1917,Z1917⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6087 u70 70),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨Z471,Z3733,(R Z7145 u104 104),Z471⟩,⟨Z1324,Z4762,Z1324,Z1324⟩,⟨Z2083,(R Z5349 u86 86),Z2083,Z2083⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6541 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z704,Z4036,Z7286,Z704⟩,⟨Z1447,(R (R Z4938 u76 76) u86 86),Z1447,Z1447⟩,⟨(R u42 Z2256 42),Z5627,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u63 Z3128 63),Z6753,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z887,(R Z4266 u86 86),Z7587,Z887⟩,⟨(R Z1631 u24 24),(R (R Z5077 u86 86) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5837 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6900 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3264,(R Z6907 u70 70),(R u1 Z14 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4272 u86 86) u96 96),(R Z7605 u104 104),(R (R Z913 u84 84) u86 86)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5084 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5857,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3519,(R (R Z7017 u70 70) u104 104),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),(R Z4524 u96 96),Z7733,(R u88 Z1158 88)⟩,⟨Z1923,(R Z5235 u84 84),Z1923,Z1923⟩,⟨(R u113 Z2635 113),Z6106,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z491,Z3741,(R Z7156 u104 104),Z491⟩,⟨Z1329,(R Z4774 u84 84),Z1329,Z1329⟩,⟨Z2122,(R Z5360 u86 86),Z2122,Z2122⟩,⟨(R u116 Z2886 116),Z6555,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z716,(R (R Z4056 u76 76) u84 84),Z7297,Z716⟩,⟨Z1456,(R (R Z4944 u76 76) u86 86),Z1456,Z1456⟩,⟨Z2261,(R Z5653 u96 96),Z2261,Z2261⟩,⟨(R u127 Z3154 127),Z6768,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3318,(R Z6934 u70 70),(R u65 Z34 65)⟩,⟨Z961,Z4322,Z7638,Z961⟩,⟨Z1788,Z5132,Z1788,Z1788⟩,⟨(R Z2505 u104 104),Z5903,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨Z268,Z3561,Z7042,Z268⟩,⟨Z1247,Z4588,(R Z7752 u104 104),Z1247⟩,⟨(R u38 Z1940 38),(R (R Z5267 u84 84) u96 96),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2718 49),(R Z6206 u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z562 u76 76),Z3823,Z7190,(R Z562 u76 76)⟩,⟨Z1364,(R Z4855 u96 96),Z1364,Z1364⟩,⟨(R u42 Z2148 42),(R Z5394 u86 86),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u113 Z2947 113),(R Z6636 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4106 u76 76),Z7348,(R u15 Z738 15)⟩,⟨Z1500,(R (R Z5000 u76 76) u124 124),Z1500,Z1500⟩,⟨Z2329,(R Z5728 u96 96),Z2329,Z2329⟩,⟨Z3202,Z6825,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z88,Z3395,(R Z6972 u70 70),Z88⟩,⟨Z1044,(R Z4378 u96 96),(R Z7669 u104 104),Z1044⟩,⟨Z1820,Z5166,Z1820,Z1820⟩,⟨(R u113 Z2534 113),Z6007,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z353,Z3620,Z7097,Z353⟩,⟨Z1288,(R Z4686 u124 124),(R Z7798 u104 104),Z1288⟩,⟨Z2016,(R (R Z5305 u84 84) u124 124),Z2016,Z2016⟩,⟨(R u38 Z2773 38),Z6290,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u15 Z621 15),Z3864,Z7228,(R u15 Z621 15)⟩,⟨Z1394,Z4893,Z1394,Z1394⟩,⟨Z2214,(R (R Z5417 u86 86) u124 124),Z2214,Z2214⟩,⟨(R (R Z3012 u106 106) u124 124),Z6695,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z759 15),Z4158,(R Z7416 u104 104),(R u15 Z759 15)⟩,⟨Z1518,(R Z5033 u76 76),Z1518,Z1518⟩,⟨(R u42 (R u38 Z2353 38) 42),Z5765,(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,⟨Z3222,Z6847,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z159,Z3460,(R (R Z6994 u70 70) u104 104),Z159⟩,⟨Z1085,(R Z4464 u124 124),Z7696,Z1085⟩,⟨(R u116 Z1858 116),(R (R Z5194 u84 84) u86 86),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6070 u70 70),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3684,Z7126,(R u65 Z434 65)⟩,⟨Z1307,(R Z4733 u76 76),(R Z7832 u104 104),Z1307⟩,⟨Z2039,(R Z5328 u86 86),Z2039,Z2039⟩,⟨(R u127 Z2834 127),Z6476,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z685,Z3978,(R Z7258 u104 104),Z685⟩,⟨Z1410,(R (R Z4923 u76 76) u84 84),Z1410,Z1410⟩,⟨(R u42 Z2245 42),(R Z5575 u124 124),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3084,Z6736,Z3084,Z3084⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4212 u84 84) u96 96),Z7448,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5063 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2378,Z5825,Z2378,Z2378⟩,⟨(R u63 Z3242 63),(R Z6884 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3268 63),(R Z6912 u70 70),(R u65 Z21 65)⟩,⟨Z922,(R Z4284 u86 86),(R Z7613 u104 104),Z922⟩,⟨Z1712,Z5088,Z1712,Z1712⟩,⟨Z2475,Z5861,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z232 65),Z3527,(R Z7023 u70 70),(R u65 Z232 65)⟩,⟨Z1168,(R Z4538 u96 96),Z7737,Z1168⟩,⟨(R u38 Z1928 38),(R Z5244 u84 84),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R u116 Z2694 116) u124 124),Z6139,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3760,Z7163,(R (R Z509 u76 76) u106 106)⟩,⟨Z1333,(R (R Z4782 u84 84) u124 124),Z1333,Z1333⟩,⟨(R Z2134 u106 106),(R (R Z5365 u86 86) u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6567,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4066 u76 76),(R Z7325 u104 104),(R Z721 u70 70)⟩,⟨Z1478,(R (R Z4949 u76 76) u86 86),Z1478,Z1478⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5660 u96 96),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3165 127),Z6777,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3327,(R Z6938 u70 70),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),Z4338,(R Z7645 u104 104),(R Z967 u84 84)⟩,⟨Z1797,Z5137,Z1797,Z1797⟩,⟨(R u49 Z2515 49),Z5931,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3589,Z7048,(R u15 Z315 15)⟩,⟨Z1260,Z4634,Z7758,Z1260⟩,⟨(R u38 Z1944 38),(R (R Z5275 u84 84) u124 124),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2732 113),Z6234,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z579,Z3829,Z7194,Z579⟩,⟨Z1371,Z4864,Z1371,Z1371⟩,⟨(R u42 Z2152 42),(R Z5404 u86 86),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u113 Z2956 113),Z6654,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4122 u84 84),Z7357,(R u79 Z743 79)⟩,⟨Z1504,(R (R Z5008 u76 76) u96 96),Z1504,Z1504⟩,⟨Z2340,(R Z5738 u96 96),Z2340,Z2340⟩,⟨Z3210,Z6830,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,(R Z6978 u70 70),(R u65 Z115 65)⟩,⟨Z1063,(R Z4414 u124 124),Z7674,Z1063⟩,⟨Z1827,(R Z5170 u124 124),Z1827,Z1827⟩,⟨(R u113 Z2538 113),(R Z6030 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3649,Z7108,(R Z376 u24 24)⟩,⟨Z1293,Z4696,Z7804,Z1293⟩,⟨(R Z2025 u104 104),(R Z5309 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2800 u102 102),(R Z6322 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z645 79),Z3874,Z7236,(R u79 Z645 79)⟩,⟨Z1398,Z4897,Z1398,Z1398⟩,⟨Z2223,Z5499,Z2223,Z2223⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6713 u70 70),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z763 15),Z4174,Z7429,(R u15 Z763 15)⟩,⟨Z1522,(R Z5043 u76 76),Z1522,Z1522⟩,⟨Z2358,Z5775,Z2358,Z2358⟩,⟨Z3226,(R Z6856 u104 104),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z164,Z3488,(R Z6999 u70 70),Z164⟩,⟨Z1095,Z4484,Z7706,Z1095⟩,⟨(R Z1866 u104 104),(R (R Z5198 u84 84) u86 86),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2575 113),(R (R Z6076 u70 70) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3706,Z7131,(R u65 Z446 65)⟩,⟨Z1317,(R Z4743 u76 76),Z7842,Z1317⟩,⟨(R u38 Z2043 38),(R Z5336 u86 86),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z2846 127),Z6514,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z691,Z4000,(R Z7272 u104 104),Z691⟩,⟨Z1414,(R (R Z4929 u76 76) u84 84),Z1414,Z1414⟩,⟨Z2249,(R Z5584 u124 124),Z2249,Z2249⟩,⟨Z3094,Z6742,Z3094,Z3094⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4254 u86 86),(R Z7469 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5069 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5830 u124 124),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),(R Z6891 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3272 63),(R Z6917 u70 70),(R u65 Z25 65)⟩,⟨Z935,(R Z4298 u86 86),Z7622,Z935⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5104 u96 96),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2479,Z5865,Z2479,Z2479⟩⟩,⟨⟨(R u65 Z239 65),Z3538,(R Z7029 u70 70),(R u65 Z239 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z4548 u96 96) u124 124),Z7742,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u38 Z1932 38),(R Z5255 u84 84),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),Z6151,(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩⟩,⟨⟨(R u15 Z518 15),Z3764,Z7172,(R u15 Z518 15)⟩,⟨Z1337,(R Z4789 u86 86),Z1337,Z1337⟩,⟨(R u42 Z2140 42),(R (R Z5370 u86 86) u96 96),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u49 Z2920 49),Z6610,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4076 u76 76),(R Z7336 u104 104),(R u15 Z727 15)⟩,⟨Z1483,(R Z4975 u76 76),Z1483,Z1483⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5693,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3186,(R Z6786 u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R Z6944 u70 70),(R u1 Z45 1)⟩,⟨Z978,Z4352,Z7650,Z978⟩,⟨Z1809,(R Z5144 u96 96),Z1809,Z1809⟩,⟨(R u113 Z2526 113),(R Z5954 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3602,(R Z7061 u104 104),(R u79 Z331 79)⟩,⟨Z1267,(R Z4644 u124 124),Z7764,Z1267⟩,⟨(R u38 Z1950 38),(R Z5289 u84 84),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2743 113),Z6254,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z586,Z3842,Z7200,Z586⟩,⟨Z1381,Z4879,Z1381,Z1381⟩,⟨(R u42 Z2156 42),(R Z5409 u86 86),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u42 Z2968 42),Z6671,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u79 Z748 79),Z4130,(R Z7370 u104 104),(R u79 Z748 79)⟩,⟨Z1510,(R Z5013 u76 76),Z1510,Z1510⟩,⟨Z2344,(R Z5742 u96 96),Z2344,Z2344⟩,⟨Z3214,Z6838,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,(R Z6984 u70 70),(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R Z4426 u96 96),Z7683,(R Z1071 u86 86)⟩,⟨Z1836,Z5180,Z1836,Z1836⟩,⟨(R u49 Z2547 49),(R Z6042 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3665,Z7113,(R u88 Z385 88)⟩,⟨Z1297,Z4710,Z7813,Z1297⟩,⟨(R u38 Z2031 38),(R Z5313 u86 86),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6410,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z656 79),Z3879,Z7246,(R u79 Z656 79)⟩,⟨Z1402,(R (R Z4905 u76 76) u86 86),Z1402,Z1402⟩,⟨Z2235,(R Z5530 u124 124),Z2235,Z2235⟩,⟨(R u63 Z3037 63),(R Z6719 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4186,(R Z7437 u104 104),(R u15 Z767 15)⟩,⟨Z1533,(R Z5047 u76 76),Z1533,Z1533⟩,⟨(R u38 Z2362 38),Z5780,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3232 63),(R Z6865 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z180,Z3495,(R Z7008 u70 70),Z180⟩,⟨(R Z1100 u24 24),Z4498,(R Z7716 u104 104),(R Z1100 u24 24)⟩,⟨Z1911,(R (R Z5204 u84 84) u86 86),Z1911,Z1911⟩,⟨(R u49 Z2610 49),(R Z6083 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3718,Z7136,(R u65 Z452 65)⟩,⟨Z1321,(R Z4751 u84 84),Z7851,Z1321⟩,⟨Z2047,(R Z5340 u86 86),Z2047,Z2047⟩,⟨(R u127 Z2852 127),Z6537,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z696,Z4028,(R Z7277 u104 104),Z696⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z4935 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u42 Z2253 42),(R Z5605 u96 96),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3124,Z6747,Z3124,Z3124⟩⟩,⟨⟨Z875,(R Z4259 u86 86),Z7484,Z875⟩,⟨(R Z1628 u24 24),(R Z5073 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2400 u102 102) u106 106),Z5834,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),(R Z6896 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 Z3293 127),(R (R Z6925 u70 70) u104 104),(R u65 Z29 65)⟩,⟨Z940,(R (R Z4308 u86 86) u124 124),Z7629,Z940⟩,⟨(R (R Z1763 u102 102) u106 106),Z5115,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2501 u104 104),Z5870,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u38 Z262 38),Z3553,(R Z7036 u70 70),(R u38 Z262 38)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4570,Z7747,(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u38 Z1936 38),(R (R Z5262 u84 84) u96 96),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2705 49),Z6167,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3774,Z7178,(R u79 Z551 79)⟩,⟨Z1341,(R (R Z4797 u86 86) u124 124),Z1341,Z1341⟩,⟨(R u42 Z2144 42),(R Z5378 u86 86),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u49 Z2932 49),Z6627,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4092 u76 76),Z7342,(R u15 Z732 15)⟩,⟨Z1495,(R Z4987 u76 76),Z1495,Z1495⟩,⟨Z2319,(R Z5712 u96 96),Z2319,Z2319⟩,⟨Z3196,Z6818,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3378,(R (R Z6964 u70 70) u104 104),(R u65 Z69 65)⟩,⟨Z1023,(R Z4362 u124 124),(R Z7660 u104 104),Z1023⟩,⟨Z1815,Z5149,Z1815,Z1815⟩,⟨(R u113 Z2530 113),Z5986,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3616,Z7071,(R u79 Z341 79)⟩,⟨Z1283,Z4676,(R Z7777 u104 104),Z1283⟩,⟨Z1989,(R (R Z5301 u84 84) u124 124),Z1989,Z1989⟩,⟨Z2753,Z6274,Z2753,Z2753⟩⟩,⟨⟨Z590,Z3858,(R Z7220 u104 104),Z590⟩,⟨Z1389,Z4889,Z1389,Z1389⟩,⟨Z2189,(R (R Z5413 u86 86) u124 124),Z2189,Z2189⟩,⟨(R u42 Z2984 42),Z6683,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u79 Z752 79),Z4144,(R Z7382 u104 104),(R u79 Z752 79)⟩,⟨Z1514,(R (R Z5019 u76 76) u124 124),Z1514,Z1514⟩,⟨(R u42 Z2349 42),(R (R Z5750 u96 96) u124 124),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3218,Z6842,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3454,(R Z6988 u70 70),(R u65 Z130 65)⟩,⟨Z1081,Z4452,Z7689,Z1081⟩,⟨Z1848,Z5186,Z1848,Z1848⟩,⟨(R u49 Z2551 49),(R Z6059 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3677,Z7118,(R u1 Z414 1)⟩,⟨Z1303,Z4718,(R Z7823 u104 104),Z1303⟩,⟨Z2035,(R Z5317 u86 86),Z2035,Z2035⟩,⟨(R u63 Z2811 63),Z6443,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z660 79),Z3883,Z7251,(R u79 Z660 79)⟩,⟨Z1406,(R Z4917 u76 76),Z1406,Z1406⟩,⟨Z2240,(R Z5549 u124 124),Z2240,Z2240⟩,⟨(R u127 Z3062 127),(R Z6726 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4194 u84 84),Z7444,(R u79 Z793 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5057 u84 84) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u42 (R u38 Z2366 38) 42),(R Z5784 u124 124),(R u42 (R u38 Z2366 38) 42),(R u42 (R u38 Z2366 38) 42)⟩,⟨(R u63 Z3237 63),Z6873,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3505,(R Z7012 u70 70),(R (R Z191 u76 76) u84 84)⟩,⟨Z1142,Z4510,Z7725,Z1142⟩,⟨(R Z1918 u102 102),(R (R Z5224 u84 84) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6094 u70 70),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u42 Z472 42),Z3735,Z7146,(R u42 Z472 42)⟩,⟨Z1325,Z4764,Z1325,Z1325⟩,⟨(R u42 Z2084 42),(R (R Z5350 u86 86) u124 124),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6543 u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z707,Z4040,Z7288,Z707⟩,⟨Z1452,(R (R Z4939 u76 76) u86 86),Z1452,Z1452⟩,⟨(R u42 Z2257 42),Z5628,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u63 Z3140 63),(R Z6757 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z888,(R Z4268 u86 86),(R Z7590 u104 104),Z888⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5078 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5853,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6901 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3265 63),(R Z6908 u70 70),(R u1 Z18 1)⟩,⟨(R Z914 u84 84),(R Z4274 u86 86),Z7607,(R Z914 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5085 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5858 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3521,(R (R Z7018 u70 70) u104 104),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R Z4530 u96 96),(R Z7734 u104 104),(R u88 Z1159 88)⟩,⟨(R u38 Z1925 38),(R (R Z5236 u84 84) u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2636 113),Z6127,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z502,Z3756,(R Z7157 u104 104),Z502⟩,⟨Z1330,(R Z4776 u84 84),Z1330,Z1330⟩,⟨(R Z2130 u106 106),(R (R Z5361 u86 86) u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u88 Z2889 88),Z6562,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4058 u76 76) u86 86),(R Z7300 u104 104),(R Z718 u70 70)⟩,⟨Z1464,(R (R Z4946 u76 76) u86 86),Z1464,Z1464⟩,⟨Z2262,(R Z5655 u96 96),Z2262,Z2262⟩,⟨(R u127 Z3162 127),Z6769,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3323,(R Z6935 u70 70),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R Z4326 u96 96),Z7641,(R Z964 u84 84)⟩,⟨Z1789,Z5134,Z1789,Z1789⟩,⟨(R u49 Z2509 49),Z5907,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z300,Z3572,Z7043,Z300⟩,⟨Z1256,Z4628,(R Z7753 u104 104),Z1256⟩,⟨(R u38 Z1941 38),(R Z5272 u84 84),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2719 49),(R Z6207 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z568,Z3826,Z7191,Z568⟩,⟨Z1366,(R (R Z4857 u96 96) u124 124),Z1366,Z1366⟩,⟨(R u42 Z2149 42),(R (R Z5395 u86 86) u124 124),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u113 Z2952 113),(R Z6639 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4108 u76 76),Z7351,(R u15 Z739 15)⟩,⟨Z1501,(R (R Z5002 u76 76) u96 96),Z1501,Z1501⟩,⟨Z2330,(R Z5729 u96 96),Z2330,Z2330⟩,⟨Z3203,Z6827,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3397,(R Z6974 u70 70),(R u1 Z91 1)⟩,⟨Z1045,(R Z4380 u96 96),(R Z7671 u104 104),Z1045⟩,⟨Z1822,Z5167,Z1822,Z1822⟩,⟨(R u113 Z2535 113),Z6010,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z357,Z3642,(R Z7100 u104 104),Z357⟩,⟨Z1290,(R Z4688 u124 124),(R Z7799 u104 104),Z1290⟩,⟨Z2019,(R Z5306 u84 84),Z2019,Z2019⟩,⟨Z2775,Z6307,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z622 15),Z3866,(R Z7231 u104 104),(R u15 Z622 15)⟩,⟨Z1395,Z4894,Z1395,Z1395⟩,⟨Z2217,Z5418,Z2217,Z2217⟩,⟨(R (R Z3014 u106 106) u124 124),Z6699,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z760 15),Z4160,Z7423,(R u15 Z760 15)⟩,⟨Z1519,(R (R Z5034 u76 76) u124 124),Z1519,Z1519⟩,⟨(R u42 Z2355 42),(R Z5766 u124 124),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3223,(R Z6849 u104 104),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z160,Z3462,(R Z6995 u70 70),Z160⟩,⟨Z1086,(R Z4470 u96 96),(R Z7698 u104 104),Z1086⟩,⟨Z1859,(R (R Z5195 u84 84) u86 86),Z1859,Z1859⟩,⟨(R u113 Z2572 113),(R Z6071 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3686,Z7127,(R u65 Z437 65)⟩,⟨Z1308,(R (R Z4734 u76 76) u84 84),Z7835,Z1308⟩,⟨Z2040,(R (R Z5329 u86 86) u96 96),Z2040,Z2040⟩,⟨(R u127 Z2837 127),Z6494,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z688,Z3980,Z7263,Z688⟩,⟨Z1411,(R (R Z4924 u76 76) u84 84),Z1411,Z1411⟩,⟨(R u42 Z2246 42),Z5577,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3087,Z6737,Z3087,Z3087⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4230 u84 84),Z7449,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5065 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2384,(R Z5826 u124 124),Z2384,Z2384⟩,⟨(R u63 Z3244 63),(R Z6886 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3269 63),(R Z6913 u70 70),(R u65 Z22 65)⟩,⟨Z923,(R Z4290 u86 86),(R Z7614 u104 104),Z923⟩,⟨(R u42 (R u38 Z1723 38) 42),Z5090,(R u42 (R u38 Z1723 38) 42),(R u42 (R u38 Z1723 38) 42)⟩,⟨Z2476,(R Z5862 u124 124),Z2476,Z2476⟩⟩,⟨⟨(R u65 Z233 65),Z3528,(R Z7025 u70 70),(R u65 Z233 65)⟩,⟨Z1171,(R Z4540 u96 96),Z7739,Z1171⟩,⟨(R u38 Z1929 38),(R (R Z5245 u84 84) u124 124),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),(R Z6143 u104 104),(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩⟩,⟨⟨(R Z510 u106 106),Z3761,Z7165,(R Z510 u106 106)⟩,⟨Z1334,(R Z4785 u86 86),Z1334,Z1334⟩,⟨Z2135,(R (R Z5367 u86 86) u96 96),Z2135,Z2135⟩,⟨(R u88 Z2900 88),Z6582,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4070 u76 76),Z7331,(R Z722 u70 70)⟩,⟨Z1479,(R (R (R Z4950 u76 76) u86 86) u124 124),Z1479,Z1479⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z5661 u96 96) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3166 127),Z6781,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3335,(R (R Z6939 u70 70) u104 104),(R u1 Z41 1)⟩,⟨Z969,Z4340,Z7646,Z969⟩,⟨Z1798,(R Z5138 u96 96),Z1798,Z1798⟩,⟨(R u49 Z2518 49),Z5935,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3591,Z7051,(R u15 Z318 15)⟩,⟨Z1262,Z4636,Z7759,Z1262⟩,⟨(R u38 Z1946 38),(R Z5276 u84 84),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u113 Z2733 113),Z6242,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z580,Z3830,(R Z7195 u104 104),Z580⟩,⟨Z1375,Z4865,Z1375,Z1375⟩,⟨(R u42 Z2153 42),(R Z5405 u86 86),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u113 Z2958 113),Z6655,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4124 u84 84),Z7360,(R u79 Z744 79)⟩,⟨Z1506,(R (R Z5009 u76 76) u96 96),Z1506,Z1506⟩,⟨Z2341,(R Z5739 u96 96),Z2341,Z2341⟩,⟨Z3211,(R Z6832 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3433,(R Z6980 u70 70),(R u65 Z116 65)⟩,⟨Z1064,(R Z4416 u124 124),Z7677,Z1064⟩,⟨Z1829,Z5171,Z1829,Z1829⟩,⟨(R u113 Z2540 113),(R Z6031 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3651,Z7110,(R Z377 u24 24)⟩,⟨Z1294,Z4700,Z7807,Z1294⟩,⟨(R Z2027 u104 104),(R (R Z5310 u84 84) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2801 u86 86),Z6330,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z646 79),Z3875,Z7237,(R u79 Z646 79)⟩,⟨Z1399,Z4898,Z1399,Z1399⟩,⟨Z2224,Z5509,Z2224,Z2224⟩,⟨Z3018,(R Z6714 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z764 15),Z4176,Z7432,(R u15 Z764 15)⟩,⟨Z1525,(R Z5044 u76 76),Z1525,Z1525⟩,⟨(R u42 (R u38 Z2359 38) 42),(R Z5777 u124 124),(R u42 (R u38 Z2359 38) 42),(R u42 (R u38 Z2359 38) 42)⟩,⟨Z3227,Z6861,Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z165,Z3489,(R Z7000 u70 70),Z165⟩,⟨Z1096,Z4490,Z7710,Z1096⟩,⟨Z1871,(R (R Z5200 u84 84) u86 86),Z1871,Z1871⟩,⟨(R u113 Z2576 113),(R Z6078 u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3708,Z7132,(R u65 Z447 65)⟩,⟨Z1318,(R Z4745 u76 76),Z7844,Z1318⟩,⟨(R u38 Z2044 38),(R Z5337 u86 86),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2847 127),Z6519,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z693,Z4002,(R Z7273 u104 104),Z693⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z4931 u76 76) u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2250,(R Z5586 u124 124),Z2250,Z2250⟩,⟨(R Z3095 u52 52),Z6743,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4255 u86 86),(R Z7472 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5070 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2397 u106 106),Z5831,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3250 127),(R Z6893 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3273 63),(R Z6920 u70 70),(R u65 Z26 65)⟩,⟨Z937,(R Z4300 u86 86),Z7623,Z937⟩,⟨(R (R Z1760 u102 102) u106 106),Z5112,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2492,(R Z5866 u124 124),Z2492,Z2492⟩⟩,⟨⟨(R Z244 u70 70),Z3539,(R Z7030 u70 70),(R Z244 u70 70)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4550 u96 96),Z7743,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u38 Z1933 38),(R (R Z5256 u84 84) u124 124),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),Z6155,(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩⟩,⟨⟨(R u15 Z519 15),Z3765,Z7173,(R u15 Z519 15)⟩,⟨Z1338,(R Z4791 u86 86),Z1338,Z1338⟩,⟨(R u42 Z2141 42),(R (R (R Z5371 u86 86) u96 96) u124 124),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u49 Z2921 49),Z6611,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4078 u76 76) u96 96),Z7338,(R u15 Z728 15)⟩,⟨Z1490,(R (R Z4977 u76 76) u124 124),Z1490,Z1490⟩,⟨Z2295,Z5694,Z2295,Z2295⟩,⟨Z3190,Z6791,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,(R Z6945 u70 70),(R u65 Z63 65)⟩,⟨Z984,Z4354,Z7651,Z984⟩,⟨Z1812,(R Z5145 u96 96),Z1812,Z1812⟩,⟨(R u113 Z2527 113),(R Z5955 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3613,Z7062,(R u79 Z334 79)⟩,⟨Z1268,Z4646,Z7765,Z1268⟩,⟨Z1977,(R (R Z5290 u84 84) u124 124),Z1977,Z1977⟩,⟨(R u113 Z2744 113),Z6255,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z587,Z3847,Z7201,Z587⟩,⟨Z1382,Z4880,Z1382,Z1382⟩,⟨(R u42 Z2158 42),(R (R Z5410 u86 86) u124 124),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u42 Z2977 42),Z6674,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u79 Z749 79),Z4132,(R Z7377 u104 104),(R u79 Z749 79)⟩,⟨Z1511,(R Z5015 u76 76),Z1511,Z1511⟩,⟨Z2345,(R Z5743 u96 96),Z2345,Z2345⟩,⟨Z3215,Z6839,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3446,(R (R Z6985 u70 70) u104 104),(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),(R Z4428 u96 96),Z7684,(R Z1072 u86 86)⟩,⟨(R Z1844 u52 52),(R Z5181 u124 124),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u49 Z2548 49),(R Z6050 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u88 Z396 88),Z3671,Z7114,(R u88 Z396 88)⟩,⟨Z1298,Z4712,Z7814,Z1298⟩,⟨(R u38 Z2032 38),(R Z5314 u86 86),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6411,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z657 79),Z3880,Z7247,(R u79 Z657 79)⟩,⟨Z1403,(R (R Z4910 u76 76) u96 96),Z1403,Z1403⟩,⟨Z2236,Z5531,Z2236,Z2236⟩,⟨(R u127 Z3056 127),(R Z6720 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4188,Z7439,(R u15 Z768 15)⟩,⟨Z1536,(R Z5051 u76 76),Z1536,Z1536⟩,⟨(R u38 Z2363 38),(R Z5781 u124 124),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3233 63),(R Z6867 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3496,(R (R Z7009 u70 70) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1102 u24 24),Z4500,(R Z7717 u104 104),(R Z1102 u24 24)⟩,⟨Z1912,(R (R Z5205 u84 84) u86 86),Z1912,Z1912⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6084 u70 70),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z455,Z3719,(R Z7138 u104 104),Z455⟩,⟨Z1322,(R Z4752 u86 86),Z1322,Z1322⟩,⟨Z2049,(R (R Z5341 u86 86) u96 96),Z2049,Z2049⟩,⟨Z2859,Z6538,Z2859,Z2859⟩⟩,⟨⟨Z697,Z4032,Z7282,Z697⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R Z4936 u76 76) u84 84),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u42 Z2254 42),(R (R Z5606 u96 96) u124 124),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3126 63),Z6749,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z885,(R Z4262 u86 86),Z7488,Z885⟩,⟨Z1629,(R Z5074 u86 86),Z1629,Z1629⟩,⟨Z2401,(R Z5835 u124 124),Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R Z6897 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u127 Z3298 127),(R Z6927 u70 70),(R u65 Z30 65)⟩,⟨Z941,(R Z4310 u86 86),Z7632,Z941⟩,⟨Z1765,Z5121,Z1765,Z1765⟩,⟨(R Z2502 u104 104),(R Z5871 u124 124),(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u38 Z263 38),Z3557,Z7038,(R u38 Z263 38)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z4574,(R Z7748 u104 104),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u38 Z1937 38),(R (R Z5264 u84 84) u96 96),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2706 49),Z6170,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3810,(R Z7181 u104 104),(R u79 Z555 79)⟩,⟨Z1343,(R Z4824 u124 124),Z1343,Z1343⟩,⟨(R u42 Z2145 42),(R (R Z5380 u86 86) u124 124),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u113 Z2940 113),(R Z6631 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4098 u76 76),Z7343,(R u15 Z734 15)⟩,⟨Z1496,(R Z4988 u76 76),Z1496,Z1496⟩,⟨Z2326,(R (R Z5715 u96 96) u124 124),Z2326,Z2326⟩,⟨Z3198,Z6819,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3380,(R Z6969 u70 70),(R u65 Z70 65)⟩,⟨Z1025,(R Z4364 u124 124),Z7663,Z1025⟩,⟨Z1817,Z5152,Z1817,Z1817⟩,⟨(R u113 Z2531 113),Z5991,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3617,(R Z7075 u104 104),(R u79 Z343 79)⟩,⟨Z1285,Z4678,(R Z7780 u104 104),Z1285⟩,⟨Z2001,(R Z5302 u84 84),Z2001,Z2001⟩,⟨(R u38 Z2767 38),Z6275,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z591,Z3860,Z7222,Z591⟩,⟨Z1390,Z4890,Z1390,Z1390⟩,⟨Z2210,(R Z5414 u86 86),Z2210,Z2210⟩,⟨Z2987,Z6684,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z754 79),(R Z4146 u96 96),Z7387,(R u79 Z754 79)⟩,⟨Z1515,(R Z5030 u76 76),Z1515,Z1515⟩,⟨(R u38 Z2350 38),(R Z5751 u96 96),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3219,Z6843,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z139,Z3455,(R Z6990 u70 70),Z139⟩,⟨Z1082,Z4454,(R Z7690 u104 104),Z1082⟩,⟨(R u116 Z1852 116),Z5187,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6062 u70 70),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3680,Z7120,(R u1 Z415 1)⟩,⟨Z1304,Z4720,(R Z7825 u104 104),Z1304⟩,⟨Z2036,(R Z5323 u86 86),Z2036,Z2036⟩,⟨(R u63 Z2814 63),Z6454,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z669,Z3884,Z7252,Z669⟩,⟨Z1407,(R (R Z4919 u76 76) u124 124),Z1407,Z1407⟩,⟨Z2241,(R Z5564 u124 124),Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z6729 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4202 u84 84),Z7445,(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5059 u84 84),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u42 Z2367 42),Z5785,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3238 63),Z6876,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3510,(R Z7014 u70 70),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),Z4512,Z7726,(R Z1153 u24 24)⟩,⟨(R Z1919 u102 102),(R Z5231 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2632 113),(R Z6095 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u42 Z475 42),Z3737,Z7151,(R u42 Z475 42)⟩,⟨Z1326,(R Z4766 u124 124),Z1326,Z1326⟩,⟨(R u42 Z2090 42),(R (R Z5352 u86 86) u96 96),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R Z2883 u24 24),Z6546,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z709,(R Z4044 u124 124),Z7292,Z709⟩,⟨Z1453,(R (R Z4940 u76 76) u86 86),Z1453,Z1453⟩,⟨(R u42 Z2258 42),(R Z5630 u124 124),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3151 127),Z6759,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z889,(R (R Z4269 u86 86) u96 96),Z7595,Z889⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5080 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5854,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6902 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3266 63),(R Z6909 u70 70),(R u65 Z19 65)⟩,⟨(R Z915 u86 86),(R Z4276 u86 86),Z7611,(R Z915 u86 86)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5086 u86 86) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2454,Z5859,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z211 1),Z3522,(R (R Z7020 u70 70) u104 104),(R u1 Z211 1)⟩,⟨(R u88 Z1161 88),(R Z4532 u96 96),Z7735,(R u88 Z1161 88)⟩,⟨(R u38 Z1926 38),(R Z5239 u84 84),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u116 Z2679 116),Z6130,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3758,Z7158,(R (R Z507 u76 76) u106 106)⟩,⟨Z1331,(R Z4780 u84 84),Z1331,Z1331⟩,⟨(R Z2131 u106 106),(R Z5362 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6563,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4060 u76 76) u86 86),Z7305,(R Z719 u70 70)⟩,⟨Z1470,(R (R Z4947 u76 76) u86 86),Z1470,Z1470⟩,⟨Z2273,(R Z5657 u96 96),Z2273,Z2273⟩,⟨(R u127 Z3163 127),(R Z6772 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3324,(R Z6936 u70 70),(R u1 Z37 1)⟩,⟨(R Z965 u84 84),(R Z4328 u96 96),Z7642,(R Z965 u84 84)⟩,⟨Z1791,Z5135,Z1791,Z1791⟩,⟨(R u49 Z2510 49),Z5911,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3575,(R Z7046 u104 104),(R u15 Z308 15)⟩,⟨Z1257,Z4630,Z7754,Z1257⟩,⟨(R u38 Z1942 38),(R Z5273 u84 84),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2727 113),Z6214,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z569,Z3827,Z7192,Z569⟩,⟨Z1369,Z4860,Z1369,Z1369⟩,⟨(R u42 Z2150 42),(R Z5396 u86 86),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u113 Z2953 113),(R Z6647 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4114 u76 76) u124 124),(R Z7355 u104 104),(R u15 Z741 15)⟩,⟨Z1502,(R (R Z5004 u76 76) u96 96),Z1502,Z1502⟩,⟨Z2338,(R (R Z5730 u96 96) u124 124),Z2338,Z2338⟩,⟨Z3208,Z6828,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3399,(R (R Z6975 u70 70) u104 104),(R u1 Z92 1)⟩,⟨Z1046,Z4390,(R Z7672 u104 104),Z1046⟩,⟨Z1823,Z5168,Z1823,Z1823⟩,⟨(R u113 Z2536 113),Z6011,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z366,Z3645,Z7102,Z366⟩,⟨Z1291,Z4692,(R Z7801 u104 104),Z1291⟩,⟨Z2022,(R Z5307 u84 84),Z2022,Z2022⟩,⟨Z2781,Z6310,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z634 15),Z3868,Z7233,(R u15 Z634 15)⟩,⟨Z1396,Z4895,Z1396,Z1396⟩,⟨Z2218,(R Z5429 u124 124),Z2218,Z2218⟩,⟨(R (R Z3015 u106 106) u124 124),Z6710,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z761 15),Z4168,Z7424,(R u15 Z761 15)⟩,⟨Z1520,(R Z5035 u76 76),Z1520,Z1520⟩,⟨(R u38 Z2356 38),Z5767,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3224,Z6851,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z161,Z3465,(R Z6996 u70 70),Z161⟩,⟨Z1093,(R Z4472 u96 96),Z7703,Z1093⟩,⟨(R u116 Z1860 116),(R (R Z5196 u84 84) u86 86),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2573 113),(R (R Z6074 u70 70) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3688,Z7129,(R u65 Z440 65)⟩,⟨Z1315,(R (R Z4735 u76 76) u86 86),Z7836,Z1315⟩,⟨(R u38 Z2041 38),(R Z5334 u86 86),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z2840 127),Z6495,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z689,(R Z3986 u86 86),(R Z7265 u104 104),Z689⟩,⟨Z1412,(R (R (R Z4926 u76 76) u84 84) u96 96),Z1412,Z1412⟩,⟨Z2247,(R Z5579 u124 124),Z2247,Z2247⟩,⟨(R Z3092 u52 52),Z6738,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4238 u84 84),Z7451,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5067 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2390,Z5827,Z2390,Z2390⟩,⟨(R u63 Z3247 63),(R Z6889 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3270 63),(R Z6915 u70 70),(R u65 Z23 65)⟩,⟨Z925,(R Z4294 u86 86),(R Z7616 u104 104),Z925⟩,⟨(R u42 (R u38 Z1729 38) 42),Z5102,(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,⟨Z2477,Z5863,Z2477,Z2477⟩⟩,⟨⟨(R u65 Z237 65),Z3531,(R Z7026 u70 70),(R u65 Z237 65)⟩,⟨Z1181,(R Z4544 u96 96),Z7740,Z1181⟩,⟨(R u38 Z1930 38),(R Z5246 u84 84),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6147,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3762,Z7166,(R (R Z511 u76 76) u106 106)⟩,⟨Z1335,(R Z4787 u86 86),Z1335,Z1335⟩,⟨(R u42 Z2138 42),(R (R Z5368 u86 86) u96 96),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6583,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4072 u76 76),Z7332,(R Z723 u70 70)⟩,⟨Z1480,(R (R Z4951 u76 76) u86 86),Z1480,Z1480⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5662 u96 96),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3175,Z6782,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3341,(R Z6941 u70 70),(R u1 Z42 1)⟩,⟨Z972,Z4346,Z7647,Z972⟩,⟨Z1799,(R Z5140 u96 96),Z1799,Z1799⟩,⟨(R u49 Z2524 49),Z5939,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3595,Z7052,(R u15 Z320 15)⟩,⟨Z1264,Z4640,Z7761,Z1264⟩,⟨(R u38 Z1948 38),(R Z5286 u84 84),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u113 Z2738 113),Z6246,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z581,Z3831,Z7197,Z581⟩,⟨Z1376,Z4877,Z1376,Z1376⟩,⟨(R u42 Z2154 42),(R (R Z5406 u86 86) u124 124),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2961,Z6659,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z745 79),(R Z4126 u86 86),Z7361,(R u79 Z745 79)⟩,⟨Z1508,(R (R (R Z5010 u76 76) u96 96) u124 124),Z1508,Z1508⟩,⟨Z2342,(R Z5740 u96 96),Z2342,Z2342⟩,⟨Z3212,Z6834,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,(R Z6981 u70 70),(R u65 Z117 65)⟩,⟨Z1065,Z4419,Z7680,Z1065⟩,⟨Z1831,Z5178,Z1831,Z1831⟩,⟨Z2541,(R Z6034 u70 70),Z2541,Z2541⟩⟩,⟨⟨(R Z378 u24 24),Z3654,(R Z7111 u104 104),(R Z378 u24 24)⟩,⟨Z1295,(R Z4704 u124 124),Z7808,Z1295⟩,⟨(R Z2028 u104 104),(R Z5311 u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6331,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z647 79),Z3876,(R Z7241 u104 104),(R u79 Z647 79)⟩,⟨Z1400,(R Z4899 u124 124),Z1400,Z1400⟩,⟨Z2229,(R Z5510 u96 96),Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R Z6715 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4180,Z7433,(R u15 Z765 15)⟩,⟨Z1526,(R (R Z5045 u76 76) u124 124),Z1526,Z1526⟩,⟨(R u42 Z2360 42),Z5778,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3228,(R Z6863 u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z167,Z3491,(R (R Z7002 u70 70) u104 104),Z167⟩,⟨(R Z1097 u24 24),Z4494,(R Z7713 u104 104),(R Z1097 u24 24)⟩,⟨(R u38 Z1873 38),(R (R Z5202 u84 84) u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2577 113),(R Z6079 u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3710,Z7133,(R u65 Z449 65)⟩,⟨Z1319,(R Z4747 u76 76),Z7845,Z1319⟩,⟨(R u38 Z2045 38),(R (R Z5338 u86 86) u124 124),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2849 127),Z6527,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z694,(R Z4008 u96 96),(R Z7274 u104 104),Z694⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z4933 u76 76) u84 84),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2251,(R Z5600 u96 96),Z2251,Z2251⟩,⟨(R Z3096 u52 52),Z6744,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4256 u86 86),(R Z7473 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5071 u84 84) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2398 u102 102),Z5832,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3251 127),(R (R Z6894 u70 70) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3274 63),(R Z6921 u70 70),(R u65 Z27 65)⟩,⟨Z938,(R Z4302 u86 86),Z7625,Z938⟩,⟨(R Z1761 u102 102),(R Z5113 u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2493,Z5867,Z2493,Z2493⟩⟩,⟨⟨(R u38 Z256 38),Z3540,(R Z7032 u70 70),(R u38 Z256 38)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4552 u96 96),Z7744,(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u38 Z1934 38),(R (R Z5258 u84 84) u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2700,Z6162,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z531 15),Z3771,Z7176,(R u15 Z531 15)⟩,⟨Z1339,(R Z4795 u86 86),Z1339,Z1339⟩,⟨(R u42 Z2142 42),(R (R Z5372 u86 86) u96 96),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u49 Z2927 49),Z6612,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4080 u76 76) u96 96),Z7339,(R u15 Z730 15)⟩,⟨Z1493,(R (R Z4980 u76 76) u96 96),Z1493,Z1493⟩,⟨Z2316,Z5702,Z2316,Z2316⟩,⟨Z3192,Z6808,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,(R Z6960 u70 70),(R u65 Z64 65)⟩,⟨(R (R Z995 u24 24) u52 52),Z4356,(R Z7653 u104 104),(R (R Z995 u24 24) u52 52)⟩,⟨Z1813,(R (R Z5146 u96 96) u124 124),Z1813,Z1813⟩,⟨(R u113 Z2528 113),Z5959,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3614,Z7063,(R u79 Z335 79)⟩,⟨Z1273,Z4648,Z7768,Z1273⟩,⟨Z1978,(R Z5291 u84 84),Z1978,Z1978⟩,⟨(R u113 Z2745 113),(R Z6266 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z588,Z3848,Z7216,Z588⟩,⟨Z1387,(R Z4881 u124 124),Z1387,Z1387⟩,⟨(R u42 Z2159 42),(R Z5411 u86 86),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u42 Z2979 42),Z6675,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u79 Z750 79),Z4140,(R Z7378 u104 104),(R u79 Z750 79)⟩,⟨Z1512,(R Z5016 u76 76),Z1512,Z1512⟩,⟨Z2347,(R Z5747 u96 96),Z2347,Z2347⟩,⟨Z3216,Z6840,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,(R Z6986 u70 70),(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),Z4440,Z7687,(R Z1074 u86 86)⟩,⟨Z1846,Z5182,Z1846,Z1846⟩,⟨(R u49 Z2549 49),(R Z6054 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3672,Z7116,(R (R Z401 u70 70) u104 104)⟩,⟨Z1299,(R Z4714 u124 124),(R Z7821 u104 104),Z1299⟩,⟨(R u38 Z2033 38),(R Z5315 u86 86),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2806,(R Z6423 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z658 79),Z3881,Z7249,(R u79 Z658 79)⟩,⟨Z1404,(R Z4913 u76 76),Z1404,Z1404⟩,⟨Z2237,(R (R Z5540 u96 96) u124 124),Z2237,Z2237⟩,⟨(R u127 Z3057 127),(R Z6721 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4190 u84 84) u86 86),Z7442,(R u79 Z786 79)⟩,⟨Z1545,(R (R Z5052 u76 76) u124 124),Z1545,Z1545⟩,⟨Z2364,Z5782,Z2364,Z2364⟩,⟨(R u63 Z3234 63),(R Z6868 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3498,(R Z7010 u70 70),(R Z189 u76 76)⟩,⟨Z1129,(R Z4506 u124 124),Z7722,Z1129⟩,⟨Z1913,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1913,Z1913⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6086 u70 70),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z459,Z3722,Z7144,Z459⟩,⟨Z1323,(R Z4757 u96 96),Z1323,Z1323⟩,⟨Z2050,(R Z5348 u86 86),Z2050,Z2050⟩,⟨Z2862,Z6539,Z2862,Z2862⟩⟩,⟨⟨Z703,Z4034,Z7285,Z703⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R Z4937 u76 76) u86 86),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u42 Z2255 42),(R Z5607 u96 96),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u63 Z3127 63),Z6752,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z886,(R Z4263 u86 86),(R Z7571 u104 104),Z886⟩,⟨(R Z1630 u24 24),(R Z5075 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5836,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),(R Z6899 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3316 u96 96) u124 124),(R Z6930 u70 70),(R u65 Z31 65)⟩,⟨Z943,Z4314,Z7633,Z943⟩,⟨Z1770,(R Z5127 u96 96),Z1770,Z1770⟩,⟨Z2503,(R Z5879 u70 70),Z2503,Z2503⟩⟩,⟨⟨(R u38 Z265 38),Z3559,Z7040,(R u38 Z265 38)⟩,⟨Z1235,Z4580,(R Z7749 u104 104),Z1235⟩,⟨(R u38 Z1938 38),(R (R Z5265 u84 84) u96 96),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2707 49),Z6190,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3813,Z7183,(R u79 Z556 79)⟩,⟨Z1355,Z4845,Z1355,Z1355⟩,⟨(R u42 Z2146 42),(R Z5381 u86 86),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u113 Z2943 113),(R Z6634 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4100 u76 76),Z7345,(R u15 Z735 15)⟩,⟨Z1497,(R (R Z4989 u76 76) u124 124),Z1497,Z1497⟩,⟨Z2327,(R Z5726 u96 96),Z2327,Z2327⟩,⟨Z3200,(R Z6822 u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3392,(R Z6970 u70 70),(R u65 Z71 65)⟩,⟨Z1037,Z4366,Z7665,Z1037⟩,⟨Z1818,Z5153,Z1818,Z1818⟩,⟨(R u113 Z2532 113),Z5995,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3618,Z7080,(R u79 Z344 79)⟩,⟨Z1286,Z4680,(R Z7781 u104 104),Z1286⟩,⟨Z2002,(R Z5303 u84 84),Z2002,Z2002⟩,⟨Z2768,Z6278,Z2768,Z2768⟩⟩,⟨⟨Z618,Z3861,Z7226,Z618⟩,⟨Z1392,Z4891,Z1392,Z1392⟩,⟨Z2211,(R (R Z5415 u86 86) u124 124),Z2211,Z2211⟩,⟨Z2998,Z6686,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z757 79),(R Z4148 u96 96),Z7390,(R u79 Z757 79)⟩,⟨Z1516,(R Z5031 u76 76),Z1516,Z1516⟩,⟨Z2351,Z5762,Z2351,Z2351⟩,⟨Z3220,Z6844,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z141,Z3456,(R Z6991 u70 70),Z141⟩,⟨Z1083,Z4456,Z7692,Z1083⟩,⟨Z1853,Z5189,Z1853,Z1853⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6063 u70 70),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u1 Z423 1),Z3682,(R Z7121 u104 104),(R u1 Z423 1)⟩,⟨Z1305,(R Z4724 u124 124),(R Z7826 u104 104),Z1305⟩,⟨Z2037,(R (R Z5325 u86 86) u124 124),Z2037,Z2037⟩,⟨(R u63 Z2815 63),(R Z6467 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z671,Z3885,Z7255,Z671⟩,⟨Z1408,(R Z4920 u76 76),Z1408,Z1408⟩,⟨Z2242,Z5572,Z2242,Z2242⟩,⟨(R Z3068 u124 124),(R Z6730 u70 70),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z811,(R Z4206 u84 84),(R Z7446 u104 104),Z811⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5061 u84 84),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u38 Z2368 38),Z5823,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3239 63),Z6877,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3512,(R Z7015 u70 70),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),(R Z4516 u96 96),Z7728,(R Z1154 u24 24)⟩,⟨(R Z1920 u102 102),(R Z5232 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2633 113),(R Z6098 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u42 Z478 42),Z3738,(R Z7153 u104 104),(R u42 Z478 42)⟩,⟨Z1327,(R (R Z4768 u84 84) u86 86),Z1327,Z1327⟩,⟨Z2109,(R Z5353 u86 86),Z2109,Z2109⟩,⟨(R (R Z2884 u24 24) u52 52),Z6547,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z710,(R Z4052 u76 76),Z7295,Z710⟩,⟨Z1454,(R (R (R Z4941 u76 76) u86 86) u96 96),Z1454,Z1454⟩,⟨Z2259,Z5643,Z2259,Z2259⟩,⟨(R u127 Z3152 127),Z6762,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z4270 u86 86) u96 96),Z7596,(R (R Z911 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5082 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5855 u124 124),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),(R Z6905 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34443 ok34443)
