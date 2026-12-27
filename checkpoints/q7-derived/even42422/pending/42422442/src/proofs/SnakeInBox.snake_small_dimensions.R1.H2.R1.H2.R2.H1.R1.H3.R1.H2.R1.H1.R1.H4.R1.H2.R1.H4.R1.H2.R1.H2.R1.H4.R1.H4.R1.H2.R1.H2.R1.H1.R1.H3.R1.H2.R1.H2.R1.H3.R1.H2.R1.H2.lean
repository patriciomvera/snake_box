import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s35374 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 8560036922513145774088) (lf 57349)) (node (lf 125356406513826) (lf 13087801408) (lf 7305793459875714990136) (lf 125356406513826)) (node (lf 16980091053) (lf 7896161313535881281566) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 1044920334828765192) (lf 6510338079) (lf 6510338079))) (node (node (lf 7453250302387237781643) (lf 3260777) (lf 9076861010750892507148) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1144052854756982908) (lf 130303739076749) (lf 130303739076749)) (node (lf 127008023044231) (lf 9371765740242601426990) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 1130504671472320532) (lf 7449927719) (lf 7449927719))) (node (node (lf 83418980840616371656237060) (lf 83570400452632) (lf 9076861015148939018260) (lf 83418980840616371656237060)) (node (lf 12148170899) (lf 9298113859841822457880) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 1135006070466281524) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 1130512369261789222) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715094446217) (lf 783720904101576748) (lf 8781695104366632828964) (lf 101715094446217)) (node (lf 1515577) (lf 9371900838335818137628) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 9298113886230101524552) (lf 135804116066455) (lf 135804116066455)) (node (lf 1908921) (lf 1044949473161969744) (lf 1908921) (lf 1908921)))) (node (node (node (lf 873787397950750854) (lf 3359031) (lf 8560117987306438590472) (lf 873787397950750854)) (node (lf 3825606695) (lf 109958679560227) (lf 8707755023276515573828) (lf 3825606695)) (node (lf 17114341567) (lf 8264925065921484406828) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 1130494775330652172) (lf 942181) (lf 942181))) (node (node (lf 3154370575) (lf 3309941) (lf 9002749776382260445198) (lf 3154370575)) (node (lf 91277957943850287122169870) (lf 7526983234382605828120) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436416069) (lf 918829989012013102) (lf 5436416069) (lf 5436416069)) (node (lf 7584161865) (lf 1130494776001740822) (lf 7584161865) (lf 7584161865))) (node (node (lf 30238650343447) (lf 918820090991370268) (lf 7305739397988488773654) (lf 30238650343447)) (node (lf 93091568025196665124454420) (lf 6641602571436743295004) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7583965261) (lf 12214730806) (lf 7583965261) (lf 7583965261)) (node (lf 16577880275) (lf 891809493645049904) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663780156267462668) (lf 1008900885470511148) (lf 7674674288259443916838) (lf 85837127663780156267462668)) (node (lf 12953526455) (lf 6715398556030482104350) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054145634376) (lf 1135019264605814860) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 114852565098911132447113276) (lf 1108015261108060268) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 9076689871766028861448) (lf 2617434119)) (node (lf 1400875) (lf 14362001475) (lf 8781713142954398154832) (lf 1400875)) (node (lf 869299194305118384) (lf 864785693971841068) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990851) (lf 1130538755796418572) (lf 1990851) (lf 1990851))) (node (node (lf 5435940873) (lf 3506557) (lf 7674737325460087685134) (lf 5435940873)) (node (lf 8781505959783715651726) (lf 9371729699350954491928) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595131529) (lf 7822239241346715402292) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 1130537656955863062) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118207768879239) (lf 1144003926019784732) (lf 7674593222366639472676) (lf 118207768879239)) (node (lf 9002857885867424759972) (lf 7084360458003596869660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 936849887965347896) (lf 16980549813) (lf 16980549813))) (node (node (lf 253981) (lf 1135002774548742190) (lf 9076843010646034153510) (lf 253981)) (node (lf 1548467) (lf 7527091324072197799966) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 9371909876321398472788) (lf 1810587) (lf 1810587)) (node (lf 2089185) (lf 6789041405042750504968) (lf 2089185) (lf 2089185)))) (node (node (node (lf 598025) (lf 3211609) (lf 6494001588452941152268) (lf 598025)) (node (lf 90671650296583557193433100) (lf 116561319690324) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747322053) (lf 963864885774172204) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1130531059349127182) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 810731500307120152) (lf 6789194534027151147028) (lf 1543675923)) (node (lf 4362477613) (lf 9371810764144247308312) (lf 4362477613) (lf 4362477613)) (node (lf 44535388872717) (lf 9298077846437966217268) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413527748780) (lf 1130517866685792292) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13745439023113) (lf 10940039198) (lf 8560118002699601379364) (lf 13745439023113)) (node (lf 93696104730988573316399126) (lf 109961632350236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098995421161226388) (lf 9371909865326282195008) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783975) (lf 1062957274601717828) (lf 17114783975) (lf 17114783975))) (node (node (lf 794689) (lf 1144021519816441908) (lf 8707755012281399296048) (lf 794689)) (node (lf 4362575925) (lf 109961766567966) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 698140414741495816) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 8781325793804024987656) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548871) (lf 3326245) (lf 6789194527430081380360) (lf 548871)) (node (lf 88859811120685952352403462) (lf 1008911880586788928) (lf 8707755016679445807160) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 9371900839435329765406) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 1071941932593037320) (lf 15101321431) (lf 15101321431))) (node (node (lf 5167751181) (lf 3260781) (lf 6493929531958414721038) (lf 5167751181)) (node (lf 8707655931444491223180) (lf 6641530511643681980440) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8486466154191170060422) (lf 8265006131814288850990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 936833944576983060) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339626131) (lf 711654507528044572) (lf 7305649325995941199894) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 9371954879332323426328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 7822284278442500816950) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722695729) (lf 1130531060959739942) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 828746454143238280) (lf 864785697394393132) (lf 9076861023945032040484) (lf 828746454143238280)) (node (lf 4362543159) (lf 1134992876326748188) (lf 4362543159) (lf 4362543159)) (node (lf 1108003719927611542) (lf 123158993305676) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040507) (lf 1130534362313244752) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 7305793433487435923464) (lf 2483134469)) (node (lf 7046897703) (lf 13690830915) (lf 8707800059272789360708) (lf 7046897703)) (node (lf 12819226783) (lf 7527082324569524437036) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1130504670935449612) (lf 1892581) (lf 1892581))) (node (node (lf 783713206178758790) (lf 3252619) (lf 8560036925811680657422) (lf 783713206178758790)) (node (lf 105015240155303) (lf 711652311524687896) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259970569) (lf 11677859886) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 882790749182656534) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 84022336846697872777953286) (lf 13087506460) (lf 8560172038198548529174) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 7822194192156302082076) (lf 99517816152213) (lf 99517816152213)) (node (lf 7584096337) (lf 9298113876334496874550) (lf 7584096337) (lf 7584096337)) (node (lf 2007157) (lf 1044931880975925296) (lf 2007157) (lf 2007157))) (node (node (lf 990895282651873420) (lf 1135001675037114412) (lf 9002839861568947552294) (lf 990895282651873420)) (node (lf 12416622745) (lf 7822203200455068467230) (lf 12416622745) (lf 12416622745)) (node (lf 1549291054145536024) (lf 138552693194836) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 69826975227999) (lf 1130538762373087342) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 9002947931467330224136) (lf 10134560903)) (node (lf 15772000427) (lf 1335408) (lf 9076861061328427384936) (lf 15772000427)) (node (lf 680003) (lf 112161729380396) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 747682759824424974) (lf 1876069) (lf 1876069))) (node (node (lf 106505) (lf 3408255) (lf 8707800029585975410702) (lf 106505)) (node (lf 35737416622125) (lf 8264952076524132401176) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560226109437932765320) (lf 7527136372163099492404) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639757) (lf 1130494776941264932) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782145171) (lf 774706001822973982) (lf 6789194542823244169252) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 9297969746852769595420) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 116561118134336) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 1062950677531951160) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 4362330137) (lf 864790088998453300) (lf 7674674293757002055728) (lf 4362330137)) (node (lf 1564851) (lf 8264961087021922041886) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 1144030862041284692) (lf 1826971) (lf 1826971)) (node (lf 2072769) (lf 5534689829625983565832) (lf 2072769) (lf 2072769)))) (node (node (node (lf 13422895238) (lf 3359067) (lf 6789194529629104635916) (lf 13422895238)) (node (lf 90673421238059478307602444) (lf 117655261069379) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1026932878649893058) (lf 9371954890327439704108) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906676901) (lf 1130534357884059662) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013723795) (lf 864774695835664408) (lf 8707655917696434176020) (lf 12013723795)) (node (lf 7583834161) (lf 900803495874592792) (lf 7583834161) (lf 7583834161)) (node (lf 100344827939109294114947140) (lf 12080513076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503521126143666995246) (lf 1130533259848810532) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3825410071) (lf 954870333990141982) (lf 7674728330355460833316) (lf 3825410071)) (node (lf 101717107859607) (lf 8265060165114212745244) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839151127) (lf 1135012667536048192) (lf 5839151127) (lf 5839151127)) (node (lf 16577650871) (lf 1130537660042870852) (lf 16577650871) (lf 16577650871))) (node (node (lf 417827) (lf 963877534855512118) (lf 8560226095687728234544) (lf 417827)) (node (lf 4094074909) (lf 7822338308443889827870) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 747682759421771784) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 7231862342004387381256) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 8560081958509419560968) (lf 1204359)) (node (lf 1035927981531652258) (lf 1144019866924638272) (lf 8707800052675719594040) (lf 1035927981531652258)) (node (lf 4228309023) (lf 9298167906335885885470) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 1107970729612066824) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552835723) (lf 3285391) (lf 6493992582353198022670) (lf 112711552835723)) (node (lf 1433647) (lf 8264843990133075312664) (lf 1433647) (lf 1433647)) (node (lf 4899528773) (lf 109962840309806) (lf 4899528773) (lf 4899528773)) (node (lf 16577847527) (lf 1062934734143586324) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136316053) (lf 783715955829489692) (lf 6494001593950499291158) (lf 117110136316053)) (node (lf 64324987412517) (lf 7526983236581629083676) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707800064226900869260) (lf 9371810780636921724982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 1130534359494672422) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 253979) (lf 918841537910636588) (lf 7674638259462424887334) (lf 253979)) (node (lf 35737953542169) (lf 7527046288075924013086) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839167561) (lf 8265096220299510841420) (lf 5839167561) (lf 5839167561)) (node (lf 2056427) (lf 1062977065811017832) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 8781532959386884407304) (lf 4630814725)) (node (lf 7046832165) (lf 963882483530252364) (lf 8707800060372300988486) (lf 7046832165)) (node (lf 4362543153) (lf 8264952087519248678956) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 1130517865075179532) (lf 1876131) (lf 1876131))) (node (node (lf 95668115988614) (lf 3449251) (lf 8560081961807954444302) (lf 95668115988614)) (node (lf 131404458762415) (lf 7379472332187444281368) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455614661) (lf 9371900848231422787630) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 1130517865746268182) (lf 15906726059) (lf 15906726059))) (node (node (lf 84023517546408279848181766) (lf 963877533110681628) (lf 9076734915458884042774) (lf 84023517546408279848181766)) (node (lf 103916265447573) (lf 6715398554930970476572) (lf 103916265447573) (lf 103916265447573)) (node (lf 15034097864) (lf 9298167919530025418806) (lf 15034097864) (lf 15034097864)) (node (lf 13724904574675183108148) (lf 1071953478740197424) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86441664369572064459407374) (lf 1144021519279570988) (lf 7674737338654227218470) (lf 86441664369572064459407374)) (node (lf 499755) (lf 9297942726354516951070) (lf 499755) (lf 499755)) (node (lf 761931) (lf 138552827412566) (lf 761931) (lf 761931)) (node (lf 14093884496544902398014) (lf 6789032397843495747592) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 9003074032256896827400) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 16912449603) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 918828889500385324) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 828747553117241358) (lf 7047258149) (lf 7047258149))) (node (node (lf 663565) (lf 3539327) (lf 6493929535256949604372) (lf 663565)) (node (lf 401455) (lf 7084369463003828371480) (lf 401455) (lf 401455)) (node (lf 15772262603) (lf 864790092018352180) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 1130504672546062372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782145159) (lf 810734798842003486) (lf 8560081973902582349860) (lf 118209782145159)) (node (lf 65424767508503) (lf 100066027552796) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319253) (lf 138551351017536) (lf 134704470319253) (lf 134704470319253)) (node (lf 69826975260727) (lf 1130537659237564472) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6510092319) (lf 963877534721294388) (lf 9002839867066505691184) (lf 6510092319)) (node (lf 1466539) (lf 7527136360068471586846) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 9372081019704308629600) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 8559955857719852957704) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1138699) (lf 3318163) (lf 8707655913298387664908) (lf 1138699)) (node (lf 130303739125925) (lf 1144031966183538774) (lf 130303739125925) (lf 130303739125925)) (node (lf 12027736550504451858498) (lf 7822230230848925761582) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9003074085041038983332) (lf 1130485979774369812) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1220629) (lf 10201096216) (lf 8560117993903508357140) (lf 1220629)) (node (lf 105564995961004) (lf 117657945423896) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827939107644646129676) (lf 8265096207105371308084) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1144045712696983726) (lf 1130538757407031332) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825410069) (lf 89620801781790) (lf 8707755005684329529380) (lf 3825410069)) (node (lf 105015642742935) (lf 117658213859356) (lf 105015642742935) (lf 105015642742935)) (node (lf 7986667543) (lf 7822338331533634011208) (lf 7986667543) (lf 7986667543)) (node (lf 16577896681) (lf 1130531063107223622) (lf 16577896681) (lf 16577896681))) (node (node (lf 1466531) (lf 1135007172595253302) (lf 8707908134668730171440) (lf 1466531)) (node (lf 8389107741) (lf 9298077834343338311710) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 828747552714588168) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 8707601867903835865096) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335435) (lf 3359023) (lf 9076590792574226530312) (lf 1335435)) (node (lf 3288653861) (lf 954873077803057219) (lf 9003056044246666379320) (lf 3288653861)) (node (lf 8523341855) (lf 9372080983420424912926) (lf 8523341855) (lf 8523341855)) (node (lf 794705) (lf 1130484879725854732) (lf 794705) (lf 794705))) (node (node (lf 112161729912970) (lf 3457393) (lf 7674584203072756809742) (lf 112161729912970)) (node (lf 61026049777679) (lf 6346391613663047041048) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874311) (lf 112161863598126) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1130538756333289492) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087250813074) (lf 864780749122306076) (lf 6789194535126662774806) (lf 954862087250813074)) (node (lf 64324987297813) (lf 8264852999531353325596) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 8265060179407863906358) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 828759098861748272) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 954870334929666092) (lf 9002803832771928522790) (lf 1269899)) (node (lf 106115288719541) (lf 8264916051025648255006) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839069209) (lf 9371909871923351961676) (lf 5839069209) (lf 5839069209)) (node (lf 14020088513050675347548) (lf 1130538761970434152) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 8560181037701221892104) (lf 4764803079)) (node (lf 3825606665) (lf 1144026466477916236) (lf 9076843028238220197958) (lf 3825606665)) (node (lf 12953575601) (lf 7527136367765052981292) (lf 12953575601) (lf 12953575601)) (node (lf 1892515) (lf 1130533258238197772) (lf 1892515) (lf 1892515))) (node (node (lf 3288457229) (lf 3391869) (lf 7305739393590442262542) (lf 3288457229)) (node (lf 131404458745999) (lf 9371720692151699734552) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912455614601) (lf 9298167915131978907694) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930667) (lf 1130533258909286422) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 87421443301511) (lf 107212853608476) (lf 6494001601647080685604) (lf 87421443301511)) (node (lf 103915996881045) (lf 7822203199355556839452) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 9371846814931498893376) (lf 14295916691) (lf 14295916691)) (node (lf 16443662517) (lf 1107982275759226928) (lf 16443662517) (lf 16443662517))) (node (node (lf 999903581552459926) (lf 13087653934) (lf 8707800042780114944038) (lf 999903581552459926)) (node (lf 516139) (lf 98966650126366) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 139653010145376) (lf 1827037) (lf 1827037)) (node (lf 17114718399) (lf 8781280757807751200776) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 6493992581253686394892) (lf 13356032135)) (node (lf 26941055082509) (lf 17047249022) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926090784102505085681668) (lf 11543642156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 1130512367651176462) (lf 7852564517) (lf 7852564517))) (node (node (lf 5436219401) (lf 711652308504789016) (lf 8560027921910960783380) (lf 5436219401)) (node (lf 7583703087) (lf 105563317338136) (lf 7583703087) (lf 7583703087)) (node (lf 1679437) (lf 7822338320538517733428) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 1130512369127571492) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7896026202252887867526) (lf 878307491057238046) (lf 9076590807967389319204) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 7822284264148849655836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 954868681635692608) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798700558169410289718) (lf 936856485035114564) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 794653) (lf 107214464221236) (lf 8560172052492199690288) (lf 794653)) (node (lf 2056363) (lf 864777997390446622) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 698136016694919176) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 6493929528659879837704) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597722763) (lf 3228003) (lf 7674674273965792755724) (lf 9597722763)) (node (lf 103915728511117) (lf 1144037461594194016) (lf 103915728511117) (lf 103915728511117)) (node (lf 12027736550504384708614) (lf 7822239238048180518958) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 1130494775867523092) (lf 7047274567) (lf 7047274567))) (node (node (lf 46732801187861) (lf 954870333587488792) (lf 8781541973183208931348) (lf 46732801187861)) (node (lf 12886352044) (lf 139648178307096) (lf 12886352044) (lf 12886352044)) (node (lf 130305886871749) (lf 963869283820683316) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983726) (lf 1130504672680280102) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825410057) (lf 1135014319085289502) (lf 8781587017975575740452) (lf 3825410057)) (node (lf 9076653869361651925142) (lf 139648446742556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 13422690376) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798329) (lf 1130534361642156102) (lf 16577798329) (lf 16577798329))) (node (node (lf 125906229502117) (lf 918839882200670272) (lf 8781713125362212110384) (lf 125906229502117)) (node (lf 12685058221) (lf 123155906297886) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 891797947497889800) (lf 16980353181) (lf 16980353181)) (node (lf 3277079) (lf 6789149491433807593480) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 8707610875103090622472) (lf 155653)) (node (lf 1026919682631049378) (lf 954868679756505152) (lf 8560172056890246201400) (lf 1026919682631049378)) (node (lf 16980091037) (lf 8265096195010743402526) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 1130531058946473992) (lf 8523604055) (lf 8523604055))) (node (node (lf 1155085) (lf 3309929) (lf 6051198666989325418510) (lf 1155085)) (node (lf 130304812884109) (lf 1144052856904466556) (lf 130304812884109) (lf 130304812884109)) (node (lf 1035945575462789314) (lf 105564793733166) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 882786895388696596) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321931657363) (lf 1134996726496591896) (lf 6125057705276382412822) (lf 86321931657363)) (node (lf 16308936883) (lf 9371900836136794882072) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323533) (lf 7379562420672666271798) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913457) (lf 936839992360697894) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 828746454143238280) (lf 878297596391964716) (lf 9003056033251550101540) (lf 828746454143238280)) (node (lf 35737953558581) (lf 1008892085954936860) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 9298167929425630068808) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135256306679992) (lf 1130531063778312272) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 872488965) (lf 3424567) (lf 8707691939896383438856) (lf 872488965)) (node (lf 3288653833) (lf 109964249923656) (lf 8781541999571487998020) (lf 3288653833)) (node (lf 12819292335) (lf 783720900679024684) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 792718755963994124) (lf 942183) (lf 942183))) (node (node (lf 9961448981879698046982) (lf 3342709) (lf 9076536752677232869390) (lf 9961448981879698046982)) (node (lf 91277957943850287122137102) (lf 86871619387416) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729796874309) (lf 116559910174766) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 792718756635082774) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 47830836387863) (lf 918841536836894748) (lf 8560117995003019984918) (lf 47830836387863)) (node (lf 93091568025198314593222676) (lf 7084324429206577840156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192777) (lf 138550679928886) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880243) (lf 1130512369932877872) (lf 16577880243) (lf 16577880243))) (node (node (lf 846763051944411276) (lf 94568939651116) (lf 8560118003799113007142) (lf 846763051944411276)) (node (lf 12416639129) (lf 7084333437505344225310) (lf 12416639129) (lf 12416639129)) (node (lf 12691792315561036808216) (lf 117661971955796) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16980549869) (lf 1130538762238869612) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 8560226073697495678984) (lf 4764917767)) (node (lf 3154485291) (lf 15033720928) (lf 9003074071839315427408) (lf 3154485291)) (node (lf 565315) (lf 9298023798844391161900) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 698140415144149006) (lf 1990819) (lf 1990819))) (node (node (lf 401423) (lf 3539325) (lf 8560181040999756775438) (lf 401423)) (node (lf 8781505959783715618958) (lf 7084360455804573614104) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035209) (lf 7896026217641687826484) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 1107970730551590934) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782161559) (lf 1144000075715338268) (lf 8560036937906308562980) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 7527082315773431414812) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433477) (lf 918839884616663104) (lf 7852433477) (lf 7852433477)) (node (lf 16443547861) (lf 1130517868027969592) (lf 16443547861) (lf 16443547861))) (node (node (lf 4362330141) (lf 1135014320159031342) (lf 9076861025044543668262) (lf 4362330141)) (node (lf 1548459) (lf 100066161770526) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 1008922872280514644) (lf 1827027) (lf 1827027)) (node (lf 2089153) (lf 8559928836122088685576) (lf 2089153) (lf 2089153)))) (node (node (node (lf 110511187370119) (lf 3277145) (lf 7305658327697637818380) (lf 110511187370119)) (node (lf 90673421238059478307651620) (lf 1135023667417153620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125907840344261) (lf 9371909854331165917228) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 1062934733740933134) (lf 15638241445) (lf 15638241445))) (node (node (lf 10134659219) (lf 819744752580083736) (lf 7305703368091958116372) (lf 10134659219)) (node (lf 62126769446957) (lf 109961363914776) (lf 62126769446957) (lf 62126769446957)) (node (lf 59928820162573) (lf 116560312827956) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 1044925283906158628) (lf 1957999) (lf 1957999))) (node (node (lf 1677910037) (lf 10603749406) (lf 8707691955289546227748) (lf 1677910037)) (node (lf 101717107957927) (lf 8265042150715703230492) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 1008911877164236864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783959) (lf 1130533261996294212) (lf 17114783959) (lf 17114783959))) (node (node (lf 303139) (lf 864791194952532022) (lf 8781541988576371720240) (lf 303139)) (node (lf 4362575917) (lf 7896107270340352737310) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 1130485978969063432) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 6125057697579801018376) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3211559) (lf 7231916385199915925512) (lf 286739)) (node (lf 100617059360903) (lf 105564055928896) (lf 9002902921859335503928) (lf 100617059360903)) (node (lf 4362592287) (lf 963857189192777758) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 1130534357481406472) (lf 17114603743) (lf 17114603743))) (node (node (lf 81000834017453136196747268) (lf 3309933) (lf 7305586271203111387150) (lf 81000834017453136196747268)) (node (lf 8707709976289488486540) (lf 6715317487938654404632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1035945575395639430) (lf 864786793483468846) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1130517865612050452) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525670547) (lf 878288799225069596) (lf 7674584207470803320854) (lf 117108525670547)) (node (lf 1482805) (lf 1143997876692451352) (lf 1482805) (lf 1482805)) (node (lf 130306960629901) (lf 7896071254737473241142) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722499121) (lf 1062940781927301158) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 101165338640520) (lf 864785690951942188) (lf 6789194543922755797030) (lf 101165338640520)) (node (lf 35737953558553) (lf 6420241643651337650206) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553853078) (lf 13691125836) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072827) (lf 1098992668690514000) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 7674728314962298044424) (lf 4630618117)) (node (lf 7046750217) (lf 13691805772) (lf 8707908145663846449220) (lf 7046750217)) (node (lf 17114325167) (lf 98967589650476) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 1130511268005314572) (lf 1925349) (lf 1925349))) (node (node (lf 86871016292486) (lf 3277175) (lf 6789194530728616263694) (lf 86871016292486)) (node (lf 97318524477583) (lf 9297870665461944008728) (lf 97318524477583) (lf 97318524477583)) (node (lf 7047094345) (lf 138550143057966) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 1130511268676403222) (lf 7449976939) (lf 7449976939))) (node (node (lf 84023517438318590189256710) (lf 954848888547205148) (lf 7674737329858134196246) (lf 84023517438318590189256710)) (node (lf 134702322573477) (lf 8264916049926136627228) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 9371900852629469298742) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 1130531061630828592) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8117414155484147122316) (lf 1135014320024813612) (lf 7305793449980110340134) (lf 8117414155484147122316)) (node (lf 12953526425) (lf 7895990176750040891422) (lf 12953526425) (lf 12953526425)) (node (lf 1549291054011318296) (lf 139652204838996) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 69826975227967) (lf 1130538762775740532) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 8707908112678497615880) (lf 11208302727)) (node (lf 11745452171) (lf 917571) (lf 9076870070726705397868) (lf 11745452171)) (node (lf 1614019) (lf 7822338316140471222316) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1130494775464869902) (lf 7315726437) (lf 7315726437))) (node (node (lf 3288440841) (lf 3441023) (lf 9002947934765865107470) (lf 3288440841)) (node (lf 3288719405) (lf 810731503327019032) (lf 3288719405) (lf 3288719405)) (node (lf 1044945627757707400) (lf 105565196386356) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 792723704772952100) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615985488007) (lf 878296495940796446) (lf 7231916400593078714404) (lf 100615985488007)) (node (lf 1499191) (lf 7084369465202851627036) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 117660629778496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664330421) (lf 1130533261190987832) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6509813785) (lf 12080930868) (lf 8560118009296671146032) (lf 6509813785)) (node (lf 1564843) (lf 819742001116659742) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 1008923971792142422) (lf 1728715) (lf 1728715)) (node (lf 16980385985) (lf 6493920521460625080328) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 109961364447366) (lf 3391835) (lf 7305703363693911605260) (lf 109961364447366)) (node (lf 97318390292645) (lf 117660831318102) (lf 97318390292645) (lf 97318390292645)) (node (lf 1026937276696404162) (lf 1135001672419770412) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 1130537656418992142) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161207443) (lf 878307490654584856) (lf 8781442893991406600212) (lf 14161207443)) (node (lf 925745) (lf 112160387203096) (lf 925745) (lf 925745)) (node (lf 100344237589254090412032012) (lf 138550545711156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773485231) (lf 1071946881670430756) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3825410069) (lf 963857187447791646) (lf 8707745998485074772004) (lf 3825410069)) (node (lf 135802102669479) (lf 918820093407363100) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054807) (lf 1144019866925006912) (lf 6376054807) (lf 6376054807)) (node (lf 135805995245751) (lf 1130538759554515012) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351843) (lf 1008906383028650038) (lf 8707800048277673082928) (lf 1351843)) (node (lf 8389107765) (lf 7896125284738862252062) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 1130494775062216712) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 7305649318299359805448) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 8707655911099364409352) (lf 1335431)) (node (lf 1035923583015338118) (lf 918844288233209928) (lf 8781587028970692018232) (lf 1035923583015338118)) (node (lf 8523341879) (lf 9371954882630858309662) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 1130538755527983112) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552966797) (lf 3309935) (lf 6789140487533087719438) (lf 112711552966797)) (node (lf 26941189316623) (lf 702645112269930520) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259987013) (lf 7822320302841473335342) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 1130533258775068692) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136348821) (lf 878297595318222876) (lf 6789149499130388987926) (lf 117110136348821)) (node (lf 31339638464533) (lf 86871887822876) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132620) (lf 7896107283534492270646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488242360368) (lf 1130537658029604902) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1286299) (lf 11544059948) (lf 8560081975002093977638) (lf 1286299)) (node (lf 3825639449) (lf 94568603549726) (lf 3825639449) (lf 3825639449)) (node (lf 5839167513) (lf 954875278705459276) (lf 5839167513) (lf 5839167513)) (node (lf 2072701) (lf 1130533264412213352) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3408193) (lf 9002893888271801679880) (lf 1105927)) (node (lf 3825508361) (lf 112161125695564) (lf 9076734941847163109446) (lf 3825508361)) (node (lf 11806208975238779568176) (lf 810742498443296812) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 1044920335097200652) (lf 1925351) (lf 1925351))) (node (node (lf 783713206178758790) (lf 3187075) (lf 8707655914397899292686) (lf 783713206178758790)) (node (lf 131403519221903) (lf 94568200896536) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147973) (lf 963865985285799982) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 1044920335768289302) (lf 16040943819) (lf 16040943819))) (node (node (lf 87421443301523) (lf 1008895937198424092) (lf 8707908120375079010326) (lf 87421443301523)) (node (lf 101716973625493) (lf 7084333436405832597532) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734856) (lf 9371954895824997842998) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724936101521842143284) (lf 1130534360165761072) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 122606218043535) (lf 864786796906020910) (lf 8560181054193896308774) (lf 122606218043535)) (node (lf 499739) (lf 9371729702649489375262) (lf 499739) (lf 499739)) (node (lf 761883) (lf 139652339056726) (lf 761883) (lf 761883)) (node (lf 14093884496544365527102) (lf 7674476113383164837896) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 9076861008551869251592) (lf 13355835527)) (node (lf 1417261) (lf 16913031292) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 116559775957036) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1130504671069667342) (lf 7852630117) (lf 7852630117))) (node (node (lf 5436219405) (lf 702645109250031640) (lf 6493992585651732906004) (lf 5436219405)) (node (lf 7583703087) (lf 100065759117336) (lf 7583703087) (lf 7583703087)) (node (lf 13758980235) (lf 7822320306140008218676) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 882795697320525860) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6715326495144419672198) (lf 878300893987373086) (lf 8707655926492527198244) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 7822239228152575868956) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 139650862661696) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975162423) (lf 1130538758749208632) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 237593) (lf 1008905283517022260) (lf 9076626843361478115376) (lf 237593)) (node (lf 1466523) (lf 105563719991326) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 138002668584987) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 8707529810309797806088) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006739467) (lf 3514795) (lf 8781442889593360089100) (lf 1006739467)) (node (lf 103915728511141) (lf 123156241973344) (lf 103915728511141) (lf 103915728511141)) (node (lf 12027664485213765386246) (lf 8264952088618760306734) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 738675560972320788) (lf 1892455) (lf 1892455))) (node (node (lf 29139004497941) (lf 13087473688) (lf 8707691946493453205524) (lf 29139004497941)) (node (lf 11879694508) (lf 123155503644696) (lf 11879694508) (lf 11879694508)) (node (lf 100344827939109294114897932) (lf 954862084565925940) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407344877742) (lf 792724804284579878) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3825410057) (lf 107212987826206) (lf 9002902910864219226148) (lf 3825410057)) (node (lf 135801968320663) (lf 123155772080156) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 918844282663174216) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896633) (lf 1062958374113345606) (lf 16577896633) (lf 16577896633))) (node (node (lf 1351717) (lf 1144014371850010678) (lf 8781695110963702595632) (lf 1351717)) (node (lf 12953559221) (lf 9371864810638310735902) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 1130504670667014152) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 9002749773083725561864) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597579) (lf 3457327) (lf 7231952413996934955016) (lf 1597579)) (node (lf 3825524773) (lf 954873085252239432) (lf 9076861034940148318264) (lf 3825524773)) (node (lf 12953575607) (lf 6641611587432091074604) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 738675560435449868) (lf 15101321425) (lf 15101321425))) (node (node (lf 918828892453707914) (lf 3482023) (lf 8560027918612425900046) (lf 918828892453707914)) (node (lf 91276186993368266130636814) (lf 6420178589958019465240) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7047028807) (lf 7822338317239982850094) (lf 7047028807) (lf 7047028807)) (node (lf 15503777959) (lf 738675561106538518) (lf 15503777959) (lf 15503777959))) (node (node (lf 954862087519248530) (lf 878307490923020316) (lf 7305703369191469744150) (lf 954862087519248530)) (node (lf 93089501971846011145191444) (lf 711654510547943452) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395977) (lf 116560447045686) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 1130504673351368752) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329101) (lf 963864889196724268) (lf 9076590809066900946982) (lf 1946329101)) (node (lf 101717107974297) (lf 774706004842872862) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510256201) (lf 1008918474234003532) (lf 6510256201) (lf 6510256201)) (node (lf 14020088513050675347516) (lf 1130534364192292972) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 8707754990291166740488) (lf 1543626759)) (node (lf 7046897713) (lf 1144026463994478659) (lf 9076861042636729712710) (lf 7046897713)) (node (lf 12953559225) (lf 105564659515436) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 1071941932861472780) (lf 1990891) (lf 1990891))) (node (node (lf 5435940877) (lf 3416479) (lf 7674674275065304383502) (lf 5435940877)) (node (lf 7010555477762724118670) (lf 6641611576436974796824) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595147913) (lf 9371954891426951331886) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 1071941933532561430) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615985504407) (lf 1134996726765027356) (lf 6789149506826970382372) (lf 100615985504407)) (node (lf 134702859460773) (lf 8264925057125391384604) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309215443) (lf 112163071557696) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 1130538758212337712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 999903581552459918) (lf 1008901984982138926) (lf 8781587019075087368230) (lf 999903581552459918)) (node (lf 417835) (lf 7896017198347805163550) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 17046683760) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 6051171642093026263048) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1122313) (lf 3424597) (lf 6789140486433576091660) (lf 1122313)) (node (lf 59926672416805) (lf 963886874261880867) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681079912863791333380) (lf 8265096202707324796972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 936833944174329870) (lf 6778560549) (lf 6778560549))) (node (node (lf 663601) (lf 878288798956634136) (lf 6494001592850987663380) (lf 663601)) (node (lf 4362477613) (lf 7822284261949826400280) (lf 4362477613) (lf 4362477613)) (node (lf 59928551710789) (lf 7896125296833490157620) (lf 59928551710789) (lf 59928551710789)) (node (lf 1067481769849749676) (lf 936838887815544859) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7896026205551489900678) (lf 900806791725080606) (lf 7231952429390097743908) (lf 7896026205551489900678)) (node (lf 93696104730989123407855638) (lf 8265006121918684200988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 9298113881832055013440) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783987) (lf 1130517868833275972) (lf 17114783987) (lf 17114783987))) (node (node (lf 532505) (lf 1135006073083625524) (lf 9076680886557006659632) (lf 532505)) (node (lf 2056347) (lf 9298023791147809767454) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 1130481580922486792) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 7231799291609604079624) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624254603) (lf 3178857) (lf 8560181039900245147660) (lf 13624254603)) (node (lf 130304007577741) (lf 138549404860528) (lf 130304007577741) (lf 130304007577741)) (node (lf 127008023060679) (lf 7896026214343152943150) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 792714901499109396) (lf 7047274535) (lf 7047274535))) (node (node (lf 83418980732527781374738436) (lf 963853888912908312) (lf 8707800032884510294036) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 7896161310237346398232) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 1008905280094470196) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 882796796832153638) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84122774184073) (lf 1144003926154002462) (lf 9002947946860493013028) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 7896161312436369653788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 139651399532616) (lf 135804116164759) (lf 135804116164759)) (node (lf 2007273) (lf 1130537660177088582) (lf 2007273) (lf 2007273))) (node (node (lf 98967590576290) (lf 918841539252813888) (lf 9003074054247129382960) (lf 98967590576290)) (node (lf 12685058205) (lf 10604118046) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 1130512367248523272) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 7231871349203642138632) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 9002758780282980319240) (lf 286725)) (node (lf 1368103) (lf 963875879145463872) (lf 7674737348549831868472) (lf 1368103)) (node (lf 1564735) (lf 954849989938020382) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 1062934733338279944) (lf 6376054815) (lf 6376054815))) (node (node (lf 3020136461) (lf 3195245) (lf 6493920524759159963662) (lf 3020136461)) (node (lf 6936768500368374268044) (lf 5829873772398985314328) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 963880284776317062) (lf 7822284274044454305838) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 1130511268542185492) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516071190675) (lf 1143997876692082712) (lf 6493992586751244533782) (lf 99516071190675)) (node (lf 12282388627) (lf 1008889886931681304) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629957) (lf 7527136373262611120182) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856716849) (lf 1130517866820010022) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84122707067016) (lf 810742501865848876) (lf 9076843009546522525732) (lf 84122707067016)) (node (lf 3825655861) (lf 9298167905236374257692) (lf 3825655861) (lf 3825655861)) (node (lf 999917328870719638) (lf 116561923440716) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 1062963871671484496) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 9002839845076273135624) (lf 4630585349)) (node (lf 7046832167) (lf 1144024264971190339) (lf 9002902928456405270596) (lf 7046832167)) (node (lf 12819292319) (lf 7084360466799689891884) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 1130500272888872972) (lf 942147) (lf 942147))) (node (node (lf 96217938911371) (lf 3162487) (lf 6494001589552452780046) (lf 96217938911371)) (node (lf 97318524510375) (lf 7822131139562495524888) (lf 97318524510375) (lf 97318524510375)) (node (lf 7047028805) (lf 117659421818926) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 1130500273559961622) (lf 15638257865) (lf 15638257865))) (node (node (lf 47832447000599) (lf 10940022812) (lf 8781478923887937257494) (lf 47832447000599)) (node (lf 101716973740197) (lf 7527046286976412385308) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 139650191573046) (lf 6510223433) (lf 6510223433)) (node (lf 16309182643) (lf 936845489918836784) (lf 16309182643) (lf 16309182643))) (node (node (lf 990878240020267148) (lf 94565516730412) (lf 8707691956389057855526) (lf 990878240020267148)) (node (lf 106115288703129) (lf 7527055295275178770462) (lf 106115288703129) (lf 106115288703129)) (node (lf 1549291054145634328) (lf 123159530176596) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9335178535360133824700) (lf 1130537662861443182) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 8707800026287440527368) (lf 4765048839)) (node (lf 11745468587) (lf 15033172035) (lf 9076861048134287851600) (lf 11745468587)) (node (lf 581699) (lf 9371810775139363586092) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 1130485979371716622) (lf 1597603) (lf 1597603))) (node (node (lf 663567) (lf 3359103) (lf 9076689875064563744782) (lf 663567)) (node (lf 8781505959233624260750) (lf 7527082313574408159256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044949476249747652) (lf 8264961099116549947444) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 110016824881924623630630956) (lf 1130538756467507222) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 100615985488019) (lf 1144021518205829148) (lf 8707610890496253411364) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 98966515908636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704818709) (lf 9298077853035035983936) (lf 5704818709) (lf 5704818709)) (node (lf 16443547829) (lf 1044936279022436408) (lf 16443547829) (lf 16443547829))) (node (node (lf 6509813789) (lf 819754099167117364) (lf 7231952435987167510576) (lf 6509813789)) (node (lf 1548443) (lf 7822239229252087496734) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 9298167936022699835476) (lf 1827019) (lf 1827019)) (node (lf 17114603713) (lf 8707502788712033533960) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 10201669766) (lf 3293529) (lf 8560036924712169029644) (lf 10201669766)) (node (lf 90673421184014633310388236) (lf 1144030862041055299) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 125908377247941) (lf 1008900882047959084) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 1130533258372415502) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013707411) (lf 819738699561877528) (lf 7674638249566820237332) (lf 12013707411)) (node (lf 7583703085) (lf 7822320290746845429784) (lf 7583703085) (lf 7583703085)) (node (lf 59929625468997) (lf 117659824472116) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826572574823) (lf 1130531060825522212) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 204823) (lf 13087522846) (lf 9002839860469435924516) (lf 204823)) (node (lf 101717107957911) (lf 112160655638556) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653250196) (lf 9298167925027583557696) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781975) (lf 1071964473856475204) (lf 16577781975) (lf 16577781975))) (node (node (lf 319523) (lf 12214362166) (lf 9002902917461288992816) (lf 319523)) (node (lf 8389140541) (lf 8265042151815214858270) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 738675560167014408) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 6493992579054663139336) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 7305703361494888349704) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1135012670153392192) (lf 9076689898154307928120) (lf 127005875364007)) (node (lf 8523358271) (lf 9371909846634584522782) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 1098963530357309448) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293049483) (lf 3162479) (lf 9076473702282449567758) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 7084252369413516525592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1646665) (lf 9298023799943902789678) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1044920335634071572) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339658901) (lf 774708756574732316) (lf 8560027923010472411158) (lf 99516339658901)) (node (lf 31339638579237) (lf 6346391615862070296604) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132676) (lf 8265006136212335362102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 1130533259983028262) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101165338624136) (lf 900827139401121836) (lf 7231916401692590342182) (lf 101165338624136)) (node (lf 3825655833) (lf 6715389548831227346974) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 139651667968076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 1130537660848177232) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 8560172030501967134728) (lf 2483200005)) (node (lf 3825606693) (lf 954875276826345539) (lf 9076861041537218084932) (lf 3825606693)) (node (lf 17114325151) (lf 7822230229749414133804) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 1130512367516958732) (lf 1990885) (lf 1990885))) (node (node (lf 95667109314694) (lf 3309943) (lf 7231916388498450808846) (lf 95667109314694)) (node (lf 131403519221927) (lf 9371657641756916432920) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416009) (lf 8265096203806836424750) (lf 5436416009) (lf 5436416009)) (node (lf 16040960235) (lf 891797948437413910) (lf 16040960235) (lf 16040960235))) (node (node (lf 84023517546408279848181778) (lf 954870333855924252) (lf 8560181045397803286550) (lf 84023517546408279848181778)) (node (lf 134702322573461) (lf 774704905331245084) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027423944) (lf 963870383332311094) (lf 14027423944) (lf 14027423944)) (node (lf 13724936101522781798484) (lf 1062946279485440048) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1302559) (lf 1144008874291871788) (lf 8560172046994641551398) (lf 1302559)) (node (lf 864792845495992472) (lf 8264925058224903012382) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778333) (lf 123159664394326) (lf 778333) (lf 778333)) (node (lf 14093884496544902529118) (lf 6124949611188743929864) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 9003056017858387312648) (lf 13355786375)) (node (lf 15772016811) (lf 1597552) (lf 9076897092324469669996) (lf 15772016811)) (node (lf 1630403) (lf 7896125292435443646508) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 792718756098211854) (lf 7852597349) (lf 7852597349))) (node (node (lf 5435924489) (lf 3473791) (lf 8707908115977032499214) (lf 5435924489)) (node (lf 62125695688749) (lf 9297969744653746339864) (lf 62125695688749) (lf 62125695688749)) (node (lf 1044949476249747592) (lf 7822284277342989189172) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307900154029) (lf 1130500274499485732) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171532423) (lf 783715955963707422) (lf 7305703376888051138596) (lf 118208171532423)) (node (lf 31339772698647) (lf 7379517370382741323804) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 123158187999296) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298262528114529304756) (lf 1071957876786708536) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 532511) (lf 12080144436) (lf 8707691961886615994416) (lf 532511)) (node (lf 1564827) (lf 9297978755151535980574) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 1135030259722092640) (lf 2056403) (lf 2056403)) (node (lf 1843393) (lf 6789068426640514777096) (lf 1843393) (lf 1843393)))) (node (node (node (lf 109961364447366) (lf 3473755) (lf 7674638245168773726220) (lf 109961364447366)) (node (lf 97318390292621) (lf 1135024766928781398) (lf 97318390292621) (lf 97318390292621)) (node (lf 1026937276964839618) (lf 1144008871808729132) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443547813) (lf 1107970730014720014) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161436819) (lf 918817891968114712) (lf 9076590799171296296980) (lf 14161436819)) (node (lf 7583834161) (lf 7822338305145354944536) (lf 7583834161) (lf 7583834161)) (node (lf 100344827885064449117683724) (lf 139650057355316) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773452463) (lf 1130534359360454692) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 204821) (lf 1008895937332641822) (lf 7674737337554715590692) (lf 204821)) (node (lf 135802102669463) (lf 9298077833243826683932) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986667591) (lf 9372081002112122585152) (lf 7986667591) (lf 7986667591)) (node (lf 9372058511608756486326) (lf 1130517868967493702) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368227) (lf 100066497790006) (lf 8781587024572645507120) (lf 1368227)) (node (lf 4094009373) (lf 8265060166213724373022) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 792718755695558664) (lf 16980386013) (lf 16980386013)) (node (lf 3375377) (lf 7674584199774221926408) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3440941) (lf 8781442887394336833544) (lf 1597575)) (node (lf 1035927981061849222) (lf 13423370312) (lf 8707908139066776682552) (lf 1035927981061849222)) (node (lf 4228243487) (lf 1134993975838375966) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 698136016963354636) (lf 1843297) (lf 1843297))) (node (node (lf 94568470126730) (lf 3375473) (lf 7231862345302922264590) (lf 94568470126730)) (node (lf 61026184060967) (lf 9297861658262689251352) (lf 61026184060967) (lf 61026184060967)) (node (lf 40136939708425) (lf 8265042160611307880494) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 1130534358286712852) (lf 16040911015) (lf 16040911015))) (node (node (lf 810733705035423890) (lf 810737553593761820) (lf 7305658333195195957270) (lf 810733705035423890)) (node (lf 64325255864357) (lf 7822131141761518780444) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854107422429315212) (lf 8265042165009354391606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312604388730732592) (lf 1107976778201088038) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1302683) (lf 13087637548) (lf 8707655927592038826022) (lf 1302683)) (node (lf 4362543129) (lf 7822194193255813709854) (lf 4362543129) (lf 4362543129)) (node (lf 6510272585) (lf 9298113888429124780108) (lf 6510272585) (lf 6510272585)) (node (lf 68727329366109) (lf 1130534363923857512) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 9076680864566774104072) (lf 1543577607)) (node (lf 7046897701) (lf 112163273179212) (lf 8707908146763358076998) (lf 7046897701)) (node (lf 106115691389105) (lf 9297969755648862617644) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 1130531059214909452) (lf 1990887) (lf 1990887))) (node (node (lf 1006739465) (lf 3219847) (lf 8781442890692871716878) (lf 1006739465)) (node (lf 96218744414351) (lf 7822194189957278826520) (lf 96218744414351) (lf 96218744414351)) (node (lf 110514274869385) (lf 9371909855430677545006) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 1130531059885998102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615582834835) (lf 89620667564060) (lf 9076843001849941131286) (lf 100615582834835)) (node (lf 134702591025317) (lf 7527055294175667142684) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 109964048269376) (lf 5839167571) (lf 5839167571)) (node (lf 16980549875) (lf 1098975076504469552) (lf 16980549875) (lf 16980549875))) (node (node (lf 855771350710796430) (lf 918841538044854318) (lf 9002902911963730853926) (lf 855771350710796430)) (node (lf 1007677) (lf 7084360459103108497438) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 15033303136) (lf 778315) (lf 778315)) (node (lf 115457101795695841518534718) (lf 8559919828922833928200) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 8707502790911056789516) (lf 11208417415)) (node (lf 24741897609229) (lf 17046986878) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734412161093) (lf 117659287601196) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1130511268139532302) (lf 7315693637) (lf 7315693637))) (node (node (lf 401417) (lf 878287699444989976) (lf 7305649324896429572116) (lf 401417)) (node (lf 4362477615) (lf 7896026202248525037592) (lf 4362477615) (lf 4362477615)) (node (lf 15772246155) (lf 8265042163909842763828) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 1130511269615927332) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7895918115861830975622) (lf 864780749256523806) (lf 8781442902787499622436) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 8264961085922410414108) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330671253) (lf 7896161332227578953792) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975031351) (lf 891820488761327684) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6509797401) (lf 98966986162228) (lf 7305793455477668479024) (lf 6509797401)) (node (lf 2056371) (lf 7822284265248361283614) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 698134917183275016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 6051207670890045292552) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2885804043) (lf 3162467) (lf 9076590794773249785868) (lf 2885804043)) (node (lf 97318390243469) (lf 123158389456992) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736542807803314182) (lf 7084369475098456277038) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 1130493676355878932) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190542357) (lf 954852741401444376) (lf 8560181044298291658772) (lf 46731190542357)) (node (lf 105564995961004) (lf 10201464856) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912724082885) (lf 9298113875234985246772) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663150) (lf 1130500274633703462) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 204809) (lf 1134996726899245086) (lf 9076689887159191650340) (lf 204809)) (node (lf 7010591510958326464662) (lf 10469900316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 117661166649416) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023657) (lf 1130533262130511942) (lf 2023657) (lf 2023657))) (node (node (lf 3557138469) (lf 900825483422752832) (lf 9003056039848619868208) (lf 3557138469)) (node (lf 12953559213) (lf 116558836432926) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 882790748243132424) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 9076536749378697986056) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 7305739390291907379208) (lf 1335443)) (node (lf 2617548809) (lf 963880282359513160) (lf 7674737355146901635140) (lf 2617548809)) (node (lf 12953575599) (lf 7084333445201925619756) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 1130493675819008012) (lf 15101305041) (lf 15101305041))) (node (node (lf 112161730035853) (lf 3195253) (lf 8707601871202370748430) (lf 112161730035853)) (node (lf 91277957943850287122169894) (lf 6641539518842936737816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 4899528713) (lf 7896125293534955274286) (lf 4899528713) (lf 4899528713)) (node (lf 9076870068535266164902) (lf 1130493676490096662) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954862087519273109) (lf 900827138327379996) (lf 8560081966206000955414) (lf 954862087519273109)) (node (lf 93091568025198314593337380) (lf 9371657643955939688476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 117659958689846) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662547) (lf 882802294390292528) (lf 16443662547) (lf 16443662547))) (node (node (lf 4093878293) (lf 963864884029186092) (lf 7231952430489609371686) (lf 4093878293)) (node (lf 12416639157) (lf 9297933719155262193694) (lf 12416639157) (lf 12416639157)) (node (lf 6510256153) (lf 9298167931624653324364) (lf 6510256153) (lf 6510256153)) (node (lf 14020088513050675216444) (lf 1099008061853302892) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 8781541966586139164680) (lf 2617368583)) (node (lf 7046832137) (lf 1144026468625399884) (lf 8707908152260916215888) (lf 7046832137)) (node (lf 12953559217) (lf 7822284272944942678060) (lf 12953559217) (lf 12953559217)) (node (lf 1925315) (lf 1130534357749841932) (lf 1925315) (lf 1925315))) (node (node (lf 122889) (lf 3441021) (lf 7305793436785970806798) (lf 122889)) (node (lf 8781505959783715651750) (lf 95667712540696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035269) (lf 9372080992216517935150) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930637) (lf 1130534358420930582) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118208171548823) (lf 1134992876326379548) (lf 7231871364596804927524) (lf 118208171548823)) (node (lf 134702322458773) (lf 783712104586002460) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 7822338327135587500096) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 1130511270958104632) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191210140077751713934) (lf 95668451278894) (lf 8707908129171172032550) (lf 8191210140077751713934)) (node (lf 94905178124558540946620442) (lf 8264952079822667284510) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 139654889193596) (lf 1810635) (lf 1810635)) (node (lf 2089213) (lf 6124958618387998687240) (lf 2089213) (lf 2089213)))) (node (node (node (lf 4899020805) (lf 3424599) (lf 7674584201973245181964) (lf 4899020805)) (node (lf 59926672416781) (lf 963886881576763476) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115941660810297348) (lf 954857686519414828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1130517865209397262) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389090457404407816) (lf 774708756306296856) (lf 7305658332095684329492) (lf 10035389090457404407816)) (node (lf 401453) (lf 8265006119719660945432) (lf 401453) (lf 401453)) (node (lf 59928551710733) (lf 8265060178308352278580) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930401964) (lf 936838892849070116) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7896026205551422750854) (lf 918821190502998046) (lf 7305739405685070168100) (lf 7896026205551422750854)) (node (lf 93696104703966975552176150) (lf 864776897878818844) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 990909030104334484) (lf 9371900858127027437632) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880279) (lf 1044942876092203076) (lf 16577880279) (lf 16577880279))) (node (node (lf 794649) (lf 1144013272338382900) (lf 7674737344151785357360) (lf 794649)) (node (lf 9224227824150015983770) (lf 9371810767442782191646) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389402717) (lf 698139315229851656) (lf 8389402717) (lf 8389402717)) (node (lf 3326211) (lf 8559964864919107715080) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11476787339) (lf 3211625) (lf 8707800028486463782924) (lf 11476787339)) (node (lf 103915460010125) (lf 138551552344176) (lf 103915460010125) (lf 103915460010125)) (node (lf 118210990497927) (lf 8264961095818015064110) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986864231) (lf 792718756500865044) (lf 7986864231) (lf 7986864231))) (node (node (lf 83418980840616371656237074) (lf 1008895936929988632) (lf 8707908119275567382548) (lf 83418980840616371656237074)) (node (lf 3691421747) (lf 8265096191712208519192) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 9298167918430513791028) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856946257) (lf 1130511269750145062) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094462613) (lf 1144001175226966046) (lf 9076734923155465437220) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 8265096193911231774748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 7896161336625625464904) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007225) (lf 1107994370387132486) (lf 2007225) (lf 2007225))) (node (node (lf 1026919682631049378) (lf 12886237248) (lf 9076861030542101807152) (lf 1026919682631049378)) (node (lf 16980091061) (lf 138549069316126) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 936833943771676680) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 7305658325498614562824) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 9076545756577952743432) (lf 155655)) (node (lf 3691372583) (lf 963877535526600768) (lf 8560181064089500958776) (lf 3691372583)) (node (lf 4362592311) (lf 9298113863140357341214) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 1130533257969762312) (lf 8523603999) (lf 8523603999))) (node (node (lf 5167620109) (lf 3244397) (lf 6051207674188580175886) (lf 5167620109)) (node (lf 8707709976289488486564) (lf 6420169582758764707864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035937878814244998) (lf 7896071250339426730030) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 1130512368053829652) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235091) (lf 734173611149213724) (lf 6789140491931134230550) (lf 117108257235091)) (node (lf 16308953267) (lf 9298167903037351002136) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 105565330604086) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695761) (lf 1044926383417786406) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101165338640532) (lf 819749701120606252) (lf 9003074047650059616292) (lf 101165338640532)) (node (lf 31339772813337) (lf 9371954881531346681884) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951382) (lf 117661435084876) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1024123) (lf 1130533262801600592) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 9076626821371245559816) (lf 1409392645)) (node (lf 3825524745) (lf 13691543628) (lf 8560226106682844512324) (lf 3825524745)) (node (lf 17114325175) (lf 7379508371979579588652) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 828747552983023628) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911367) (lf 3211639) (lf 7305658328797149446158) (lf 96217938911367)) (node (lf 97318524510351) (lf 8264852997332330070040) (lf 97318524510351) (lf 97318524510351)) (node (lf 4899512329) (lf 123156980039726) (lf 4899512329) (lf 4899512329)) (node (lf 15638241481) (lf 1130504671606538262) (lf 15638241481) (lf 15638241481))) (node (node (lf 47832447049751) (lf 10469531676) (lf 9076626829067826954262) (lf 47832447049751)) (node (lf 101716973740181) (lf 94568469331996) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965257) (lf 8265096208204882935862) (lf 7583965257) (lf 7583965257)) (node (lf 9224480056519836713138) (lf 1130517867491098672) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 990895282651873428) (lf 107213927350316) (lf 8781478932684030279718) (lf 990895282651873428)) (node (lf 12953526453) (lf 95668115193886) (lf 12953526453) (lf 12953526453)) (node (lf 1549285556453179416) (lf 14227996756) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 2089087) (lf 1108016360619688046) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 8781587002582412951560) (lf 9597689991)) (node (lf 11611234443) (lf 15033983072) (lf 8781713156148537688168) (lf 11611234443)) (node (lf 614467) (lf 7822320301741961707564) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 738675560569667598) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5436219407) (lf 3383707) (lf 8560226076996030562318) (lf 5436219407)) (node (lf 1450033) (lf 98966247473176) (lf 1450033) (lf 1450033)) (node (lf 936859236700815496) (lf 7379562419573154644020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110016382146554406048989228) (lf 747687708499165220) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171532435) (lf 774708756708950046) (lf 9002758795676143108132) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 7822230220953321111580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433429) (lf 9371864829330008408128) (lf 7852433429) (lf 7852433429)) (node (lf 16443416757) (lf 1130531062167699512) (lf 16443416757) (lf 16443416757))) (node (node (lf 253977) (lf 864790095440904244) (lf 7305739412282139934768) (lf 253977)) (node (lf 2056381) (lf 7896026205547059920926) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 9371954912317672259668) (lf 2056415) (lf 2056415)) (node (lf 2072801) (lf 8781289765007005958152) (lf 2072801) (lf 2072801)))) (node (node (node (lf 109961364447366) (lf 3342681) (lf 8707610877302113878028) (lf 109961364447366)) (node (lf 90673421238059478307651596) (lf 1144030866671910996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 954875284611965122) (lf 9298167914032467279916) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15906676933) (lf 1071941932995690510) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161191059) (lf 864780748853870616) (lf 8560081965106489327636) (lf 14161191059)) (node (lf 532529) (lf 7896107267041817853976) (lf 532529) (lf 532529)) (node (lf 59928551661581) (lf 123157382692916) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574767) (lf 1062939682415673380) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1677910025) (lf 954849988058832926) (lf 7305793448880598712356) (lf 1677910025)) (node (lf 105015777091751) (lf 7822338307344378200092) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 9371954901322555981888) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1130534361507938372) (lf 16577781943) (lf 16577781943))) (node (node (lf 352291) (lf 954870335600754742) (lf 9076689893756261417008) (lf 352291)) (node (lf 4094074925) (lf 112160789856286) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 1130493675550572552) (lf 8389369885) (lf 8389369885)) (node (lf 3260685) (lf 6789140484234552836104) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 7674638242969750470664) (lf 1138823)) (node (lf 819750800901554310) (lf 1144019869408149568) (lf 8560226100085774745656) (lf 819750800901554310)) (node (lf 4228309039) (lf 1008893185466564638) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 1130537656016338952) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479093899) (lf 3244399) (lf 6125057700878335901710) (lf 112710479093899)) (node (lf 8707709976289488437388) (lf 85772107743256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453701) (lf 9371810776238875213870) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 1130531059751780372) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525703317) (lf 878296495806578716) (lf 9076536757075279380502) (lf 117108525703317)) (node (lf 64325255864371) (lf 7084261378811794538524) (lf 64325255864371) (lf 64325255864371)) (node (lf 8117504253868195217548) (lf 9298023804341949300790) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510992432) (lf 1071947981182058534) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 237595) (lf 918828892922937388) (lf 7305703377987562766374) (lf 237595)) (node (lf 4362543157) (lf 7084324430306089467934) (lf 4362543157) (lf 4362543157)) (node (lf 6510272597) (lf 7896161338824648720460) (lf 6510272597) (lf 6510272597)) (node (lf 2056435) (lf 1130538760359821392) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 8707745983091911983112) (lf 4630683653)) (node (lf 3288637449) (lf 954875284275494988) (lf 8560226107782356140102) (lf 3288637449)) (node (lf 1581121) (lf 7896017206044386557996) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 936833944040112140) (lf 1876163) (lf 1876163))) (node (node (lf 95668115988618) (lf 3342711) (lf 7305703364793423233038) (lf 95668115988618)) (node (lf 105015240155279) (lf 6715389545532692463640) (lf 105015240155279) (lf 105015240155279)) (node (lf 7047028745) (lf 954858786031042606) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 1130512368188047382) (lf 15906726091) (lf 15906726091))) (node (node (lf 84023517546404981246148614) (lf 963856087936163868) (lf 8560226081394077073430) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 9297933718055750565916) (lf 103916265447589) (lf 103916265447589)) (node (lf 15034097868) (lf 1008906379606097974) (lf 15034097868) (lf 15034097868)) (node (lf 13724936101522781667380) (lf 1130533260654116912) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 2080563215) (lf 1144008871808360492) (lf 8707745999584586399782) (lf 2080563215)) (node (lf 516157) (lf 783713204097630238) (lf 516157) (lf 516157)) (node (lf 761939) (lf 14362214486) (lf 761939) (lf 761939)) (node (lf 14093884496544902529086) (lf 6493884492663606050824) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 9076842994153359736840) (lf 10134610055)) (node (lf 15771984011) (lf 16912769148) (lf 15771984011) (lf 15771984011)) (node (lf 1663171) (lf 8265060173910305767468) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1130500273023090702) (lf 7047258181) (lf 7047258181))) (node (node (lf 401421) (lf 3506559) (lf 9076861011850404134926) (lf 401421)) (node (lf 4362477615) (lf 9371756720948718764056) (lf 4362477615) (lf 4362477615)) (node (lf 1044949476249731208) (lf 7896071253637961613364) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127590605) (lf 828752501791981604) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782210711) (lf 878297595452440606) (lf 7674638258362913259556) (lf 118209782210711)) (node (lf 65424767508519) (lf 7527091322972686172188) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 12885819456) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 1130534360702631992) (lf 2023543) (lf 2023543))) (node (node (lf 794655) (lf 13087703092) (lf 8781478938181588418608) (lf 794655)) (node (lf 2056383) (lf 9371765731446508404766) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 1144037459111051360) (lf 1728667) (lf 1728667)) (node (lf 139654889996480) (lf 7305577260705321746440) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 13423018121) (lf 3490139) (lf 8560081960708442816524) (lf 13423018121)) (node (lf 95119232770189) (lf 1144031961552699459) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630279) (lf 98967723868206) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 698140415546802196) (lf 15369543845) (lf 15369543845))) (node (node (lf 7748434236364146507923) (lf 10939990040) (lf 7305739396888977145876) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 116558433779736) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947084) (lf 7896161325630509187124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654017663206) (lf 1130537657895387172) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1677893641) (lf 1008913529518686238) (lf 8560181053094384680996) (lf 1677893641)) (node (lf 100617327796375) (lf 116558702215196) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839052823) (lf 112163608428616) (lf 5839052823) (lf 5839052823)) (node (lf 2023669) (lf 1044943975603830854) (lf 2023669) (lf 2023669))) (node (node (lf 1400995) (lf 107214598438966) (lf 9076734929752535203888) (lf 1400995)) (node (lf 8389107757) (lf 918821192918990878) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 1130500272620437512) (lf 15101304989) (lf 15101304989)) (node (lf 3408145) (lf 8560027915313891016712) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 9002803816279254106120) (lf 1204363)) (node (lf 8486322024707295297670) (lf 954873077803057187) (lf 8781695115361749106744) (lf 8486322024707295297670)) (node (lf 8523341871) (lf 1144001175227334686) (lf 8523341871) (lf 8523341871)) (node (lf 794719) (lf 1130481581190922252) (lf 794719) (lf 794719))) (node (node (lf 112160656171146) (lf 3408241) (lf 7305649321597894688782) (lf 112160656171146)) (node (lf 61026184060943) (lf 9371648634557661675544) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416071) (lf 900815590502498350) (lf 5436416071) (lf 5436416071)) (node (lf 16577781959) (lf 1130537656821645332) (lf 16577781959) (lf 16577781959))) (node (node (lf 954848893111279762) (lf 819740898585133084) (lf 8560036930209727168534) (lf 954848893111279762)) (node (lf 64325255864341) (lf 7895918118056491204636) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898083468) (lf 9298059833138968330294) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1990771) (lf 1130538757541249062) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 954857684640227372) (lf 8781442903887011250214) (lf 1269907)) (node (lf 11511056563710617616408) (lf 7895981169550786134046) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510272537) (lf 963882477960216652) (lf 6510272537) (lf 6510272537)) (node (lf 68727329366077) (lf 1130537662458789992) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 7674737322161552801800) (lf 2617319431)) (node (lf 7046733833) (lf 1135019269370642508) (lf 9003056051943247773766) (lf 7046733833)) (node (lf 12953575609) (lf 8264961094718503436332) (lf 12953575609) (lf 12953575609)) (node (lf 1892547) (lf 1062934733606715404) (lf 1892547) (lf 1892547))) (node (node (lf 122893) (lf 3375485) (lf 9076590795872761413646) (lf 122893)) (node (lf 131403384938639) (lf 8264916047727113371672) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035271) (lf 1008901981559586862) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 1062934734277804054) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879251) (lf 85769423708188) (lf 9076861016248450646038) (lf 118207768879251)) (node (lf 134702591025301) (lf 95667980976156) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 9298059838636526469184) (lf 14430150867) (lf 14430150867)) (node (lf 16443662549) (lf 1130537658700693552) (lf 16443662549) (lf 16443662549))) (node (node (lf 999886538786652302) (lf 11677491246) (lf 8560226090190170095654) (lf 999886538786652302)) (node (lf 516147) (lf 7527082316872943042590) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 138553498501216) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783983) (lf 8707493781512778776584) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 13355901063) (lf 3490125) (lf 8781289767206029213708) (lf 13355901063)) (node (lf 59926403964965) (lf 17046683715) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115943860034904130) (lf 123156845821996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 891797947900542990) (lf 7852564549) (lf 7852564549))) (node (node (lf 663561) (lf 734173610880778264) (lf 7674584206371291693076) (lf 663561)) (node (lf 62126769446959) (lf 8264961083723387158552) (lf 62126769446959) (lf 62126769446959)) (node (lf 1053954476615417994) (lf 900818889037381684) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930598604) (lf 891802896575283236) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7896026205551489900690) (lf 864777994370547742) (lf 9002803831672416895012) (lf 7896026205551489900690)) (node (lf 65424633159703) (lf 105563585773596) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206549) (lf 8265096213702441074752) (lf 134705007206549) (lf 134705007206549)) (node (lf 13798732086116386390070) (lf 1130512371275055172) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 532509) (lf 98963563241524) (lf 7674728336952530599984) (lf 532509)) (node (lf 1400987) (lf 8265006123018195828766) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 1130480481410842632) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 6124994647185017716744) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033287691) (lf 3195235) (lf 7305739392490930634764) (lf 5033287691)) (node (lf 130304007577765) (lf 1135030262339436640) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217821732469624815622) (lf 100067235512366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 747682760227078164) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801155093) (lf 954846689523949592) (lf 8707754996888236507156) (lf 46732801155093)) (node (lf 12886352046) (lf 138548666662936) (lf 12886352046) (lf 12886352046)) (node (lf 114912724082829) (lf 9371900851529957670964) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017630382) (lf 828753601303609382) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 466969) (lf 1134993975838007326) (lf 8560226089090658467876) (lf 466969)) (node (lf 9076653869361651925158) (lf 138548935098396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 123158724870216) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023609) (lf 1071965573368102982) (lf 2023609) (lf 2023609))) (node (node (lf 88255274414894044026257412) (lf 918839888039215168) (lf 9076843016143592292400) (lf 88255274414894044026257412)) (node (lf 12953559197) (lf 117658348077086) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 1130511267736879112) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 6494001586253917896712) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597587) (lf 3424565) (lf 7674674271766769500168) (lf 1597587)) (node (lf 7046750245) (lf 963880284506996808) (lf 8560181070686570725444) (lf 7046750245)) (node (lf 12953575583) (lf 7895990184446622285868) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 747682759690207244) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1171471) (lf 3277173) (lf 8781388847497343172622) (lf 1171471)) (node (lf 91277957880799342247591950) (lf 7084261376612771282968) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729259986953) (lf 8265060175009817395246) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 747682760361295894) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 918823944650850332) (lf 9076590800270807924758) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 6420241642551826022428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 123157516910646) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 1130511270421233712) (lf 16443662515) (lf 16443662515))) (node (node (lf 6241361941) (lf 963877534184423468) (lf 7305739406784581795878) (lf 6241361941)) (node (lf 106115288719513) (lf 9371720695450234617886) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510157849) (lf 9371954907919625748556) (lf 6510157849) (lf 6510157849)) (node (lf 14020088513050138345532) (lf 1130537662727225452) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 9002902895471056437256) (lf 4764852231)) (node (lf 7046897673) (lf 14227767363) (lf 8781695128555888640080) (lf 7046897673)) (node (lf 12953526449) (lf 8265006130714777223212) (lf 12953526449) (lf 12953526449)) (node (lf 1925283) (lf 1130537656284774412) (lf 1925283) (lf 1925283))) (node (node (lf 3288457225) (lf 3473789) (lf 8560172033800502018062) (lf 3288457225)) (node (lf 8781442908838841073806) (lf 8264925054926368129048) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912455598217) (lf 7379517383576880857140) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930605) (lf 1098963531296833558) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615582834823) (lf 1135014318951071772) (lf 7305658340891777351716) (lf 100615582834823)) (node (lf 6936804533563976614036) (lf 6715425576528734748700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 7896125303430559924288) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549845) (lf 1130512370469748792) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080612377) (lf 107214061568046) (lf 9003056034351061729318) (lf 2080612377)) (node (lf 1564861) (lf 9371756724247253647390) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 963886876006727764) (lf 2056413) (lf 2056413)) (node (lf 17114833121) (lf 6493893499862860808200) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 204809) (lf 3178841) (lf 8707601870102859120652) (lf 204809)) (node (lf 59926403915789) (lf 116555749425219) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681115943859833552900) (lf 8265105209906579554348) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1044920335231418382) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 774702703288090648) (lf 8560036929110215540756) (lf 1204243)) (node (lf 7583703085) (lf 864774698855563288) (lf 7583703085) (lf 7583703085)) (node (lf 59928820162629) (lf 918833287546896436) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 936838890701586468) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 918841536971112478) (lf 7674674287159932289060) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 9371810766343270563868) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364884) (lf 963875880890449984) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880247) (lf 1130531062973005892) (lf 16577880247) (lf 16577880247))) (node (node (lf 6510092313) (lf 1144013269854871604) (lf 8560181059691454447664) (lf 6510092313)) (node (lf 1548349) (lf 7527172388865490616350) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 1130484879457419272) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 8707538817509052563464) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624270987) (lf 3228009) (lf 8707908114877520871436) (lf 13624270987)) (node (lf 130304812884133) (lf 139651063988336) (lf 130304812884133) (lf 130304812884133)) (node (lf 127007083520135) (lf 9297978763947629002798) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927751) (lf 1130500273425743892) (lf 7449927751) (lf 7449927751))) (node (node (lf 83418980840614172431630340) (lf 89620399128600) (lf 9076843000750429503508) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 954846691403137048) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323589) (lf 9371954894725486215220) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946225) (lf 891803996086911014) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715094462601) (lf 1144021518340046878) (lf 8707908128071660404772) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 954848890426392604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 954873079682203720) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443580601) (lf 1130538759688732742) (lf 16443580601) (lf 16443580601))) (node (node (lf 125355869642914) (lf 12885450816) (lf 9076870037741356564528) (lf 125355869642914)) (node (lf 12684992669) (lf 139648580960286) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 1130517864806744072) (lf 8523620447) (lf 8523620447)) (node (lf 3359007) (lf 7674593206973476683784) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p35374 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd161a483c106894f0e2f493c18c12187a966c05925994efe09e86110b0d4ef608785f30abd4eee29593b6a77301940adc00f0131055e0ad801102ad1d5e33b864d0e321a8c43d88b3114a1d5a0fdc1eb03f52b461c98385071e2b42836d06f20da1c0483953b78bd2187a370c017011e49fa36ec6e10c561b729dac52b0bd6145a9d9c7870bca02242d886c304ce4ec645f88179136205a9d7caf50a422baa9d6c24305414e0e0ee9382840719bc10153ab8a9e17529d4c079012906ee1e283bf0c1a06ea9d3c08920f9085e2128429042d4e969cf81c703b62f629d1c1c72743076c5e9539f95b20734551539d88460dd29cdc0e302a92afe55f81c703ba2eb255fcabf2733073c54d539783ba073c55153958a5214846c4527785421e2493b53938f921b628d8c6790cf646c29c8c0e302314e3e03c80aca71b01e4054538b80f202629c4d38727062bca9c3c1e1270b077456c538383b635329c0c5c707b94dfe8f591ed0df647a294ac195252a17529b7c1950b724dba56ec10b15b94df69be8b05039e2aa29bec1c703ba303a9bdc1ed0d32085a279c41d09e54de60eb8a8ea6ef02b4123807905194dd622585e90bd611b29b8d33726e120e6468882d877a20e4416435b86b64dce46588239162208a9b8d371152207045535371838e074c58c4add8be6494254fd37115ba07840e78a9e95bb4dc455381cd15b94dc60e381dd03b62f5a9b7c0ad037506a60c981a88f731ee420e86f0a66b4cd49b6c1e103ba0764546536b8c1a187a542d36b03b607340eb8a84a6d74dac54681c1153d4dae0e381d3161d4da603c8096a6cf06640c98096a6cb211c44ec8b511394d8e03c80aaa6c307bc1238020a6bf1074220535d8026191a9adc68708eb111423a489f9122227a9acc2ff07b94d5e0f686950c8d4d56008801701554d4e12282baa6a33d441898e9690b722f4458885aa4cf1e1c933534f8c8e1e3c39085d4a69b2e0c0e08c0ea6971024219445b8886116a238c44508e14d264598844a68f066c547479b8f0e1e6a9a2c0c901ae035483647998f0e1e629a1c78707d61e6a99fc78f267d4d06221864f0946116a99fc71d0ba94cf60718116a67706e421684290de921d621288748b630fbc361879e837306540dc44f3848a0bbc16044ed89da16c427953398bca1af4933533783ba07640e78a84a66b4cd454881d715b94cd60e981db16b51f5e0f5866d066a0802036c04900d91f5600687d70fa94cce35984d6a66301ec27b8098a5f7015c99852ad85de4ab2004c00900024bea998c44d0b024cbe34b848aa65b10ac3dd532b8cc61aa2994c1ed04254c960f69324a64f07b434d8212a64b0da410a45538a9a154c2ea532383da1a3c10953218be2144a98fc7470f05218e17f83768fb31f6443185a6a63b038c0ac47bb8f1a1eea412c89110494c6e155931983da083a98bc44b262b07ac010531389fe14ba988c5370ba94c3e25993029143199c282846c81ff001c00080fe8fe722d43f9488d916622323edc7db11414c367348e670ba94c2e3378468a58721c442140ff81fe4b0c2d3530990c2201e45a8806a60f18542d45305896e4c0e34692f2a6031514572480981ca0f723efc7df10114bfe0cc8080a5fb0aa415283dca5f7169c962845ca5f3220497bc89110c54bd603f80aa890b113424252f3889a121a978c6930d360af2974c44d25d14bbe195866d0e3e1d32976c6ad0ddd4bae3c682170d2a1a643dd52e98d36121a973c69904294b96295861ea4a717bc92952e387fe069a970c10b0041069e2f981a6a5bf17c42ae52dd889a122a96dc44d0d36122a965c19325954b660f6869b042d4b5e2f5852b0a1d4b562f9810f0ac94b260c992c8a5a722443fa48879152221a968c5eb0a1d4b0e96187f2a59f22d441e52cd8d36085242ec887115220fa409c8bb10251f863f0885ca57b064c95e52cb8bee4b261fb81a8a58f169c962c83d258722d443052558bee495292cc62724b220ea95ec5f925794b0641e88b510f94afe0ca819901554af620181a8a577017c7f252b991321c4295bc81f116222f295ac6910ddd4ace12282bca56318d431d86eea51b18a431586ee918b1c4c44cc8c5118e22523f1c7e311310fb61f6928ca55f497c45b52ad87ea1102955c3a524b94aa61bf92a787a20b12952c1ef03e20f72951c24505154a8626985d4a53f1e2c20086d50f4949ee3c3927aa53b011c034529b809e02aa93ec40724f91ff645d87fca5334a1c2195297814e06ea94ac0eb0371207645d881ca527113c22885d4a4cb499438a529180ae121a947c6bf04cd4a362f386bf0f3d4a2e17f9289848a0fe41ee5287917220ca942c1db15c54a0e1fd9281821a494293fc1a9034a0fec08c527d85fa0d6a93dc5e70f3949e6088818c90eb065409d81b88def19ac23546f58dea18cc37b40af815e003c058483791a210cc3f2c7e5106d1f4e3e988750c4d49de93987b2a4eb04fc0c55273919a206e44d881aa4e30a8444a8819918e2062937c0e3004149b60ca81baa4d714dc2af5269847e1c52933c7110f3e499644b88b9917622e2931c04701551ffe46387fea4c3233c402c8731009497e46388c4a4bb0fcc220525b87f20a1a92cc8b310e9495e46288c7106149560c9809324a70ffc0d441a78326043c0d352518326069a927c4d10a19) (ReplayFast.packedGroup 6 0x1fec7f6822b228207b411f915f27f6453c76e817d22f2016434d92cd2216084c1b382ab2132059c24f81b515c706bc551486790ce04ba24fcfed0ff608fc8af822b228205f40f683a3259905f67f6817517c6435c57391b10ff61a7c2668fed22da127c1159141047e457c43b858902fa2b8a5f1cfed0ff608ac8a081ed047e457c9fd914f17c6442c1b48055041e0aac84c80bd1fd92f8e7f680e102c246c43fd916d0cf211147f6849f15ce159c23b884b11221fe4097834b045645040f693fb229e083c15593c721312b9e57393fb229e1fec7f6822b228201540f6823f22be0da4a0c820e95cf1fec7f6822b2282505c88587fb1fda45b424f822b228207b411f915f27f6453c34f887722fa15cc2668ae70746083c15482ab17c5516e0f6821504260d8c97e46e18bee1b8243bc1ed10ed216645d8858a79b110c32793cca7b711149ed5459a67e1754075853ea8af09ec17c545585564e3aa29c05925b54eae07385d48aab15549d554518ade35d222ec44308b9510633c8474a36346c43fd53fb8ff608f47f6517983da45e29edc56f08ed4a4601b929103da45029e9c1ed06d64b32948c037006a4504885917986d24b328bbc07b0ba922be02992dc90ef1a649fd46af8d5e17523fdd17927a612348bb868d089a4a449ed91770efe45ec3bc917d0e3221dc342917927a61234020857106ae1d64457882f0ff6513c86b94411fda0134a265441a2ee45e434693d3091a129ca20544f81c2058c097544d830201aa2bbc57d0aed4a46948910aa897113402b8581091121de8bb91790d1a11349e9848d10ee4502a24c5f10abd50f63468487889a121a9edd17922ee1a349e9848d089a4f6c243c04d090d4f6e9ed943d22814f6e8bb91790d1a11349e9848d10ef0164243400b8cfa1aac3ac88a7115e22d441788770ff6189c005812ea2f345dc8b68445289600cca268fed0092012c88591410d0e45e48af87790efe45f48bd856f06ae513a8bcd16d289651347f6804b22821a1c0f28047213201248858033088a45dc1a694490d121a2c8bc917d053215cc9ed5449a89245b2a20d44122d1513e38c8759115622444258478a89b45b424e93d2910b22d4442544ba2da4f4c246849d00d23fb29edc20927b611e2a24d3d3092245a48bb848d28831984354543f8cae1524398488f9152223aa0ac25d0caa139ca124827918e209c1de53d3a2ee4f4c019941500b2015c02680532282442c7f6909903ca50fc3bc877f22fa45ec0b383570d0a15c438c8759115622bc448882f101a1fec10480a1026150fe02c9141009a50f67f6822722bd50568bb93d30f025052a0dc3f9068d50568b684450066457ca0a80490096011c885914121320d3434381690ade11dc42588910ff206bc0985415a2be3fb4a0a8fed282f0144a0b53ff8cba4ffa239c44508e5501631d86f2a79315cc1a893c8a7a745dca0d8fed288e4f4a9f5c44302e251029e9d41b1fda45dc3c0806522be45b40af8069098245a49e9817b21ae50f422281ed0d1e08541a5837322fa1a0c2b69440a7a745b403484c122d2057c8af910b008615bc9f593d30d0650fa9e9c44508ee2114a0288b322fa217c3b893d30b4d4fae1a5834d27d5511e226868d0976121aa22c1ed2599510e3b4837a8acb05ec03545618ac216ec2b254418a8a00bc2d3886110ca22d4438883d115a11743108758a87b4504a1e943f8eea45f2a1ec687008a15b41a793e5280b213443888ad0eb21c64a02543b87ea0a12433c7fb105e219aa1cc77506f12f8e8858edd213206d40d78be2a86f1da42c45435805603842a2819b01f511ae225846aa86717cc0d254318c561bcaa17c3d1057550b620d837507821102a15c02f0a8a038422e812f107650a645987f6a837506c8bb5415844e4502198c44b28290c9e198832707b9506e3c0915f044e08e48a0941b229d509e41e8545116a21842d554258d561b1a92cc6ab24b14e3614881ad2719508e070812ea8430aac991541f8c6e18e4010541d86ca0f729edd3db1099506e99194198556505e05e9098a82b142423454138a0e13ec2ea45778aee1752a08c67f08e9503e0a1818aa81b1d6c323540b80724f92a04c4b30d51122e2b3848aa80f22d443b86268fb71f6c42148a591662292a02c77b22f5500e3b4848aa8032134374887111254ffe35686daa7fb0a5437453fb86d608529fcc443004a11729fbc6ad0de54c760be931ca7eb0d2c10a53f3849a0f729f8c02527a94fbe0d79098a7db1a3c99253eba2824fa634793e783da08529f2c4450d0615b423b53e3855a4c8a8d8d1b127c63fb4026849b22d94f8e05e849f2132014c8b651b180664f8c7f6804d0092012c023916d221645048d89099088a030c8a7822922be15bc23b884d10e2203c9efc43f27bd4f8e05e909900a208ac8a053e1885a184c0dc53df83ca0bdc148820906ae4f763bb917c84f309e413683dca7b721c440753d7909a4f5c35153d98b8a14329ebc87111054f5622186570a8611729e9c54322f5162e22684b508d516262c485c30b154f4602c92e8a79f14dc2c3471b8e3619ac32353cd8a8a11729e4c37d279204ba37bc44b0ded4f2e222847702564f269e2884a95cf059c2b78ae686fb1a0c2b9847686f70dec1e4837ca78f00ec0d7812a8907113424153c591221fe21a4c053090d)) (q (ReplayFast.packedGroup 6 0x45063e68d34a217183493650d78bde069284cd09922a208848a15099845208ec89c505d855a3fb634a93289dbf1a6c2444edb818a036c8484be38d1a1222463c163285522ee94994588163013c05848b180864f2a455c7872671226e0c9927e912305b4a1a487987de4eca439c1ed25d521c61f7928e82fb112c0be47a18d121aa238dc6ff282916c6225871a86fb11141be41f78f0e16c20f1c7870f4106860f181f6831f063c0d044578886115a22cc44308b1117e221845e90df0e0c93e41b1832206c2104c1e5041111de222847690db10a494b47af8f121eba3dac7890f691ec63c487b08f5b1e243d643ed8f0e0fb23cec7870f3911e622284788f3f1e1c3cf47b38f121eca42bc4a5279920a64398828905f21cc42b400d905e0032432c87110c92136438884c90ab226c42a47f191361fc240fc8b1103d1f7645d87dc877b22ec1de48539176214a434c8c710d12086463882090d72244455462790f2189a2dbc86d0b6d21a643485b6905321bc2db47dd90d616da1dec829077900363ee800c916b064ca1948b38d26120a450c03f2821210e2f7936a907b1274a054349889a0d2210bc1ed042d080e0f58202901f01149ad47fb889e4cca3fcc41d25591fde22588a08feb015499247e98d1e4caa3e8c19324a503be0cb80ee8e4f1e3c393425183de0942108c1ed0421135e22784d68347064c0d141a5832606920d5c193035508060f5820083fb07ac0fe41ff83d607fa233c44b08cd11b6225846c8d6b1e4435a4489889a1222184c1f1061114fe228853e836f06540db41bd832a06f20dac19503691e963c587a48e7f0fc493d4469889611a22b5c05517c515a634b944a8a0f01549f6448b80a250821b8c05925b10d56225930a842717d494f420f807e0114847417d8a0211a2040c3d107960dda03ac17d00ea012404080648147008431b82128103028c8b68081008a450401f909902fa01d402487fb02fe457c11d914f055602c60f680b10276083a094c1330041028e051815f0251028e051817d00ea012497480a306e20d548af4371a7921fea1aac17d051e01d2154c73f0f9d0a3e0bf806c814705f40518075051301240bd8064814705f405191410d361fec25a9169091a113403a804921ae15149e6883d116a218424540a3814604a60be8ee100e9028e3fd807502fa05fc1b84075a216028c021916d02fa01d401d90990d36067c8a781291fda457a0cfc04b03da0aac10940a38252028a0cec28907860a3a095c7690f0504a688581650ff6442c094807502fa012c021916d0d3608548be857125e6123425a91690c9e00242a187e88253442c0b2817d00ea012c032807502fa07b404092cd0696012c34d821522fa442c2b887fb0302435c1549169096a4bca03ad10b02ca442c8a080750a0d03ee9ea92c50b5501d6020808102fa01d4026806502f901d63fd8041010205f43fc84b522d2110c246804d089a19ec0f28edf1db6060486b80e10a8a4f3401788431076210443888b31122203c3e887f70fea0034a1a80fb00e241740cf819d00ea4264095812906ae4cbc8be412980820794104938d025104ae2b3812b035a02aa1a9c04d25b901de37d86a280eb01040d793c700ee01d4094856b0ad20d4c1aa882b8b6e0ef4415886e8ff305f402080810fd7013403442a98886193c252942a81471fec8af93c927be07b4040869b02fa013410982ab21320aa414892cd0696442c8af8169089a4f748be83790ae20c140108071035e04c43fc88910fd6028a9eec1ed01021a6c0be804d27ba4b329efc7fb22be08ec8a753dd889a500a245c48b0b4d4f3601793cca5cf0134948c69325e54a2e02692e89dbb1ab436b40819dba442c0be8049010245ee0af80649dbb059404043318cce0cc2573c423251520ae439882a908b1c0c3514215809621da040c0810ff605f4573818122be4f240be808115ce06048af82151fda453a10ac17d009607b43fd916d0cf2111424d808115ce05ec885856f08ee212c44887f9108a1a6410a821306960aac9f78130908b05f43fd916d09360204573817b221615bc33c844508ee2114459885f0b52212c44887f90302457c8be8351039e04c2573cedd0ff645b424d8679088a4fd48bd910b0ade11dc4268871101e2b9c9ef914ea2f705f4770c04900c93b7694891409153134c2894081a2da020486b88a927b92b9e11287fa91531fec24d856d27ca2114459885f0b4e151c3f4c77d22f51c5e307932c81030204283d1410ff60dc6114915e810345b43fd915f0936435c33c844502fa07b40258081221603842b78ae708ee45f4425869925cd02060be804b03da45b49fa87fb22be126c86b86791dc23b7411d8be3229e45f42b693e5109a21144248871116622a4456885f0fd2169c2d485410a8e15148bd91690cd6112c236850706960dc41b781350eb2008438b808105ee0bcc21e936107b90206269844b03da083415682a50556191c04085090d69141e0be844b0ff608ec8a7804b03da083c14882ab2132141c09b802100e2073c05145078ff608ec8a78d1d071202dc0ec8d4b20ba2dc421e850724a14fd63fd915f25224f261149140a5cf22443fc93f5289d4a460be91b1809601927f6c23b0ff52f8e0f6837325cd2b9e22293c8893f1f54423417d8ff63fb411f915f02fa00e4948916c82fb) (ReplayFast.packedGroup 6 0x211c42692cf1106088490d818122020864a13918924921f5c260924d279248b2a4cc00d23fa12ec1129248a92f011c034800d23fa525c91d84b901b64912a4bc0471fda492ca49908100d2123403c9137001a3e8c7d080430ade19fc23b8847109a4b3c441942724921304a46868f245a4624994865b0062116c15a84d901324da41ff8286a92b15bc24b8476a84f011c00691fd04760894118921b238646247f687d7249649343819426a927003406791fca92300348fe8fa31f42060490d822d047608848c4948fa492470ca46c68f0cc6522e9f3932904022b9c0ff54898cde0802a43c3f50882127e1e5828a801b00348e1804b093e520e2468068a60f1a3c26186a8912312fc034449f9122433c00691c3264a492c24f923b1142211c967804b260e44040349483098612fc92488572459520e44890cf28ff031492254658cde07fa24fc00d23864c94925804b260e440403484b5097612e49169249248a19d4380864f28c9003600693072202127c924947f00925164916802f0a8a520c26184bb248a48ec4078847259e117422c86490cb613848c49081290b09d40ff5483a29e51fe24f9249226e51fc983910102c603840068891219e1a1ca0ac56f035e22c224fc00d260e440433d8229043e486c8c487d7249a151c24f923b109e44dc0b19087a7b615bc3ecc7d9109500f60708073004e00f2427c04902fe019224fc04d00d211e625a84b9210d00f6222849f27b50036246800d2492126c01e400d891a00349168491007b1fac91d400da82a49142468891219e00f40f2930722021984a2c817d0d52013402490810ce648ec89b8073004e1114070856f001a213c23c5415891a12ac24b9249287a48ea983d307051244da983c11f1122433c0d79415248a520c91d85890ade4c1c92484c3271a01bc8e1818124360dec1a68bc725d614c2983d483247615bc08f8589282a491444890cf035e059424d867927b622c4423884b00064b3c97b8d75097e48b4327845b09b24c1c2975483a82a4914a40c04d267151fe91d9467809a511aa0ac89125b703148675097a5b6470a448c047112248b4a2c9249212e420403484bf01a24912058c2ab01612246023929d091a519c90d9481238601940c0817f220244dca0a884728fe210496988912102425c92484bb24761a1c9ed547fa8ce486c0238065030244042a2802f253a123442b845d2492196ca3f9188a82b519c90d804700ca05fc89b818122024a7424692cf0fe650544489080a903519c90d929d091a011c245819f0556492434d93190c9e48ec1a58369226e01940218443030244042b788c6a8cf011c7d18fa128ce4624a3f92490452470c0cf82ab0c524c640ff820105fe09cc13583dd084a02baa3fd29d0986198c92281ff04ea03448405467846a086c924848b238551662608068a82b00bc2a2845908ba136432d938b04ea462299cc4b900d1443e0238064a12f01e4023909700ca462413a81fb01320254851c10d07f6427e2fb9250a12f011c10f94552385421e922922d0452486ca0a91010a2f060403245118a2216f428b4fed856e3fb25f1c56f221d083e107804b26722f8c96d909697c74ce41078be3091a01d4a3f9481213e19fc85190870ade51649ed50a382fe15ac84990a30ada519ca1a8470a9034c9476d547fa362083a9edc04327b551f638c93d50eb221ac420547b873e1102a3cc56f220d51de386870122a951d617f833ea8e7093432354718ae21d62a37c87d0d4551b63a3874508d951ae0d7857317ed15662ac846ca8d318cc36b546782ee18642b685a8a21345d4884546590ae518e96086a2a8c31d1c2ad545f8d124fdaa2ec55b0231513e2fb93cca53f15bc88150a181c24f1a841c4df2681083e5f1929f09764ce48479097041e1a1c84150958a8a058c2d3508397c612ec84b848d00ea420c843856f289e50d423b508380ea2f8c30c84c1212a12ec84b848d009201940af817b210600bc2a285ab10c2217c967934927aa4f94850877121455166a1a944f8c3205942d4544b85220bcaa19c42707b9506621f82f8a53f506499c908f2136425c9ee820f17c6123403a86192866421c0b2856f253d50d697b884aa8670124032817f0452424a8c0d3e50ada4602a15d2b10ed9509e32686a2a843192c38386a2a833506403a80c5211d50665f184b5009a123403a9339213642541149093283201921b2c36502b150660c094152105505e19b855aa82b18640b69411a84e215aa05c69325b9500e2f4855ca7f710b4309926ca7eb17ac286516d805645b29f7c57122b14fb61df837ea7bf198423453dd8cf61a1c8b753cd87ee49429e5c41f03692f8e9549339212e453c843856f17c635d29e4c02f27a9443e2b6910ea53f11dc8c0c84b25ee16a25f1c07526724a7c0268be323014ece652812718ed4e360258068a6b70c140775339818a01d284cd09922c244ec1129148a66717dc0d2532f8b8a187a992c04b20b945d62b7857122e94c2e23484670cd6157a975c60d036d4b6643d86a2a59b08a489f52ad8ab21bda954c04d09094a7e24b9096a52f01345f152938c2606f2947c4d325fd49fe76b8ed90ba949f621192a8a4f70d341a7910ea4a701ec27d87faa30312ac84d517d8e1a1c148c0516d89c24d028b4c66708d1457e34486a90f824a328a7c04900d1))) (q (q (ReplayFast.packedGroup 6 0x552e1188e32aa8f17042e9844b0a2a096c4c883c52a8d552612d844b078a170427382311eba551e4d386bd13561dec3d249838c5e112c4c1825d1322139c0ff8ed2930707fc70d4981832e06644c189810041551612d8e1aaa8718bc0ff47d98ada1f649f251898d3601648c44b0f83c22c3aaa0c451089a1612a9fc6670cca156aa9ec6110ed2053c2c3553b8f221acc2ea55398be601fc03c85d5078e06a2a9bc147029a00823a4c44b089e143239dc73b0e92191aa9ac4250c22053c0dc5533884a04ec0da55318c2204f40db552f8c2204f40dc42698b9617142c3426584d20ec41324b0f83b2073c587552d83b22462a8ac5f92a2954ae0868344a56f3fc48bf822b22890c8e95b8322aa3718ec3a642c38bf2546a15fc2c307960afaa94c10f1169542e1fd950aaa4f047c04f81b0aa4b043c2ae55238fca54861c78432aa3f05040c5551d8bde4a0aa8dc10d2a2b100c9284be1aa2a2f840e68d3484231a64108551984860b2c43c55178a7a03baa8acbe10f9a073c6bb54f98c0e10643aa94f8aa27014498c55118dce543e20c86070f655436837819b21cd542e08681a2aa131af4a83c51d2571541633481feaa0717943cf540584865012a80c7210a7d53fe9d8879ea9fb0b34a5954fb8e460d8aa7cc1270f6a49840d854f7904e2044131481580aa4c6218dc3e705fa0e140fa831b102a09a2a7ac0f1034553ce12182cd04cd078e36185e503c507de2f281f6a9e3100c0d34815903e2052a77c7770b1153b6105939ca9d710343d854e9871e4d2aa3dc41b28f516d61f5872b0f3913be95c87110b6a13bc44b54e7871e0ba421954e58dce1ecaa71c2ff068553862e28512a9bf144c28794dd8cce11aaa6dd2990f39536617e872b2951535e21992870f3d535641784e8a9a74dcc3d854d18222157aa67c5ef0fa249440468103004152a61f594a90f3953363358468a997182c30f54c98a7203baa63c21d232553161d58440a98752fc14254c1a4ca1e62a5fc669040152f60868342a97714dc2c24359840e0d62a5cd32f0a2552de0888342a96b014401054b38dce4ae2a4fc62d293d52c629088aaa5734ae43d944ef90a613baa15c691285552be20d83a1088152b63068874a9571a5c24154a9a56e0c7aa53c11324a12e263618b88a94b1d543d854a3a51a1e82460c697090d20be41788c0a9430a1412486d6a93f18ec36b525d88360e6492e548b8bde4b229cdc5ef03514a5e02b8484a4df15142d592f7005e210484b524982f64e6a90dc1710a8a00bc963845ca38712ec94b45518b76154445d5053809e49ba415c0e7004110d629a882a86c70394184400d86c610d47f6800d23853fb60288fec801b003482982270456486c3c09248a80b209c4088266a3fb18d4a02436386c6470c006905323fa089c90d54318cda07f2a04c661281147f6006905306c6470c3c0822b2491433e337846a86c7003482990cf06c602fc8fe524b8c2249b238fc71f06114626337948a9f4719b419e82008ff719bc236436780f61fea128c25107b90d8e21a82ad0d2a50c421a82ad0d2a084400690531f463e84a4f9249047e08dc90d918906ce0d8c925549f801a414c21a8fa31f421e0490d8233231207fc100827304d60bfc1ee84270de9527607183330231526e19a8200a5834b0422d5499896205f2a4bc661097a05f2a49c66329230ccc100548f80b24c3aa3fc057260511e63468478a103134435a4479896e0d2221ac479086a4202a2dc68d0d51511e02a948ca84f12dc3544435801a414c7d18fa1016a433c21a9249045608fc11e82372386486c8fe918900a20aac98c932906c60d9c314924b840207fc197913784d60f7221ac00d20a63e8c7d0913723fa122c8e1821d044e462490d8663040207fc139826b064a0f74157843505ed44de00690531f463e84111822f23864624028948c88f300348298479231208748e1822f23fa08dc924848b017a433a880c48d0d5111e60069053226e486c23c91c30456088c8805137801a414c11c823f220347f49248ae384ea48b223cd24b001a414c7d18fa108f2509c8fe823d2492198ca468507040207fc028913706660c9413790cf22020f7414b8161075244dc55e842915c5509e23c827503fe07ec314862b064a516c97e800f042209441b383dc88f30cbc23c52db87f6068a945c66d040149362dc8586a48b0fe4951523b826e03ba916c66303fd42861d487828077170c30f400d801a00ea84bc54508b90036024800d23fa3e8c7d090972312213c90d823b0442523a84bc231043208b492491c30a0e486a01dd0a12476013401d94472491231e95787b288f309f40fd403ba14248ec026803b0ace425c2b38479255100ee00691fd007651fa23cc04d091a11e201dd0a12476013489b924d219e00ec922848d096a48b4221864f00ca51141a588c729224402922d0a1251648ea850d137249a433ca49908125b642849c691c2a14315bc01d800d23fa1a1c1129249248a212c9e28221243601bc0af818121424402922c56f08ee52542489245245a19840be52db801a47f4a13924925b651fe11291c2a5b7123489b856f219e00eca1392490cf211dc42392cf00964b6c92284bf245a215c880949100c9509e86784c328fd493689b800d23fa011c0348065091a525c8e18041293248ec2b7868708ee) (ReplayFast.packedGroup 6 0x173c0cc82212a8e37c40f593172926143c6fa8ddd0aba13842a293eb057a382414a8c9aa7d719741e985cf0d5a191c3bf87790e4d281e47a8a1d0051263e46d8029131e380247ac8db11ea00a471980cb1c0123d65038029121e0f5c1e2865d2aa60a1447a8dd5283e509c6fc8e090cfe06640cb93171bea00ac1eb83cd01723764aaa82bd27ce0d2c9f587751c214fae354848d0ada51f4706877f1f4637c49f58ddcaaa723d4aa9555f845e08e4767516989fe12f48b45553aaa600a2aaed2bf05824ca2aa9d5512aa5556e1ce8342aaa73794a11c22d0f0237c2503c90f0d5a281ca11865d0db21a24a26c7bd0ddd508e50388db0052380411795511dc53cd62658be0943f1a243774a07940e23d60148199032a02ac47a4a078052236c48783c507ae0a143348a1f0332065c0f58e0100424c146fc86890cd2281c6f493e704023fb41ce830b1bb200fc3ba8df1069637e40cb85c9079a0f4c2e781951c22160c1bc856d27ca0554535884b02be0ba44128396940f37e433485c90b9e080479a8e110b0615b453582e90442281c1d38df09e6b1de478ec2211be1287e0cc8197262e12349488a1f0f42380250fc48d143e12543d08f6e943f12343d08f5c91b700a411e88db11f200a246dc8db032e066498b84af094a37d250ec0d9019638ba47ac0bf0196385246dc029032e066446d88f51bea4c5c47cc2311bc923d611e802891b700a411e88da91d7065c0c9811691b708ec3278dd51be200ac11882251bca37a446d885727aa37747d18e0c91b721dc70886770b92173c41d92cf269221f435187031c121a543fa8de10b0e4f6c96e8df891ab1ab49ab402980523ca447a8f1911aa08fc6f648d580523ca447a8f1911aa07ac46d48d580523ca447a8e231e320f141e6844102ee065c0cc88f911aa008246dc2351d9523560c9819511aa236c0e188ea91f3065c0c985c10b9e0664010844b0c5e3c7411a8ecb040223e473e855d0336151449648f9889a3c842258f1d0b9205ec7d181111d46550479a856f0a86297247ac0291e52388c48781970326066447a944d143a3ce450f8ea32aa6508c10a81811de639f40cd88f900421134498856f1e41508e48780291e5251340ca8be1032e0664a11844b089a132aaa9ce2311ea287c0cb85c903325504a11c0210052554c7944a1f82fe508a50ecf29032e17242e78199032a1d3c50e83a302ba160c226955a943b1d3c79481970b92173c0cc8ea30b0e15c450e8a1f2ab70084aa9c1eb03da553e765821f1de5287e0af844b089a3c7479084cb00861f640c085451cf928760cb8199143a287c01048f580523ca40cb819511ea05540a9836906da3bcc2e785c90b0611340cb8199004223e60f5954e91eb065c0cc8ea311ea112caa9802103da3bca47ac1970b82173c0cc8f1d282e39f42ae854502c623e447a8020a82f065c0c985c10b9e045ca0b8114aaa700a4794819703324c5caa7c21f1d95513624684a509563c747928667145d440643b858725b928be27f84688053388c48785d3032e17040cc80290042112c78e91011e4a143c270844b1e3a18f432e85c10b9e1b5c3d18f350ab6150c51751019c46507c487865d0d52130ca114029a83e243c32e954f1bda00a479084bb0d5100a6a0f890f0cba4404aa78ded1c4607ac765802903da3bcc487865d2aa620ec10d8f19289a3c749ea877f1e6951362e085cf09821dfc235944d0abd554e0f68ef3008a1a1c0f58ecb032e06549a493db27ca11dc7518f390ace05741b6821b1e31553e0f58ecb03da0874779541f832e0664a0f554d8cba1aa2aa2c2991931508e0648deca5874afc7314f65832a2f8271dc23d1f21263e1118f06930708bc771498189ce12a422d488b91164b0c22d4161806a0584a11490f878a0f5c145955113060f141eb828b032e0f340cc954d2aa655144c78981057a07b4010890f1eca38ec37f89a69ecb139c7b2490faa8a064c48780871c6d2606aa28981033206540598197033255640f6954e9ecb112c4d386ff1ec95516aad95451c6d554eaa68983078a0f5c14585d3032e0f342e081990a2a112c01081ed057a5554aac89812ab6554c71b555b84b209747735559aab20a5c1498f0eaab3174c2e485c10b9e392414a930caaab06640ca80b2aa9b260c1e283d70516174c0cb83cd0b8206640ca8f2d1c463cc4765955904be1454225802103da0af47798981053202cc7264983878a0f5c14585d3032e17040cc89831e5a388caaa8ecb04be5564aa68514aab33b2c12f81970332263c27184e71e4a3c74225802103da18c47798469097e555e10e8decaaab0f141eb828b2aa1554e70f8e151c360a4c12d8980aaa3065c0cc95529307260c1e283d70516065c0cc955104b6097470d955383fe07ac3178020aaa30f141eb828b2aa1263e0cb8199131e26440105551832e06644c9954f932a0082aa6c44b13260082aa4d5430982551eaa38219045e37a2aa3cec704463792aa1d5430462089476355439dc608647834983878a0f5c1458197033238dc4c1802103d63b9c12c899293070f141eb828b13063c2caa182191dcd260e2e981970b8206640f68021089618bc28a89831c6e551c0ff8ee6aa8f112c7b0862f0d2a09644c884e11f0a08c47c8822f0d52130c70249838b82174c22585151306096c4c895492a8e)) (q (ReplayFast.packedGroup 6 0x9dca8248eb8b9e17042ae85c9023e161477f8efb1cee054e2b7854502c62bea04dc09b1f0a3d942468e371ec2054c77380310cb623ac70284c309723e447b98679046a3d244278eb727b6211c96790971d220604a0b48eb91d6016c71b81531dce3d94265821d045e3c2c796848b017a398a475ce3b02a723ac7d18f65091a054c7c8809b1f0a12dc7b984c31c0a00e44758e9102de38dc7b085450ee21f6400648eb81363e147b281531f22130c70284b71ee638dc7b08663091a0f141e98f9d27e220ec9a4883d1f4223ac1008779068523ae7b2809b1f0a12dc7b984c31c0a123471b8f611f3a4fc441d9349107a3e8442092f70a86173c2e0855b292623ac7a4815f044e169c785856f2585054e0f58e371ec23d9404d8f85032e17242e085cf03323d6470284b91ee6509c7ce855b0a86054c475806302f6008475b95411891054e04d8f851eca3d6470294271c6e3d8425c8f730cf2193c0f5848d032e0f141e98199032a3a44017909710764d249ed8eb7009200843178201068605fc1ce8152a84f3d9404d8f851eb2381425c8f731c6e3d84327848d0fae3d247d18e91243608a42b6856f1e163e84961c56b1d6d3d6634f92c31ee611348808f58a58738dc02d869f1eca11bc2654e3781363e1496195611c6d4b0e04d8f851eca12c47b984bf1c0a00e425e8f910cf212340cb85c90b82173c0cc92c31dce4c5c33794271d223d6411f805100aa3d247318eb70b0a526c2b7803d1f3a157c2a38a5aa84f4b0c773866f01363e147b284bf1c0a12f47c8823f04020ccc7a452c381363e147b284bf1c0a12f4aa94f65a5863d94a138e6300a6011caaa5427a84e3d8404d8f852ac202dc71b54098d1a5022aaacf73093a3812a13c19517c2509c2538e04a84f4b0c02684911ee54b0e96180691c094b0e9619427016a38daa13d5551f22558c7b9844d032e066488080211e1607aca135563aaaa3e440ca8be101363e142498f612ac314049b3555d892a11d2aaac09b1f0a01a470293051ee6065424e8be0aa970b14179409b813603147315427843e3b9a880c197033207b402c80209c773b9c10e823704663c2c7c891011e91026e04d8ee7257e011c70280512a95070e15980ae8137509c71b85190ba6065c2e0819901364c5c0e1409ba84e38dc04d8e631c76031c7964e3b8326066471d409ba84e38dc0c9819901363cb471dc2750129026e0238e050136088c78541c38a1a4d9a04dd4271c6e14640e1804b00b20154702809b04ea3cb471d86630402555411c8f48aaab3adc7b985c90b82173ca4983351d223e742af85850ade151c6d14e3b9c76381204dc5d3032617040cc809b28ca14320e1c199032e07aca138e370042174c28c819512ca064c49485c1262e143404d82750c5e507c10093e7038649745005427a84e03347025553846e3e42059c2ab0165552e10e8f0aa84f02ec7318199032a498a98ac19703324c52880c5070d1e17242e7805922014ffe1b49318a7ef526c9f5c201264f0ccc2af4f8b832606545424f599e1608ac7c840b38332065402880b29eab179c1f8879e9e83123c026890e9d1301649934e5b902e20d270fc0590d36387a70ac8770b0d37d66fa8ef3047a3c1a6fac22304563ca26eec2391ded28be00980150d124faa4c7cbc7014231ea4acc02912b2388c06480b71bda011c726495981aa033c0618dd5008e3852487c959094a243a4accf5509363d72487c4911edd236e31786310041123e33384bf145d00a646d8029121e236c2478029032e064c0cc8195004218bc03282e7131e246c0e08958989315bc52e498fa83e0f141e692ab28f608049f39542921f07ac0f6954291b7236c247890f0cba130ca0f86a891b7243c2e985c111b607b447a850f131e37746248df51f01312646d8ddd131e1a54014890f27ce3124334820104760e747a04c499bba31240144e2f818a391a6eec02901a637726fac6950d5a19746fa4ddd8052236c4c78fed018e3852624c23100e9263e4c78e2f005206640ca80b90156396a4c7c8db03da243c0cb8199131e19a4100941f00424f9c92e8a1d83260654503c92912ca070c500498f8052236c4c78a0703da23d41eb83c5050a174c2e0850f189237742708a1c9bbb3d741188ed2940f094caa88ddd140d387e8bc91009bbb034c50ed54b1c35281e717825900e9263e1eb83cd11b61a3caae48f5832e0664225802091b723d4014898f11b6034c014498f9c3e086470d48f58052243c1eb8197079a06640f5941f00424afc15d89b927ee556246dcf031c5e00a40cb81930b82173c0cc8225043208847c080751e8207ac98b94930fae00847ac8e891f16158c2a4819b1259123e47a848f1bfa00a446d898f143a065c0cc8223045e3c0c6ee8074891f281c2474df58dde1ef436b448f891e136401488db11ea287448783d7032e0f140cc8dd509c237d498b82851bca4ffc12c8e090e0a3162247c8f5131e174c0cb85c10332281ca138de5262e143c6fc8199032e4c5c6fa848f098e35baa13c029140e37544c78df911b623d450e83d7078a17242e781f304b20a1411695471be2141c43b8de10b1a38442b98c549bbb4c5c26387e8943b2874700498f931e06640cb844d03da008264dc7790b0d263e5038de911ea37f46ea898f0d1a243c22680290ba60f5c0cb83cd0b82) (q (ReplayFast.packedGroup 6 0x236a47cc8f91e5208dc76548f9847a260a47ac5c9007a25646f68e01140e23e246dc5c911b608f405f8e5e91b71724794823711b63b2a2e4c5c911b7281c4ac467d8cfa3774779467d8446089c78c45c9807a17246f68de5007a508a2e4c5c91d961e04aaf45c9846608bc3c08f1887a7551c77995571d9502ce04d88db11ea2bec05983d30b92386c72345c999360f4c11980b30f02389c72843d38f0223d43478153091a00f405985c90b9e0f4c6f080550ad64f9c708834b0cfa160c68ec44d220119f66ec868f25ba37e42b693e31c1219f46fc803f27ca212c43587590ef61c6470643d3807a37c447a83c50b920f4c2e7811f1a3a0d2c1c28351288a38446fc85850ee215bc57d834119c9347608f88f5007a17242e78dd5288a37e42c2856f1a39375608f83cd07a650e247ac03d15f61e0471148db81362bec46d803d12de23d401e8dd5016637626eac03d1baa09eca0c4dd5816e375247ac03d12de23d471780511c0a02d464d8e329c5f00f44b788f5032638dc70280b5018238cc7c0827b0a06027247ac237007a25bc46d88f5089607b40cb8199004201447028e1b816a326c70d48f5895e25bc2e485cf1c3e065479a48db807a2bec47a88db1c5d23d66f888f51c01389e05a8e26921f243c7008de9045237c2711ce3b1bca37a410d8df09937064c0cc8c9a92df388c4b78e008fb71f6ca1f4e059cbe08dc723490f921e381271dce3b0466089c7634e3b9dee08747674e2f9e8a08dc76748db847e236a711ce231e0e08747714e23845608dc7634e059e8a08ac77b496f9bd2087c6f2490f847e089c78348f5846a08fc6f248db9c0208cc771403d832a236c5f0803d02a607b402588f525d2243a458c143030d054e347954c807b065446d8be11c0a25bc57d803d02a622c475b8e231dfe125c2488f03091e3bea711c5c912de2bec702803d02a622c446d8eb7032a2f842e985c10b9e086c93f8497092201d42478ed291b738144b78afb007a17242e088db02a622c4261861f1c46086c03a8e9100c64afc7174e238b82172430f8f031d22018c95f80c51c91236e46d8e229c6f06640ca82ab0151236e01e804b11b6507c73e93290ff24e4a711c04b03da065c0cc8a1d0041381601e8199032a38149318e509c0b00f44b78193033202dc7138c9b84f602524b7c03d12de011c64d8f190186394264dc96f0096011c7028959018a030c64d8f249c0b39241108e4c940f19a414081fe92df00a446d941f1dce0f3401e83c50882065c0cc8a07004207b44b78e3a940f0f3401e83c5088228724b7c6a9032e064c2e485c103320654261861f1c0a2f1c0108e2312dd22c6771821b1e0d054e0a9823504523b1a0a9cecf043e3bda01ec03d02a622c40f68197032606640ca941f00424f9c1cf8a069c4707040e6891a9c0b064c0ca8b0e9937140c9b34c4987464f9a458c03d02fe17242e788b11892326c8e14c4982a622c42269339262a065c2e485c10332187c0108bc70c323a325e3c193032a28be49981c112d922c60a992bf0f0222c2475c2c505ed22c60a9803d02fe06040af88eb091a28bc24788b115f63b9c01448b18ba617242e085cf178e3a6c7238ee324fe39cc76380e1035e15bc33d88b0978f173c2e0855d0b9216147318bc71e0e3a7c77f8e770cf20384a0a4bc7832a38dc624821f1c0a3acc2a281af0ade3002517c1970332131498b8e2291d700f40bf85c90b9e16140a98197033206545178be1121e123c98b820f1c6e125c4754153807a06540318be1007a05fc0318047009601340a981810b82173c7a0890f1c4653743eb855e945f06547838eff09362f820a9c5c90b9e16141eb83cd07a606545178779058a0dfc0a98bc71e2a3924a358efe978f2f1c72b8f7d1eee0a641ab857118f52f1e2e485d30b82173c0ca8e6d1f4e4c341ab8573035e2f1a736c1951c8639b4737c56f06ae3472721c299037f4ecc5d341538b920f5c1e682c50b9e16147218e9f1d5a3aec761856d0532329201ec3d7079a17042e7803d037e0194023804b00920aec74f8ea31c86089410c82931d663a6ca4987d702a639bc75f85631d52328e2a48ca29dcf0a04aa841bf807a2bec0df8ee11d3506fe032803d07ae064c1e68195008e012c0248e431d3e087c7598a2f1d760b1414c8ba7157a06fc59b4ed78976160a75bc65d28b53a460ca819326e100f601e843f1f153a36475807491b7065c0cc88da9cfb065c0cc863d0c7e0082711ce2311d60314731ce5f043e3922711ce2f00e923ae781821f1f0100f6711803d1cc60194023804b009a38ec73e811f0b92173c2c2941711d608641074e7d945e013402580470ef23a32731ce23007a39f403588f503da398a73ec11f07ae17241e685cf008e012c02682bb1c7628bc3bc858d041e3a3410c95591dfe39f478a4e8d8b92047c2e7858d079a0f5c15d8e4d1e423bcc7988f39053239f62b98ca49c77550c71d4e638982552471dd54f1e51388e3348afb03fe0a044ac41538b82173c260855f29b900f6247811f0b9217042e7806f00ca123426184b90066011c0258585282e15744758e3b0cd22bec0ff8281007a3d7474681531edd00f60f2867b044a39347118f21007a39f271dc5cf0b8215742e4811f0b0a312470281531c6f3dbc10f8ed69c0b3b4c10f8f5c98933a3410f8e7295f7) (ReplayFast.packedGroup 6 0x57363a187371e61572e02380acab93004403255c78e86191aae2d28b050d570e25c85848e673bcc397c4510896156a310c7330c421cba798c6eb1e6157061f18266ab7f0b0415e805126c556f600d8094ab6b10a4ada55bb8be214542e58562ab73149c6bb55b787f655eaadac065014e01240da55b38b7256c69c5926caaf70434abd482f89da20bc0fb55af8d86366aad6c24b011e4a3a12bc2570f3556ae331865f068956a635085270e29569e29b95a588c24b7aad1c055057d56860f781ed05791c3e3f1870eab3f0fbc17286bf10e256769d8879aab37011c9b155998db21452acbc6690db11ed63aa87b4a7e70bfc3a287391df54e763c893f2856b0ad49ce55958a6e17c4ac9c4610ab5564631986d8ab1f052c0a28020ab1b562c02a82baab170b0415d95898d2a4f9a988c5f12621561e21693f0ab0b0194ac1c00f0129560629e85d4aaff08141ba557d9e2a064c2fb90a30dc20424771557baae607fc19f557983ee4ec4aba5573867e19b41a14f2585fe3c927bbcf772ae63222abbc34107ba07cc1208262aaeb0224361826483c7090c0f1557385aa0b2c61f45ad8b5a1e7a150c4170dce0a82773c41f24d916b62d687b283c70fbc0f193b11dcd55c620784171a6555be20f92aaaadb08d48c95455a8aa0de2ab5cff91fc608d480055678b9a16fc2ae52c189ce4b02277c52105b2105c37384eea9c3538403254c7aace4544a639010aacf559c1158237227121fe443887eaad3011c02582baa9db04fca7641ab850206aaaacc3f9064a5562ab3cfe5043e3fdaab2c6950de10536308814d0379558e2e2808d25fd558611c823d0446468aaafc2211ff544de29d875d0e7244daaaec77102f60d0aaadc2ff06e9556613883dcaaaf06e4027926caaab22dcaa9d25f1c9155462e181b8aa9f4e3c0da5549aa8e37cc11d8e02aa8f37bc78d823f1e55550e78d8ef5044e37baa2ac69928a95506023938eaa730ca41ee552586020f72a81c207071a3fe2462c527118953f6024815886bb208c1ae54e580964f9aa70c00f012d3e9e2158fa6a5b3180c763475388524a22089c5f302251d463a887530fa64b62a67c2ff287e2b9c3c794cea9bb1d3c72654d187924fc2a67c2ff15ce108c3c88efaa97b04f40c354b58e8e04441a254a78d221db27d3c6ed0dd63e9aa52c3cb0519526e216861328215256023804f030904060a0847d0b1103f6080800301f951ce2dd85cb0a2951ae0f88fbea5030fe4214950b250202342dc85bf10da505c010545b8b725382a2ac051265150fe1fc81f90e8a0d02094c139025150f635f824304c53e860498fa0a87307e43a28344a84f04cca645423831a453c0c353bd8a6e4ef2a0bc19706024a22a0ac7450f0549fe053927ea8234fc4a85540d8e321f6a9f8d26d00f23d229f1c61310e94ece03e8f4890bb21743635367a8ca15829aed3e705894ce6204840b17594c56a9b81b8a603134c7a452e980aa4ca2961c2070712462a949c3d107860f5c7c2527f814a0082932c1050041498e0dc929502b149262f1879ea26f0c0c39347db8fb64f2253ac1ff068129ce5398a750c8d440635f8c4ea12f17942f38b688e2f1d8c38b4fbf860200827d3c3f925124a9418186469f4317dc0d54f9d82223bfa74dc5f707f63a6c928886d0dc2042608480209f230af47b282c09f17092c1624f85a54a51cc1ee4f7d8816101c5e44f7785aa0b846104f5d88123d727b9c05309953d9602893e69ec34e2c0d44f5d880e31f27acc8f90c8e006c056424987ba4a94124864690e701544394f49837249b402780ac9e8b0fe419291369e83005c0ac4353899e0d4c2624f3980964c6279ac32507b91eee309842d0f75044e08981aa9e631bb43234e578be6395a773c6c31dcd3cb612490809e531b8c3884f25884a0f7278cc2490d693c561fd8e9a9e171af429092651e0f1af4a814f0382221582338c4630ce13bfe23085609df7191c779820d06ed3bde0ce828d048a0bda779c75f0ece191a773c08904cd3b8e1fd92509dbf105ca7e45518b961542704c4af1c1123d625388f49da7064ca9c4ecf894a5042728c7471ca13b1e20b94e480ef19d403b4ec38072557275fc5372a493aee1fd94bc9d67010ca4a4ead805e425a1b2c0e906c939363038e4c9c93104c7244ea980a251522dac5e30b693a8e25393f09d3f012492441e387de078a74dc5f3294d0df6021837c9d1b107c8854e778dfe19fc14b86ab0dd121b60ca886c9c1b0fdc0d3432d865a38322acc66b0ab139ce26093de9cdb016476f4e63883e54ba72fc0990351395e92881a900f24b82728c2ff0226556a726c4190f61392630194a49c8f1d1c2af4e3b87fe533a71bc40d0dce0b5c95c4e338b72170c717c74729a1389e09d842506e9386e9368be09c230af4160807929691d862aa94dc8b6f1d84a064505885a4a4a1afc4f90a0a17521aec35f076e0d7210bc21703710ed61da83b30b6d3836072871e9c13193ca3193f080ef192c03b4e05898250f26fac0310cb611726f8c04901c605ec0ac4de59bca37c411e822b214937c68588223215137967de8fbf044a3f0a6f0c6930ddd377630a87ce9bb311842674dd589fe1b5a64dc2971951260e1ab8c7691f300549ae48f582de4c0246dc4b10b9313fc1aa40b3813602cc2e488f511f2281c0148df500a2))))) (q (q (q (ReplayFast.packedGroup 6 0x565e2558dfea7f31e443c5800d1c820a04acb44a98c9e12a49fc46f98f221e3437c55d58f221e3c22695d4ad4b09d49c556a38c9e192cb4e8f62930308a478640238046192c4c056a189ce116ab4ec7910f165a72b4fc7910f161bec703969d84ee565ab4dc3571d4d5a66b4c8df7093a3d5ab4cc491094e37eab4bc49b1e7d2d6e5878b5aad2b126c2528f56ad273cfc0228ef8ad233c140228f6c8df31a4c37c568f9e661c04793568d8f221e3c0f5844b0cde191ab45c6530a86137c22b56898cf219ec78056878c9e19347b45685a19e14ac3fd5683807e5102b40c66b2a7d3eb61128facacff0fdc0d1567d8a86195c39846838ada1a0c3ac567b86520d8ab3cc3170fb559de19981fa9f4f1e347d3567583722f82b39c60d083e06e20d0c56f000d00b60168659034159c6843856f0c46169c398889d10c159be02485648afb15f4a55566d89a2144ab35c04700cd59a613a94649117059c2b785a68e37139c015888b0e35599e01881a0accb47442a191c4a2b745942a1915aacc71f94a735661919222e47aa55d18be21452812d5d119f5406e80d85432049597e10d8ffeaaff0fdcabf565d98ba1b0c6c9565b83b22c6a921d2430a8648a2ae3d5c700d15966ac18068ac4f589c67d5657acae3fc4811821b2005595eb2b8233044e4512b2bd163043a4692b2ac5f10ab5594e3b4944481f7150c07d56518022045a98ac41f262954fe2f4926a8d5f54fc36b87910d5d593e17e95dcac8710a430993fb037204cc93f55a18e82590aaacc3830865518634684828d931b2484048398f12090c41c8ec6a85b10640d841ab832655642df81aa8dc30e7ca16441183261b82093c411024d509e0839426a12f177484b4e5187f639421ebc3d701661adc1e2828a9c235684708482b882631d2397c7470e5e51844158560990310342048407190158b61f7879c91af077c46b54b583a258b2a1bc143286d4d9e088874726ce0ea4a5a40a383da028a91dc1052475557eaaf919d0446406aaafc2392abd5936805918d044e4712b25c66b08d9592634d86469e6b142479a56478ad6160ab22c237043a46da127c24f0d6906ae1fc83330355590e1fe87a4ac830f241df8340ac7f005c04c563783d658dab1ec3f926d20a2ab1dc5f90f4958e6a63832f1e5637bcaa4c22b1de9551eaa49546a6bf0fcc9af411387f6044a792c1951e495526aa48239047a3d1a8c9c10924a140868109192ac6f07bc143440f85ce103ab1ac5dd0bb2298aab0c6690dbd534e35b80b2a47714f491d53458bf24af403c8e5e8cbf197c33183409f6719842354361a9a60d827d8cfb12012034c80f473b87fa1cec3d24faf9f664d1406880db1f5d4086ab09021044a08ec7fc5021aac240041109020868f1df41a356338bee1432b18c087161948ee180923a867b51942ae833d0ab509261fc82489e6b199c2364b1181120214588432f865e3cd2a19c78d05fe50caab5c17b037145868b096332c62087c11b956aac67458411f82292ad558c67f3822b227545868b09631043608ccab55631a34608748105161a2c2450c1138feea32758c48c59193047e3fdab18d631202208a480456318456089c8e5555b809e0144aad4c1d85ce30727dfd2a51f7e0f7260ec2d105ba3072b17c04f008e06225d1c2e705a22e8ab16c1cb11cd2e3e17082d51715103e16e8b8e86b3103c1ac562b8bba176c2ec8d94ac53185454f4f41801e3d02ae3c0110235049e302812703611cde39b95c68e1f1c3c466562787262c12b12cec72c474abc7835621a55e1e7aa8dd51b0dad587e09f820b06f558761f594b09d7f17cc75f557f8be606a2054d57f0152191ab0dc20303fa19a428656198be615727d9d3451f66033c8075617ac2e034406b8fb0ac2f41e4064901e926724cc0eb8a08a9fb05fc0dc5373ab9253f2054c8f9003602a2391c723061104c6209875502624dcc1ac5615aa2a040c93f9532ac2719943a656119a9a583e0e68bf896b72d6c0eb81cd16312d6e5ad81c117ad20de41b8e48ac1b0f941c185b5250e4d2a939d273053d52de3a394b6ac174ec41325609975a070459d5607824e0d6ab02c1412c07011c0c553158c224c527d0c3ff1f41580692a8cdcabff16d46d255fd843e410aae8c1f518c909561f38255062a0c34ae855fb8a5e01d29a7ce27055654ca18fc3e1063d4c061f2879e8f371a5c9a743bd8b8a4c02188c8b90f36204c1de831104c550f635f83ef117250f42d9879ea87b090c1f7878710260ef4186943cabf34a3476e55f7a67e1d32ad7d1011b3a319c3608dcca20356bc35e9100ab5f56bc63255ef8be21454af78512abeb19a436b557f8032004c05443bb87760becabf829aabe7005c00880acabe31d8c9e755ef88c214c2392c7250a7a0c22af6c3831a3d0c7617e831cabd715742af874308d157a621486390c7e1bbcad055e78c7218fc37755e5802e025a3dac72b0bc603dca5441318c061ed2096c6e729f1001e09880070259578e1f58f06a98b107ca6255e19b72329c3738db4abbf1af427755dd824a0d6aaedc30506f157663aa886eabaf1b8c16255d58d1a191aae9c3c106f150b609d942c86b7104c3aa835b1c91574641688c30f355156a99813b28aa389a152c20b05750a8e331820081030a94040429f85460ee414f55cf8ed2050ca218e890b11) (ReplayFast.packedGroup 6 0x3cf2444c8891e113d6613a85149c8f1e443c68ddb855a559264bce072d3a37ba3b8cf4b047e381a397c22b1e250a4e64b8ddb0526171c23785cd0e9e160c33187910f1e16fc0f586a50c8e23e400d82a30e5e1dc478f856d14ba15142a18e7f1f463cda3b8c5c708de17343a785830ada0bac53542939bb6325c149866302fa1e443c786a511f20a8c3b88f1f1ed61de411c8f3c8ee30c2c02d8e470ee21de47ac856b2a8608e41118ef89eb33d6411c8f371d4a05e432b85432ce13d667a88ea70cae150c0b396709c8f3cec72393e7073a08e47a94e479e76088c78b4e4182fa3d9c7cd8fa9004a195441e8847259e4f547568fa51f463a526edce472d3a325c149866302fa1e443c781eb0d4a191c0ff82751bb611bc2e385cd146a1dd42c18a6b0ada3dac00684e71c81376e3ba80390f1614bc5158a530c2a1af402f91810019325e1498ddb0cc61e8402d817d07b20f3c3f482bd1eb2325c1758e529eb3016c1688e538f02550a6edce470a5935f679982231e2131ee6bd86e71af10a4e63d82932d3a281c3c8878d1bee375c6be8a1f005637bc331817d0f220f643c783cf03d6382c33f80b91bb61a947ac8f9106961dd43bd8e131c1e15b4a3e4d7d9bde1fa46f582210f0237ca149cc7b0526381a63dc4c305464a740378069006601240af85c708de198c3d0817d07b20f3c2e687750fd20b141d4852d0a621634723861518f6460479d42939bee19541498d7d0eea384a6bece0f1bee198c237817d0f221e3c2e385bf0b9a07ac3a7855b0b06150c2b68d7d14ba2b563528646852737dc0be8fa31bbe1dfc3b88df31c2615b490d41a18f221e2c36b417d8526394cb46868b0d1e522424690cf034205f42e383cf07aa173444f949302220ddc2c192d315aa12747094ad5893a37cc6f5856d02ee0d3c56a52d39bf63c041138f3e9ca706840be96989c8f17442df969d15c61452721c5d10b7e143c503850c913f16fc2e68e4685270a4c0d0817d1c0612747b847e7a5a61f9a149c17d034212bc24d8dfa834305f40d082a329120a4cb4a8f7085270684a4482a32906012c14984910ae63d7a149c17d0342522415181fb2906011c13a82930926398405b8e3485275a547af41a182fa12340d08293113e326e46d83548527068464d8293092e3c9a149d4830096068464d8e53008e0a4c7214e53892e3c12721c4971cb90a4e2469483034201bc1e783d9008e012c15d8293018e0b9c1108c83074a3d0a64dc17d290606840238f6d1cb2031c79141bf8b8e0f3c1ec82bb0f1a1bd40de83d50b9a06fc7958e4f1dea3ccc345837f0b1a390a0dfc78d0dea06fc7828e4b1e221c1464d41bf8b8e1e3437a83cf037a06fc72e8e6917471c144c7c295195106fe3c686f50b8e0f3c1ea85cd0526263c7ca868b06fe16340df498f8526171c2e68ba7157a32a411081230e0a3d0c6528f830ef216324c1cf27044a3c120d0c48d034201ba2b9cefd044a3c7a0d0c3cf2906011c024804b002a05f43c883d90f1e0f540f581a11cb23c0475785731ee2198c729864705763c8c345829306fe260c7bf4573a90605f40258f01045215ca0d0c49b034115ce0be848d0b7e1734b4a9697219e1f5c99341a1a906011c024804b006605f45d18e531cc23c2475a8573052206841d48f4683431a1c0af834d041220349e281af034115ce75a8f091cc20f3c2e381bd0f221e341ea85cd2d861bc417b8691074a0dfc7cc858d1e8e15cc1a7898ead873ad47848e61079e171c0de8f95053206bc5d34e53a906012c023848d07b20f3c33187a1058a14c43e682f69747520c1e780470b8e01240de804b02fa0f641ea85cd05765b0c5d1868b0d120dfc2c683a918f63ccc7278ef51c863a9263dc3cf07aa0dfc2e381bd18f63a841108ea698f731ec72582211ca531eeb628ef91e2e3c442b98351052e31eab62ce4304423d3a5d1c3cf07b20aec2e381bd1cc23cac75a96c5074a06bc5d156c59e1208847a356c3879e0f64a41804700960aec00a87910f1e07ac323866303f23cac9558c1cad8338bc86756bf8956125c7b8489f913e12842488f6c913f3d5c24b8f5a82fb123444f87eb02f95af61ec83c703f60804334828aad7712ac79356b7ad6607ac33796492b2f3c241118f2a91b717442df8afb2cd2144a44fc4af2d665adc7af81eb0cde5924784848d219e0d54a4488db113e3e5a46dc3351111227e2e6872928920ccc444c2271e8d189e35586fb0d8d1896b4e8f1e82fb5adcb59848d1c0637dca4490cf02fa19343a38e0e82fb5acc70195970c4e1894b5b8df703d619bcb248deb091a433c2a0948906165acc701817d1112227c11487311be60cd4707462783d65adc6fb866f2c9237ac0f2968d0d26382c2e3844d0b7e1e442e883db0f36384c339848d2d66380c2558dff11b605f470388870d56189c38c8e0f0fae08a46f9417dad1a1a4c705835509b25194129866f2d66380c1ec83c711b605f41458e072d3e5092b5bc4a52d6d5ae66f582251bdd5adeb5984a71c0612343f556b589423e0ab59c1eb0cc65752b58c7912d5f1e346f056799f2e3d7c7cc8e8f0e3259e2b56c4cf25e5420e0129082ac931e443c7844d2c9111c62b684708d771aec0029406ad571c343808f32ad531e3c3c6869906e61db2b53c493279137563c8878b0e1a1c246ff8dd51c0d)) (q (ReplayFast.packedGroup 6 0x3d9a238c0011eb6390c0be867908e23954b41884d1106132478f86c728423d8a363c7910f1619a413b86de899305f411d870d1e7a1f5cb4386a288e319e40008f5b02fa132478f823b047a08943868f3d1bee3bf402387d710ee5a1c7b586a310f64d2423844c98cf21a7c000846f02fa1e341cb8df7099200e411594411dfa21347f682ab11063d9c6488d7b0dce5a8c3514397808e1314034429384ea4ee20b4c10d0139008e01596a080030a4c237817d0f1e1e2c00084cb00463d7c701803902d219b47d195671d1e1d3447a816f0a8a0cd40c487d91e8e3e64113856b1e1105a614980231ebe0004701817d1f2e150c751883b10824d2497b883d11163e6475a856b1e12089c3bb8f46804719e4000817d004637dc115823d1dfa3c7c723969d1ece3d8c03b887b269220f49ed8f6b0ad63aaa011c1690cf20a4c237800109961e3c3c5839700461ae63368fa30d070cd4ab3874c80470a4c000846f099619e40b483970c9e05f43c785bf0b9a156c01186b70cd25a74a4886831c1e325c6ef8543044a4f2450d8deb259e235443e88451c151a0e3c5878d047a39fc47a816f0756377476740238b9a16fc2ad8293000211bc265867902d20e5c222817d00461a0c707823d1e6d1a0e312878b0a86285c6c086831bde1ddc38484a91c251a0e327823d1c123a8c35c883b0eee1f4c38c8f3a8c4b381c11e8f2e804719e400080231f3e381c7518ec31075008e2e685bf0ab60a4c000846f099619e40b48397004618943978e0e8c4b05f42e885bf0f16150c6c085a70d7e1af46238f591ae1008e2e685bf0ab60a4c23784cb02fa391c0118e0b1c1e5a7c2d3c5431afd008e0be85a71f4a01dc43e887b259e4d2401188a11c7e3aa473545a78cf2382437d8e470eee39021cbd5471be65a7411587711df20e5c7a88e090df6391c7a7439782fa17442df866d1f465214ab38e810a2a0e5c71441698cf20a4c2378001099605f42e885bf070208fc114823b2a8e37dc6f58c972d3a05a43368fa3290a559c6ef85151bae0e5e2a284e71ae105a66fb83811c1e150cb628de3016315ac3c14001852605f4000866d1f461f5c94581ff061605a4058864f072e3a04114823b1cf239fcb4e932504ea3a4c74a8e1900ee00ac96040b182fa0a4c0008fa30fae4a2c18581690cf23cf4312822904763bf478f932523623d9c03b887b26924f6c4508eab016239521cbc17d052600047d187d725160c2c0b4867910ae20ec9a483970ede11c47a9439782fa0a4c0008fa30cda1f5c945830b02d215140ff85d10b7e08ec0b880ff1d9e18543b78f3b2d3a09d428a852e82d33d7c7478f470a8a03fc3b78f9881ff05c42b680ff0fb10006149817d0f1e0f1c2df878d07aa17342ad80011ebe3e5c32b85a71e8e05a475a828906863a3cb3c82011d5a05c490d83170c52210493785670eda20941a581e1072d05a67a385430cae11bc1e385c7079e173408f856f2d8a05a42c286870cfe59c47848f95071e4c942208d548b4f195c0be94831d1e3ab442092f7109e3ad42b79094800317342df855b02fa19e4b4380011ed2169c9ed8ec1109e00040be86790b9a16fc2ad96871ed2169c9ed8ec11ea208a411d8f131e6e15acb4e93251f3e46c43638fa48b4f05f4423884d259e220c7568e9729063d44114823b1e263cdcb4e93251f3e01dc7d240019c2e00042d3877702fa19e49ed884d1106173423785c7023e16143c783cf0f1a0f541ba876d0d221a0c11482251e9e3c6c03b969d1e951a0e77c8efd0a865b122d3c0011c2e17342df855b078e0f5443585a70d0601245b38ef904763bd4032817b0686494473c81fb062e09d45a3819b1c412d9e02485d1078e16fc1ea8229044a3cf478d969d1e9601940bd83431d0249440fd82750a2a38a4273819b16cd1a0e75082291d4d169e0be87910f1a169c4278ea1044a5b1ca418e7110ae4b3c43e8077256a3af2000ce170b9a16fc2ad8683000221ae2a185471d563a14993817f2939000670b868305261e0c76280010b4f213c75540018ada05f42d3886110be4b3c9a493d500024f922d3c17d10d6169a762c84f1d8945ee2b68f168b4f05f48bd85a690d71e2c3c680491d8a3a84112856d1d4a168430a843f0f9d1a0eb43867902fa15bc9ed884710964b3c97b886b0d06150c22b85a109b2185429746839ed63bf438c83570d05385eb43867902fa012cb648e1727b6212c43596cb0a86151c7b58e850e321a0c1a5835129ca3cf43149490ad9705f48bd90869c2f5a1cb64804b02fa385c4278ec51d56150c8bd8e458ada00243ec4e17ad0e5b2414987828d8f5a1c0be83c707aa01dc37d88a10d5621f44428e4502f60d0c10081fb0c52094c13a819f0d8e385c2738e549c8b0f3c1ea83791c8a0aac79c56c98cf205f410a86990ad65b249ed8ea704763a94992819f1d7a228472256c9842a19e40be884d11061a8cb6596cd0c4a150cb6446259e7a3d8c11d8624ad9b19e437d87092d92150c7b393251e3d5b2e2b582151d4e08ecb638ea50df64c9475e56c982ca421ab63cea52d3a3ae2b62c169210d5b0e34c9565844e3c22a41c33303021cb6ae481188d7705f435144a98c9e1c64351887d259e2274254845d08ae1cb435d8e06a7af171c1e7967486fb4f5c1be53c590fa01da761d3491d854c9e77e92d38452) (q (ReplayFast.packedGroup 6 0x1e443c68de102d25a747b18f9b0cea5a74a408e07004a05f43b8822b1e1a1a6ca2287f50fae0d2c1b58eb91f3e00342b8947c83d31a6c3fa93d682d307ac0b496490cd24f4425c862482d305a477a822b2902325a0b4c225047a52046f54005800207ac7218f6d2d663e0c0028f870cd21b1cb248982800b05a47ad80011eda5acc7c1864f02fa00147a181e91f1201dc43e92cf004638c413a837d84763c9a0f4c0051e8600047b696b308e23e0a002c0011eda5acc7c1837d1f1a05a41298f5b0c9e374c0be8785072e3c14a22805922f20d2c1b58eb11f1e1c6433b80051f124174793870903cf1a8c43d88a528e1001633b87190c9e110c35586fb00ee1d5c43e887b0f561ea444292cf280e229431386c503ce00140f4875909b613943cb843508b90e5e0008f6d06fa3e347ad83972d663e0c1158dff009a145a1cbc3972d663e0c0be878d1d164f24967887d00ee20921cbd6b31f0619ec0f2864f088611340be87910ba21e3c1ed85c70b7e07ac3cd94910c8e3e3c74586930e324f2492c8f8886fb00047b696b31f061e3c3c581eb0cda3e8cb2486831e0a08a47a1416980023db4b598f831c8605f40b48e31072e3e1c1be88f51f190df67ad864f00464b3c43e837d1e8601dc7c48471847608fc1148f271bfe4c9478243978f221e2cab0437d9eb6139c1be87291eb616fc3c585cd0ab6150c6ca437d9eb6193c01192cf10fa139c39485bf0b9a1ddc7c7855b0cee150c35186bf189505a67ad817d03f607fc185866d1f1a05a41998e8b0fb61c643bb8f8e82d300047b696b31f06390c0b441a18c9e4f243ed92cf0c4651ba000c17d0002390c23884c903423e0c33c864f0dbe3e341cb8f8706fa152471881fb03fe05a41998e8b2d4e20ec967934910fa224c79387090d45224e0be878d2d4a39744508825a51a3e220b4c1ff03f60f1c1ea8f432ae608fc11d8dff1e4e05a414945498002390c23884c903423e0c36f8f8d072e0df47c3864f0cf205f43c8878d00464b3c43e854903f60ccc7a1822904763c1479380771bb63e222a4c64f00464b3c43e84e71f1a16fc3c585cd1d16158c2a48c4b1b2a1afc351439782fa281c33486c71e4e08f411d82251bfe3d0c782821529225af47c788251d150df61298471000213240d08f830c9e05f47c3837d1f121aac37d83971c62139c42ec85d00450e5e26480011f0e06847c1837d1f121bec355846f1c8611c436f8f8d0c9e19e4222817d04ea3c9c11e823b044a37fc7a18f05042a3e3c38c807710fa501c2628a2086fb13240008f8708e206847c1864f0cf205f41cb8e3104ea3c9c11e823b044a1c246ff8f431e0a085434a8f8f0fea0df47584397899200040d08f8308de1e441ec83c70f1a020c1458ddb1e0a08ac6ff8397016e397236fc64f02fa1e443c6866d11263c9c36394851f0e38c42738023107e221c47a82530c4e3e246ed8f0504521b7a47ac66d03fd224e11d86df8fae3d0a0d0c0011c86198c0d08663099211c4000846f02fa1e441ec878f079e16fc2e681eb1f0e1cbc7c486df0c8e1a2c3478f8f1e0a5a444498e31245a09d479382bd052a08847a187d729263e3474585631945224e32a8023111f20ec9a493e48dbf13240008f8708e2198c72186df290a38c42738a2a8dbf48b426480010e5e390c1ec83c705161b7c3c08f428dbf3c9c3318201002a0f641e78239044237fc78286df05824c8a397c7910d121e3437744c98f221e342648a1f099211c439784df09c20004721878d108a3e4c71c888f251a5212447c88f0f220f641e7878d0dde1bd434a82ba911f00042378fed111e3bd411e83971bd5223e000846f045608941cb8dee911738941128e2090d7398472782251c951b7e02385bf26d24a0c03244c9899200042388e4302fa1e443c781eb108a3e6c26f86df1f2a198c4358f330e1628d456a8d7290d7198c4228f9b0caa05f4a428e3d004620ec9a4886b019a382a435c663290a38f42e885c70b7e173443580bb261921ae151817d078e0f5424580471e220194343804527ca3acc7d48ebd0ef2557236fc4710992000472188451f36137c3838d8a89930004721847108de13240be86df108a3e4c38084c51af1212613a829303f64a0c04e48458f221e2cafa482586165032397c0011c8611bc0be84c51add13263c8878f03d6198c26486471456137c27087910f161b5c5268e390e0a521479744c98cc605f43c8878b0d1e1b5c36f84c9290a38e427086a51add13261ec83cf057a132236fc4df0cff1bf46c544c99e1a2e8c79744718002390c3c8878b08e23d7c33184c90dae3d8a264c4711ebe00047ad87910f1a19fc37e84c88cff20947b3867f00021b7c2388f5f1eb6390c0be8d8b0e5e138c4498e2b109a01e440784751dfa00cc01c80430d1e3d946fb8eab00ca04ec05548258dbe1adc2388f5f0cc600047ad8e430f221e3c0f586890c8e209471584e3146920962388f5f0cc61e3c3c88689040207fc7f68efd11f2000472183d90b7e521478f82231bee0194941963c8e5f11c47af866300023d6c72181eb1b16138c71594851e3e1cbc33986890d1e3d9c77e86ab27f91cbe3c8878f149a191a36fc4711ebe198c0008f5b02fa395439788490dbe02ec78f94851c551cbe01f87910f1a11d445086730dde3d9a36fc7910f1a223c73b84c9943e) (ReplayFast.packedGroup 6 0x19dc38c81e682573c7c11d8f3c8017002c02681eb2c9219b4a22869b25ba04ac2e385cd22f23852005c00509be1c1c22685191c8605f43c8878f0b7e17340f58397086a1a4c323866d0952002c78944a98cf6089414b8f36886b3c441128f32872f0e5c00285191c8603140688e692d4a38f21cbc00509be1c1c325844d0a32390c3c8878f03d61a4c323866d072e0dae1b58f12872f19ec11481eb0f1e1e4422686930c8e19b4002817d072e518c9a0439782fa00bca31817d08ae15042a18e9729061aea0b4c009089a00140be87910f1e07ac7018e0b1bee1a4c323866d1c1e05a414bd42110fa4b3cb4541699c0619ec33b8deb1c26016482e88772a8d0026002817d0012380c6fb867502d237bc14b8dd70c4645b214bc0051bee05f4a42866d0a92383a149c2c52a8905a600280091bee137c2218e030cea192c37e86e30d6e113428c8e4302fa0f641e7878b07aa173416381690e3632846eb8da1052e0af4aa3805322f221dc70886b901de384c707833309521cac66f4009800a1bf422685191c8605f41e385bf03d60134004864b05260e5c26f871b052e169c21a866d0a9238fa14bc2c70dc60f641e782c11d12328414b886a872f0b1c02686fd0dc611341ec83c7079e16fc1cb85a705823a241128efc8b4f01e49b480650042040c9284397858e1adc1ec83c7051638ac271825d18a10a4e0048675000a1bf435585191c8605f42d3866d0c420a4c03b887b111a0e5c72a96a501a238aa1cbc6e905220a647448efc852705f400285191c86169c3368621001219d41cb817d000a15242e685bf0ab6137c32586fd0a32390c1ea8885259e50948b6885704a638fc74b81fb0526520c75d809c8a931524b454623a59e0e5a310c6fd0b7e173478f8f3709be002a2d3c009000a1bf428c8e4303fe10d413a8f1f0a2f137c6c5443583fe094c325800502fa10d471584e300ee21fc313443583fe094c33a864b000a05f426f8627110a0e5e43e94208013001437e86ab02fa3d7c32a84df00123cac1cb81ff290a094c42e8e34872f19b47cb80051ebe137c37e85191c860dae2df85cd00150cf630c8d9080133d7c00285191c8616fc2e680090cda3e5c005c55b0a86364a004c0050a32390c16386e3079e07acb2481ff1e124acc14a8ca0800b0004002800900160cf41cb8f70867b198cb598dfb09861e8421a8f7880170024000800b1ee202d63c080011e7e198c0008239044e3c8c780848b290a396405a8e2c81733cfc34782271e01002e00496b3001602e47a382271e125acc74482ab017a398205cc00b2d6600247af817d0d723e5c751854310824bdc3c5878d087e1f3c30a81750b55002e00496b31e56016caa382230a2e3c22004c0010012002c7ab96b11ecd002e0048005067a0dac05c800b0e12192c000817d0b7e1e2c3c685cd1bf63de479185a71e7e1ae421f884f0ab61f3c75794830c2a05949378e8680170004005836b1ef23cfc2d3c23b0452188a005c00b06d75204b588e0a801702e4325800102fa37ec00592cf10fa1a8c33b9689042a3dfa19ec0090d3e0014000817d00b60cf47bc836b0c421ae42d346239e46391c78045a79ef616fc2e684cb0ab6169a310c0010c450dae05c80010e123c8c723822b1e010cf60128009000a02e40be878b0f1a0cf435c96b11f4a0dac3848f33087e1f3c0ba861501f50dae1b58f110cf638221b5d44506d63ea433b8e088b1b08f4aa4433d80125ac411f8f4e8013001434f8009067a1894aa380050012189419e867501721bec2c68621259e1a0c11f86bb9e7a3d4442b8fa31d011a0e00280b90012189437d8675067a163431092cf047e3a8c79e46218cea1bec325817d28dd163605c864b02fa51bc6fb80b90c9605f42df85cd259e22740118dd704ea52140fd866d0616383c2a186210ab61632312c625067a19d405c86fb0c9605f4341887d259e1aec35c85170dbe37dc70780232792375c3628dde8dbf1ae496780b90c9605f41158efd1e26008c9e48e211cf21b1613a96768d731e3c3c586b88d7737bc28b95488d0702e432586ba8c4b0cf433a80b90df6192c000817d1eae3c8c6fd862328c605f40118e2d04ea1f5c0fd8f7b06664f247434623847e3cfa19ec0b90df6192c000817d0b7e1734a408f571e4601dc43e92cf113a008c42b8e2d1d0e09d47d181fb067a3dec18585430c42163622b86c318b9152696793c4886b1b8c0be83d9079e4e3494e8f011cb20b1414c8c90801300140049481086a08f46fb45178b8e173470f4435800a002405c86fb0d6e10d411e87d71c1e110c33a817d0a8612a4709822527a637aa21ac2c703431a7caa3416985220a547448dea801700047ab817d0b7e17343eb8f7b27923a1c2ad94828013000405c817d0c963d5c22186fb0d56171c2df878d0b9a08ec112823d1e7e3c046fd82150fae213c0258f7f1ef63abc2c6855b00ca1c642b8854302be37040048a5b0ea2002a05cc00102fa05a47ab8f750cd25a7479184351ee2080418580b91ef21c0c11d8f3f0fae0ccc7bd81a11d0d02e65038e2d086a3dc4b4e8f23017239647f684e7844a3c02272d69d099308f47914435ad3a3c8c5038e2d0cd210d40658dfa88e3287c7bc44359e464c1c78082210f023cfa0b4c1eb2d6605a47c986692d3a59247958f0904460e5ea408e0282d3)))) (q (q (ReplayFast.packedGroup 6 0x171c2e68f4704423c249ab86991f2a3e642c1870506d5008e00484710a320004b469489219e326c0118519016a0444b37806b008e012c0df8ea11d4e088475240b5878e0f543a383428047000486783550cde17340954009800a00040048169004602d4b5996b715f63e4a05ac0012d1a3dd47b88afb0d1e3c8c1118f00804705a40048005004613947ba4023816a1464000802303d6000433796490d3e079c0b4c0010012001433781eb1c0e37ec57d8168816b0024000866f03d602d40d08dfb02d35acc0b441a1816a002400081a12d6e3c8c11c8f3e8343068405ac009000a000433781eb15f63dd47a596b32c9226047c94009800a0004b46800915f6381c05a8f4b0ee2089c7c9868f1e1902d600085190047236c00587fa801311bc28c80012d1a522433785bf0b9a002434784cd219e551c19a93ea80130004b46866f016a00246f78dd50e0a380c3448e0a801302d4004870d0e0a35f400080232d19002600094891ca6002479540b5800a0004b4680b5052e0cf47978a07019a389219ec0012d1a02d419e829680471a24011433d800a088c7868a07019a388214bc3d9079e37bc6f58e030d120af44c78e0a83cf0024a4440b58d3e0004a4480092d710016000866f03d602d40f38297000a05a419e8dfa82d337bc701964902d10cf62378297016a001470187070a3205f42668d78800b0a5c00081e72d1a11c40028695067a3dc42738f22867b0004b4680050d221a54a3286b707b20f1c0f3828b08e20cf41e783d9057614641e385c70b7e17349f885830c3e132406d84a88993213c74f844124a22d6a254c3cf07aa0dfc77a8f3b1cde3a92002c00128ca1adc1ec83c703ce0a2c14b83cf000a0cf41608ca905a20314727433d8002522422583d50b9a07ac19e4471800210d625a87ea872f151c6d3433d808e01e49b18065262e04a493280ee852f00040f380b52d1a19cca44817d0d3e5acc344868f052e0cf426090cf00de044444f433d9bf637bc7058deb0d560a54a00880e83cf02d428c80012d1a326cb3488db03ce13043448dd71c16138c33f41e78a32171c2df861f03ce0004a4496690a32236c3fd811319365a341e385c7079e0f5400584cd296e4c7c3b3876500ca4dcc02381bd26e10a4e98f948883cf000428c88db0ff65224337844b0f2217441ed85c70b7e07ac005879b263d02d602d851900025a3405a82932d6e0a5c19e84cd03cd0cf62e385cd0d161a3c2c1833d04463c8c79d836b8ada36ba19ec5c70b9a160c780917b1b5d0a5e38586fd1e561a2479942938002146446d87fb0016326c05a968d0cde07ac352805b099a592444440b580b6146434f80b503cf000433785cd06aa433c64d954702571f5ca489448816b1a7c02d85190002522433781eb099a592405a9669001102d62e38001089607ac33785bf0f2217441ed805b0a321a7c266879b0d6e522428987fb263e002e000866f0b7e17349fb400980b60f641ed83cf2a8e08f4b1c40058e0e1bf47ca4001800a1464004805b00025acc00584cf27a1002e00480012d66002c2c695968047088c784400b80160004b59800900b6001428c8e4302fa07ac0118f5f1e12009432a84df03ca116c41d82271e8e1ae47cb81e71f2a04ac34080b483cf11343c8878f0f1a1a4c94686468257398478483d9079e0a4c7ca40b59ebe1954221851900a602d47ca86ab0fa61c647cc86972d5902d615986f880470024011822b1df9008e002800b0e0e002428c8e4309be08ac11f8ef90d720daa005c00900b60004b5980050a32133c00096b30012001428c8e4300161b1c7c9822b27a23c32005c00b00025acc00481eb1e563cbc11586692c923bd2005c0012d66002400285191c8608f44228f928003002400285191c8600040058f7100463dd436384c8804700047ab800b1ee20014004817d0f221e3484192cf047a08ac43e8f231e02376c03b8f78801702d4004c0050a32390c00080092d663d5c011800b0a2e3dd2011c00100125acc0118f23000a1464721870b108a3dd2011c00900025acc91682531eae198c00285191c8605f43c8878d03d61b1ca428f751c5a195426f8023107e221c09586fd08e104ae3c8878f284a3de43448a350c8d00260028001001237ec09580d11c5904ae09580050a32390c2df8848825700047b88f2309ce00047b88f23025608ec79f412b800a00047ab800b1eea05f435c82151ef63dfc33b82968017001428c8e431089002600285191c8607ac004800b0256381c33486c72c925ae20b4c2251bd504ae09581690f225abc7cd4169889a001428c8e430f221e3c0f586690d8e59243238693086904ae00285191c8607ac0958f630cd21b1cb248572825705f433a80050e02193c351887d259e45b4026844d0a32390c0f5812b140e19a43639649111504ae1e385bf1c72169c0628e648017002400285191c863e4c50386c71c6a034c7954009889a001428c8e430f221e3c2df85cd03d600240b4800b1ebe3e5426f86930c8e19b47cb855b0a8614642e385bf0c3e0cf2005c00b1ece07ac3c78791089a1a4c323866d1ed20014383864b02fa16fc2e6855b02563bf433d86a311024bdc969800502fa520c74286190a8e05b42d5412b83d61e3c3c8844d0d26191c3368f69000a1c1c325804d02fa5114992834b025645e443b8eab1ed6) (ReplayFast.packedGroup 6 0x169c52c8a530b9310341f281db03ae28ac49488f31e0e54744619663139d169e3c68a1d05a516363e685ed0f16113c2288a01143a07342ea860d12c915ce29584e68a93152451a86c3134d152635e86bf1321145e304858489cf0dac50a44e5883e492a271c3a526bd132620e9352897b10a4a9744a98b7249421b5c015091a01a424686370c5e1134225836b0d52128e24e84af094e487a238c60f0ba91116248849b20590dae3178637091a1134222849106d51116225844d091a18dc317902909361aa48164397946229ac35e8a6c86fb129481c436b894a1aa481c433d802a006c05543358bd61d22169c44f08a2186c30e85d4852f10a40dc429394561474526416baabe593207ec19b02d603f20d5d16d0946518a0bec3ef0d7e17743cf412b87ee395a05cc231017103fe07f8497095644b40d790c281ff03fc0d790c70936430207fd12f093644aa05cc077046a472203bd20f045a47a2005c4c10cc21e82004c2d3296500160008d1d231100060008005001602e47a180090a821fec46d8f2700ee08ec7c140778016001400080090a821fec46d8f2701723d0cb46868f04423c12004c00b000a02e47a180012d1a19cca44830b02fa171c1e783d50b9a00247c196b30d161a3c7b68f8f0b060ddcb4896c50fb203fc75881791d1637c46ff40098016001405c8f4300025a340be80091f463a2c0b880771f121a4c34a86911eda5a443ec8f8e80ef001400580b91e860df4002800b01723d0c0048fa31d1605c40009489061605f4b348afb1c623e1c03b887d0fe6066c07e40098016001405c8f4300025a34a44830b02fa3e34326812b1f1206ac03b823b00123e1a0d5c00500160004b46948906163e3432680b91e8621f444e87310e323e3c34c82291e0902e6002800b00025224185968d0cde05f42df85cd066a52447c6855f1d161fec2a388db1e4e02e47c1864d02563e2438183a902da2bfa095c6930d2a1a447b6969102563e3a05cc00129120cd433794910b7e17342af90cf0d4a5a32005c0b90002522400584ff0e8e1fea05cc293035602e4000948900160cd4a3282530cde112c0be879107b21e3c1e387470ff61364280828b0ee208fc114864b1bd64d5c705969f00ee21fca1241bf837e5222149c001291216fc2e6829283570004a4485bf0b9a06ac149c4bf2d8201ba0d5c0010356433c3fd84bd0a02380c0648e3483570004a448747001502e6000948900160cd47d1968d02fa3a041498df3035605bc7a396b30d161a3c25e80b91ea65a4c86785410fb10a4e000948900160cd4b46867302fa12fc03787eb00d2433c0af8f3f009215048438ea683570004a44800b066a06ac79f84b1037f1d1c86741ab80163e8c0009489066a3a046f9816f0cde112c0be87910f1e00e40d58f53107a1f64426854111061fec11584ff1df21dc49ab80771e9d06ae005800129120cd40d5968c80170004a449465001619bca4885bf0b9a157cb4287fb1f420e9c1d4933480170004b46800b219e12fc25e81bf1e8e380c1499564837f000400590cf097a12fcb4681bf1be608a46f582938d321e0a0dfc0010016433c25e968d047e06ac3c1400b80025a34a44830b02fa150400584bf097a12c40df8df31e8e3d4479f864d007204ac0d58f52837f000400584bd097e5a340df8699052608fc14b429380025a3434c95651c0506fe000800b097a0a4a011ce130ada37ea005c00129120f1c1ea834302225a340378023001606fc98f806f047e0004b468699052f08a46f541bf878e0f541a1811100de002c6f9931f03571a641158ef880470004a4483c707aa0d0c08885c900de1504b46867302fa5acc344868b0d1e008c6f98f3f1e963d3c7a98ef9088a1aac41e81e5108e3d443298719280d008e1ea83cf0d161a3c1bb80230b8e17342c18deb1c2637ec1a7856d1a25008e347868b0172089c01c8f1702f21f62005cf471c065b0c98f400995f63c9a002c023000a0004b46800b00121a640d58afb037d079eb308e488013002c00480230d3e0a4c00041ab9e1a08a47a5400b801600220d0c61f0f9d02d67bc856d1f51002601180010cde00242c585190ff6236cb4680b50d321e44225878f26ae171c2e685832d5636bc0b4878d1b760014a4481a1041a34843aa80d327f1068679c8ca9059e49746a741699e4615b479d40b58a3200043fd88db0cde008c05a96ab02d23bd41148f1b1b4e1f5ca488f370a8e39fa0b4c001004614643fd88db016a5aac337822503561f5ca488f13072e39e205ac0010cde5a3434885190ff6236c011869f016a05a40d08fa329221e0a05ac5c7000219bc004858b0b9a5a3434885830a321fec46d802329120c2c0be81e7016905a600085190ff6236c011854702d2079e3eb81bf83563c6c1148ef48357089411d8ef8834339fc1128e7882d33cdc1128f12816b05a405a8f3682d3193405a8f231dea3cec022812b8e324f949b28730816b1c346df822522f63c02011c009000a0004b4694890cde51942e383cf0b7e1734238802309823e4c7b88a0715f638d405a87d7292206ac7cb855f1d1e151c09581690d223e642c1856d03362dea0b4cf091e560f641e782bd1f2a1c1414a8cae82573dc42e385cd0d323e642c1856d1b4502d60048001004613040028f9315f63cac2388f712d1a19bc22587910f1e)) (q (ReplayFast.packedGroup 6 0x96c6bc81a127a212620d0c5c70b7e1e2c3c681a08d0745e435c41a1887e068224ccf2b1e4e1264791425b84b61a0c36385c7079e53f403346c78d8e2f82341c78104b61a0c025865984621962363c78104b61b7c341804d0096086436346df80d2096a363cf091e02126478246c58b7e173498542158b8e173410a86b98b0e39b2341c00100ea3b94255867f8b8e0f3c31bc28f2ce9096e3c0800104b608c433f425b9dca08f46f342598002096431b8ee884b3096c12c8e388d0300041ec83c7050a0cc4372467f845e380a32cc2191e11190611e80010462379a31ec001044a08c4764463784ba387214ac0011bd6379c7058e07052a1bfc12d8c228c5f169c2e685bf0ab6000476487db052a324a310c5cd0b7e156c62387db0b4f08641178dea88a3000477a8ecd043a37ba226cdb3194a1b9c6d7444b98f632421cbc5cd0b8e160c0b48f27092e35d21b5c0011dda096c7cd43618e321964b3e88a30fbe33cc35f966685a7039c94a82a5877e4942149c01508460914573941703320084aad82a484db51949229488835707d413240b9802a19a446a40b587c2539a00ac2d3148e078400a40a385da1c5200fc64f0355005650080150c41006e16c8417296500561b582d3148e1b1c22680150896114400d801f083e398c05186270172201c05a852903b21e5c4a2893105b24b643e484170dce233449f92b90fc61adc35e871312461a7c350858f123a24b426586f925be05ecaa740b585a6291c0ec8938803f169c00dc2d3148e02e41b592550d8e028c313801b05a6291c36f8293039e1b144af894f12e60b6420b86e725721af43e486e880370dac1d586c70146189c1fa80150036107ca6287c926de0dac92a863d0c5e1b5c1698a471cc6201c20f86c70146189c0c983f50c6e113400f80150c824a0c92892c90402553c136811f027605ec3b683092cae0f741cb80b50cfe0d8434089be8cff29fc51e86bd15050d8620b86e713de2764103875505fa0d82322c5ff1d8d028e1b586c70c6e028c20e82ef048a1dc47c840a3803e005400d80a28c4f107417792b286d70dac310c2d30f0a291a227d099089e08b411882192345113e3cd821b2ad90dae1b582d30c7a18dc3178015089e112c35c862126524f9ca998875055616e43e484932b7a20e2310c6b91cc61a0c1b5851905a6291c322863d0c5e113c2258627073e54cc3708e2710ea04ec41e809f058e0bfc2dc874f0f921dbc3e9852f0e66062c28a805b01060374b1a88070fda1fbc92f8813117218843d883b9075e19fc3ec858f133e1d5c130467f8f3e099c4d5462786d60b4c31e862f0f9219fc31395bd0db21be4297467f85a6291c35c87c92c6a1a0c73183ab03b219fc2c78a63133220fc1f788c911721f643cf467f8c5e07fc320844b13d22974498867f0e9a27443ab838522b5188654187510c4207648518944907f299c52e8e4913cd20f61cf813b06f5146e155851a9073566429746b985a6291c35c867f05a6291c35c87c91c1a18bc320874d0dd220e40ff81cf12a625a40fa872b0fa625cc35f91868cff006c33f4839839e252a412c3a52a55203e20b8838900f17fc2fe8a708d771afc76f454985be531a1b5c63d0c5e113c1b5844b0d764e4cb19451baba651ea249c3f728f50dae1698a470a92146c2a486370c5e1aa431e862f0db60dac2a4844d089648c4914923d0926284c4c6801b01324e9a1b5c54906d6263450986c114451526225844d098a18f431786db100e1234226844b245a01d43e48549246248a43c0877b0eea196c9089243001a05dc722480785a60a4c52347db80023b542a18eee8fb3298453186bf13311f4e31e862f0db11b961ec86e48f5708bc10c823120011ea689d914904463f9a3cdd18b043e472a3cbc1d912251e160ee88f28ee30e7c3fc475793a207d44cf451b9456146c50a4751950627842da8a668e930b740fa90588e630fd4a62471bac42543a2a4c54914fa26ac3608a368df3113c22595d08dd3073c4bc46e580020a1a36fc5ff0c0225fa363c63d0c6e1a0c37746c5839e25fa264c2ef09911aee31e862f089e112cade850f0a2217d436c46b983b2073c48546ab87ee1102341c2d30172291a340c9b50d7a270a05cc7c303c2280203bc0b900ed19fe85180992a15194e3a38f028ac717c408885628c4f043c313464b83ea0b6c8a4462788961144b0c4625885a54ba311cf070d7a22fc42a84ec8b9310b47a4458d87ca536a2b9c3eb253216d21ccc2ff0732106c1ba42d38f8e0b4a273c4e71f7202f482b44e7819202dc7e342d38f820b4a23ac475019203548384475a026033c7db433d816e02f47db43359f8a032482a42d3949a294c31e862f067a1b5c19a86370dde139c34f836b142a28ac52c84c30d7a026c16986bd089a112c0008e071f363dd47b18ee901aa00e437284750cb63c2c42383eb07de201cb33433d8ae60cd6529863d0c6e1bbc2c68843067a0cd42e487d10106296451589650d7a17940e684ef140213cc4dc45c990861722310ca3d03ee26c22e4ca2b14b225944ca841907de07dc46187cd0fca2804a7381c9139e547447943358c7a18bc19a92550db116362c6936b0b4f24a40e089648b1b139c2f587cd0d3e16344fd891b07e20bac785458d83ae17244a244e789ce1f34226844b098a16345268a010a56) (q (ReplayFast.packedGroup 6 0x187c1b043978b8e0f3c2df877b0b9a1984235855f2cde1dd4a04858307aa4e341bb8001078e0d048b4861f253a083c1b0c361198a32fc2ca8cc286c30d8477c969b1ea50d8610d8f1706a23a82004c3d503d203ec0a98775079e06843bd938d06ee00041e383410f22171c2df878b0f1a17342ad839719a633cc67b8cc108260d8435b865d1d6e1b642c1800919de33343aa83891ea500263e68cf10a4617fc00482ef18e10d862e685bf0ab600041ea83c7068217443c5836104b10e5e3ed83970a863d4410d8f12872f3cf410d8efc86c333cc67a86bd0d7e3364616851500de01a404995c70092061a12cc0011e963ba410d8f0c82d305a412c8c290d7a30ca12cc6c30d7e337a0b4cce1186a1b04680415383d2068400083c70b7e1e2c1ea85cd02d237cc6f387750ef6384c1a08e0f062a096434781530d52381c330855b1bee150c1b08cf484b300046f38df3043637aa0b4c1e901f6068400081691da20964253849d1daa502476c42598002171c1e78e1b0916089c764416982d21984354868f0466087477c41698b8e0f3c119821d04b23be42458e1a81f707a407d816886d73d0c18a8f8c84b73cf418a8f6882d306840b4877b0b7e173412d86610ab60a5479b86411bde3c7c2a184a719a50a5600083971be608b46f3425b80020a540f6836b04b60e5c6f3436b83da550a14ac0150f1e1e443d087750f165754323868f06d61a041ba95430d020f641e7868f057a0a541cbc001045e08e4768436b87b20f3c3d082bd0f1605a43bd80010f220f1c3c6969906d61b5c36c82850a060e5c2258f4f045a3bb21b5c3d9079e0af400083c7050e10c432086210c5e0daa218ccd7184e0b7c22842599e7a129c6f9416980020f1c1ea816881f707a40d08001078e0f5407d81698ef60d0207dc1a103d205a4024877b0b7e173407d866108d615942af40fb879e0f1c220877500921e2c3bd86830f1a1f3c2e685bf0ab6096407d86c50c6e10c47a846c588623cf231bc54319a6124498184311e7d03ee30a80011e363b3479b8f1f02ee00c407d821b09221b8477a42598b9a16fc2ad83cf078e110466683cf078e110466385c70b9a4c0c2c18591199d05a63c5877b03421a0c1e783c70882171c2df878d0b9a06e43ba85870f9e187c12c855b0c6e05a46638ccf0b2233320b4d1c302d21b1231bc5cd0b8e161c1ea83cf06f23c6c75286371e751b1667c800107b20f1c36282e30d8e0a1c61741698b9a1dec2df855b00020f641e381690d8a1b1c14382e1184e164461646c78f221e2c32e86d68d8b00043c883d9078e1e2c39786c50cba140c14286d88d8b00041ec85d1078e0f3c2df82870a2a0b54adf82e1183509668e194970d02123c12c8c2f184a30cc17681688d071dec2b487752cde1dec1e785c707aa17341bc858723860a3c2e685c70b0e0f541e783790c820f1c22080010d8a1a0c74e8ec922ea10c493d8d0a8d8b17342e3858707aa0f3c1bc8ea71df23d4c1ab85711a5a0bb468546838b9a171c2c383151d823c4c7d58431069a15c4685464180023c6c76683151e6d0e5e1cb8f228c6f0d442b88cc28ad300042b48ed11dde0c5c73a4569a6a20c5418c8e8086eb197436c4259800209647668e2504be3cba147c68f29c9096e11682191df107a60008ee503423d1c0f482331c05085610d8f0883d301bc0d081e91f0600047728f47078e171c1e785bf07aa08540bd833f1d1e187c189861919aa5afc2b48f99271a3c241bb834f198908561e785c72cea06840f48f8300023b947a383c70b7e0f54b5a8f5f0c3e061c30c92ad06823e5c18a852719f507a63f58f7100023b947a383c70b7e0f542e681e902f60cfc7479251062608547af855d0922151466942159d1e000477283d9078e123c3628f930a0238d4146819b04be2c820f4cf7100023b947a383c70b8e0f3c1ea85cd1d6a16140c396750ade12449c68f5f06ea3c24956834d06823e5c18a8cc2834300042e385bf0b9a1e040d08ee503d2380c10a8f7100de0a3c0c08eb50b0a1df41d48e8f0ade3e5c2af83190a8e33ba10ac1a10f0207a4701825b2d62190421f828f042a18da320c1a10f0200047728f2b27a2196212dc5c70b9a0d2434b92a9051e161a0f4c0011dca1e2c3c681e91e5610fc3e787770c2a3e640ba84991ee2096c2e385cd0d0518de1ec83cf11d5126601c849d230107a6000822f1dc906860f4863d03d2068431b864083d306840f486df1dea12646f78637851e1b9403786c70c6d1b960258890893308dc24c46e1a7a23c8a36fc21f093118de2e383cf02fe59d20f4c499043e06843bb81e90b8e173424d84af0c6e1b7c3418dfa8dbf012c037817f11221b1e10a96948c6f3c043f58dea83d3171c1e7967503d20a3c33f8dea89330004766863703d2126231bc001093612bc76c87eb1bcd12662e383cf2cea0a3c24c8de683d3171c1e78e1b2cea014415593fe834306840f486370cff000411582371d9106860d0863703d200046f5821f1bcd06860d0867e8c6f06843c085c7079e1b1c31b8e028d8f1e040f486b980023b9412dc21d1e1106863c0825b0d72068479546b984b60684b5d46959d9a087c77a4499800208ac76441e984b61e0424c8e471e561a5479384ab0b8e17340f487f51e463a942c294508933096c3c0849903425a3c79544998f02) (ReplayFast.packedGroup 6 0x8663d48219045e3fe2450c8a10039242e48587c703c2290a18fc38305fa0c7a485c7c913f9241e49981e12a59237646e8a2e9207107417788a091bb07640e78906912717fc00d4885910a224c4e348d583da07ac82c9061043641a244ec2e705ba262242ec85d12aa07844b6485d839e0734504480f922224d437389408f733ff410f90388f6b0e8cae7470f8bda4daa34ac70f2a1d19660f881eb07f20cfa31ec1d7124910ee10f8dea87a70bf43da40cf832a033a0eac29922a9033e3c6842d2549007600e80cf077e07b40f881eb074e0d043bd844e838b1774b1640cf803a107420d8421083e1f2406781c513522a044ed897513e227042ff83e703220bf44078a7a838b1f2400e841d0842107c31f86390c621ee436c81c5128e25c44bd894d059a23520e2c1cf019f1f24443801d083a106c210841f0c7e18e43188643134229e44b689eb1376274c53b81910c0e0bf41f5880f14e50076067801d00531e0401440cf803a0f1c220402983da07ac01486951e5500a60f681eb0c7a1964772401d8f92007421d81ef03e200a41ee401d88820fdc00e890d0f9a07644d0401d803a11041fb83f3019e07ac0f6844f0d6e18e431881f100321aa43ba84c109860ddc0e281d5012a14420eac1eb02d207540fa838514f60b7c8a441d58d861afc51941c593e21afc4f6401d819e07b40f781f103d600741e983dc803b10ec1fb83f303da07c40f5844f110e1f0c3ba8377003a062c08f81d5130a24344c389a1135a07141c282fd128e0d6c731899a83ab07b40f5885d0d7e27540ea89ec90bb07b40f589db13e207560fa83850f51007600e811503aa227442e41d5921a26840ea88dc91ff1dd41bb48f9844e44e247ac7a908eb402410e918a819f02cc95283f7003202540f681eb019e23d423a907122a6465406880b723d642cc47c821f23e123e6261929c91eb18fc31886d891d74244852821f2161229610f906e819f02cc95283f70032025431f86310db2033c0f681eb20be08648334029802600640c98095005122860f781f107ea58dca6983dc913b05b40ba81771f9922360b6817502ca3f22443c7cd110d0ee645f88c3102e1f94ae083b90865222e1e39250910f221c47781db13f921fe43f88a112a9221e3e087cd111623ac3e386390c6207b400981eb110e14ac03486a9124a495417c89fd114a531a443c9fd039a293c17389cb14920f94446897b147252b47839287110d22361f2840d29ce20cc45c888c91171f1c52787c10f9a23ac47c888b11861f9444e83e5039a23d448a893512821034a7348f590862582445c8ff07ca23d4445893491eb210c47a48ff938e282caf189f691f317ac9b5889d11eb07344b048f38bd652e2475c7cd03ae27f246dc63f0c6249541ff86d72c6d235637386bf23f1229617088a385da268a443c9dd110e27cc20384329143075c483433d867a07044ba889f8d7e251a19ec93b0d7e243219ac33d066922763e689fc91270e244e2488d9e0e289a445cf07123d22265f19108910f283c1c189f2910b0e141c789e290ff07340e0891890fb050ca21487b8c1e57c243bd5e7058921ae295884290c7006404a909f0131217647f86bf120502e621182450582064c1ff83dd060a0c1c05c808d0041213e2948af4909b14a45fd4849888a40a2423c1112a7d211617f839b068520fe214910a8b93184c2e4483d88521f7a164c2c9269520e61fb85ef273620e49284565a4da555c2b2453d8a7a051c2c34839ace61f4c74640b9848a0aec95180b90509201e1d481868fdb183443647df8c1a442c00a81b88fb7182c37a46ad8d121ab4a2686890d5a1bbc32e86ad0dae0dd43e187c105ee0acc9fd925516b51f6603180208fa701e400a479ba4da0efc0d44797a8ca5414288478580a612123abc6ad0d26068219dd33f0aa61d3213ec27d067650c200ac01520a504ae00a812a8ea30054b21473b802a4c5239bc0152325092600a82488e67005439d472f802a51aa37cc0151f7d042600a81088dd3005439b46e5802a563a094c01502511b8600a96148dbf00549f946c7802a3cc2362c0152b991a0e00a957c8d03005474d4647802a49fa320c0151f4d18de00a8f848c5f00549494621802a4a022dbc015299d159600a8e568a470054708448b802a16da225c0151c750e5e00a8efa86d700547794361802a54da12dc01525c108c600a936083d300549ab41a1802a191a010c0150041054e1ce886281f700040a98f3e80db00042b3856d0ade3bc4b548e9c801307a407d8009034201b42e383cf046a08c411b8f1b1be6012c0378be11c3621d498d406d80023b442e383cf04b63b34b3a8be11c3608fc1558de700da21d479c425b800208ec76841e98342002407d81e927a25a5a0f4c49b00024f440a9c2351db103ee00481a10017000407d800b1da103ee000823504523b22005c235043e3be2004c1a10b8e0f3c2e681e901f6054c3bd8775271a00242b4966f0b0e470c1b083972cea125c248825b00160daa1cbcf7b062a3cfa1b0c0010b8e0f3c76c9675092e124403a8ed50017123c0054009834207a407d81530ef61dd49c6800107aa0f1c1a085c70b7e17340048661281211ac2c1855f2cde0e5c005836108634a74107400b801600041ec83c7079e525c94e828d2a950d862e383cf0b9a160c1ea83770b7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a231ec5e3070a536231cc245058918861e492a68b6f089c8c74221a03a08847fe45ad912a225c92f88b90b5916c643288ac8acb44842b6912689171c64a38401380261f4a23ac0130fb1112e0098756886f004c41e442780261f7a05cc01301710e5e009856486ef004c41c429380260a4a00ac013002904ae009812a86eb004c3a8436b80261cea1b0c0132ba90c66009873685b7004c39941098026042214ac0130dd10a0e00986e48253004c094425b80261b8212cc0130dbd094e00986c6845f004c36241f180261a0a0f7c0130d0107b6009864683d7004c31041c9802616da0d6c0130915068600983968153004c1b5409780260d82035c01304b500a6009844a8043004c2d8401d8026068200cc021002707ac00981ed0152006400e802900ca23ba014c8a3003a00a421b401d8032007404b81ad10ba01aa04bc1ed012e094c31f863903e20ddc21184270de1007605480970c7e18e400e87c312061bc204bc253003202a40f681ef002607c40e482bd06ee025c03581ad1142019414a41c9815207b40f5844f0ef60064b20888704b2025c035822f035a10940e4422f815207b40f5844f0ef659044438019003a107c46d937080d702a40f681eb089e1dec1298019002608bc8a4918b23a601ac26084bb2cca12348e288e31bea01144474259815207b40f5844f0ef659044438019083a10a40e44253815207b40f580cf8eea113a04bc0a9114618f4129801c8033006416d80a903da07ac18c844f0026033c3bd8097045e45248c591d128ce516403488e3238a123402285431bea20ec9a493e50eea474a04bc097077e006421780a903da07ac18c844f03e20a0a067c09700320fe423a409792160064321842f019d006605481ed03d60c6422781f10032025c12c83bf07fe0fec4c4889d138e07d48a4828391fe221212cc0a903da07ac18c844f0032025c4858a0d04b2262444e863f06ea02a40f681eb089e07c4505877b0d7e0d048e6915323f60c544e342598032025c48580a903d60c640f782592c6e0a0c14240978152236c00e401986322354054801907ea1f34a6288dc8033006418c88d50f52025c05481eb03de246c92d890710fe140c285936a85070a0c44380ce8f5302a40f581ef0f520a141fc891a91ab02a400c801d1312025448c82dd010a235218cc3a9063118f616d82d1136511d623a863c863300a418c885d914610de16d82df141500a60548029086d0c663c0885d138e1df447e80a903da07aca6388d702fe244418c8777074644e4882915906ae278a488c0a903da07ac8ab9199043e47d221bc0a9086e228247ec0a903da07ac0c088ee90bb02a40f681eb10ba23be3c094c690bb05fc485888710b9239e2dc81b890bb10bc3e793e110b90b6e16d88a291af02a40f681eb21a6436c10f90e6845b08841168fe2835b06b446b89e291c702a40f681eb229a463c10d91c691af0e34473489f8efe455a0b7c16302de3f6243bc7630f750e5620b9276839307241ca48638bde4f02407d6412ad60d123d4c0a903de07aca1d801c8c634adc31891bd043a412a318c237043e400a0e4c63112da0e54a5a81c911f9196607f8be08c87221ca8e863c8543090c1504631a96a235a1cac955296a282219ec6bf24cd09660868658835b0e241ca88e281532924054890b149d02a612c80a9121606b40eb892507fe033c0eb892503b6221ca8e88ee819f1f3c067885c84b302a417c41ad93fa02a621e843904b24a942e381ad122602a400c8f49129a25ec21f87a884b306b40548439087e06544a687a90f8625ea0d6c0a9121618fc31882ef0db206b40ca889f013506b648586310c7e0bbc36c843903da4a9421f82590d7e264a054c0a90872242c318863f05de1b640d6801300320cf448980ab03da07bc43b433d83260cf404d40a9835a10e431f86390c62190c0548863039e24c43e2863f0c721bc405081c112224a940c9880f1ccd24464888e689263028432186310c7e06b431c80a9178e244c95286f114f21b9c73448638f9a073c4dd47a98c7e18e40f681eb0f4e1bc437387a9254a3d34787821b1dd51ea64988f4f04363c4223ac3fb021a218ca85422f83da07ac3d4822f08e925d629b93cf2ca616124b9d4452c8d1996332811b257a546a4b8c4b3255912a625481b88db718ec36d496980ae4c3a4b2c66f292125862588348905f1b0c417495f880658ea4a9c0f1031d01de03b80748dbf0e7436f422f858e08ba46dc90b11b51d4e0ca8752888b1274222494f89425a2a4a5c3872c9d0a5614a95428aa3170c2a849478002511a4a2c001291921f61d1887c8a7b184429e402d863200b24a0c607285918be1e5862e927f07b4b24493b8d9a3cb249cc4b925cd24d60008ec89267000476c493180023bb2496c0011bcd24a60008ee492470004766425584be09521ddd55724c50ede1db83ba923f0b34a1e4681a1461a021cbc423072d1b7e21186de8e6f0fec39b491d80023d122dbc39d0b6d15462e78550865f0004197462f87b218ba183c3070e4d24569f895289147242c16888a3058e236c48e891512060bac4de4915922a21fc06795e8923b0fd41fc82c711b6246e4438906922b18f44d9491383de07c43c6842107b9240e0f6862712061e34af348a3858e0074451898892231b9c52a490d85fa581a117c1ed03d6) (ReplayFast.packedGroup 6 0x4f4a98807900320ed602983b48887072c5288443039e07843e489568887545409e92bd2a62040c03c801908fa0ed6a7796048767235c47841eb811e00620efc1cb14a2077ca7888f083bf1f2444741d1834e0efca9741cb89e207ac0e581d1076616743e18a6483a3072c0ef890511d223dc2c788fb076a074446c43b58c1e10b4a9a955711ca2404203851d11da49540f888df11c20b8c1c1857283bf167447e41cb8f26077c0e583b38f8624120e5c59f0b2e072c46a88a10765077e3c983b50b3e165c0ef81cb13ea28143728956876b078447443b3944a1b9453741eb83c2177422384490f0e185c27883b3116e21a40c881eb0c023834a9483b513f222b44ab43b383d617741d98e0d034e043c1ef879d0e524ef40f089f9140a3bfc2ca89f4876b078450843b383d6078430041eb8c32185c2ee87870886112422384e90d7a1ccc0f5886910a213ac04188fe83d707ac30b86190e66177427486bd0d6e1cec26c8191076a21544818191076a1fec42d808d0766228c4b343b38bba0ecc3ce87290b6a275c086874290ab265c4d789490b1e18944ce43b5a5c638340f0898a83d7185c30c87330bba13a435e873b0f0e110c2248447120e020c275885110aa21a41da879d0e524b540c881eb120729944be858f0b6a29bc46d89de83d7110c0c88903021a4a0c74185b90a8e265c4b3808d085a07ac7a449039206297a483c6170c321ccc2ee84e90d7a23fea8588ff120716d44eb48ffaa52297a399c5dd09d21af439d8443088e22fc42a84eb010654a4a858a5f0bba275c39980f103460ffc4d2485baa521feca8581910bba216c47f894912a20ffca7a873291ff163c216952f14d1216ea94899712ce0ffc14693e1048e04a23a1c3a906891cce22184490e5616d442d854a8c031ccc3a1862511fe18043e1895691ff18942ee87870892111c3e18a0313f2255c92a90a30322262c4e4886907de1cac45b879c8e871ccc51d8a1114ca17dc965859b279a023c512810308ea0eaca8f80188e671d0c3e18a6f0b1e2992278c4f10e651ebe520858f147d1cce52088ff1206163c2cb85ff0bba186439981e1120d1cce70687af0e6613a2483ca0313f24b8c39d898a9207165c47848ff9482163c2cb81e1039e241c481895711fe383446c4907a5964ccc501810f11d1240e52085970b2a163c0f088f1011e17dc094890314321d0c9e683ab020611d40c549039c1a069c08789f5077e5544ad244e98886112422384e910aa22fc1da879e91ff25ac2c789668e8728142c78a0289e31d0c2ff85dd0f0e112422384f1034e4ef41df83df0e5254bc47f879c89e31d0c2ff8a3f09e2398c09e952f2a620efc202842911b6240c02980ad00f206a42dd93bf0e9e1ec446488b9120d240e2ff85890e9e1ec446488b90b6a07844e444f18b36240c91d81cf12b6542c04190a3021a177427883a9011a11d40c648ff91fe22da481c5ff0bba1e1c48188b7120f16d44e649038892111c47fc8690322258a3a1c8f10b3e16743a18a3e91af167451f474383961d0c46b89628e871e4c47f86e503be27d2372c6111e2a14dc2f981930dca49ac928855d034a1d0c1df83c7067606e403d80968dcb184429b810b12063b4c04b801908fa1b92481c6110a6e17cc0c981b724da1e6c04b83cf22ed23fe0ef8956872b090c1ca473b8d861cea47ec1df1405238e30884e5083e4af4a8a88dd802606e23e9d3f12595147628e87d291b704f4086880691af18441cb44f18886111c4a484f112b923563e1897c912b04a444a48d3821e069ca9483c1011e509c0948019077e52540da48b5885207b40da48ad811e228e09493e09143184c1cb489d80d622d21cbc3f7083e0e5a44cc2831be1225620f88e72799223e0ef89fe910f1c3c5224885a7c24af4a8a801327f51f7e268801c8f5f28b470688ec8e77110c22385e529aa07da387c70f0e751d2e30493ce84271d2c109475180121752387c70f03b623c2387ca4b110a1f0452b82ed0c1a21d43a8870f081a28a44f287c714a20f94443883124be20647248a412a5e04f4a9887df08524cec04f8a3f136e583437389cd0f5e0a7c1d4834f06ae4492443c43303ae0e0c49390a3139922160e6896290ff120c314846890d7015c97947dfaa6204f49e785370fbd21761ff87d1011a10dc928483d8a5a210a41cd3bf0fbf16143b283488ea31d4452547d38886111c3e9470f8e1e292a3e9c3e50bca20f2387c70f0a561cec51487518ea21f1c52847a98bde0ffc3e8801324a11d461f285e510b91c3e3a889630ea21ea43e9870f12ee210c49e47d383ae1cea3d4c73b03ae1ea43e9884310711f4e2f4875126d624223d4c7d30fbe218c49b873b0c120f943d4885d8886111c290883d8d7a535478347df8ea21f7c421896290731d444b147df8f821cec1f287511212250c497860d0fbe234ca5689170e6e39244909623126d1f7e0ed873a8fb30b549a547d38ea2179c2f285e3145a24ac435896689e307dc36188bf10aa13c23d4c73712411d5e2f7861e8ea31f340e689fe8e771f344ff47378bd64b92399c6bd14bd1bc646494dc8dd31af47aa46e58c2252ea370cca901422fea36fc1ed03791b1e27a93ab02311b1638988992a1d1a0e306828303710b4e0c982d30ba91a0620193448c8f15c42b691208c87092c97f463f87fe)) (q (ReplayFast.packedGroup 6 0x4af24a1c7651285257ea1b93d110f91b4e3698ebe92bb16ec92646d3a99a4ef2366c6d30d9a0072368c6d1003109cea5f82728ec30a8ca4484ca8a1f143c3b0851292b70b9c1688c8e92af14a428f8d8a92ab1dbc3bb834292a30004a9c482b881a105c415494d811a025a4a4c6a50d4e00724a1c75d0ede1cc236fc4290dbd24f629d8586926f0fac3ce4727aa7624ea368c231251d11264af86d10d961124393801c8e631cc44af47278a761c9a48dc141123524c60468018925f05042c2804d030924ae6a28d3d0b6a3322493c3cb2aae08c2481c611120523c645c85b51a911b6e36d88f1124b0764484c1cf162523c636d939711e223fc4844921803204043bb8912923704dc00c4919811a0a1248bc1370206061a478c9090db607740e788f112162a6c92a81cf03ba2a8430a87c30f922ab455588ed26f9244611883dc91e3073c0ee86db154624243e489091c1a1f0c0e792550db624445f88ba517de2fcc5db88f117d1244636d89090f862442489c01908ea547a488c1cf17fa073c5d38bfb11da2ffa485c10d2476542c04680190282201a484c1cf03c21b6c5e946658cca0a3236dc6110db6240e214926d0372029404b46db83ba240c36d8e630f862be236dc1dd12061b6c2ff8611083e06e40a3955709ca398c471925507fe065457b890904624fc4964967f0b7e0f7419493770d6e2af49d7801b15e92426731925512122b1456588ed157524267318abd0c220e5c731925512122bb44768afe9213398c2da88b724be241e3228af487a7023497f85bd0c7d0e1e1c383d292074e1c36d89012a62189430a8777297a5814081801900f24af43e74901aa6204f42c4853d277e014c2dd801900f218fa47bc05300311b6e36d84292a5e23a60ec88e583ba2a3a36dc6db115b0764450c1e116ad1b6ea9a8e6309ca1f0c04f81d903ba2a2c5438a97040e0b442ff8a931d8e1b9c939432d865a0d8c4af862d0db5221e303852100350946008811881cb005c072825090b709843e487d592061f1c13047af8a56118426345038a06257a2cec59d0575042e29c810a8e431c84075853e8e631b44365801c84c336c413087cd0f5d0b2e958830884c3098416582eb05ba3182165c26105960bac6e542cb8faa1ebc13082cb0e62073c0ec8b168fab36b416587af11fe1ebc3ea81cf11ed1f5616587af04c21cc616387308f5f09841738d4a8d0710a412283ff095222d40f681292ac649b2254c133020612a21aec35d119516b617794c484c309846d8444d8bd6186c295875084c309843e682cb04c211346a587d50b3f1834214868324d9152e1df93f0889b11346a581d716e1140e394854a889b1ebc13082cb0bde216c17a8d4b07ca221c0e6859f0dea11345fb936b18aa36bc28c86bf23f21c4493385030b5a178ca948dc08b3f23949b585190b3e228465995191b2d228628c88a1115a546465248ad910e0f9464e8d990dce16b4388459f983e3184631859f1899216ea8e85ef0c2a057c92a80290c7e003c00880330106216c0e688ad0c1a4dac09c852d25d64cec226848d08ea014c0c5877705ee47fc8c091e290b7321c6af8ccf1ac234fc373961c8f5f1f04130cdad03b22dc4481842f039e098416587af1c1a300460588ff0a522e5c0be86bf075622fc40b87e30e2a216c96590a3010606ac5dd485b98162e5c35f8beb0dba022441795750356151411a8bbb021a43ca3d7c2cb120610bc13088e9083a23fc297890110b607ec3d78074920b22d42e1810326b5240e4818dac910f1034443490383c2352a480d50b2b664a0a47fc3ab0ff109866a582611b5922561f68871a76221c2130c1d916e2073c44a826091fb07ac96548e191c20c22130c2cb1c1a23f45d58b9718020fbc12188e52596428c0418bbb0b6a22fc40b81f504c123f616588fb87ee0bcca624895912a23de5d5925517d61f0c6068c0b11db147c35e8892912b0b2c92a88951c1a1f0c4768c9d1b2e363c6cc8cdb11e3191495785b4912b542c086808d112923b62268ca51b5e36cc20b874289c70bbc27148e98bee4b2c9e6808f020604a445a4273a9121452135c26b04e60f72472cbab17d654645cb48e18c6a18ec46fc6f30f752376086818691431af435f8c4c85970b2c578485d8bde21723eac1cd17ed0b2e0ed82ca8397072c3ea42cb95e2228416548d9883a0fd4122941d0ff10b2e0e98b7084cf090c165826691af1b9c1d7c6bd0a420b64455871107620ebc93848d58bd614aca6548a19142071c5fb48ad981a302c5f58bab0bca577a1a9c4c50d2e0d4a451c3fb0c31228642883771a95223e18281ec910f102465a486983da56b21acc2fd06b121464288dac90b7147c6c34855a5962b740478283116921460ee8af08f5f31540fa8ce48f4b0bfc9a747438bfe542239dc2ff28a91ccea89931900aa4f2a387d5ad00311b9637a91fe8d0706e409981ec8c334e6c30bc4250d0601e48854601aa2a004c95e459f8dce0b5a2cec0e900aa056228ec7290f05042e08595a48a0b0bbc278c3a726bd0b5e1f282d7115513ae34b84ea8397072c0ec888689d74b7497d84e980a61412224c7650eba0072223c6d10f49110e09e887a8767107c30888dd09c9077e09f81ea83971c3c522892703be0ecc0ef87af0396077c5288443088e073c5f0859b12cd111ea8a8103257a) (q (ReplayFast.packedGroup 6 0x1a2e345876c8b2f165c0f081d9146e28f45bc8a3d0f92237c5ba8b6511da2dda46fce6311be0e9420f81110e8e38cc93c8eff2aae01a251ec3a52506428ca858183147716e451cd38b1dcd28de5ab810d1dc616e41fd83a9030650441e4957a8b2f07640f08a370f92165a51bc59703ba2a3457085f92b421adc2fa8ade8b2f4e140ee8597151e28dc5758af711da2bd251bd25515ee2acc57a88518d7e17d22cbc3f30c2a2a5c78a859710a228d61d989d0946719145ba43b38bee4f341d981a88b2f165c2c78b02946307745664a2983ba2b1a50dc5ff0dce1b04a8348df96e2163c5b74827848e4a3a40ec52916e917269f0813327f61894309878d032a17dc46985c90eb701fc2ea853f0c6a18ec3ad88de83070434a858ee3011a16e409481b72b96060a18ed0e906260c5c8a9943123f5095e17e83e71066095c40e831c89e713cc111823d20c9095e3c388311066209c45c8256864716d439580f906450c46115908e861b0fac3c3831084c704d4aed425584861afc3c38263061a095450d430f92e6161a131c78729ee0c3cace82628fbf144499084650fbd289e5148a271fe528be21f9162945b0f049f64a2b878203ba514ca29043e08dc8024a29a37e08748264a27a28e08ac8c14a25944a289c11a821b2379289e8bf82292289289690a9163043e46924fbca2513ee08a411f900293ef46f4113904a9303289c4c089f6944f128425584ad2059289690a902304564692511d043093640da0b7c16f21a2059c7e54a2180aa062a182c305020e532250fc1af212528761d1940e94370b34a0246cf8d9e36e250cc207194d285e65d82071a651b3e3738ca6849b093495a43e383164bec3c142db8d9e0b6a164c3e305911cee1cd84250e7520e641c9530942b1094a2a4a1387362812508d257016920de2068836941f04f40c54a0d871e15ca1c4c3891791282e2f294d694130e24a6b4a0585fe56da082c10500311b1637382d90d89280e54781c11545280605094f893e34abc76347a99c92498409342d785ae1f3457942d795d62b645798a0315ea4e7c16b87a908522af216bc7c10a4227c416b8a008f53183488581b90f524de2501caf315ea2b645758a0115660f9478388bf0fc6205c35e82ed0a421c540449575046a0ee2500c7c715ed0b2616494f293ff1b9c38d42c99cb60b224dcc611137127f62f286bd11ae02dc277455f8bd2157a4fdc3c30496397a4f9c9f3090527e679482c493ef489c253904293e71e144f94849894621224faca8d15b603e456149f38d264f4415f49f18dce2be24ddc5e5137527be5b68b250d7e2daa4f6c08313d71afc0be89e9a76227824f3c613085a4ecc9fd49d38496274a4f2c2311e49278e1e883c306850b7e16f926893c30b7c0d549df8f921b72149ce491a0d07260e483db052527464e8882f8a3e4e5c0ee861113be185429786db15ea078404481d90d822b64547839711c62bbc36e8af720fa20bc1d9854521f5277e36d8ab293bb1b046b449db85be07d48a949d983ea57ea4ebc2dd035527565cd86c31829274e211935885270e7414949d183ba2baa4e7c1cf03ba2a824e6c1dd15791cf639e8018939718549be49c983b22a224e3c1cf153127160e78aac93871b045c449c1840e41824dfc0892c6126ce60a81f71735267635e86c11739021e0438089164d26261ff89889307149c4ce470b8462260a384c70b0e11254619c895091bb0e9446e42a1859a0a82449c40b112515462e6855087af1fe4122841d05de0f5c1fa89b2867719ac19d42558f0e09521dcc3e3077107be0c981ee937b1024206840b176526ee35e930081eb03d466649b9812e06e24dbcad307062b1a164c3e3059126d63738d4e8e4b350c1728c3889ab44dc3a2801c849f135412744718e4a11c23b2c47b0d4a1d92488c72312211d963b2869c93133e84049898881730bbc264820b017126ce197828488e31e3423849b18b724f624d7c229232102fe85d91c9017e407a4d6c24725fd14ee024804d29750c1e29d876b060d26ae280819c935306342ac84ca934f01d44d2c9a5203e08748d049a58466597a4d1c9a3134a269c10d8ffb0a8640124d3cff30a863fa24d2c233044e451c2a1913c9347456c4d1821d2035268e8d485432339268603a89a1046a086c8db49a1a41e087c8d0499fa8fe160a4cec2eb0d4247a24cdc5b90b8a14524ccc62928d1173e2e78724932f1e0c31686350d512656122956900d1264e9bf8709247a1c0c92047098dfe1c2491f4809832e20224c8d4a103390dc61b8937b0b11263e55e80a1154513ce7d68fb4859710741fa84f309920b2c958928d273a07a2165c41d048a562c2798011059508968078fff044a410a4c6c7750995262e026858493130a144c29490930f132c3b08f35050d2616145866905090546105815128851c962e6872507b9260e00c893125fd0f4e12383d2930312bc252902a92ff342468284551a0525de4bb8bd28d171a5c34584cc92fb14dc2c18057279d224e2068407179d17d6294889285b717d416d497b8a6e54f24bcc5df0bb22dba4bbc0a1190525b62c3858302824a4241cc13d0c2220e2292c5250a5235e239ec1972b01111e200873d088d1b4636880910031258e3a68782826f050409b896292d701fc26b414982a2052400c49678d7a0b6438849639262) (ReplayFast.packedGroup 6 0x16eca9a8e631056006c2ff93bf0e9e1ec446488b90b6a07846a8484d918e12a4340953110991bb692f8e491a4512a646385f708061bb4a98952f2be60efc0d481eb008e014c09e84a88ddb231c20181e111f61bb2254d4ef141d100e201813310d204a2201c429116a06e408184a90b8628aa196c8c7146e07844268e632a6212f46a38c45191e1a04a8c8d6c813310a40ca878b2a2a4af412d84030132092c19683dc946f231c2fb884d2a6204f4a9784bd2be60efc0d483b5876a07aa482c8750276241218fc31f18ed146e1cf851b06f5231e51b81d903c2231c5ab4a39897a2132519c33d168925e61c18836924b497c2ef48dd8c4a21362c7884d0fa9231e731884d8b1e20be3e482608e8707845a046ed8b1e352a150cb7505422c9a072c3e119022de407285df2a4623422efca33166d039616780e48bb30bf41c2835a89df07740e78aa4867b13bc19e85df0bba176478a86ed03ba1f2454a46ed89de4e1a2ecc4ef067a17642ee93870f92077458044efa6ce0cf42eb928312f10cf619e9387067a073c185874305863c548518925118e20bc37682e311ba13ba376d0a32a16056cb1f810d07522114376884c924b428ca8592830b720c2c00d88e9885256c246ec58f172a546460348c783c22f42426c15d030d20be3a182c3067a37723a1d367067a0c2c587801b085254bc3ea858f146d0c06180847486bb0d74724433d867a1d0c1f9884d146a216c78a81dd105d213619e88e88e870cf49cb4445888a55da19ec30b074a28e419e841f003654bc95587a50f864d9c3a1810d2506428c51d967e8e871e4c1308743109a07645ba484d8f2609840be88b724be163c0ec8b811c922d4a3a1c58f03b22ca219eca39039e0c2c492810d214659fc04187c3067a0b8c5228bef10e22e4219ec9250f86428c086967f250616e42dd8a390f260e941f981cf083a4d7c42288dd2af60b1c40383d1271625cc16286e30e86213419e8c171a4226cc2ff8413118d0cf61f7833c8e872e7c5c68b9b1722104c3a14a3994d2043494190a32cfe16e451c8a692146073c1618bf1173a4a0c2dc85bb021a59fc1d283f30616147c3e18c19182a17fc4ce82e50bea0b8c20e884511ba55ec5e6880707a2104c9c589732bae4ae2534c7c903b22dda533c1d9165d28162b388dc936726cc5f74845821a0fec0c982ff0846096442248dd87520434b3f90a302b658fc502815d11b929964a487828ddb0ea489b87630e2e1bb4375825309aa56ac3c14a638bba177c59749bf937e2c445c84a61a88a4f9c34784cc94bf013cad149d38332274a52ed50b214658fc0ad815c94b70be4ac54a59a4da092c9c04a578f061b642364a559a8e39246824a5389a22522424d44529ca1a642c442db8c5218ac16d470fa49e1bba18cc5f708220c62251c2ab04161c3a222c00106810df642484a3088a0df22cec59d07b922be97888ae94a311b42634a4fa8a64082526c1b503724ea4a2d4259a73a0962525c4292b1a06d24c4c2451311197e32f8a749493514c52482be8b3b0f442ce4a4985764ac494686930c5d291e02b84ea93ff092c94748df89de006c46f48e18212068a46fc1cf03ba4cdc78a858f15491b6631686290ed91ac635886d8905f163c57745db8bba2dda277c4ef0036073c5fb44ef91c20b8c00d89ff039e1b6c27787c303b2237a277c6db09b220bc2ed82c32a16020c3e18a45182a30644ce84ee91bf2c3458e8b1b082e237a522d519173623b45cf49ff839e2384171801b13fe1b6c3e18a4517222fcc3e48bf110a22fba522d0a31483076458949e793ce2ffa4ffc8e105c6006c4e887c90c2a1b6c9b889ff26fa2904965808310e129060ee8a9890e3090c166887102f927fe0ee8aaa93cf1b9c5fd49cd80f20062470c1e111c1272632f878291c3006c0e78bd28c8b1afc1f789fe8b2f1b9c1ca42e38036073c5d34251a50616fc0868193074a0fcc20d82ff092609aca3a40e5963e0b8c59e401b83c2006c0728c6f1906076451e8b3681cb273400dc25101ca165c0f0801b19960fd49f193e1026610b430995570f1a06544f383dd122223821b1c19507fe12a443a95572b0e249c48881a307ba1eec8fe83628037165c67682510db603940f0859719961f2413085fd0756191430a8a4119d2006c35b89c9148a07645a488ed1685291620f83bd2bde02440948a439462062a4e4c58f03b22d1a322c0e504a207842cb8ccb07ea185492a89c9013e1bd429783ab298a0b1c6768a4119d21b9c3229213119a206c3f1829f04521c4a4e4c3d302524f2a128c0e504a2165c47d81d9168909462cb81e119950396072859703c21f0c66541fda7220944aa740e58b2e078466580e5139249543e481fc948314a467440e583c2165c66587c90b2e27242cb81fd03c2332c1fb8a35259617dc072808f279a226452083a10e660bcc3c082d1298d226644c8a31aa824f2a0fec1dd158a28c456788ed15950396101800107ee107c0ca92cb0bee4fc49e681fd2862170c31580e528b929060f0859719960bcc50d89c8947f07ec2274a1b883e1aaa4e4c1dd139113ae275940b0f75165e2cb87c31436165c0f08613085a50440ec8b569437286c3e18596946f07645b74a1b8b2e184c216819527f64f84aab89e72be6286c0ac943307f64db250dc9d103e24db246fc2cd1435)))) (q (q (ReplayFast.packedGroup 6 0x16e4ac9929c86b322842ef89090036298c07287930db609843d283bd1a4239243aa88cb10460d621dec0e512121ccc2ee87930db6098400d85fd11420fac185841f07ea27f437382d91d8e17d42ca88c9119a1adc45c87e30f3a1c4c394869f075653143c18131032a2d3c5a683bd0be2118477f800b0a2a53ec13c47a596fe1e945a945df9212177c1cf80e5142a0f4443a85b90b8654ccaf9813b00360fac18583f50bba232445c879d0f3e1ca435b81870316046c518855b29120a320e7ca4514b21e4c07286db04c24b8c92a81cf1482006c2c78a371b0a1e4c07286db04c228a446488b92bc6369a514ca291b4e39244fe8c78946f2904476c13b073e21d42dc8a432591073e5228a3714b2073c072925525c61e4c36d826111da163c5f448ed839e0394971836314c630245d488ed1809298e3c980e50db6163c1304a4594b22d5c07292e30f261b6c522826094b329645bb8a6303ba2bda531c0e525c61b6c42d858f1b5129663e48a4b96ae077456c80e525c61b6c42d8a458b1e3522520c68301c90a861d182a0947710a4141820d24fa223c1bf4a3985c231b242ac3f710a928de47f80e4946b0e0c45647ef9cc61fba514c3631b5507f620f85f7259607f49e649e786c62be2450c36316f11d0e1ff893125450d8e1b1878d0e860cf4450842d00364feca0b81ec91431d0c3e181e10c2a2d6c19e86db0faa0fe44f388a08e8707841b187c30e8628d451480e503ba2b0a514c36300361a0c5144a3586c61f0c51a474383b21d0a51ac1e1039e2ed2519c3f90736274c17f94ed003128ae2ff812886c707840ec87c306c62d5a4fac2e105da2e6a4f3c1a72c510d8e0f087c306c61b6c072938486c71f0c4f383632709279e3e187d52c52039497188a18b1e22821b1c42d0c260c2c3c680e50d060d8a4e8c2ed05c23172417c9d10db60392205c40b105d2776072833d13b3073c54e49c781ca271a4ddc0e51376073c54c8aa910e2546404192cb139d26ee0e78aaa936b15c47ea910d0456440a0aac04902a90d661c28358931b0ffc0c9827504d608040d1862d2cf503d64fa80f301e906d6242929700a606d207bc129036d03ce07980f716b11ad659181f5168104d609a935a87e30cf4563418f91721ff41f88f55031e1adc0419486835b1ad40d64979975e2ec44dd8ba492af26d46a94937936a320a48ac3e1059e53a246fc6bd0706535a3d2c6e702630bf4098435d8eaa0d721f4c39b0f490c8e1f48322915b178ca6c482b922a4d32413c3e110550c6678a83188fdf0fdc51a426b800209aa1d9c3f707650b8e1718c728d8f0c2c46f45ff8122209a165c2ef059513f627e86c681cb073c072452988ea49d400c40e581ca17fc2948e0d1481176e1be8be08b3722e43f74529839e176c29480e5039e2fd22cbc6c101122782294c1cf01ca2fec2cd88ad126e17fc2cb852907560cf430a81fb0b1e098448b89d92596023c4894937839e0394520492581e2513a2cdc0e50b3524560e7965a91f70c2431b459b8b362f8246ec05114c1231e1d5818a915b1f242ff48a1839e2f52434c6c313b92136a2294c6905f10245d8482b880e55623f7cc2b0b6a314a2ffc1cf03c217fa358cbbf141a3022325c9e7174d0c1609a83048bff03945e945db81ca2e4a2e4c38f0c95165e072833d1771149608d819727550dd61d1961f0846098c00c432d863a4732072c0e50f8603942168613065a0dd448a88ac86eb0dd4072c0e50a4a398c4174525865a03943ea81d111590f9e08f85d882fb0bf41c1835a81cb0cb430a80e529e238343e740e583b22dd407288ad0f920cb45bc83ab12ae0f9c5a8813b2a66062c04f805b020e05f45928a6711ae2c7a0bec2e502fa1fbc06e808716c90f9e5bc8a331c92232445c817d164a578c533417d917205f45bb40e5865a234c0ec80e485530b942cb40e591420eac3e4832d01ca0cf430a82a916a204ec43a9533020e17149d495ef0d6e2de42ed8b2707ce2ddc3cf8925116d0aa600d8b3f054304ec0834203a5f62632072c1d901c90716898856f246503961968a3305522cdc072841f0f920eac1de8b791c92232446688b910360a8493685c3038a4f2c3948129289205ec10141c5838a298c49b8b2e838b07145bb42a1813e0a82101c5f10c2a49b42e1855b04061194af786b1251d03961a580e516ad0aa6196834b0ace0aa41d581070b921492083c8b5020e061a2e4c429027204cc6f881ed24da170c4154525865a0aa41d5842914660d2c19e818b026604a40f6824b13fe49b42e182030bfe10f45254203867a595410184610a02149403a85c9062a42ec05e901e8b93412405e90ca85530cb430a82a90b9120aead280688bff10a40ca8133025207b438f8a588b930cb41a585670b9217fc45a81070a7251222ffc429026637c40f694490b8649b22e4c32d0b9222d408381848b9310a41a58139026604a40f6824b14b504c61c281308a3f0f844bc432d865a17243e1851e8b93237419644a988061722196c8c709520cb447d851f83c23522254c32d118e100c254851f1b0912a619688c7080612f442d833d013258ac6d584a919c60fac48286150bfe346c72488c911721e7caf1965c8bff100c62581fb13b112a619688c7067a36a404cc40301310cb619684a9147221342c7885b118e54c4a9783bf1ec2) (ReplayFast.packedGroup 6 0x180c0e74409848e04ac1d780e506ee183461d859108121cdc69a4409aa3234ea1f8d2eb03720f9e1df8f60876f17bc30690d70a9649421d7c12b048e0c2c07b42478036091c65341e38036367c0f18c68871f006c6d243658036315a1b1c01b1a32546461b424781ca1e4c0958247085e1f3c00d840909524f8c9f093fb023e027c16a82c92c1a209c4188819104221bc3a787bb0dc64eb41b183af1b864b8c6324363803636449718c4e8643179446f4247803603943c9812b063a1f3c70688ed048e078472488c9117257fa123c01b1a6634841238d26863b006c3e18d4c8593006c68f40e582560c2c07282c9295a0ddc3e387c101ee31fc6468cbd183a147a164c01b194e039609580e5295a0ddc3e387c11aa20b546de851f1a4503de42183770c1a0ffc01487d125c602341648011027203dc23a892700a6062c3c082f7130d0b2692a852c82674f84099842d27f61e342f7860d03264fc47a495290eb50396164831d00361024af081e10c06039218ec01b025622146db42c9803636dc3e481d884ab2fa42c88bde8363006c5fc412b864206c4217812b0f260c2c1b1810f04aa1f0486b92e3137a020c5c782f505922ecc5d78b8b0a3e1afc5d081df12f21b7418e83b885931f0497182c9182e2e6c28f95191796077c5f742c98f824b8c1f58bff0a3e4b6446488d10fca1f6448f838f03be2e3212ac01b021e10bc1f59339175a303c16a92e32a522e6417a808304861afcacf82c9062e39ec12a436386422e9c0d8812b06420d8c3e0836512290e3e1c783b717de54645cd43b7a5b227f4464891f17210e3e5cf951917e50d96418883324be22e42da8c0925b230121b1c01b2672300c5d6872b0bc60b541c7858c83bf043c86b83a303bd0c860e681b0860b15cc60442a980360aa2165c01b0142329a0efc30503be061a0d8c1b10f9a320c0d887cd059606c409583eb17b21f045ee860306c658945e842cb83621f340d8812b0f820c8417a8c1d01420b2a190cd4f24aa4b8c302830b1aa61e4c4fe8ec7255e24aa131c6bf0d7a30e20d8c01b025606c45eb8bad181e38343e18c031826091e2da860313e106c600d812b07d60c2c0d88c891c1a1f0c6568cbb0b6a22dc92f8e491c9a31f43a7849305e6006c24982c708360eac1318e0d07ee32dc92a8c9f1e161a8434f8c950a521e0c123808d25161994b3f41b1803606c47068d4c8363006c050860502560fac19081d90f860eac1b285b5116e1ffc92f8127036234cc7638d2e8363106c24982c703610d9600d83651b8d06c600d841503221e1c45b88c30ffe497c40c81b1023e0edc416824318ca3b1c6344321803604ac050860507d607643e1925507ce16d445b87ff024e0c846998d2f2c4a3462190d25506410f9e00d8dc31b8e58946c843218036124c163841b07561f0c20a80a10c0a0fac39585e30b6a22dc45e87ff24be206440f81b1023e0edc1f380f129520c842b88e4d1b9e367c11a8f0a87cf0eac0c343bd803636da1acc01b2c1d04ae1ac8cab02560d6420583bd0c06073460a86e701cb03943d943bd82560d641de87c11b790ef600d81cd18210d661ac87c706df006c65343598f8e006c09583590c06073460780e51d8d0d6600d812b039a1ef460942a983ea30da095c3590f9a006c1ac836f24aa04ac30187c91b9a304465c8c6701420aa21b7c3590f9a006c1ac8e0d0256180c3c487c91b3a37346088cb91b8a178437382d90a42064420c80a10a6a543c36292b9119223343ee87f11036137406e822b053d0d9600d8dc30552316a1acc12b06b20d8e92a8c1d05ea1e9c05786f5126e25dc85a435982560d643e38d5086b3006c301878917ae35946a08c891ac6064420c94f12a2a0d6416c85211aae03c446488cf296614d42f0885910521adc26d850286b3006ca888d62867b36ec2938d7a859702bc37a89572169078600d8db883b3006c6a6412b803604ac3e48db70f8a36f2095c01b1a9a35443df8d528037078400d40e591a21f9448a401b83b2039447280e514b2006c0958a4a83bb0154264412b83ba04ac92a833d158e04ac965808307ee49541ac87930fde09842c782cb06c60d9442a8add116a047c4f585d91a410d964f58afe86c70fdc92a8ab510aa2b7455783e711690b2e1b18b0b13d62ae2095c12b07e21414563412b86b21854297884f0f261fbc13083f72b6a10740c9830b0b1e04ac0fd807515de17ccabf839713f6397c7b0815b0b8e4f2c1ee8f4106ca0dbc4d2412b8fde0fdcada841d03260d8c12287f905de52bc3c082cb014e22bc09584cd15fe260c572435983ba272c1de835924aa4b2c4f689c6877b277428289d886b3272c4e78793105e09841ac95e30b1e22dc277925f2afe392404189eb138e1fe41d08ad28037292c52c80e5003507f61c2890c803707741de801b07d61fbc20f86c70a2a495496585f703fa1f4c04185c30bbe2af43c982610bba241c46488b90f3a1ca42ca855b08c22ac44288ae88bbf0d8c5608b0b10e22ae228ac9e7157a2bd44fe8aea877b07744e58793273226ec92a89cf13fa0d661b189c4839f30f46ac86bb190903960728a4511fe291452c81cf103a242400d88a114c60fac072841f0f261b6c13085dd0bbe0d6459e8b3916620eac72482fd070a23241ad88b9023e1e7478393cb0372062c3948b350b86)) (q (ReplayFast.packedGroup 6 0x537c00481aa825b0e8c3e0813303ee04d41e1939a80ef026407f9255024e180c3e383a301ba108c2f787370a5604b42e2961b011e435c9cd92d707820f7c17c8077081a3ebc0bd83790e9e53ac46488d111721f940f185b513a254820f1c0b505a901de17c8faf098201dc3a48c3a80ef034403b40ff81321f1c3e085ef01ba078c29680ff13f60be40fb938b253a3eba0fbc3a3084604cc15d82c125624a34a51874d0f060dcc034818a81ff078c29681270c0602643e383a301ba108ca568567048a00a4105813f2c3e062c3a787752956265402382c7058a1b8c3d688c911a222e43f280ff07c21034a9040ff925603fc1f585b52962356207fcbdb01fe34da0f1c1270c0602643e383a301ba108ca5687c10bde159c0c981e313f6094486b939b02060f041ef83c70a5253b40fd82f9041a027c97a825b1f5e05ec1bc874f03ee103412b94ea83ef091c5e98e4d03ee2322123c6dd1ad2310c12389da84b71f1c211861b0baa540429f83790e3a047c3c1869f04b60a6c16f81cd17f50b7e17681cd1e162f9a16ac5c918d50a6e0e68bfc84b735445e98941100207de45c892b0b6a07dc61e420d88464bfc15d82c10d6608343774251813217bc06e83a303c627ec3e381270c06108ca5687c10ace064cb1f815b26c60be4adf82bb14921b8c9588367251a07a429f87910baa186c128840d0f66095e46488d111721f9405a81cd13650946128846d098a1a7c12b83eb17a61c6c12d85e31ab1096e38d86950bca1c9212bcbdb1ad2310c172869484a3091c20585b5116e497ca878bd9133a2f42123cd6918861b046a241e380521f4404680110a5106ae30d844d117654044cb853e82d307342e48b9e826b07ac0348103031904ce211820b285e53b2096c7370a52170c0818134824f0264a5687c117fe07346a940e5983207346b640a391262f3c5cf82e1024d026600d8ce70036039406e8099083a383409681fb01460eac3e186ab058e04cc0b485f725964f3404180f103060e1418d88ad0d7e370a0c1c01b1a4e34842da86bf13d105a600d82c70f261b74ad781f52af228bc1c28d188267006c1f58c3718b631a439585e3063d028e00d809901ba04b40fd80e5083a0eac3e187c90d5634c46e882fd070a104c051960708063042096c0dd11fe0262072c0dd013238342b3877109260e7c0fd82c701ca1f0c482812d03ea04cc2fb92cb011e4f341ba81030eea128c29491610a6210c2099c01b03ea55e43c991010dba2fb46c8801b03ea1cac2da9187116e22fc3b787ff102e0034aba81ab0ae2367c05b8940825b006c3b88c5681cb006c04c8e0d01ba1dc424981fb073e1f0c3e489051ba237146088419014617dc965808f279a040c29485911b05028e00d8c6703ea180c6e68d9d0dba56bc2908597145e01d4408881324be225c3d882df1fe215b4a409170813304b40ec80990036037407284031efa04cc0e68c0f13ea2f245cc8383104e1afc2b98127106a300c39487e3021e3bfc5f285270d42028a099d25501cb006c06e81330d0605a46c4801b2bda03920b4c01b0f2656bc1f58c65186e313c1768383080e282a099c01b07d63df40e68c0f17922fb41768320825b037448281ce824f0fac219858d0b66095a072c2e10d8602241dc81f68133006c6db81d901ca0374093812d0132006c0e689f50a3e2f22096c01b024e076407280dd0d0604b46078bc905da147a096c1cd03b1049e00d80dd04b65842072c3bd0f7a078206ec0e501ba547463780dd0f9a049c06e951d01ca04b4301813301ee210c60e8519030605a44698ce90c063b1c71b88c90d7e166a0b4c4170f2605a4a598c332a32337a0c1c417184a334435f94b282670374a8e80e5026607345dc4133aa3a332a096c0dd0f8254740728cec824f0374a8e80e50f8e33aa06ec01b01ca037417183a90586428c9418cb9193e16e42eb8127175a21d451e8183293631f46448c2119761d547ae83e50d86180cb1087b0824f006c78a8cad2506175c8518c9f2a16020c1618cb9039a32243e18cbb196e1af4290825118fa39244648853117213b42a1879881bb039409981e301ba28f409540dd80361f0c12387c92146542c041812d01ba049c4fe86e717da280468c41278036303c69080a10f51037600d9571182634cc6e78d9f0142049c400880311721fc440d87e301b904b600d8c111a6237446e680a10259091e00d8cc5177a33fc05094f90dce33ea0f1c133039e091c1d490a32a16060c94185b90bae526c14d81d903c61ca4a688eba83c70f9416a81e306c60c7eaaa879c8537006c1618db6848f039409540dd85b2148435e8f0701ba1c541d8822b053504ce07282470f921f0c476813304a309445094133803638345de8cff19e233f467d85e313fa1914099424781ca073c43a85b9250604aa0e7c01b2c2104ceb008c308257006c67340e5861604ac12394ad06ee04cc07287c101ee30741db810f190a32c428f8c7881cb04cc123812b06ee52b4072872b0f8216d445b88bd24be207c1db80f1063e31d47248c8e8267091c0958377295a159c09983af039e102460e83b7021e36ac28f8d1a8817597435f86bd189510260e783af0ace04ac072824702660ddca568c1d0b6a583445b8d2124be4b6469241cf875e159c09580e5048e04cc1bb88430a3210241db810f1aba) (q (ReplayFast.packedGroup 6 0x120424340a381fe04dca8a92bd0b1209a408189310186028a06ec07710b602d407f8683048a0ffc3de860f08561c5c2e7896d0b0e040448d80dd07a503fe1ff876902860dd44ae808d035103961de801b194e339c6d2960d1a3d02d603b885b016a250c3b192550f9e00a62f793c10052003c00889210a5902d603b885b120202bc03b885b12020ffc1e9891b0b1209a44ae9251016a0404026807710b60f4c48d818b07fe069c92a84670a5a1e044c08be081bb09141ff807710b6064c215871726aa4d8c97a86eb03860adc3a1898510fa1b5c2fb8470818705040298588816b040c38540a38bf2111c008848100b202d431080a3089102d62fc8245088e1e2c1ff819325624bb439888fb05625712051c7350f463c6400e407781ba01dc0868099083a428c94184e32cfe16e4ad880dd00ee02642718a04813301dc06e80992a16428c94185b911d2026403b83a901ba2114086856714ba061a04cc01b013201dc1d480dd108a5474086819328721a0ca8592830b7216f42df80a3016a0f940e682e717920e2441b8c12816b006c03b951d1a99028e122842b0c82505c291932d04f606b204cc01b013201dca8e8db681330b0c03bc0990f9a01dc051809901ba07342cf8bb88147332c03bc0990f9a01dc04c87c10bde03743e380b508064954061810f2a520394394877d030e047c05180ff02fa078a07fc0990f8201dc3e380dd016a100c92a80c3034e0f7ca9485ef021e0394394877d030e063402481eb0a720f1c0c9855d282617ec051827d26c6159c280820f0216047c3bd876f1aa2341c17e87551c920c7c1ad88cb0b5e0c4c5f087e10aea126c87f40a39aa603fc6928383039a028a072d4490ac2170c280861e8187026405a925501ba100c3e380770f82030c072820d03c5039604c87c100ee1f1c06e80b5080649540618d511a0e392447888c88187354c44980ff1a4a030c1768a3881870e0c0e68304816b01dc04c85ef01ba04b44fd82f9016a069ca9483bf02b64e2cac540b58132049c096813503f60e043e380770f82030c07280b5041a04fa072c0990f8201dc3e381f681870be407280c2826b167c06e40e581ca224c17381aa81871b740618d6c825b049c1c080990f8e01dc3e085ef01ba21741ff92e324a203c409a812c827f224c69082ed0ae607345e24135827e02d40f181cd0a3e22b41768c04816b224c05a86ed106104b604c85ef07fe494407892e301ba217409383810f8e01dc3e08d53112603fc09688ad039a3022096cd211a560bb42b9412781321f1c03b8567024e04d441e81fd02d204b41f0820b041a34845f081cd0a4e2e3412a81df1789082e105820d839a27d428f412d825a04cc45b925f1c92340c2c88d0883fb043ca94815b041905a604c8135107a049c3e387c103fa07ec17c8168841b435c0c3963f02b907f669c8d6d1aba35ac6228d470a4e0fac0efc4550112188a09ac0990bde037409389fb0f8e01dc3e0813503ee0be4106840d03fa018c2cf81df0dc6091c15f83e70579091e9f3828f0c6a18a434c896283fb03740c6818b020607f4206856703be05743718a5e841b02643e080770f8e049c06e85ef13f604d40fb859f039a2ffa0fec1ed107d07de6a9813f9aa20a4c9578132826b069ca9483bf02b64e2c52d412781321f1c03b87c10bde037442e83ff00524b8c92880f1024e04d4025804703fa224c09f81df0dc60afc16381f6841707345e641df8c061ecc46488d111721f9405a85b503be073460241df8c0628443d940b5816a073460a413f912604fc16381de827f0afc371813e83fb02643e8808325c6037442e87c700ee1f046a981fd07d604cc45b925f1c922954690897f0a42188a099c133125504d604c92e3024e119c2f783ff24a203c401480dd10ba1f1c03b87c10316015c09a83e104160b1c106851f1a42091c1288f0b0d3e176a128c1cd1781091e68b85911a51083644981de8417224c08f8a5f0dc604fc30187b31196234441187e52bb202d4690413f867a04fa09ac0990052062c02a92e3024e119c3e880dd10ba1f1c03b87c11aa604d4163827503fa0fac8b0869f0ef6082c2f28f0b1a423564395831e8417268c69e41fd9a1e07f45ed4135813200a402780dd048a01dcac68a5f080a1b8c09a413f81fe04fc6908a351b9104fe1f082ed1156073412a413581324b8c3e387c11aa6180c3d988c9117224ac09681338b6a578c6ac412d9a6e16446ad412781324b8c01480770f82159c031818b00ae04cc09a86a714a2159c04c87c100ee4b8c01480630316015c09981350d3e03743e383ff00aa1d8409382c7009e17bc3e88011048a21740c9861b025a1014a4b813f03be07de28f81e3839a2f0a0efcdbd03570734358413f81ba0ffc014818b024e0b1c02a92e31aa20fac09f89a31ab104fe7858d3a826b295c26541338ef626a2096c2c528564ac41b3928d061257dc9ce8a64824f091414395f914bd03fe0e68c18818735ac6228d470d7a276a03bc0dd01321f1c093860300ee54a41d1810f030e047c0d383df03be17bc97189fb084652b40fd82f92b7e1b8c061840d0f6623443f281cd081e5482061c2f90dba091c5e9950f119e20144a080c3065a34ec3618c3a80ef02643e383a3295a17bc06e8567032603fc92a807705f204b49aa929d031a062c09f801325ea) (ReplayFast.packedGroup 6 0x252c3aa838d00be04ac81395dd0db21dbc17d8a74809f016c42d807727f64f8402780a5054e00540ac40a790b601dcada80a6817306a405c85b92aad029e50d83a714360e0402d885b00ee0ddc3e1878103f60dcc05382df081a0d6402f81f505d63f92053c0a709ba105c674812506ba08142a440a7929634841f382a905ca4aea02dc377035a0ddc053925506ca0ddc02d93e103c20b9402d93cb083e06e407493e106ee006c2fd809f072a0dba074c05b2796107c0dc85b9259201e41fb81ed002a0a9ca5740a780b64f2c20f81b90b724b2403c83f71ec2029c0f682450029029e1bb841f03720fdc9e585b91ec24b24af980a680b7216c03b814b00ca052c02d8ee70b724b240a2893111fa277c0a2814b11fa0ddc02d8ee70b724b2449880e90f921632074c14b00b6051447e837710b601dc16b81750a5e3f14062904480b705140a588fd00b659fc498938a80b70e841fb801300b605cc1bb8145029623f404f8601032606a42df88d90f86216c03b806501d20b5cb0b83930b2a103c20a82e311ae10320b9c1a90b7e052c0a289e480b703a4009814b10b601dc0a288fd05ae167402d81732c2d16761bb885b028a052c47e860101d21b742c680770b5e019482240e98296051447e83770a5d03562cd82c88173068c0d4931d11cd005620f83f7032602e477381b901d200541ee85bf279902e620f83f70b72171c40493cc814f024c046841f1372216c03b82d707ee064c49895570b72171c30993cd0a5e16bc2d985c9087e035412280a70172167445a40d5883e26e437a801b113247b406a90468b931fe437a801b242516ce20f89b9070205cc3fc86f50036226482345afa72a06b22d5c70913261c14386924688630d9c22484310dd2111a2d4d14304463fba2d2c4c108d505c60b88574805b151c01693090a29168e25292c710ad006e00d95e08b43006c367459b803628622cbc01b142d0b5e00d82d68933006c24c45958036589a2c7c01b2049163600d95ae8b0f006cab8457580363b3a2b9c01b154d157600d8ab68a97006c6e6453580363672299c01b1709148e00d8d888a3f006c2d1451580361692282c01b0b51140e00d85a089df006c2d544ed80362d5226ec01b1989136e00d8d188993006c68a44a9803634c224fc01b1a65122600d8d908903006c601447180362bf222ac01b1b8d112600d8b18888f006c5f6443380362f22218c01b181d105e00d8c30882b006c66e441380362b22207c01b19f9103600d8cfe8817006c56b440980362c22202c01b1609100e00d8a9087d7006c58343e7803630da1f0c01b18cd0f7e00d8b9887a7006c62743c3803631921e0c01b18b50ee600d8b2a876f006c5b143b580362da21d8c01b16f90ebe00d8d9a8713006c5c143798036370a1bac01b1a5d0dce00d8af286cf006c60843638036304a1acc01b1b9d0cf600d8d9e865b006c6e84321803632ea16fc01b18d10b5616a82df043e448c2b79206862708d41149146861346fc8c1821b24310c16036856f046a3a9a170ceb50ade3dc216fd19f0ade444a16ad47922b90af60238f72856f0294141429ba7ba19e489f42938bde4a0c09a427d8c121cda12dc62f0581095e306910b1da6109a12ac78f0f220072128c3bf093d091e00d8c8903ae2cea118c01b16aa075c686420d809a1222105c01b2b7107f600d8b8703ae359a0fbc01b182607045c341e3803658220efc5ef1dc50746830819b21b5070e00d8c5f18424b6463441ad803636d20d5c77922b1069e00d8b7282fb014ca054169943a12e4a1b41358146030c09a8c3a826f01dc42d9531027a54bc25e95f3077e0ed49cd413581ca01dc42d81ab018605a46658d510266182439b85f7278214646a48d351a9e178c39582e50d7e1a84a604133821e4ef40d395292b4e04dc1e0808f026a05fca8b80190ee601342c440e580ee216c0be81ab0c1217bc9e080e5014605f40618ccb1aa204cc45f88171a7630ec04486c313ad06ae00d80c31a9905f606181698f8e0762080c07710b654c41f3952e818701dc42d80c30bde028c0809531027a54bc25e95f3077e4e6c1da8f608203028c03b885b018618242f787c727821f0407281cd177227d45fe8bff081a28345fa40e5814601dc42d8193277a069ca948ebf078e4cc419d40c3814601dc42d8359097a04040e8953501ca028c03b885b018654c41ac40c3aa2a040c95e807710b61a040f596050eee030a09fc89713f104de0c29333011e246a09ac10f2a521b4c48b8187028207aa096ca1f220d049e80491c9019a41a2080c01b1eed03fe00d82dd187d037600d8d76817f02fc06380d91f81028e01487cd00ee216c01488ff0f6a0eac48b83ff0326037421c898d0146002407f92c90b7616e408081411316231a080c23112220f7414685830e3e3adc3c140ff922e064c04682790e4603fa051c07710b600a447f83ab122e398c051892081bb00a403b885b0756245c92a8e6307fe1aac1e581010a66037404689311236581407f88c70eea013432c81b082030eac48b892102020234a5f94868217006c65c8c111b9a37444438d9c82030ffc48b86ab12260f2c48c40dda986521a051c0af07a500a603b885b24aa00a403b885b01461d8c4a187ce816b42ac06291c8814701dc42d80b501ba028c3e740ff9236006448985890316))))) (q (q (q (ReplayFast.packedGroup 6 0xe4426e408183b64cd404082d685fb15142d142fba0d6066c87141c38386598459342e5a5b21f0c0f042a7854e3f0c854821d21350a9e1538fbd043e3eea153c23706210a0e14191b3043a45ba141c237045644fa132c0752c8a57f47ff425984b212b425584972071096651184af093a48ba0a8c1511b1507ce0bb8165224900ee2dd803a83db26dc5688ac283cf191c90641dd8ada15bc89a419fa352087c1844191877e52920c1c62925b905466c686e7193104b649b8957191d047e2de932e820f25749e041038506576c00c40b7a282037204ec6bd0bca2822040d5570631016ea728a2127cd01463e4836f05de0d940f6843f00a20bbc02d8107010202741de812b058e02dc04281a6816f1afc1f789e11026205c44b88bf2b524d0c3cf83ed04ca0edc394909709da11842b080f10635027604e83eb05ae104c20586bf2596020c081409d802a0b1c706807704c202dc04e840f06ce12a40fa838520b6245c081858d11fa05040964103870a07d4163831b145e03c436e850b2799027670680b70d7e04ac0fa81830636249404e40b781060224965967f0a6a105424484db01e218f2040c10700b607b421f805105de0b1c08f80811c1a01dc08182610b1a1b740a880b701920344044841503ea42747f8807502d24a720a8c151081e14d40fa8521286e2874a40807482a302740fa812a813b55e40cf4081802a10f420e83eb05ae104c2b986bf2596064404189e10f86204440b84090ffe497c45f80810832181c3d8950f0b6a1d3c3718471013a2b74251411f820e016c0f6811f07d6100c20986bf1eaa02144f4411f887e047c16f408188320b1c1208081061a1bc208fd533111e4d3a083c05b03da10fc02882ef083a0b1c202858f19d2152cabc83af020e0dd4081882b03ba54cc09d86b7054e0acc28d8a4d21021dbc3ba80a90ce214c2081c0770bee09849e6810302a223f2083c54b070a041c70685f706f24f3407888ac820f0bf42a5838910560c8c25e837910b61f0c1ac835b023e041a02dc1ed087e014417781e7080a152c1f7805b0b1a428c1c4882b010a12f41f4885b06ea07cc3e1835883e7179c724831f11921ca43fe89530689016e2a581ed080a10fc02882ef0166016c1ba87c303e60d641c4882b1eaa12f445b955310b5079e0f6843f00a209640f342c58866070427641e786e6079c35f83bc83cf1f0c059805b077a0b240f382de84cb0fbc3cf83ed0bc60ec20f3c4bd10b607840f381a684b307b421f805105de064c02d837303e7428c941882500ee163436e85bb0b721dec3b78261061e28920f6c1d3034600540d341a3838e06c20b9c7751dad04fe1ef81c107710276162952706f5016e20e83f305fe09641a04051887e0bbc0fd87c915f60fcc00081f305de0b1c02d805101062b8ca4286290cda04fc9b8882b013a560c04a817313a60ee429993e70d7e0fbc4fb82652cb2205c7ce88bf24920ec209fd46503e63c5409f83c307820f7c0e3855d214616341e985210a5e490a09fc083083a068c2a58367038e0fac0868a132146278c2c6938b02b614d413293e70a42204c09f41a39e2a0fbcabc819f21464df435f8265102e22fc3cf85e308e2071c240419f87de163424482650bc653fa028c05b0f922bec1f982ef083a0b1c028819f0326542cb3f92cb05ae25440e3824107be0d9c43c8446833f51940f982c726e220ac0b983b90a661afc1f7957901360cd41da81ff0f2e51cc4ff866d0ac60ec42f1879f117e205c22283010a6101461f982ef28ca00040f9841d058e027c153805112a20f740d1832b26e220ac0b983b90a66112435f83ef2af20ed4add83b10bc61e7c45b87ff100e1f0c08f894103ed05ce0b981c107be1afc1b3405b8f922bec1f982ef28ca107400a805b033e0004ac1948527520254314862b27f6092c4e986ef26b9067e000899b24da0654153952503d9016e2c6809d0b5e14bc02d907d242207fc91680b70c5248f4864819f045246e2171c44703820ed216fc1a7055307040d8417383820f7c0b9836683bb0f0c2a5838902e70214b058f54825b58140964159811a246c403414b8c5256420a2d2ed0e1d049659286bf16d9048e4ce8b910d7e2fc2084c9d517dd02e659689c316d5029e09181251795014602887cd1d2101461d592bf008e014420e80b905de029a05cc3c50881029e711922d121d013e1ea8001067d00563e1837701720fdc20f80150c2206e44a681a90b7e068c0278e6307660b5c1cb955709ca238ca9a849f065a11541c3840d014e019402f83d70e66540c19040b9802a0ecc20f86112aae238c731837701720a442c686dd27e2019402d40e9867a0b7ca8c832c817300541bb80b909c9013e00a84e506ee013c05cc0b906d5016e29785af00b6032483e40b9814a0dba053c193021201f4193405b9f6e0344822404f802a139404f88e307660ddc29183bd11ae06b200ac37710b601dc1b9801510b6016c1bb80a70591005642d807700b6013c7a08015083e0ddc7a4861303c1013e42d807706ee02e402783728173016c1bb82c8814f252c2c9838f1e2a04aa027c85b024a4f2c20f8015037216e4964938f00a228c41bb859b00be3f5a00ac05b083e0fdc02787f9048a02e40468015116a24c40f681dc809f016c42d807706ee0fdc05395b5087e013c1b982c903c2) (ReplayFast.packedGroup 6 0x164404c42d9893a0262163c49b01310b0e24b8098856b125404c42a389220262105c4af01310776255809881ef217407b412383ba048a0fec1fd041506c600a81b0853f45f419340a180220282081c42502050a6e34f829a84d710bc09a414d8d1a0532117c57b0e41013e1e3804e83eb19842d240f58bde226a040c7c10101030e250809881031f0c061829f01021f0c221897b075a020414f8443063a25ec0fa860f0ec614dc2c1897d10ee4a4429e842d032a06b417693cf0f7a0a8c19f95a5045e1dec38f93950a5e03d443991c904d62682151c5370b061a4c4be82a3052a155ca9d42a3a52206b43c19595054612ec98293952b12269a14fc31d053e10b4a9793e105860ad4162c1db05ad0b0e3e1832c856b104404b429f8f86030e54f831d01021f0c061832c83eb0c040fa410da4aa0b5a040c7c10f8602041968ee30bee07640e681db05ae0c3c0d840818f821f0c307832d021a2a7c216808103b10a763a289c884b34f3c29b899e84ab2d740e08bd8839f1d7449e413f8ade15b488f4131a23615c48f34123a25a15c491c410b83b604b2084c123021103a609881cf074a03a40e186aa81d304c40e783a5027e043477185d707f601f41e48421083a0d0c39481ad0b1a06c4085879906de22dc074925f2a21073e09881cf027f01f403b82612a164e2ca984131863601f41d2813f04aa0b8c098951906890956ab781c3a896014209fc07d027e0f84731956f00a20a443e18c590b1a070a0a4c3070ed64cfc13484d30291049e2d58993024e0c7a127d375278109262bc857f06bd091e80790110e024052093c9930e021c1c8fc40bf8d36016430492dc816b02fc05a40cb824e032c7d8423185ce08c2120c6f5025a4054118c2eb05a2322a108c17502ca3f82105d217241e1c148e542059302133c04c41fd840a07f48e442058e1a1c0c90941fd8e02473a0fcc00106aa433c27a9310829b12dc99540f388524bc419589f30692053206cc15f01e5025693681b907760254009888a812b3d0404a40cb81b2032c83c41f784da06720fac40b0706104a0f1c6d9282906ce26682590131063e02b940a81130df404c407d80fa022207fc1db06e502263e4938880fb0ff43c580ff01120e6c2128f252a6604ec03e955b056a02b2044c0ff0112063c028956e831f0b0c18d4089811206b442d82c305220b643e482310f7a07f4373875505ee1b9416181ad075208c416c829104224b0c0ec40ff85860b7a044c2c305be0b0c1d4818f24760ff4731952f027a54c4a9a8611048e0f241e581ad05b24cec3a09137141e0d04b02801906e201e40d981e305b607e404480fe83c700743b2929c83671b2412786cb0a5e2bec044922d20d9063e14884bd16b60e94098415380fe23da098c05126be078a05bd4171465026604c80b68257579408a40dd85ee217417c409997c2037404c9285107200ec296813702550266942842f0faa0264095c1d716c103c680385711fad00a6a8e802881ab11a4b4084668143005c1fd83192c7e238204fc06500de013426240218dee19ac010855309a211a200dc15901420fd406a8e6310b603c4095839f28f61dc49f188752a660b1c028809f035a006c0988205053e206c46692d903c104c6a9995f30a5201e4007813b031617142dc85c306f6054c9bb876f0261054e151948904e614bc1a941318b7206cc0c3811b0ab611849898e730b5e2682095c0d507ea16b416480d50e661f0c09583f5070a04c410383ab003607d2098c051298903c6078812b814204aa078c0d501e20e7c09d9533253a062a078c0d51cc6216c1fa83ab0f8653143fc81ad0a620b1c02887330dea006c1059213237608a42cb86e702624b6446284c8814302840ac83a505be04e4b0193ca81430354731885b2ade014405082e5035903560ac82de8143056427183a507ea232446688b910361f8c3e187c9035a054c98c80d50792107c21c81e3058a07dc16882070dce092414f876f12aa0314050919901e21c4422483670f2a063a06ac15909c6054c98c81ad0f921f0c46687e31036232445c83a507ea4aac16380510b0e035416281f7040e1b9c14f829d013e031405082410e2610c400585ff0da2065c37c40d5919a1f8c27192ab00a206b43e487c300360ef406a809f018a4f2c4b38a2b0a450356466881b02a6138c95587c3058e014400d80d5053d092616281f7040e1b9c14f80c501421c4c22483670d3e147439f4153835a05643e188cd1036138c1d283f5083651ec39d82c700a207dc373824902a60814165829e84930bfca1f87670ebe02a412a8e7d049105660518077021a542c0ac885a85d3530c12841f58dea469a0ddc12b03ea0d92033c5ef24a2019c02381ba813b2d945ab8b7516ee2d441f2840705d202721acd38305ad03fe07f8b5b046212f4a98824705e2544c4e042cb859606c21a2c53303820d9a07fc2e701fd0226043808907a50b3e14882cf26324b0a19fc5370c1e1d8c43d87830b0625a42b0433d925e24c215ac3d105690cd68e3856f22310cb699a862516b50cae97892f2864f51dc8a8424d8576093415f432384aa18da190c9351246088c496431fa3e21bf48f9431b83b20c460eb81a6861f01dc46d87d4861b542c09a40f58dba16349084089811202141da40f381ea03cc5a041639fba058c7e843018716)) (q (ReplayFast.packedGroup 6 0x3f940129149006a08fc8a8403990ce0cfa01ac025229200cc7f28039220a00d40b3877522b24fbc24c8351229a011c19f84b710be01d4a148227025e44e406f80cd0182016482c89cd2121011e0198fe5007244140b3877522b212648a6802522924f4447c402580663f94012820b0f024542012c039220a00cc7f28047229a059c0bc8033008e453401c9105004a0df49f7402580663f9401290d3008e453401c910502ce0cfc42f942903560582012c047229a00cc7f28039220a059c0be91510416035c258914b004a193c115913900b21a6c10793ef067e2184967831f09b2312416b420f82fa45440198fe5007244140b38047229a082c06b84b122960dd41bc40d781ae01d20d5c34b1099035e01980d71fc905f6023914d00663f9401c910502ce248c765817d05ca02641b58075229619844b884f522ae523c23591390a8215542be915927de1c6434283570a2a16c43ac417d808e45340198fe5007244140b381798966452c1ba889e808f00cc7f28039220a00d40b382d90ade126419f915910be4d24183867906f500e60198fe5008e05e401c9148808f00cc7f2829f229a05f48a88499070d00e60198fe5053e453401c820f229602640be91510a0e44e434381ab060e212c02380ce83570a7c8a6817d22a215b40d5429f80663f94107914b013205f48a884b701ae01d2107c17d22a200cc7f2820f05b251fc8a6420f82fa45440198fe5096645341079139044e45240d580331fca05d424c420f82fa4544259914d00663f94023856b06e105f60198fe50d3e531c11f856b008e45248ac917909324532023d2bb006705f482c8013006601d476d804710b6075603c9363120602b20bec03301a201d2067d2f7067d007e18c92c5064d004e009914906aa00cc2b3910f041d004e0198567041e01d40ea80cf229a12ec25a817d22a2452c8aa829f02e219d400f90d320b2004c882835327dd033e1c0856f220a15b48ac856b019d00ce0ea84c3097212fc8a8914d229600cc8a4817121a60c742b7828922090c760ea84c322a200cc8a484bf229612e48a68679045244e40b890d323620a240af9105067e010c1bb40338066434c0ea84b9229a0cb41a781d5097245341aa8033063a434a1a7c5670ade0e12019c1d506aa00cc295816d05ad0cb60ea8355006614ac16b832d03aa12e48a6836d06aa0c7626191510cf212fc8a591b122720114183884b25ee0c742a08543069d0e166f8910480670d54019852e865b05b4869403389b2075426191510972453433c832d10764d24019836d060e010c022910506d244e21b6c56d0ade0db48ac403383aa12e48a680330ace15bc9b991048067075426191510972453433c830700660192196c1d50986454425f914b0c9e0cb442b85410a86434c1a7d157066e1cb20eac385229a0b1c8a881d50f0245220eac385229a0b1c8a882a3229619843ba9159058601d498391390d0e01141a7838b04124a743d081d521210e2e1c2914d058e4544151914b0eea45642b681f50a82203497b81770a290e263049310870f1dd48ac4385870e013495493031182121c8a8862905fe0e148a5874b0b150e1e243838700ea24e48aa868d22a20bfc8a5848f22a61bec0d64385870e01d4024966f21a60e1403788912606159c0af914b05fa45421c3c0c303ba452c7029150870b01241c2929722990e1616182a300ea22448a5437da7a6531a1bdc77922a10de63b9915686ef50d418343758a863a8c962831886db0db48824371893245621b5c20b013245449ef914a83cf15942b781e6813f027c10243638812071c1b140b7884602da1aec5890972041a1aac3ab010d065e0cc819708e903de1fc8ef6810f03dc043835d06aa2c4a1aec08701ee07040e8435b8c12224425a803b0b090d560e68b5682ff07040bf433d96b2073458a430d88ce17a4af5428b87f20a2a103c1cd03822d5a0e8cbd303ae2c4a0bfc1d717a905468ec82a323bd03e616391d481ef0c340bf807701ee1f5413e87eb29dd03de186818121ae00a40bf807702b61f5403494ef0972218a043c30d02fe183497581b9077e021ca8e85ef01ee04dc7b0408781f2021c0eb83a9168903e60bf830d0c1a06e421482f702fe0c3430681b925d64a7439b936901f20ea417440f982fe0c3497581810c1a4a7439b9369295a06e42148f39183a06e421493e1267604b48759073232e066c5a582071665021e0bf830d0c1a06e421482f701f20c340bf92eb0c1a06e421487c7061652b479c93e1253a1cdc99d936905d207ec17380870f020742043c6dd067a47e40438150867b075c04389ee83a34184452905881f30c34a56817f0c1a06e42148f3925d64f840c0833d1a222d7c647895b040e0bdc86d81d101f24da46ae93bb25390cf6186830b02fe4bac94e830d02fe18340dc842925d6060439b936905ee24dc99d82e903f630748aa833d0d690ba61e583bf05d10cf60dc8429126e4cec875819b20e50c361d581d903020c44217830d04d601dc94190a30faa16ec2dc80e924760cf21a2c48d0d450d0e246851e867f1234282432d891a115a195c48d08b90c9e2468458863f123422d431d891a140a18cc48d09dd0c1e2468476860312342394099894e026217fc4a501310186030809880bb017404c42ed8a4e0262172c4ad01310b8e2cc809885b7) (q (ReplayFast.packedGroup 6 0xf6c1e7878b0b9a04ac08e81150d5e005c1468427038e26fc0848e3883c305d46ef41df8b8e173474381771d021ddc2c18e990ada216a0ecc78b01721b74703410d8026028c08641d18f82004a044c4cb0111070e3e8801283770b5411a821b222d06c692a8013033e028c42e81ada7460b5a0d3c92d0876380a0d1c7af0025067e3e6801282a31db43c14147828e05448ea416b8f0204fe0b58025027e23d20b5c219047208b20b0c78102d6051c0b0823904460ad48cf4161854608820a3c1510132403209fc21b04663fda047c53712e625d203ec20b23bd004e09f837300fa023c0a38013034d051e00d84928027023c00982a8811f01f43e4807d0f8607840a381a700fa067c1de8161011e0b7a0cfc1d100f905860d683ed116e554c164414782c201f40d6801b002a1f0c1d586ab083a02bc16586f50b4242d2047ce6304c101f60ec813f085e01f43e7808f0f4e0b340d5831080fb04fc1b9807d04d60c4209fc1a303b6074c18781a682771bd436e81090c963e6a09ac1771be5006e3e6801a80a305ecae1401b80a206b43e480150386006c92a82d70f8604d40e3836313fa0d9a09bc1c70c9504d60e384468263199c76e40a181420c4c1844119841607748074101a0220b948f440ff85ca0b0c061902881d3481c0fa920081bb03747c0820b1bf9037617281dd1c01028ea8e80a2810b02947c54013802625ec06e82a10356069c0eb81d90f92006c1de81ad06de02141b240dd81ba069c07481d3048503a618d80dd87220dca009c02901ba004c99a40dd802654d40d5831a802700540d381d30486006c009925d07d20bca009c015034e074ca9a82432a660e7c00d81610276216c06e829100a2062c0fd801281bb57cc08d8186802706ec00940a1833e4592047c0810f9d020e041951d05ae00a49d140838106023c0d5890b01d1023e041802905ae071c0d88a9e810700a48519255153e070c1fd85f70352020c01490a3153e495478a807d035a06c40e383eb0aba11c435f83ef0bc61e7c45f881704ce13c455f4029805203fa035c0a906fd017e09f8130805300a409b80290bee4dac014925500d6028478a81f10bee017c928939b011e109c120813503264cc4295850107920374975805301121e043bd865e81bb18342ea809700ae14fc0448781053d01ae0149255002a17dc02f92512736023c21b8c1d05e2090430c81350c1a064c0fd83ad004a210c998852b0a020b4c2ea81eb023214dc42d806b25d6015c1c382e303d901ae02982570111017e01492550c1a17dc1df95570372017c04a936a80bf037c1df83fb0c1a06e4aab806a8053005402f80ff005217bc080405f81fe077c06e8135028e0fec9cd82d7002a017c152835883bf037409a814703be228c1fd939b0bde005402f82a5036a3d8441f881507250c5697c834481bb005406e42a5983a4e2c41f42418bde0f3c1e3842724a1051e02f8015025e017c07f81b5026a07ec16b80150482051c1d6836905f2531a120c0ff026a1e040a341b58bde18341f8414780be06d41ac40958bde18340f584f70c2e038c0a382a5012901ae07f90d701c6090407f90d727360efc1cb83c70c1a17bc3cd813500be07ec0ca81b5004a095c035811884af1dec18a41b5802a0be2035c0ff27360efc30685ef0f36435c09a805f002a095c0358537014a0bc40da84cb28a6531a0dac1b501f10e5e08c854f04ad0c5623c878106b20b5c2958315072b13d42aa8fb2862b0e2c1c38315158d0d660bb83948483210c07f41359dc2443c97540ff861e017c00a813501fd017e02f8015048249541ac439183b60c3e00a81d88483005418780a280bf1f4404683ff0bde4944213842d002a00a4306839124aa0b5c42e81db00be0bdc120439582ea40221c9c015075a0ccc4774391a21e0a240db438f96ca075c69d42638bd622a20e6c1cd04c50e36018845e87170e2c81982a3207d0e2e16c809924490e1e8e282a3238d0e161c2902b05b248721c2c099054640da1c0c0c920d50cf62bb94aa82ff05fc19e437d81323f121bdc61d0ea104962348555001f18a4092800f25e509663ba825886f3594402b888c86ef1e040c54371a21a3f7410e911686db488c16c903086a70d4c163820b20750dae304944512e6145a1a9d04b05b248d21a8c78104090d3e1a7902f05fe412a1a7c099041648aa1a5c34b20760a8c817434b81320b64910432d8eea160a193c1fb245a078c0ff41258c56119426b40b981722c9c360812484c735441318c410d7e21a46c5432182860c7e3b4895c863b291c27484ea84871f341b94085810a090a181c3210b4e1142173c4f50aa90b3657c87c106e5090e12182cd1129071692a8a8482a30b64151900a81f3054417f80f88057193c015832a818f0b7406381c50ae215b489542dd85ba15c42b6908a85bb43142b7908c853f0c0c39c865e84ab07747da423f847e42f417f90c2847f0a8c16390be841f0d54a1141d180360d920d5c07710b5035e12a81cd01ad011e03d8046826b04d485180e882fb081c0e8417992a2046a0a9c5e90a6e52ec0a985d482cf0bac16882dd1845037e06f816185d606b206fc7cd01bd04be17382dd1875037e17382eb1a9d035e0eb8b1a819b0b9c1758d58808f13dc26b4035806a403c16c91dc806b0b0c172900c80671edc6f040258066) (ReplayFast.packedGroup 6 0x45bc8ae8229227e03a60b4884880a3056c0e685370a760a84028806880eb056c03a81cd0a76224203ac0750cde0854127407583ea10d41aa80e922de457403a806900964b3203ac15b086a07d4074916f0ace057c03184bf04ce0ad4083803b049e01d4b25817b028645c44b986490e0e45cc86a829b041103a60ad843508a60d542b3815f04d203a432882cb00c612fc13382b5020e00ec902964b02f6050c90489730e0e482c877919f0cf60822165c453086a0d54074806900960a0610f919e84d307d421a8235050201a40258268850308d40fa815b086a018c25f82b50076050c4b98269843646ca009d4650ff6024400942098a8e0c541a141cb8396202c104403382b6172c13486b300661612138c271129d09fe3ba858882ff15140bf4271a58a0cfa131d1c70b6e40320ccc0a303324a820fecd3b0a42353a0c0c5370541041e0f881cd04c61fdc148819f059a08140bd81070ede07f40be817b0302056c48181b7101e57cc08d41fd83e2073413187f7059a081401d815b02f61614026831f039e060406c80a313321b740cf85c10b7e2bec334827f050209c4a72967b1dba0f74165842901a303446908d4f059e32a2068c1fd01be41b406882d285bf0a440be42d3935e47a2166c1f101b2028c36e82630eea041c0bd82cd04ee0a047d742cd8eea041c0a1826302f600ec0f893bf0ef61e040cf81cd0fee0a440e6803b0576268c0bf426384c60d54a5e82cb85220b260cf817c84c7098c0e687f703e1098e1a8818c8027098c0094095812a004a15dc36b002506d60da8012856b0d6c00942a986ba004a152c30d00250a86a018012853f0e24009415382a6004a05fc0bf002509f613e801281eb03d4009429da5a2004a14ad3f500250a4e2af801281ab0354009429190c6004a033c0670025041e0838012851b1d5c009424f849e004a01dc03b0025047e08f80128513167c00942878526004a142c44d002509ae46a801284cf1cdc009425991e6004a12bc847002509063ed801284731fb4009422d907e004a110d53f00250866b398012842b5a140094211aa3a004a0f8d3c1002507b69cd801283d7522c00941e9a95a004a0f0d2eb0025077e86b801283b3457c00941cda786004a0d4d375002506869da801282eb4dac009416da76e004a0b2d2d70025056e3048012828b17a4009413b8c16004a09ac60d002504ae3e58012823b14ac00941178f8e004a08ac61f0025042630e801281f7186c00940e38bde004a06cc5ed0025028e2f580128143061c1aa81848107082c17f900a80db004c3048258809f004c2f5868928be493c3794023802617ac3448144803718a4235400b802616fc2e883db0b9a1134011800b00363d8402783cf22161e2c3c6813b0f9a1e2c36e82f5183a0734797404f879e1e441ec878f0f1a506415d82c1251a07a2011c00b0362004c2df800b24a217441ed85cd0b8e113405182d700020f643c5819f05ee0a1c35780830e5a4e443c686f50216084200dc0130f9a004c027800b0b8e0f6c2e885cd0b7e0dec00d80a324a21134000879107b21e3c3c582f71292008c14395470d5e1cb2027c01b0362002a00dc0130b7e002c0d485c707b617442e6837b089a1e441ec878f079e1e341ea8f6102b6013c036801b0d5501b617c958b05824a340d0404f8f221e3c1e782f3088230744a48f1b124608d4795402380260f6c2e885cd00161134041400b809e002c00985c707b617442e6837b06aa0e8c0af87910f1e25243be87770026171c1ed85d10b9a0dec00080230962511451381a706ea19fc7af40238b8e17342c1885b022a008c11b867f00da24ca005c013009e171c1ed85d10b9a16fc1bd844d0f221e3c0058949014212e425f95670ab605ec3b7858510b60b8408481e681431e3c3c8894900020364050916081b3062c3c78791129200043c1856b22c102864d4869b0529002e009804f0b8e0f6c2e885cd06f6113400087910f1e0f544a4800b0316028402b92fb0f06036414e893f22c103663c78791129200043c5874d0c524b7450e944522c102860c6818b01c626a41a0811a8017004c2e383db0ba217341bd878f0f2225243e6804f00020f3c25c84bf01b21e0c07d87d5286e54bc1b5800b01423d7c2a1817e81f7045c07d800b0ad60c1208bc9291e8e0b842b5821481b3171c2e6876f0b06216c06c81159ee215b47cc40d98b8e17342c1885b02be000406c828902123a042ba8f3c821303ec005823500d903660f380b9846a2222027c0130b8e0f3c05c80d9009e042499e81b90f9a2a12084c00107aa1d1c1a040d98026171c1ed85d10b9a16fc1bd80d9097e02e400083d52b920d1c19b855b022d036600985d107b6173422682d702da0784084813502ca378c06c87811c050366009892d0b9a087c06c8dea8213004c2e883db0b9a11340ba82d681b301541b4836b263902e600985d107b617342e385bf089a0b5c00083d90f1602e40b681e102560474357828d03a605d40ec40b9802617441ed85cd0b8e113416b837b00020f643c7878b097212fc084956701720454b0981eb050a004c0ed81d301b215a43e68b4081b310fc06c81de83d7004c2e883db0b9a1134a70411580260f6c2e885cd089a00041ec94e1051902e63c586dd022a074c05c411582da3a4a084c01305ae171c2df800107b2)))) (q (q (ReplayFast.packedGroup 6 0x1c0e9c0a30229073e80c80c9017a41d49b490b6828b03748fa91d906ea4042020c04116e9022e0458145075238cc3299279097e04520e6c1cd239647c4873906f2a1a009c5ba86bf16ed073637a82c723c20bec8f186fb16e9022e08883a92845009e013819b01fa1f9c04541c183a6071c589410b84324f8414b810a80cf019cb37966b03c1002e1e3800a801f081400781b282c708c40fb812e824b18d443581ce82430484042c1d9033e0bdc17c925502fa10a404d808482430484060c0810112067c9e882f705f2495406084bd02f9030617c925505ee2a1421480c1010b02144dc412180ea01ba06cc11f0529030637a82b3045901ce039820b06e102ee141812480630b940b181dd0ae23f7200ac265002a0a9a015c9b10229005605d80c104a9001e00a800705ad0056018802b0a42074c090801516e900c6015803105ae14840e38bfa805700ac0cf81fc805710bc0158287058900ae6c5842f0055001e28c803102ea036409a81cb000d00c628c81cb00622d940e08be68063148401841cb852206aa0a6c2ed15e9043e01d819f029a0b5c23382a5021e05140bbc17502f905360cf80a302ea07c40a64173833e4e7a0a6c17d03564e7a092c7b91fd504860ed8d4e81c34de456c40c383a6076c5ab40a7814e34b40908c0a81370aac11640999fa20b1c7e740739fb60bfc7ee405d85ea307406e403985f218e417b400d80ba0b6402e800d00720b94918405d801a00e481d82c3208900e6030800d06a61e048118177001a0d2c1a9805d292e381c04d80391f6e3f4c0ef934680bb00341a583531c0e026c0c6803981f600de1ca93de801b00dc229834f006e00340618099208900363468775001a00dc296947f09b20d241be93d1029a02f47ef900306ae1a147f8865b007241442458543114e4b3c1c640398efe595a01bc17303ea4f441048125237a079401b822300ba18c44fb91f1219e1f5c4b29669044243f483f8483252e1e1445994ab0ce644cc8668039001a0d5c070807303950496104812502e6081c04d94611f660a7c27a81cc841305cc915868d03ea4f448d786a90cc608748b5412582e6081c0fa809b024a14b41729228824b21fc0ad8124840f3e4c7b1866106c107d60b9902f20961984a30806d08d505ce105902f03ba4114703809b02e600342be81af2956049609280d4835f028c27a833c82e70774822869f01364f440b9815b03f218c20b9c85b252e15c47ef4125824a119a00dc01b069105a60b49041058e413a0b4c2d9041648e20b1c1dd05ca413a0a1c423049904160ee82e502c501f608282d900f9041680682c72021031606282a306d901060208b7881bb020c8ec80992021003e9ef846710fe002429b815b028a03742ea800f08d103fe07f838481af035c074c19f01b70be40ac817c81af067c068c28905ed03161b68099207902760d582c880eb056c1338069833e0a1c0be929d2a6101460ad813d267501063738b36807346f48668299248d00c65ba81c117f5001e0cf8007005714841c7400783fa035c0eb88750139000e0038039000601d4020869f098a11ec0ad829106aa067c0be8875120604f410b953126760bdc0ea80d0800f00e40018075005600c490f82910fd6001c09e82c8800f159c0af833f10be50a48948355240600ec0ad81150522159c0af819f063e0aec8d6834d040e001a018d46702b600e4001803b065900ae0ad8039000601d401d804102e600ac262847b02b6045406c85c10b7e047c083805106aa00c4a5e81871236160406d80df0f0619b494592ef03fe4a2426a8f1905620ae4062806881b7047c05780db05e609d44d640db80d21b8417580c5818a47a2034d0c701b642c2018c02b020e159c0af8fa30062067c17b80df23ea47a413891f0806300ac1488355051200c40fd87f902f900c6144815b022a17042df810506720ca412583dd083a0b7a015c15b022a0c84083806900760d542b3815f057600ac4d080e90a860d0c43092cf0656253c018917e81d31dbc184402b80760aec083806902b604541aa856702be25740bd802b0a8a03a2015d0f100564362074c02f0656210497b834280d3196c32a917e808301a401cc07500a20d540249605009a018c02585892a6200e413f823f225a487c0d78bf50a861dbc91b403980720bfc11491aa80730bfc900402b8436437a001c07506aa159c0af80690972130c001817b005600e490f90f50a8a00bc1a18861259e1fcc195865b008219548b7928b246a0c2c50380fd20f500e60af856706aa01d40bd802b1236050c0ad8039046a459c114823b235647544b994e51e720aac2e58629290a190a01cc15f0ace0d5403a817b0056050c034864f05fa0cfc432888304524374a7295890ce643e41a286fb047608d487b90e315f64352015d201240e0bf4877400380ea01a426184b906aa159c0af818702d23e8c02080e90072480490391212416150c28a886110be4b3ca14832b0056000c83b93c703aa42e2074c0e900d10106020921f0cae48da020c64f0c9a489201cc567007246cc8da91152356150c19f886110be4b3ca14832b0056000c83193c703aa429a01cc229243e44b491b8041069a150c19f803910c2000c967832a82d301a425c84c306aa05a40fa9207043603a48d941f589720d540748235050105a625c84c306aa) (ReplayFast.packedGroup 6 0xc6172843503ba380c028833109f2028c2bb94190daa00c2028c249252d00c617281dd1c06028c018826102b6041c28781050299011621a93d10606018435b84ff09f20cc433380b3010652240ff90cf04261b3414f8697008a014494b826100620162041d3d1086a531c13280d309e5018621a93d10106018411280b9298e1eac0288fee81734f4421a9021219e1f5c4b28221011f52ac94b803110b5020e041843527a24084a4c808f042a07fc3eb896504da094414982210b861e1494b885b1bca06f41718185131d023e041949909ea10d49e8830312de067404789f30163056c988846a811f059ca634083a7a210d433780df298d01c6333844a80b346dc111822480a301140ee823d0449011608c8100807f0994a6387ab0e1a16a2017c4c701fd009e064906e800f1a7c0108027005e00fc1028007298e5224a32866f0ff60ea4a3683f90352044412b8e2f0a72538c06d8188800f008434f803f040a001c0138005046e009201fc007007e009c01084b100a2016434f8021004e00fc028800702be08ac2ba837521b601148cc405984564632003c0270042001c028d44500b21a6ca298c49281d001e010869f004e00bc0038051202601c433494c680a3008437d90150d26074437a80e500a208e496e40718042057c013802f007e001c038900b0aea3f2c34f94c729223e8c1f140718d3e12c480782470e0e404c08b8130800f00840178071000e403a038c021007e009c0af869f0962402c32785751f9601c41a286770cf640647fb94450ed2514a038c88125ee0cfc18c85670a86514c80b80459f46531a01fc02f004214b408c402f804200fc01781190a022564010802f007e046401393d10d3e01146f781af00e252240df90a080e30084a634045841600be13e869f0042009c01783a9149d00be010803f08c61a7c08e8dd9004e00bc08b9021288a016434d80bf1a3a4b7405181490ed2258a017c021007e009c34f83a907465114017403f8d3e020c08e8204804f008434f8089004e40841d4802fa912531a013c0210d3e06cc03e811d004e062c4d480b0804f008434f808900fa06cc08e8027286e056c04794ef0fea18a4236402780421a7c0d98089004e52240458214804f067c3ea869f00420094a638237201a15bc2b68fd90ad64062010c0210a32009c0ba80a3000d009e010851901710086091802702f601c402d802106aa054425c8063033e057c07b80d50faa52f4458803f23b2439c2a28343005e218201fc19f0faa056c0af8679067e217c9a48307008a00fc07e8171231a03e485640fd82b6067c86d908501f325cc0ea85bb034a05f207bd1df21c605c48ea40d58246009c0bd80710042057c06a91d921ce15140178861063100be01792cf0fe60cac324865b0caa45448f88201140e0c2c07e906e81ab15b4013807100b603548ed856b0452463206ac0710ada048c02d817121da15ac11490da80e30d540bd8123004e057c07b4027804212fc25a91dd06aa47240bd819f00b601c401387d480e300ec1aa91c902f6048c45882bb05a5009e2b691ef0ad60b4a010c35502f6048c0cf80d509b201d43ea81ab021e4aa407c848f0a02008487391cb23be41bc16d856f223a066c0be8b5703d20a24094811703a22d440388383039900860bd8075255203e427a8501091e06ac0cf87d501460d5409182db058e3c8c8e390e31e424784835805b00920bec07d828501d600640388021004e153445d402786aa05ec3c140219e423c8c117808b0042154c34891e523c60c5c37d8ce880433c8479184d90042479418b8ce9004e045c35f8b48821f0d540bd812302be043c0a840d586aa05ec09180d50a5a47a40a882c708d24774314820c81ab05ec091800301aa11bc07c417b8246067c1aa817b0faa01d4a5e8e730302060c0bf84c30a5905fe0cf81cb23ae05fc872418380ea001a0bdc567238605ec3ba805e82f7453c2b391c3098605ec8ee856d0eea47ba0bdc4c3000e057605181750171021e260810e803f067c10284c5010e11bc0918003003e4384873822928a6436a00fc19f040a021c091815f01ee067c102808702460544262815f02ba47640178545003e0c6426f84e110c247c483792cf140e0cac32d802482bb11bc00181710452514c8c64151a3ae47a48e4817121c9048e0bd805a81ef47148e5857521c1036e02b815d02ea060c0d440cf81ee0be204ec3710ae2413c8e0821d2309016e067804300b61dd4154809c8173072c164405b81720d5402180db0d32016c3b4809c81b7036c02182c9042205640fd40db86aa010c0cf80db089d02e6067811705520d540c3819f0f063e8c3ea80b9024612e4a2980071341048e25a84b9023e0d5403180a304ce059428680bf25ba052c13d844e8173079c05c812281cb067c0be821101c9033e067852d00ea010c04e40cf833e072c0be8043808604d413381508087078409a81b9077e010c07181591ec1010e08b8135052e07a40cf815f02a20bdc79c80df019e159c02140cf83c24da49f08355030e04d414b81b903d2033a0a8d29d03c1033e0fa81508087000c0218301019e212a021c045008644420a8cf39033e0bdc1aa81f703c607f41df82511322527c4cc8fa302a107f6193844e83ef3ce40cf82f706aa0ba451f41f5833e1f548e18775033e0bdc118805e83cb)) (q (ReplayFast.packedGroup 6 0x7403481b30246018c0cb872f12aa5194a4483f900d60004944804d05624bf434e406b833e0bdc0264069803219bca328011002a0474352801c802b004413580690022047400180190cde521406f802103661bd400a406980325194137866f290a004ca448011023a00040cf8003016e01a4ac595692b1a0b040d9825301be00b2034c0190cde5214008811d000601a402681b280d310ac1e6801900025224a3280b7002617fc008811d033e057c00184c101be00b44a3891b057e1f54a1583a904c600fc24c91d3044e466a016c27f0faa1a2c02f40138022118400c9465291219bc051811d02ea00040019355015e28cc122802d03662374034801301564a6c0358ae300e20ae400ac6a5002901c60e583a9031205e433e8de91e3a37b2035c2450146144c14585d3055e2544197962e80d3004408e801928ca00b400181b300c31a94366402d8146004408e81750032018cacd92f50a262bec02640118032000c008929d005a02243f480d702c1004600c8011005b522404590ce80230064001802d00c2004404487e901ae0afa030c00303b20044044402d833e0bdc06f8021028d00660168019009b037c0104019805a0064026811d002101360af8087033e0be406c827b023e0a72022c025066a08cc806856f1fb100fe806856d203100b60ae8019033e000c08e802d06ee00fc3ea895f02824fa408e812102c100fe00c811d000600b41bb8077033e05f40f4813927d203440b0402d8f02047433086a90d1e035c09f40198006006401681b30a020222016c19f014601d409181ab041e04740bb401f85aa00fc00f40198006001403a81ab005a006201fc23504524a7c89f402d833e04740518176803f007c0dd821b0ade46ca00fd16f0ade443200cc003000a0046091820e800b06cc08e808909fe004400280e8802302240cf8016800b001404481b309fe04740cf8011002f058c03e4011833e026c17b40058366047404484ff001a067c8b080bb05b20b1c7f78fb50f56097c03e82f91dee0fe420080050ada1ddc0b44005833e06cc08e80bb05b20b1c7f787ab00fa0be40ac804512de022427a815f014609840ad829f0676289c01685250131000e008811d02ba0044034846308c210d4001804d000a047400b801d00c207ac133815b25ba0de41214017833e045c008847f0d361a5c3498069086a000c0268005023a028c00b945b115218c400c828d003e0be4a63803f09e6097462c401fa2c201140ce819105ee2a1451d94170759005e00180a3029618fc0a580110006013403484350d36011423f941f08f618cc230800500d6005c29f801e80d745840228019150a118c09a835f01d6039c076877d28360eb4212806a80d30044001811d023e0592026c4b314a6059200fc35f026a2a12001c011009a001400f819f0006018603082f9025e531a001c2f9023a11bc25a809f06aa000ca29844e809b067c008801f000a0be40268061817e099a026d46702d501160d3867f0d71007e049801f033e00ee09a817c803f099c00840058022028c000804d28ca001427d8091003e056c23e873c803f0134a3280052cd2142427d8011008a007ca44832512ca118c21a8001007600541d383a91f4209ac37a8753150900ee048811d01461a4c23f941f024e00641d48af5073a037c030816e800b0134a32801108c6047400e847b08fe001200ec0a3003a1b34b364005809a0044022801f2912001496e940b283e0ea408e825928ca25947d09489064a118400084f90076005c2ff853f033204d40578627150900ee00c839d014600ec030c0eb02ae04d42ea403b823a00ec077404d8022011400f811d009a11fc102835500c90136008811d0066028c00e8669005500ce0518032808b0474051868d0966198c00e803389a2493c503829c803f004408e846f008a013425a806500064b7431481ff0066037c00f404580220474102800508c6408401cd48515f60962019c27704ea068200ac01d127607fa008c19f008a00cc00a803927a21fac810805105f209dc13a899b02421214a558483252e00443c1862904021b7c7d1818b25b62a1201cc0450fd600cc00a805100c200e40fd812100a209144c480f302f900e6028800107520c94199806905f200e2034c7531f422a12030c00127a21e14459848313e6188431482f9040252443a98fa107522a1202cc00300dd014617b8038808b00cc00a93d1008a4aa4a55929710b601cc04e857105fe082c81a40458066005402280c1008a00cc00a8038808b01a4037403981be0372019d3d128c2519c34686a90cc602140b54015a812011400a869300e200e402880590146144c9488057006622ca02cc4350012494c9e8896f1166056c051803b0ba9014633790cf290a1f7a01cc8b302b610d49e88039042a07e448787d712ca088201cd6b109ea22cc21a93d112de0a7c235808125190056022843527a20054028803929564a5c42d809d041603c410f89b51fe900e69e8843512de458428084ff09ea50640c8843f00723bdc4b08629078e02c2028c01509ea011400082150cde52240ff893b003a1a5c028815b053e25f4a0f4051833e1e14280811327a20bdc01c842901162a1200ac045002a0144337948504b1014621a93d104ca023c018c0a303e1005621a93d115f609948b086b701660cc401887850029) (q (ReplayFast.packedGroup 6 0x2bdc577872b158d0016007819f005201bc133802c800300040cf8020800300040c6819f01be000c002800901a20072002c001001e099c0c6819f00361f5400980df03d200640ca8003051204a417b800700164da49f8807b27f60f3c00686d90406003c002400d839e00fc2b680bd215d002e0138775039e00fc2b683808003000406f819f01a20d540af80070eee000c3c0901123be12648fb40018052003c0008267002a0b5a001c00f033e002c0008267000600940db81b9052e014c05683bf00f207b4006802d81860b5a006c00f03720efc0db8053052e02b403c81ed00fe0f3caf98195033e057c06f804301420ea408d82f702da1554003930500190096007800b0002099c0124003801e002c000826700060096012819f035900960cf80108007003c02b800b0002099c016819f002e0b5c06f813d06aa4b74352828905ee001c00184b1001b1df40a2400b8016003400bc0290029003600581c7033e4e82005c00d033e002c0b98011803205f2005c029001e065402b819f00220b5c00d8025031e0c7496e80210c661a940c683e30ab2154400b800b021217544b58047045a139c02081d702590046007819f04ce4a5c09e80e0801b003c0cf801300222a140ca81b703720a5c0188053079e0b5c13380252cd64c0c00680508023003c009819f01c60454005802f24aa099c0088033273e06dc14b806708f20172019c1c7274200c6007933b021607ca017c00f01c6045429682d7096e12c40ed81c717a606d40db82970386023415e80ac8043037c0688020805b003c28c81e4804f009c8084025801e0092015cc1d05ea051a012c785252e06da00fc00f052e08b4052886d0146045400f80951139007e09981aa803704f40094019833e0a1a007c19f02b6003c0d5803a8027016c0c5400f801e04d49d1400f826a4e7a006d5f302a6006a002c55508d9000e00391e880031e040078001000606ca000c0030032067c0078781011214b428084f5014600041d48273000900062968001001e1e04044800b045a009454240018a5a003c3c080890a0213fc0068001291219bc0ff826d055e2472000c00f0f02022428084ff000a0004009862d0c76007c77b82ab00560ffc54280bb015228b40b4814f0ada1f52015c0cf0759009607d8010804704d40084019801e1e040cf8018803f13fc4d5401985ee037c03e400f803e003c24180190a59003e00f800f0032120a007c781001e4aa400fc02302b6049400f402382b6074c3c0846f00b2003a00fc0010a59007609a8195028e01f401b8034803318d4000401782460812008c1930a0207b40ef83fb05ce13f2006c011058e0032008ce0105b23dba006c20b1bf1000e1aa806e80030044001800d023a06cc0178661033e0004352801f004a006454280110006003408e81b3033e00bc33086a50146007c0128781003a024400b894912761bd40d18195026a037c214872700461f5404b827e804706cc4a487910ace14fc07580ed04f2008a012c1b3005e0be4a32816a803f00340cf801f04fa1f5200fc003033e0034008811d03661e043528949003e15ac974805514c239f44a2802b05f204bc01f80250466032c05a82b726c500ae006811d00220154530800303661a942b58001033e00bc3308781003a006404881031509007e0018001033e0034008811d036600bc3c08949002e068c00f893b0dea0ab401180cd05d6164c57a4023836600bc022802d0392522200fc2f9025e519402240198126007200bc26b001b00040cf800d01c2003400ac19f0185004e04482f9002d0036009801100060034044850109fe067c00a8016801b004c014819f0022000400180a30eea0064036885b002a003434780df00be051c0ab850109ea3944139816a8033067c00c925505f1006600880130052067c0008003003200360ec86a92a9a198400680c5028e1bfc9d240198d1e0584347821502d5004e0cf8013002b0bdc0d882f88027004400180df0069004600f80010022000c00980152b9201bc00c84c508c2028c08a82410046495407a82f30a12049a011c1c1140500560008af5002a01bc00180190026131400895c9221e46c437081550056008c1688ca88057067c17b4023a11242bc47580a70ade52241cc87d48027004400080130032013c00a80030146443c08a813b0eea572442d815505ba263c09b878103e500560ad8001002900460008019014607c4008801f800200640518174802300048878001002201bc00c801f0026008c015851100c20be2015c0a328ae00aa011c00100260044037801905de107408f8165052a561432e803d0d5a46c41fb8621064604ac0a5401f80020044ae48155004601bc00c8003098a46c401882ef28ca007c42d40318006004401180012b92055400c806f098a46c423187d50072007a011c011087e0be40008019014605d40008011087e0712008c19f0022000c000801900de46c4032910f08c60afc024825300621f54019802300bd00ce15f87d5018e008e0a194a68023000c000801100321314000806e802300640098010803304740374013898201ba008c0130022443c15f828f0d1e108c12d401584ce01ba009d10f00ca012c15f86a703b1004612980228003000c00c8011023a0004262803312910006008811d0032000c337948928ca0fe400985ff002a) (ReplayFast.packedGroup 1 0x33e0004008819f274605ca000c003033e0004002801701c2003c16b82670012028c08a8117033e0434011808900561dec0f7801f0716)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35374 : (runProg 6 (evenMask 217) (s35374,get4 s35374 0) p35374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h44 h66 h72 h80 h84 h103 h108 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s35374 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,Z6812,(R u1 Z3 1)⟩,⟨(R (R Z933 u66 66) u84 84),(R (R Z4524 u39 39) u103 103),Z7688,(R (R Z933 u66 66) u84 84)⟩,⟨(R u93 Z1535 93),Z5292,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),Z6006,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z244,Z3797,Z7029,Z244⟩,⟨Z1140,Z4730,Z1140,Z1140⟩,⟨Z1811,Z5531,Z1811,Z1811⟩,⟨(R u49 Z2588 49),Z6192,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z485,(R Z4107 u120 120),Z7285,Z485⟩,⟨(R u93 Z1286 93),Z5040,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1963,(R Z5648 u120 120),Z1963,Z1963⟩,⟨Z2846,Z6416,Z2846,Z2846⟩⟩,⟨⟨Z605,Z4314,Z7553,Z605⟩,⟨Z1413,Z5177,Z1413,Z1413⟩,⟨Z2235,Z5772,Z2235,Z2235⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6606,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3572,Z6833,(R (R u65 Z34 65) u66 66)⟩,⟨(R u20 Z994 20),(R Z4573 u120 120),Z7736,(R u20 Z994 20)⟩,⟨(R u93 Z1583 93),Z5426,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2492 49),Z6052,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3848,Z7092,(R u8 Z308 8)⟩,⟨Z1172,Z4928,Z1172,Z1172⟩,⟨(R u44 Z1829 44),(R Z5555 u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u20 Z2647 20),Z6244,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z518,Z4155,Z7344,Z518⟩,⟨Z1332,Z5089,Z1332,Z1332⟩,⟨(R u8 Z2046 8),(R (R (R Z5683 u39 39) u103 103) u120 120),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u113 Z2933 113),Z6458,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z696,Z4350,Z7580,Z696⟩,⟨(R u124 Z1446 124),Z5223,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z5812 u120 120),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3183,Z6682,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,Z6854,(R u1 Z102 1)⟩,⟨Z1042,(R (R Z4627 u39 39) u103 103),Z7808,Z1042⟩,⟨(R Z1653 u80 80),(R Z5460 u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2518 113),Z6096,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3878,Z7137,(R u8 Z360 8)⟩,⟨Z1198,Z4978,Z1198,Z1198⟩,⟨Z1860,Z5591,Z1860,Z1860⟩,⟨Z2750,Z6284,Z2750,Z2750⟩⟩,⟨⟨Z547,Z4186,Z7493,Z547⟩,⟨Z1355,Z5116,Z1355,Z1355⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨(R u124 Z2985 124),Z6502,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4414,Z7621,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1485 93),Z5249,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z5842,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6737,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3726,Z6959,(R u20 (R u8 Z160 8) 20)⟩,⟨Z1116,(R Z4660 u120 120),Z1116,Z1116⟩,⟨Z1749,(R Z5495 u120 120),Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z6148,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4071,Z7227,(R u1 Z408 1)⟩,⟨(R u8 Z1215 8),Z5011,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1937,Z5623,Z1937,Z1937⟩,⟨(R Z2786 u120 120),Z6372,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z567,(R (R Z4222 u39 39) u103 103),Z7516,Z567⟩,⟨Z1386,(R (R Z5149 u39 39) u103 103),Z1386,Z1386⟩,⟨(R Z2186 u108 108),Z5742,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3030 124),Z6550,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4468,Z7655,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1501 29),(R (R Z5269 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z5966,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3333,Z6775,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,Z6818,(R u1 Z11 1)⟩,⟨Z962,Z4534,Z7700,Z962⟩,⟨(R u29 Z1555 29),Z5297,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6014,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3814,Z7056,(R u8 Z263 8)⟩,⟨Z1144,Z4908,Z1144,Z1144⟩,⟨Z1815,Z5537,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z6202,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z491,Z4123,Z7311,Z491⟩,⟨Z1304,Z5050,Z1304,Z1304⟩,⟨Z1969,Z5656,Z1969,Z1969⟩,⟨Z2853,Z6428,Z2853,Z2853⟩⟩,⟨⟨(R Z615 u108 108),Z4326,Z7559,(R Z615 u108 108)⟩,⟨(R u20 Z1418 20),(R Z5188 u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2239 u108 108),(R (R Z5791 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6616,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,Z6839,(R u1 Z41 1)⟩,⟨(R u20 Z998 20),(R (R Z4591 u39 39) u103 103),Z7743,(R u20 Z998 20)⟩,⟨(R u93 Z1593 93),Z5434,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6060,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3854,Z7101,(R Z347 u72 72)⟩,⟨Z1179,(R Z4933 u120 120),Z1179,Z1179⟩,⟨Z1834,(R (R (R Z5562 u39 39) u103 103) u120 120),Z1834,Z1834⟩,⟨(R (R Z2677 u84 84) u120 120),Z6254,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z533,(R (R Z4160 u39 39) u103 103),Z7356,Z533⟩,⟨Z1341,Z5095,Z1341,Z1341⟩,⟨(R u8 Z2050 8),Z5691,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2946,Z6470,Z2946,Z2946⟩⟩,⟨⟨(R Z721 u80 80),Z4362,Z7585,(R Z721 u80 80)⟩,⟨(R u124 Z1455 124),Z5228,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z5821 u39 39) u103 103),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3228,Z6696,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,Z6860,(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4634 u39 39) u103 103) u120 120),Z7835,(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5473 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6118,Z2522,Z2522⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3882,Z7147,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1203,Z4986,Z1203,Z1203⟩,⟨Z1867,Z5599,Z1867,Z1867⟩,⟨Z2768,Z6352,Z2768,Z2768⟩⟩,⟨⟨Z554,Z4195,Z7501,Z554⟩,⟨Z1359,Z5125,Z1359,Z1359⟩,⟨Z2156,(R (R Z5725 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2990,Z6514,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z783 16),Z4427,Z7635,(R u16 Z783 16)⟩,⟨(R u93 Z1489 93),Z5253,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),(R Z5849 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6748,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),Z3733,Z6971,(R (R (R Z190 u66 66) u72 72) u84 84)⟩,⟨Z1121,(R Z4679 u120 120),Z1121,Z1121⟩,⟨(R Z1761 u66 66),Z5502,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2555 113),Z6156,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4079,Z7233,(R u65 Z446 65)⟩,⟨(R u20 Z1219 20),(R Z5017 u120 120),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1945,(R (R (R Z5628 u39 39) u103 103) u120 120),Z1945,Z1945⟩,⟨(R Z2810 u39 39),Z6384,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u44 Z575 44),Z4228,Z7523,(R u44 Z575 44)⟩,⟨Z1394,Z5160,Z1394,Z1394⟩,⟨(R u44 Z2193 44),(R Z5748 u120 120),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u124 Z3035 124),Z6560,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4492,Z7661,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),Z5278,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z5978,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3385,Z6796,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,Z6823,(R u65 Z25 65)⟩,⟨(R Z984 u84 84),Z4551,Z7707,(R Z984 u84 84)⟩,⟨(R u29 Z1565 29),Z5305,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z6022,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z283,Z3823,Z7083,Z283⟩,⟨Z1148,Z4916,Z1148,Z1148⟩,⟨(R u44 Z1820 44),(R (R Z5543 u39 39) u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2612 113),Z6214,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z501,Z4134,Z7320,Z501⟩,⟨Z1316,Z5064,Z1316,Z1316⟩,⟨Z1973,Z5662,Z1973,Z1973⟩,⟨(R Z2864 u64 64),Z6436,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4336,Z7570,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1425,Z5213,Z1425,Z1425⟩,⟨(R u44 Z2244 44),Z5797,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6654,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,Z6844,(R u1 Z45 1)⟩,⟨(R u20 Z1002 20),Z4600,Z7771,(R u20 Z1002 20)⟩,⟨(R u16 Z1623 16),Z5438,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2510 113),Z6072,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3861,Z7112,(R (R Z351 u72 72) u103 103)⟩,⟨Z1183,Z4956,Z1183,Z1183⟩,⟨Z1845,Z5571,Z1845,Z1845⟩,⟨(R u113 Z2714 113),Z6264,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z537,Z4168,Z7375,Z537⟩,⟨Z1345,Z5103,Z1345,Z1345⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5700,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2970 u60 60),Z6478,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z750,Z4368,Z7597,Z750⟩,⟨(R u29 Z1470 29),Z5233,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R (R Z5826 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3234 u64 64),Z6720,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,Z6875,(R u65 Z126 65)⟩,⟨Z1091,(R (R Z4643 u39 39) u103 103),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5477 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6126,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3886,Z7176,(R u16 (R u8 Z368 8) 16)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z4991,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R u109 Z1905 109),(R Z5604 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,Z6360,Z2778,Z2778⟩⟩,⟨⟨Z558,Z4203,Z7506,Z558⟩,⟨Z1370,(R (R Z5130 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2172,(R (R Z5730 u39 39) u103 103),Z2172,Z2172⟩,⟨Z3012,Z6524,Z3012,Z3012⟩⟩,⟨⟨(R u16 Z787 16),Z4448,Z7640,(R u16 Z787 16)⟩,⟨(R u93 Z1493 93),Z5259,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z5868,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,Z6758,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z194,Z3756,Z6977,Z194⟩,⟨Z1128,Z4692,Z1128,Z1128⟩,⟨(R Z1786 u39 39),Z5514,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2574,Z6172,Z2574,Z2574⟩⟩,⟨⟨Z459,(R (R Z4091 u39 39) u103 103),Z7242,Z459⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5030 u39 39) u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1949,Z5633,Z1949,Z1949⟩,⟨(R Z2835 u120 120),Z6396,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4238 u120 120),Z7534,(R u44 Z581 44)⟩,⟨Z1403,(R (R Z5166 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u44 Z2199 44),Z5754,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3080 124),Z6580,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4506,Z7673,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),Z5283,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),Z5986,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3395,Z6801,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3536,Z6827,(R u65 Z29 65)⟩,⟨(R u20 Z990 20),Z4563,Z7720,(R u20 Z990 20)⟩,⟨(R u29 Z1569 29),Z5312,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6036,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z3829,Z7087,(R (R Z296 u66 66) u72 72)⟩,⟨Z1167,Z4922,Z1167,Z1167⟩,⟨Z1824,(R (R Z5551 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z6228,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z509 u66 66),Z4146,Z7332,(R Z509 u66 66)⟩,⟨Z1327,Z5068,Z1327,Z1327⟩,⟨Z2030,Z5675,Z2030,Z2030⟩,⟨(R u49 Z2895 49),Z6450,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4344,Z7575,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,Z5217,Z1440,Z1440⟩,⟨(R u44 Z2251 44),Z5806,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3179 u64 64),Z6668,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z6850,(R u1 Z92 1)⟩,⟨(R u20 Z1006 20),Z4618,Z7785,(R u20 Z1006 20)⟩,⟨(R u128 Z1641 128),Z5455,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2514 113),Z6084,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3874,Z7119,(R u8 Z356 8)⟩,⟨Z1194,Z4965,Z1194,Z1194⟩,⟨Z1851,Z5579,Z1851,Z1851⟩,⟨Z2736,Z6276,Z2736,Z2736⟩⟩,⟨⟨Z543,(R Z4176 u120 120),Z7489,Z543⟩,⟨Z1350,Z5108,Z1350,Z1350⟩,⟨(R u109 Z2116 109),Z5716,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2976 124),Z6486,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4392 u39 39) u103 103),Z7607,(R Z773 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z5239 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),(R (R Z5831 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3246 128),Z6727,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,Z6947,(R u65 Z130 65)⟩,⟨Z1107,(R (R Z4648 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1734,(R (R (R Z5484 u39 39) u103 103) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2531 49),Z6136,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z372 8),Z4055,Z7209,(R u8 Z372 8)⟩,⟨(R u8 Z1211 8),(R (R Z5004 u39 39) u103 103),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1924,Z5618,Z1924,Z1924⟩,⟨(R Z2782 u120 120),Z6368,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z562,Z4212,Z7510,Z562⟩,⟨Z1382,Z5141,Z1382,Z1382⟩,⟨Z2182,(R Z5734 u120 120),Z2182,Z2182⟩,⟨(R Z3023 u60 60),Z6538,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4456 u120 120),Z7646,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1497 93),(R Z5264 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z5958,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3324,Z6767,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3769,Z6984,(R u65 Z221 65)⟩,⟨Z1135,Z4706,Z1135,Z1135⟩,⟨(R Z1791 u39 39),Z5525,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2578 49),Z6184,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z478,Z4096,Z7261,Z478⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z5035 u39 39) u103 103),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1956,(R Z5639 u120 120),Z1956,Z1956⟩,⟨(R Z2839 u103 103),Z6408,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u44 Z585 44),Z4248,Z7542,(R u44 Z585 44)⟩,⟨Z1409,(R (R Z5171 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2230,(R (R (R Z5764 u39 39) u103 103) u120 120),Z2230,Z2230⟩,⟨(R u124 Z3087 124),Z6588,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z927,Z4519,Z7678,Z927⟩,⟨(R u93 Z1531 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),Z5994,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3427,Z6807,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,Z6813,(R u1 Z5 1)⟩,⟨(R Z934 u66 66),Z4527,Z7691,(R Z934 u66 66)⟩,⟨(R u93 Z1536 93),Z5293,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),Z6008,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z247,Z3799,Z7039,Z247⟩,⟨Z1141,Z4732,Z1141,Z1141⟩,⟨(R Z1812 u103 103),(R (R Z5534 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z6193,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z486,Z4114,Z7307,Z486⟩,⟨(R u93 Z1287 93),Z5041,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1966,Z5653,Z1966,Z1966⟩,⟨Z2847,Z6418,Z2847,Z2847⟩⟩,⟨⟨(R Z612 u80 80),Z4316,Z7554,(R Z612 u80 80)⟩,⟨Z1414,(R Z5183 u120 120),Z1414,Z1414⟩,⟨(R Z2236 u108 108),Z5781,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6608,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z6834,(R u1 Z36 1)⟩,⟨(R u20 Z995 20),(R Z4576 u120 120),Z7737,(R u20 Z995 20)⟩,⟨(R u93 Z1590 93),(R Z5427 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z6054,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3849,Z7093,(R Z326 u39 39)⟩,⟨Z1173,(R (R Z4929 u39 39) u103 103),Z1173,Z1173⟩,⟨Z1830,(R (R Z5559 u39 39) u103 103),Z1830,Z1830⟩,⟨(R Z2649 u60 60),Z6246,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z519,Z4156,Z7347,Z519⟩,⟨Z1333,Z5091,Z1333,Z1333⟩,⟨Z2047,(R (R Z5685 u39 39) u103 103),Z2047,Z2047⟩,⟨(R u113 Z2934 113),Z6460,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4354 u120 120),Z7582,(R Z718 u80 80)⟩,⟨(R u124 Z1449 124),Z5224,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u44 Z2264 44),(R (R Z5817 u39 39) u103 103),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u128 Z3195 128),Z6684,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,Z6857,(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),(R (R Z4630 u39 39) u103 103),Z7809,(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5462,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6106,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3879,Z7139,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1199,Z4980,Z1199,Z1199⟩,⟨Z1863,Z5592,Z1863,Z1863⟩,⟨Z2754,Z6286,Z2754,Z2754⟩⟩,⟨⟨Z548,Z4187,Z7495,Z548⟩,⟨Z1356,Z5118,Z1356,Z1356⟩,⟨(R u44 Z2150 44),(R Z5721 u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z2986 124),Z6504,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4416,Z7625,(R u16 Z780 16)⟩,⟨(R u93 Z1486 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),(R Z5843 u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6742,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨Z176,Z3729,Z6962,Z176⟩,⟨Z1117,Z4668,Z1117,Z1117⟩,⟨Z1750,Z5498,Z1750,Z1750⟩,⟨(R u113 Z2552 113),Z6150,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4074,Z7229,(R u65 Z434 65)⟩,⟨Z1216,(R (R Z5013 u39 39) u103 103),Z1216,Z1216⟩,⟨Z1940,(R (R Z5625 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2787,Z6378,Z2787,Z2787⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4223 u39 39) u103 103),Z7517,(R u44 Z569 44)⟩,⟨Z1388,Z5152,Z1388,Z1388⟩,⟨Z2187,(R Z5743 u120 120),Z2187,Z2187⟩,⟨(R u124 Z3031 124),Z6552,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4470,Z7656,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),Z5271,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),Z5968,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3335,Z6793,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3500,Z6819,(R u1 Z15 1)⟩,⟨Z979,(R Z4538 u120 120),Z7702,Z979⟩,⟨(R u29 Z1556 29),(R Z5299 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),Z6016,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z272,Z3816,Z7059,Z272⟩,⟨Z1145,Z4909,Z1145,Z1145⟩,⟨(R Z1817 u103 103),(R Z5538 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),Z6204,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z492,Z4124,Z7312,Z492⟩,⟨Z1307,(R Z5053 u120 120),Z1307,Z1307⟩,⟨Z1970,Z5657,Z1970,Z1970⟩,⟨Z2856,Z6430,Z2856,Z2856⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4327,Z7567,(R (R Z616 u80 80) u108 108)⟩,⟨Z1419,Z5208,Z1419,Z1419⟩,⟨(R Z2240 u108 108),(R (R (R Z5792 u39 39) u103 103) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6618,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,Z6840,(R u1 Z42 1)⟩,⟨(R u20 Z999 20),(R (R Z4592 u39 39) u103 103),Z7754,(R u20 Z999 20)⟩,⟨(R u93 Z1594 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z6064,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3855,Z7107,(R (R Z348 u72 72) u103 103)⟩,⟨Z1180,Z4935,Z1180,Z1180⟩,⟨(R u44 Z1835 44),(R (R Z5564 u39 39) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2682 49),Z6256,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z534,Z4163,Z7362,Z534⟩,⟨Z1342,Z5097,Z1342,Z1342⟩,⟨Z2067,Z5692,Z2067,Z2067⟩,⟨Z2965,Z6472,Z2965,Z2965⟩⟩,⟨⟨Z722,Z4364,Z7588,Z722⟩,⟨(R u124 Z1458 124),Z5229,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z5822 u39 39) u103 103),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3229,Z6704,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,Z6869,(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4635 u39 39) u103 103) u120 120),Z7844,(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5474,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6120,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3883,Z7149,(R u8 Z365 8)⟩,⟨(R u8 Z1204 8),(R Z4987 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1868 u108 108),(R (R Z5600 u39 39) u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2769,Z6354,Z2769,Z2769⟩⟩,⟨⟨Z555,Z4196,Z7502,Z555⟩,⟨Z1360,Z5127,Z1360,Z1360⟩,⟨Z2161,(R (R Z5726 u39 39) u103 103),Z2161,Z2161⟩,⟨Z2991,Z6516,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4438 u39 39) u103 103),Z7637,(R u16 Z784 16)⟩,⟨(R u93 Z1490 93),(R Z5254 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R Z5853 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3306 128),Z6752,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3735,Z6973,(R (R Z191 u66 66) u84 84)⟩,⟨Z1122,(R Z4680 u120 120),Z1122,Z1122⟩,⟨(R Z1762 u66 66),(R Z5504 u120 120),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2556 113),Z6160,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4080,Z7234,(R u65 Z447 65)⟩,⟨(R u20 (R u8 Z1220 8) 20),(R (R Z5021 u39 39) u103 103),(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z1946,(R (R Z5630 u39 39) u103 103),Z1946,Z1946⟩,⟨Z2828,Z6386,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z577 16),Z4231,Z7526,(R u16 Z577 16)⟩,⟨Z1395,(R Z5161 u120 120),Z1395,Z1395⟩,⟨(R u44 Z2196 44),(R Z5749 u120 120),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3041,Z6564,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4494,Z7662,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),Z5279,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z5980,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3386,Z6797,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,Z6824,(R u65 Z26 65)⟩,⟨(R Z985 u84 84),Z4556,Z7708,(R Z985 u84 84)⟩,⟨(R u29 Z1566 29),Z5306,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z6024,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z293,Z3824,Z7084,Z293⟩,⟨Z1154,(R Z4917 u120 120),Z1154,Z1154⟩,⟨Z1821,Z5544,Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z6216,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z504,Z4136,Z7321,Z504⟩,⟨Z1321,(R (R Z5065 u39 39) u103 103),Z1321,Z1321⟩,⟨Z1974,Z5666,Z1974,Z1974⟩,⟨(R Z2865 u64 64),Z6440,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4338 u39 39) u103 103),Z7572,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u20 Z1427 20),(R (R Z5214 u39 39) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u44 Z2246 44),(R Z5798 u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3158,Z6656,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z6845,Z88⟩,⟨(R u20 Z1003 20),(R Z4606 u120 120),Z7774,(R u20 Z1003 20)⟩,⟨(R Z1628 u64 64),(R Z5439 u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2511 113),Z6078,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3866,Z7113,(R Z352 u103 103)⟩,⟨Z1184,(R (R Z4958 u39 39) u103 103),Z1184,Z1184⟩,⟨Z1847,(R Z5573 u120 120),Z1847,Z1847⟩,⟨(R u113 Z2719 113),Z6270,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z539,Z4170,Z7383,Z539⟩,⟨Z1347,Z5104,Z1347,Z1347⟩,⟨(R (R Z2082 u72 72) u120 120),Z5701,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2972 u60 60),Z6480,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z768,Z4378,Z7599,Z768⟩,⟨(R u29 Z1471 29),Z5234,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2301 45),(R (R Z5827 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3235 u64 64),Z6723,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,Z6876,(R u65 Z127 65)⟩,⟨Z1095,(R (R Z4644 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1712,(R (R Z5481 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2527 49),Z6128,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z369 8),Z4051,Z7203,(R u8 Z369 8)⟩,⟨(R u20 Z1208 20),(R (R Z4994 u39 39) u103 103),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z1906 109),Z5610,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,Z6362,Z2779,Z2779⟩⟩,⟨⟨Z559,Z4204,Z7507,Z559⟩,⟨Z1374,Z5131,Z1374,Z1374⟩,⟨Z2179,(R (R Z5731 u39 39) u103 103),Z2179,Z2179⟩,⟨Z3017,Z6528,Z3017,Z3017⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4450,Z7641,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1494 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z5922,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,Z6759,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3763,Z6978,(R u1 Z195 1)⟩,⟨Z1132,(R Z4694 u120 120),Z1132,Z1132⟩,⟨(R Z1787 u39 39),Z5516,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2575,Z6178,Z2575,Z2575⟩⟩,⟨⟨Z471,(R (R Z4092 u39 39) u103 103),Z7243,Z471⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z5031 u39 39) u103 103),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1950,(R Z5634 u120 120),Z1950,Z1950⟩,⟨(R (R Z2836 u103 103) u120 120),Z6402,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4240 u120 120),Z7536,(R u16 Z582 16)⟩,⟨Z1406,(R (R Z5167 u39 39) u103 103),Z1406,Z1406⟩,⟨Z2209,(R Z5757 u120 120),Z2209,Z2209⟩,⟨(R u124 Z3082 124),Z6582,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z883,Z4510,Z7674,Z883⟩,⟨(R u93 Z1527 93),Z5284,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z5988,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3413,Z6803,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3540,Z6829,(R u65 Z30 65)⟩,⟨(R u20 Z991 20),Z4564,Z7725,(R u20 Z991 20)⟩,⟨(R u93 Z1580 93),Z5418,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u128 Z2469 128),Z6046,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R Z298 u66 66),Z3830,Z7089,(R Z298 u66 66)⟩,⟨Z1169,Z4923,Z1169,Z1169⟩,⟨(R u44 Z1826 44),Z5552,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2617 113),Z6238,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z510 u66 66),Z4148,Z7334,(R Z510 u66 66)⟩,⟨Z1328,(R Z5069 u120 120),Z1328,Z1328⟩,⟨Z2041,(R (R Z5680 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u113 Z2921 113),Z6452,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4346,Z7576,(R u16 Z682 16)⟩,⟨Z1442,(R Z5218 u120 120),Z1442,Z1442⟩,⟨(R u44 Z2253 44),(R Z5807 u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3180 u64 64),Z6676,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,Z6851,(R u1 Z99 1)⟩,⟨(R u20 Z1007 20),Z4619,Z7789,(R u20 Z1007 20)⟩,⟨(R u128 Z1645 128),(R (R Z5456 u39 39) u103 103),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2515 113),Z6086,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3875,Z7120,(R u8 Z357 8)⟩,⟨Z1195,Z4966,Z1195,Z1195⟩,⟨Z1854,Z5580,Z1854,Z1854⟩,⟨Z2742,Z6278,Z2742,Z2742⟩⟩,⟨⟨Z544,Z4182,Z7490,Z544⟩,⟨Z1351,Z5110,Z1351,Z1351⟩,⟨(R u109 Z2121 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z6488,Z2979,Z2979⟩⟩,⟨⟨(R Z774 u80 80),Z4402,Z7608,(R Z774 u80 80)⟩,⟨(R u29 Z1477 29),Z5241,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),(R (R (R Z5834 u39 39) u103 103) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,Z6734,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z6948,Z141⟩,⟨Z1108,Z4649,Z1108,Z1108⟩,⟨Z1735,Z5489,Z1735,Z1735⟩,⟨(R u49 Z2532 49),Z6138,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4056,Z7215,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u20 Z1212 20),Z5005,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1930,Z5619,Z1930,Z1930⟩,⟨(R Z2783 u120 120),Z6369,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z563,Z4215,Z7512,Z563⟩,⟨Z1383,Z5143,Z1383,Z1383⟩,⟨(R Z2183 u108 108),Z5736,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3026 124),Z6540,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4462,Z7650,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1498 93),Z5266,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),Z5960,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3326,Z6769,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3793,Z7003,(R u65 Z227 65)⟩,⟨Z1137,(R Z4714 u120 120),Z1137,Z1137⟩,⟨Z1799,Z5526,Z1799,Z1799⟩,⟨(R u49 Z2579 49),Z6185,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z481,Z4099,Z7267,Z481⟩,⟨Z1254,Z5036,Z1254,Z1254⟩,⟨Z1957,(R Z5643 u120 120),Z1957,Z1957⟩,⟨Z2841,Z6410,Z2841,Z2841⟩⟩,⟨⟨Z593,Z4250,Z7543,Z593⟩,⟨Z1410,Z5172,Z1410,Z1410⟩,⟨Z2231,(R (R Z5767 u39 39) u103 103),Z2231,Z2231⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6592,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R (R Z930 u66 66) u84 84),Z4520,Z7679,(R (R Z930 u66 66) u84 84)⟩,⟨(R u93 Z1532 93),(R (R (R Z5288 u39 39) u103 103) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z5996,Z2382,Z2382⟩,⟨Z3430,Z6808,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,Z6815,(R u1 Z6 1)⟩,⟨Z936,Z4531,Z7697,Z936⟩,⟨Z1553,(R Z5294 u120 120),Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z6010,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3811,Z7041,(R u8 Z261 8)⟩,⟨Z1142,Z4904,Z1142,Z1142⟩,⟨(R Z1813 u103 103),Z5535,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),Z6196,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z488,Z4119,Z7308,Z488⟩,⟨(R u93 Z1292 93),(R Z5047 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1967,Z5654,Z1967,Z1967⟩,⟨Z2850,Z6420,Z2850,Z2850⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4318,Z7555,(R (R Z613 u80 80) u108 108)⟩,⟨(R u20 Z1415 20),Z5185,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2237 u108 108),(R (R Z5789 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3105,Z6610,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,Z6836,(R u1 Z39 1)⟩,⟨(R u20 Z996 20),Z4587,Z7738,(R u20 Z996 20)⟩,⟨(R u93 Z1591 93),Z5432,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2502 49),Z6056,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z340,Z3850,Z7095,Z340⟩,⟨Z1175,Z4930,Z1175,Z1175⟩,⟨(R u44 Z1832 44),(R (R Z5560 u39 39) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u124 Z2662 124),Z6248,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z522,(R (R Z4158 u39 39) u103 103),Z7349,Z522⟩,⟨Z1335,Z5093,Z1335,Z1335⟩,⟨(R u8 Z2048 8),(R (R Z5686 u39 39) u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2939 113),Z6462,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4355 u120 120),Z7583,(R Z719 u80 80)⟩,⟨Z1451,Z5226,Z1451,Z1451⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z5818 u39 39) u103 103),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3209,Z6692,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,Z6858,(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),(R (R Z4631 u39 39) u103 103),Z7810,(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5463,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2520 113),Z6108,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3880,Z7143,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1200,Z4982,Z1200,Z1200⟩,⟨(R Z1865 u108 108),Z5593,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2756,Z6288,Z2756,Z2756⟩⟩,⟨⟨Z550,Z4188,Z7496,Z550⟩,⟨Z1357,(R (R Z5119 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u44 Z2151 44),Z5723,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2987 124),Z6510,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4422,Z7633,(R u16 Z781 16)⟩,⟨(R u93 Z1487 93),Z5251,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z5845,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3300 128),Z6743,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u84 84),Z3730,Z6965,(R (R (R Z188 u66 66) u72 72) u84 84)⟩,⟨Z1118,Z4671,Z1118,Z1118⟩,⟨Z1755,(R Z5499 u120 120),Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6152,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4075,Z7230,(R u65 Z440 65)⟩,⟨(R u8 Z1217 8),Z5014,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1941,(R (R Z5626 u39 39) u103 103),Z1941,Z1941⟩,⟨Z2792,Z6380,Z2792,Z2792⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4224 u39 39) u103 103),Z7519,(R u44 (R u16 Z572 16) 44)⟩,⟨Z1389,(R (R Z5157 u39 39) u103 103),Z1389,Z1389⟩,⟨(R Z2188 u108 108),Z5745,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3033 124),Z6554,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4483 u39 39) u103 103),Z7657,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),Z5272,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z5974,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,Z6794,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z6820,(R u1 Z18 1)⟩,⟨Z980,Z4546,Z7703,Z980⟩,⟨(R u29 Z1557 29),Z5302,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),Z6018,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z281,Z3818,Z7066,Z281⟩,⟨Z1146,Z4910,Z1146,Z1146⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6210,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z497,Z4130,Z7314,Z497⟩,⟨Z1309,Z5058,Z1309,Z1309⟩,⟨Z1971,Z5658,Z1971,Z1971⟩,⟨Z2859,Z6432,Z2859,Z2859⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4332,Z7568,(R (R Z617 u80 80) u108 108)⟩,⟨(R u20 Z1421 20),Z5210,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2241,(R (R Z5795 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6620,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,Z6842,(R u1 Z43 1)⟩,⟨(R u20 Z1000 20),Z4595,Z7761,(R u20 Z1000 20)⟩,⟨(R u93 Z1595 93),Z5436,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z6068,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3856,Z7108,(R (R Z349 u72 72) u103 103)⟩,⟨Z1181,Z4936,Z1181,Z1181⟩,⟨(R u44 Z1836 44),Z5567,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2708 113),Z6258,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z535,Z4164,Z7364,Z535⟩,⟨Z1343,(R Z5098 u120 120),Z1343,Z1343⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5694 u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z2967 u60 60),Z6474,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z724,Z4366,Z7591,Z724⟩,⟨(R Z1460 u84 84),Z5230,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2297 45),(R (R Z5823 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3232 u64 64),Z6718,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,Z6871,(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4636 u39 39) u103 103) u120 120),Z7846,(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5475,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6122,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3884,Z7158,(R u8 Z366 8)⟩,⟨Z1205,Z4989,Z1205,Z1205⟩,⟨(R Z1869 u108 108),Z5601,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2770,Z6356,Z2770,Z2770⟩⟩,⟨⟨Z556,Z4198,Z7503,Z556⟩,⟨Z1368,Z5128,Z1368,Z1368⟩,⟨Z2170,(R (R Z5727 u39 39) u103 103),Z2170,Z2170⟩,⟨Z2997,Z6518,Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z4439 u39 39) u103 103),Z7638,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1491 93),Z5256,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),(R Z5864 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6753,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3738,Z6974,(R (R Z192 u72 72) u84 84)⟩,⟨Z1124,Z4688,Z1124,Z1124⟩,⟨(R Z1763 u66 66),(R Z5505 u120 120),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u113 Z2557 113),Z6162,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4087,Z7236,(R u65 Z452 65)⟩,⟨(R u8 Z1221 8),Z5022,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1947,(R (R Z5631 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2831,Z6388,Z2831,Z2831⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4234,Z7531,(R u44 (R u16 Z578 16) 44)⟩,⟨Z1396,Z5163,Z1396,Z1396⟩,⟨(R u44 Z2197 44),Z5752,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3051,Z6572,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4498 u120 120),Z7663,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),Z5280,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z5982,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3392,Z6798,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3530,Z6825,(R u65 Z27 65)⟩,⟨(R Z986 u84 84),(R (R Z4560 u39 39) u103 103),Z7718,(R Z986 u84 84)⟩,⟨(R u29 Z1567 29),(R Z5308 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6030,Z2435,Z2435⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z3826,Z7085,(R (R Z294 u66 66) u72 72)⟩,⟨Z1155,Z4919,Z1155,Z1155⟩,⟨Z1822,Z5546,Z1822,Z1822⟩,⟨(R u113 Z2614 113),Z6220,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z506 u66 66),Z4138,Z7323,(R Z506 u66 66)⟩,⟨Z1322,Z5066,Z1322,Z1322⟩,⟨Z1975,Z5667,Z1975,Z1975⟩,⟨(R Z2866 u64 64),Z6442,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4340 u39 39) u103 103),Z7573,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1430 20),Z5215,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u44 Z2247 44),Z5800,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3175,Z6660,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,Z6846,(R u1 Z90 1)⟩,⟨(R u20 Z1004 20),(R Z4608 u120 120),Z7782,(R u20 Z1004 20)⟩,⟨Z1637,Z5441,Z1637,Z1637⟩,⟨(R u113 Z2512 113),Z6080,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3868,Z7114,(R u8 Z354 8)⟩,⟨Z1186,Z4959,Z1186,Z1186⟩,⟨Z1848,Z5576,Z1848,Z1848⟩,⟨Z2731,Z6272,Z2731,Z2731⟩⟩,⟨⟨Z541,(R Z4174 u120 120),Z7386,Z541⟩,⟨Z1348,Z5106,Z1348,Z1348⟩,⟨(R u45 Z2084 45),(R (R Z5709 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2973 124),Z6482,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4388,Z7602,(R Z771 u80 80)⟩,⟨(R u29 Z1472 29),Z5236,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3237,Z6725,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,Z6896,(R u65 Z128 65)⟩,⟨Z1101,(R (R Z4646 u39 39) u103 103),Z1101,Z1101⟩,⟨Z1723,(R (R Z5482 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z6132,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4052,Z7206,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u8 Z1209 8),Z4996,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z1917 109),Z5612,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,Z6364,Z2780,Z2780⟩⟩,⟨⟨Z560,Z4210,Z7508,Z560⟩,⟨Z1377,Z5133,Z1377,Z1377⟩,⟨Z2180,Z5732,Z2180,Z2180⟩,⟨Z3018,Z6534,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z790 16),(R Z4454 u120 120),Z7643,(R u16 Z790 16)⟩,⟨(R u93 Z1495 93),Z5261,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z5954,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,Z6765,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3765,Z6980,(R u1 Z206 1)⟩,⟨Z1133,(R Z4696 u120 120),Z1133,Z1133⟩,⟨(R Z1788 u39 39),Z5521,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),Z6180,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z472,Z4094,Z7259,Z472⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z5032 u39 39) u103 103) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1951,Z5636,Z1951,Z1951⟩,⟨(R (R Z2837 u103 103) u120 120),Z6404,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4246,Z7537,(R u44 (R u16 Z583 16) 44)⟩,⟨Z1407,(R (R (R Z5168 u39 39) u103 103) u120 120),Z1407,Z1407⟩,⟨Z2215,(R (R Z5762 u39 39) u103 103),Z2215,Z2215⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6584,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u20 Z894 20),Z4515,Z7675,(R u20 Z894 20)⟩,⟨(R u93 Z1528 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z5990,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3417,Z6804,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,Z6830,(R u65 Z31 65)⟩,⟨(R u20 Z992 20),Z4566,Z7733,(R u20 Z992 20)⟩,⟨(R u93 Z1581 93),Z5420,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 Z2475 128),Z6048,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z3843,Z7090,(R (R Z299 u66 66) u72 72)⟩,⟨Z1170,Z4924,Z1170,Z1170⟩,⟨(R u44 Z1827 44),Z5553,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2626,Z6240,Z2626,Z2626⟩⟩,⟨⟨(R Z511 u66 66),Z4152,Z7337,(R Z511 u66 66)⟩,⟨Z1329,Z5072,Z1329,Z1329⟩,⟨Z2044,(R (R Z5681 u39 39) u103 103),Z2044,Z2044⟩,⟨(R u113 Z2927 113),Z6454,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z683 16),Z4347,Z7578,(R u16 Z683 16)⟩,⟨(R u124 Z1443 124),Z5220,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2255 44),Z5809,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3181 u64 64),Z6678,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,Z6852,(R u1 Z100 1)⟩,⟨(R u20 Z1008 20),Z4620,Z7803,(R u20 Z1008 20)⟩,⟨(R u128 Z1647 128),Z5457,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u113 Z2516 113),Z6088,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3876,Z7128,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1196,(R (R Z4971 u39 39) u103 103),Z1196,Z1196⟩,⟨Z1856,Z5586,Z1856,Z1856⟩,⟨Z2748,Z6280,Z2748,Z2748⟩⟩,⟨⟨Z545,Z4183,Z7491,Z545⟩,⟨Z1353,(R Z5111 u120 120),Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z5718,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2983 124),Z6496,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z776,(R Z4406 u120 120),Z7618,Z776⟩,⟨(R u29 Z1483 29),Z5242,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),(R (R Z5837 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6735,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3719,Z6951,(R u20 Z157 20)⟩,⟨Z1111,Z4652,Z1111,Z1111⟩,⟨Z1736,(R Z5490 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2549 113),Z6140,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z376 8),Z4062,Z7218,(R u8 Z376 8)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z5007,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨Z1934,Z5620,Z1934,Z1934⟩,⟨(R Z2784 u120 120),Z6370,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z564,Z4219,Z7513,Z564⟩,⟨Z1384,(R Z5144 u120 120),Z1384,Z1384⟩,⟨(R Z2184 u108 108),Z5737,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3028 124),Z6546,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4466,Z7652,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1499 93),Z5267,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),Z5962,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3327,Z6773,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3794,Z7011,(R u65 Z232 65)⟩,⟨Z1138,(R Z4716 u120 120),Z1138,Z1138⟩,⟨Z1800,Z5527,Z1800,Z1800⟩,⟨(R u49 Z2586 49),Z6186,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z482,Z4102,Z7278,Z482⟩,⟨(R u29 Z1255 29),Z5037,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1961,Z5645,Z1961,Z1961⟩,⟨Z2843,Z6412,Z2843,Z2843⟩⟩,⟨⟨Z594,Z4251,Z7544,Z594⟩,⟨Z1411,Z5173,Z1411,Z1411⟩,⟨Z2232,Z5768,Z2232,Z2232⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6594,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4522 u39 39) u103 103),Z7680,(R Z931 u84 84)⟩,⟨(R u93 Z1533 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z5998,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3452,Z6809,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z6816,(R u1 Z9 1)⟩,⟨(R u20 Z941 20),Z4532,Z7699,(R u20 Z941 20)⟩,⟨(R u29 Z1554 29),Z5296,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),Z6012,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3813,Z7054,(R u8 Z262 8)⟩,⟨Z1143,Z4907,Z1143,Z1143⟩,⟨(R Z1814 u103 103),Z5536,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),Z6200,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z489,Z4122,Z7309,Z489⟩,⟨(R u93 Z1293 93),Z5049,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,(R (R Z5655 u39 39) u103 103),Z1968,Z1968⟩,⟨Z2852,Z6426,Z2852,Z2852⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4322,Z7558,(R (R Z614 u80 80) u108 108)⟩,⟨Z1416,Z5186,Z1416,Z1416⟩,⟨(R Z2238 u108 108),(R (R Z5790 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6612,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z6837,(R u1 Z40 1)⟩,⟨(R u20 Z997 20),(R (R Z4590 u39 39) u103 103),Z7742,(R u20 Z997 20)⟩,⟨(R u93 Z1592 93),Z5433,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),Z6058,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z343,Z3852,Z7098,Z343⟩,⟨Z1177,Z4932,Z1177,Z1177⟩,⟨(R u44 Z1833 44),(R (R Z5561 u39 39) u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u124 Z2668 124),Z6252,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z531,(R (R Z4159 u39 39) u103 103),Z7351,Z531⟩,⟨Z1336,(R (R Z5094 u39 39) u103 103),Z1336,Z1336⟩,⟨(R u8 Z2049 8),Z5688,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2942,Z6464,Z2942,Z2942⟩⟩,⟨⟨(R Z720 u80 80),(R Z4356 u120 120),Z7584,(R Z720 u80 80)⟩,⟨(R u124 Z1452 124),(R (R Z5227 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R (R Z5819 u39 39) u103 103) u120 120),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3211,Z6694,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,Z6859,(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),(R (R Z4632 u39 39) u103 103),Z7833,(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5466,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6114,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3881,Z7146,(R u8 Z363 8)⟩,⟨Z1201,(R (R Z4983 u39 39) u103 103),Z1201,Z1201⟩,⟨(R Z1866 u108 108),Z5598,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2757,Z6350,Z2757,Z2757⟩⟩,⟨⟨Z551,Z4194,Z7498,Z551⟩,⟨Z1358,Z5120,Z1358,Z1358⟩,⟨(R u44 Z2152 44),Z5724,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2988 124),Z6512,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4426,Z7634,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1488 93),Z5252,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z5846,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6744,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3732,Z6966,(R (R Z189 u66 66) u72 72)⟩,⟨Z1119,Z4672,Z1119,Z1119⟩,⟨(R Z1760 u66 66),Z5501,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u113 Z2554 113),Z6154,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4078,Z7232,(R u65 Z441 65)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5015,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z1943,(R (R Z5627 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2796,Z6382,Z2796,Z2796⟩⟩,⟨⟨(R u44 Z574 44),Z4227,Z7522,(R u44 Z574 44)⟩,⟨Z1391,Z5158,Z1391,Z1391⟩,⟨Z2189,Z5746,Z2189,Z2189⟩,⟨(R u124 Z3034 124),Z6556,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4488,Z7658,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5277 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),Z5976,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3376,Z6795,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z6821,(R u65 Z24 65)⟩,⟨(R Z983 u84 84),Z4550,Z7706,(R Z983 u84 84)⟩,⟨(R u29 Z1564 29),(R Z5303 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),Z6020,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z282,Z3821,Z7082,Z282⟩,⟨Z1147,(R (R Z4913 u39 39) u103 103),Z1147,Z1147⟩,⟨Z1819,Z5541,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6212,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z498,Z4132,Z7318,Z498⟩,⟨Z1311,Z5062,Z1311,Z1311⟩,⟨Z1972,Z5661,Z1972,Z1972⟩,⟨(R Z2862 u64 64),Z6434,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4334,Z7569,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u20 Z1424 20),Z5211,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u44 Z2243 44),Z5796,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6624,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,Z6843,(R u1 Z44 1)⟩,⟨(R u20 Z1001 20),Z4596,Z7770,(R u20 Z1001 20)⟩,⟨Z1606,Z5437,Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6070,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3857,Z7109,(R (R Z350 u72 72) u103 103)⟩,⟨Z1182,Z4954,Z1182,Z1182⟩,⟨(R u44 Z1838 44),(R Z5568 u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2713 113),Z6260,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z536,Z4167,Z7371,Z536⟩,⟨Z1344,Z5100,Z1344,Z1344⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5698 u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z2969 u60 60),Z6476,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 Z729 16),Z4367,Z7592,(R u16 Z729 16)⟩,⟨(R u29 Z1468 29),(R Z5231 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),(R (R (R Z5824 u39 39) u103 103) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3233 u64 64),Z6719,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,Z6872,(R u65 Z125 65)⟩,⟨(R u93 Z1088 93),(R (R Z4642 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5476,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6124,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3885,Z7165,(R u16 (R u8 Z367 8) 16)⟩,⟨(R u20 Z1206 20),Z4990,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1870 u108 108),Z5602,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2777,Z6358,Z2777,Z2777⟩⟩,⟨⟨Z557,Z4200,Z7504,Z557⟩,⟨Z1369,Z5129,Z1369,Z1369⟩,⟨Z2171,(R (R (R Z5728 u39 39) u103 103) u120 120),Z2171,Z2171⟩,⟨Z2999,Z6520,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z4440 u39 39) u103 103),Z7639,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1492 93),Z5257,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),(R Z5865 u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z6755,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u84 84),Z3739,Z6976,(R (R (R Z193 u66 66) u72 72) u84 84)⟩,⟨Z1127,Z4691,Z1127,Z1127⟩,⟨Z1765,(R (R Z5513 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6170,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z455,(R (R Z4090 u39 39) u103 103),Z7239,Z455⟩,⟨Z1229,(R (R Z5029 u39 39) u103 103),Z1229,Z1229⟩,⟨Z1948,Z5632,Z1948,Z1948⟩,⟨(R (R Z2834 u103 103) u120 120),Z6392,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z580 44),Z4236,Z7533,(R u44 Z580 44)⟩,⟨Z1400,(R (R Z5165 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u44 Z2198 44),(R (R Z5753 u39 39) u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6578,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4500 u120 120),Z7665,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5281 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),Z5984,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3393,Z6800,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,Z6826,(R u65 Z28 65)⟩,⟨Z988,Z4561,Z7719,Z988⟩,⟨(R u29 Z1568 29),(R Z5309 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6032,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z3827,Z7086,(R (R Z295 u66 66) u72 72)⟩,⟨Z1158,Z4920,Z1158,Z1158⟩,⟨(R u44 Z1823 44),(R Z5547 u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2615 113),Z6224,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z507 u66 66),Z4143,Z7326,(R Z507 u66 66)⟩,⟨Z1323,Z5067,Z1323,Z1323⟩,⟨Z1976,Z5670,Z1976,Z1976⟩,⟨Z2893,Z6444,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4343,Z7574,(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1436 u60 60),Z5216,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u44 Z2249 44),(R Z5803 u120 120),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3176,Z6664,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,Z6848,(R u1 Z91 1)⟩,⟨(R u20 Z1005 20),Z4616,Z7784,(R u20 Z1005 20)⟩,⟨(R u128 Z1639 128),Z5449,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2513 113),Z6082,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3873,Z7116,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1193,Z4961,Z1193,Z1193⟩,⟨Z1850,(R Z5577 u120 120),Z1850,Z1850⟩,⟨Z2734,Z6274,Z2734,Z2734⟩⟩,⟨⟨Z542,(R Z4175 u120 120),Z7390,Z542⟩,⟨Z1349,(R (R Z5107 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u109 Z2110 109),Z5715,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2975 124),Z6484,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4391 u39 39) u103 103),Z7606,(R Z772 u80 80)⟩,⟨(R u29 Z1473 29),Z5238,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),(R (R Z5830 u39 39) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3242 128),Z6726,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3677,Z6897,(R u65 Z129 65)⟩,⟨Z1102,(R (R Z4647 u39 39) u103 103),Z1102,Z1102⟩,⟨Z1733,(R (R Z5483 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u49 Z2530 49),Z6134,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4054,Z7207,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1210,Z4997,Z1210,Z1210⟩,⟨(R Z1920 u103 103),(R Z5613 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2781 u120 120),Z6366,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z561,Z4211,Z7509,Z561⟩,⟨Z1380,(R (R Z5140 u39 39) u103 103),Z1380,Z1380⟩,⟨Z2181,Z5733,Z2181,Z2181⟩,⟨(R Z3021 u60 60),Z6536,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4455 u120 120),Z7644,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1496 93),Z5263,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z5956,Z2329,Z2329⟩,⟨Z3320,Z6766,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3767,Z6983,(R u1 Z207 1)⟩,⟨Z1134,Z4702,Z1134,Z1134⟩,⟨Z1789,(R (R Z5524 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2577 49),Z6182,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z475,Z4095,Z7260,Z475⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z5034 u39 39) u103 103),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1954,Z5637,Z1954,Z1954⟩,⟨(R (R Z2838 u103 103) u120 120),Z6406,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4247,Z7540,(R u44 (R u16 Z584 16) 44)⟩,⟨Z1408,(R (R Z5170 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2229,(R (R Z5763 u39 39) u103 103),Z2229,Z2229⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6586,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z908,Z4518,Z7676,Z908⟩,⟨(R u93 Z1529 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),Z5992,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3422,Z6806,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3566,Z6831,(R u65 Z32 65)⟩,⟨(R u20 Z993 20),Z4568,Z7735,(R u20 Z993 20)⟩,⟨(R u93 Z1582 93),Z5425,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6050,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z300,Z3847,Z7091,Z300⟩,⟨Z1171,Z4926,Z1171,Z1171⟩,⟨Z1828,Z5554,Z1828,Z1828⟩,⟨Z2628,Z6242,Z2628,Z2628⟩⟩,⟨⟨Z512,Z4154,Z7341,Z512⟩,⟨Z1330,Z5088,Z1330,Z1330⟩,⟨(R u8 Z2045 8),(R (R Z5682 u39 39) u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2928 113),Z6456,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z684 16),Z4348,Z7579,(R u16 Z684 16)⟩,⟨Z1445,Z5221,Z1445,Z1445⟩,⟨(R u44 Z2260 44),Z5810,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3182 u64 64),Z6680,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,Z6853,(R u1 Z101 1)⟩,⟨(R u20 Z1009 20),(R (R Z4623 u39 39) u103 103),Z7804,(R u20 Z1009 20)⟩,⟨(R u128 Z1650 128),Z5459,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2517 113),Z6092,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3877,Z7131,(R u8 Z359 8)⟩,⟨Z1197,Z4974,Z1197,Z1197⟩,⟨Z1857,Z5588,Z1857,Z1857⟩,⟨Z2749,Z6282,Z2749,Z2749⟩⟩,⟨⟨Z546,Z4184,Z7492,Z546⟩,⟨Z1354,Z5115,Z1354,Z1354⟩,⟨Z2133,Z5719,Z2133,Z2133⟩,⟨(R u124 Z2984 124),Z6500,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4408 u120 120),Z7620,(R u16 Z778 16)⟩,⟨(R u93 Z1484 93),Z5246,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),(R Z5839 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3293 128),Z6736,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3725,Z6954,(R u20 (R u8 Z158 8) 20)⟩,⟨Z1114,(R Z4659 u120 120),Z1114,Z1114⟩,⟨Z1737,Z5494,Z1737,Z1737⟩,⟨(R u113 Z2550 113),Z6146,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,Z4063,Z7221,Z406⟩,⟨(R u20 Z1214 20),(R Z5008 u120 120),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1936,(R Z5621 u120 120),Z1936,Z1936⟩,⟨Z2785,Z6371,Z2785,Z2785⟩⟩,⟨⟨Z565,Z4220,Z7514,Z565⟩,⟨Z1385,Z5147,Z1385,Z1385⟩,⟨(R Z2185 u108 108),(R Z5739 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3029 124),Z6548,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4467,Z7654,(R u16 Z796 16)⟩,⟨Z1500,Z5268,Z1500,Z1500⟩,⟨(R u45 Z2333 45),Z5964,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3328,Z6774,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3795,Z7022,(R u65 Z233 65)⟩,⟨Z1139,(R Z4720 u120 120),Z1139,Z1139⟩,⟨Z1801,Z5530,Z1801,Z1801⟩,⟨(R u49 Z2587 49),Z6188,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z483,(R Z4106 u120 120),Z7281,Z483⟩,⟨(R u93 Z1281 93),(R Z5038 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1962,Z5646,Z1962,Z1962⟩,⟨Z2844,Z6414,Z2844,Z2844⟩⟩,⟨⟨Z599,Z4252,Z7552,Z599⟩,⟨Z1412,(R Z5174 u120 120),Z1412,Z1412⟩,⟨Z2233,(R Z5770 u120 120),Z2233,Z2233⟩,⟨(R u124 Z3093 124),Z6596,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z932 u66 66) u84 84),(R (R Z4523 u39 39) u103 103),Z7683,(R (R Z932 u66 66) u84 84)⟩,⟨(R u93 Z1534 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z6000,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3460,Z6810,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35374 ok35374)
