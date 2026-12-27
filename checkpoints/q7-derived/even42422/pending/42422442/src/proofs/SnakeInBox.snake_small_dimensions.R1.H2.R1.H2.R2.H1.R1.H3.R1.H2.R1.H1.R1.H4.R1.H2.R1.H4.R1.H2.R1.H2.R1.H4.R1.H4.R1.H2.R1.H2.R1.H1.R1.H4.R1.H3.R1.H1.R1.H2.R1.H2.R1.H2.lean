import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s27385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864774695835664408) (lf 57349) (lf 57349)) (node (lf 86441664369572064459407374) (lf 7822284265248361283614) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217821732469624815622) (lf 12349300792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 130857722298476) (lf 1941613) (lf 1941613))) (node (node (lf 684626317392527492) (lf 963886874261880899) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403915789) (lf 963865983540854830) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223437) (lf 138005084799024) (lf 6510223437) (lf 6510223437)) (lf 17114783987)) (node (node (lf 1187857) (lf 9371810759746200797200) (lf 1187857) (lf 1187857)) (node (lf 6936804533563976614036) (lf 123158993305676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167513) (lf 639585917098639368) (lf 5839167513) (lf 5839167513)) (lf 3457297)) (node (node (lf 17044108140551) (lf 7895918118056491204636) (lf 17044108140551) (lf 17044108140551)) (node (lf 12953559213) (lf 1071941932861472780) (lf 12953559213) (lf 12953559213)) (node (lf 827427) (lf 738668407435853838) (lf 827427) (lf 827427)) (lf 3195219))) (node (node (node (lf 7158066364012550996100) (lf 783713201077731358) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 123155906297886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874309) (lf 747687708499165220) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718439) (lf 8707908128071660404772) (lf 17114718439) (lf 17114718439))) (node (node (lf 24740957921293) (lf 5829855753602429288464) (lf 24740957921293) (lf 24740957921293)) (node (lf 91276186993368266130636814) (lf 8265006135112823734324) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7718215763) (lf 1130512371275055172) (lf 7718215763) (lf 7718215763)) (lf 1040507)) (node (node (lf 114908697059465) (lf 7895909108658213191704) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974287171734) (lf 698136016694919176) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810587) (lf 738665108900970504) (lf 1810587) (lf 1810587)) (lf 3408159)) (node (node (lf 10671546503) (lf 810733699665920028) (lf 10671546503) (lf 10671546503)) (node (lf 17114341567) (lf 1130512367651176462) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 91270471270436) (lf 7315726437) (lf 7315726437)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 963864889196724268) (lf 13221601413) (lf 13221601413)) (node (lf 2617548809) (lf 98967589650476) (lf 2617548809) (lf 2617548809)) (node (lf 59928820162573) (lf 137999849750566) (lf 59928820162573) (lf 59928820162573)) (node (lf 130857723298000) (lf 1044936275599491120) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 112710479126669) (lf 7822122127965194256400) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477615) (lf 139650057355316) (lf 4362477615) (lf 4362477615)) (node (lf 134704470319301) (lf 1071965573368102982) (lf 134704470319301) (lf 134704470319301)) (lf 17249067233)) (node (node (lf 29139004465171) (lf 7084333434206809341976) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526425) (lf 1130512367248523272) (lf 12953526425) (lf 12953526425)) (node (lf 14832738461) (lf 9445615746041636225032) (lf 14832738461) (lf 14832738461)) (lf 3162419)) (node (node (lf 84122774184073) (lf 1144000075715379228) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115624304824) (lf 936833944576983060) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 13153894448) (lf 16443547813) (lf 16443547813)) (lf 3252619))) (node (node (node (lf 10134610055) (lf 12886237248) (lf 10134610055) (lf 10134610055)) (node (lf 7046832137) (lf 116559775957036) (lf 7046832137) (lf 7046832137)) (node (lf 8707854107422429315212) (lf 1130537658029604902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547829) (lf 7674737348549831868472) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080497675) (lf 8264916043329066860560) (lf 2080497675) (lf 2080497675)) (node (lf 1482805) (lf 139650862661696) (lf 1482805) (lf 1482805)) (node (lf 7986667543) (lf 1062977065811017832) (lf 7986667543) (lf 7986667543)) (lf 3318163)) (node (node (lf 117108525703317) (lf 954846689523990552) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056383) (lf 738675560435449868) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 129751768203276) (lf 17114587351) (lf 17114587351)) (lf 3293509)) (node (node (lf 1269899) (lf 94568603549726) (lf 1269899) (lf 1269899)) (node (lf 55531042086981) (lf 936833944711200790) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 130855037943876) (lf 16040911047) (lf 16040911047)) (lf 774708755769425936)))) (node (node (node (node (lf 1138821) (lf 963853888912908312) (lf 1138821) (lf 1138821)) (node (lf 999903581552459918) (lf 918821190503039006) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035945575395639430) (lf 13288824902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 135256305746036) (lf 15906726061) (lf 15906726061))) (node (node (lf 83572548509828) (lf 14227767363) (lf 83572548509828) (lf 83572548509828)) (node (lf 130303739076749) (lf 8265060175009817395246) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223377) (lf 882806692436803640) (lf 6510223377) (lf 6510223377)) (lf 17249001705)) (node (node (lf 26939175854089) (lf 7822338300747308433424) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857884217955877012) (lf 123159530176596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510256201) (lf 6051198663690790535176) (lf 6510256201) (lf 6510256201)) (lf 3277077)) (node (node (lf 87421443301523) (lf 7084324429206577840156) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992669) (lf 1130485979371716622) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 107762072190996) (lf 1892581) (lf 1892581)) (lf 3277145))) (node (node (node (lf 4630585349) (lf 954849988058832926) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 7527055302971760164908) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 1130504672546062372) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144045712696983726) (lf 882796790993518630) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 81000834017446539126980612) (lf 7084234350616960499728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 1008905279020531764) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309199059) (lf 1130531062973005892) (lf 16309199059) (lf 16309199059)) (lf 70927023792239)) (node (node (lf 936828446616682632) (lf 7084261376612771282968) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953542169) (lf 16845438984) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 7674593206973476683784) (lf 1826971) (lf 1826971)) (lf 3195173)) (node (node (lf 7895918115861830975622) (lf 8264952078723155656732) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226783) (lf 1130531059349127182) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 114360215797796) (lf 7315693637) (lf 7315693637)) (lf 3211625))) (node (node (node (lf 1006706695) (lf 864786790463569966) (lf 1006706695) (lf 1006706695)) (node (lf 7046832167) (lf 8265006130714777223212) (lf 7046832167) (lf 7046832167)) (node (lf 12249124497688531386380) (lf 1130511269750145062) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1990771) (lf 936856480001851440) (lf 1990771) (lf 1990771))) (node (node (lf 112711552835717) (lf 6420178585559972954128) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702993) (lf 7822338327135587500096) (lf 3288702993) (lf 3288702993)) (node (lf 134704470204565) (lf 1130538759688732742) (lf 134704470204565) (lf 134704470204565)) (lf 141304358772929)) (node (node (lf 46732801155093) (lf 7895990173451506008088) (lf 46732801155093) (lf 46732801155093)) (node (lf 1007679) (lf 1130531058946473992) (lf 1007679) (lf 1007679)) (node (lf 794719) (lf 8560226073697495678984) (lf 794719) (lf 794719)) (lf 3506491)) (node (node (lf 828746454143238280) (lf 116558702215196) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441922744) (lf 1071941933398343700) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449944167) (lf 15838576688) (lf 7449944167) (lf 7449944167)) (lf 3219847))) (node (node (node (lf 13355901063) (lf 112155286896675) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 9371954890327439704108) (lf 3154485291) (lf 3154485291)) (node (lf 7449747527) (lf 138001863180336) (lf 7449747527) (lf 7449747527)) (node (lf 2023543) (lf 9445624786226239815748) (lf 2023543) (lf 2023543))) (node (node (lf 87420906365067) (lf 783705504831881232) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864341) (lf 1008922871206674504) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 1130537662458789992) (lf 135804116164807) (lf 135804116164807)) (lf 3514795)) (node (node (lf 99516339626117) (lf 112160387203096) (lf 99516339626117) (lf 99516339626117)) (node (lf 1400987) (lf 85221546786828) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 6789140486433576091660) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 1279055281468424212) (lf 7822203200455068467230) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 97926681079912863791333380) (lf 1071941933532561430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 114362497499206) (lf 15503777959) (lf 15503777959)) (lf 864770297789153296)))) (node (node (node (node (lf 1138823) (lf 711654507528044572) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 1144001175227007006) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 15570526312) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 8560036937906308562980) (lf 15906480301) (lf 15906480301))) (node (node (lf 9597722763) (lf 14362001475) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674252) (lf 116559910174766) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750363153) (lf 936849887965347896) (lf 53331750363153) (lf 53331750363153)) (lf 16443580601)) (node (node (lf 44533509398537) (lf 9371900831738748370960) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577405095) (lf 9371954913417183887446) (lf 16577405095) (lf 16577405095)) (node (lf 1549291054145634328) (lf 9127198728) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3424537)) (node (node (lf 10671562903) (lf 94568469331996) (lf 10671562903) (lf 10671562903)) (node (lf 4362592287) (lf 747682759824424974) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 140747421515796) (lf 1925351) (lf 1925351)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 1144001175226966046) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682161262724) (lf 95669054717996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028745) (lf 1044925283906158628) (lf 7047028745) (lf 7047028745)) (node (lf 17248936169) (lf 7231952430489609371686) (lf 17248936169) (lf 17248936169))) (node (node (lf 112709673787531) (lf 9371630615761105649680) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260774) (lf 112162266251316) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 1130534361507938372) (lf 1744981) (lf 1744981)) (lf 9445881521099734106334)) (node (node (lf 1204243) (lf 6420241640352802766872) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 1130494775062216712) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 936823494652854280) (lf 2056395) (lf 2056395)) (lf 3457325)) (node (node (lf 1677910037) (lf 7527136358968959959068) (lf 1677910037) (lf 1677910037)) (node (lf 70922862534705) (lf 1130538755930636302) (lf 70922862534705) (lf 70922862534705)) (node (lf 6778560549) (lf 135250937036836) (lf 6778560549) (lf 6778560549)) (lf 3309933))) (node (node (node (lf 1543626759) (lf 963869287243235380) (lf 1543626759) (lf 1543626759)) (node (lf 3825606693) (lf 1008900880974020652) (lf 3825606693) (lf 3825606693)) (node (lf 130306155323589) (lf 1130517866820010022) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880243) (lf 1044943972181000240) (lf 16577880243) (lf 16577880243))) (node (node (lf 7527046280383705464964) (lf 86871082516496) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 7896161332227578953792) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 1062963871671484496) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17248821441)) (node (node (lf 86321931657363) (lf 8264952076524132401176) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564861) (lf 1130537656016338952) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 82472767504396) (lf 8523604055) (lf 8523604055)) (lf 3473729)) (node (node (lf 101165338640520) (lf 139648446742556) (lf 101165338640520) (lf 101165338640520)) (node (lf 614467) (lf 747682760361295894) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 107764488110136) (lf 7986864231) (lf 7986864231)) (lf 3408255))) (node (node (node (lf 1677860873) (lf 117653516124227) (lf 1677860873) (lf 1677860873)) (node (lf 11745452171) (lf 864786790799114286) (lf 11745452171) (lf 11745452171)) (node (lf 7449665551) (lf 138002668585008) (lf 7449665551) (lf 7449665551)) (node (lf 16577880279) (lf 8560226107782356140102) (lf 16577880279) (lf 16577880279))) (node (node (lf 96217938927759) (lf 7527082309176361648144) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973740197) (lf 14362001480) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951430) (lf 1099009161364930670) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227913)) (node (node (lf 6641530511650192507012) (lf 123155503644696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548349) (lf 891797947766325260) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 9529851918) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391821)) (node (node (lf 990878240020267148) (lf 9371729702649489375262) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 11007123492) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908967) (lf 135253218738246) (lf 1908967) (lf 1908967)) (lf 954842291477438480)))) (node (node (node (node (lf 1204363) (lf 10940022812) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 7896161313535881281566) (lf 1400995) (lf 1400995)) (node (lf 7047028807) (lf 15973179502) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 1062939679261065252) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 15033983072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 123156980039726) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 1071957876786708536) (lf 14027432081) (lf 14027432081)) (lf 140753999134904)) (node (node (lf 10035389090457605750792) (lf 6346382606463792283672) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 855785096216887446) (lf 108862054031430) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1827037) (lf 127552476479496) (lf 1827037) (lf 1827037)) (lf 3473693)) (node (node (lf 14429659287) (lf 7527055294175667142684) (lf 14429659287) (lf 14429659287)) (node (lf 8523341855) (lf 828747553117241358) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 108861718052886) (lf 1990891) (lf 1990891)) (lf 3408225))) (node (node (node (lf 11074084997) (lf 864785697394393132) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 7527082324569524437036) (lf 15503581351) (lf 15503581351)) (node (lf 1053954476615417994) (lf 1130537657895387172) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906709713) (lf 9445831935316424818726) (lf 15906709713) (lf 15906709713))) (node (node (lf 86321394720901) (lf 6641530507245635469328) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 8265105214304626065460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852433477) (lf 1130517868967493702) (lf 7852433477) (lf 7852433477)) (lf 9408965512754617893054)) (node (node (lf 14161191059) (lf 7895981166252251250712) (lf 14161191059) (lf 14161191059)) (node (lf 1515673) (lf 1130504670667014152) (lf 1515673) (lf 1515673)) (node (lf 15101305037) (lf 7674674271766769500168) (lf 15101305037) (lf 15101305037)) (lf 3506479)) (node (node (lf 1677893641) (lf 105563585773596) (lf 1677893641) (lf 1677893641)) (node (lf 11806492703664705601584) (lf 828747553519894548) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16443613413) (lf 127554489745446) (lf 16443613413) (lf 16443613413)) (lf 3195253))) (node (node (node (lf 9597689991) (lf 105557948653632) (lf 9597689991) (lf 9597689991)) (node (lf 7046897701) (lf 7896125292435443646508) (lf 7046897701) (lf 7046897701)) (node (lf 8707854109071898132676) (lf 1130533259983028262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662549) (lf 1153055653616320560) (lf 16443662549) (lf 16443662549))) (node (node (lf 1171471) (lf 7084324422609508073488) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 8265105220901695832128) (lf 12148170899) (lf 12148170899)) (node (lf 7986667603) (lf 1130537660848177232) (lf 7986667603) (lf 7986667603)) (lf 3219847)) (node (node (lf 117108525670547) (lf 7822284261949826400280) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056381) (lf 698136016963354636) (lf 2056381) (lf 2056381)) (node (lf 8523603999) (lf 101164465455116) (lf 8523603999) (lf 8523603999)) (lf 3178821)) (node (node (lf 253979) (lf 774706002158518302) (lf 253979) (lf 253979)) (node (lf 1663171) (lf 828747553654112278) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 135252279214136) (lf 16040927463) (lf 16040927463)) (lf 684626312694005776))) (node (node (node (lf 79791760533807327459983364) (lf 954875276826345539) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 105564793733166) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920488879407022094) (lf 138004547862576) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 2089207)) (node (node (lf 783705509597364358) (lf 7527136352371890192400) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973625493) (lf 17046683720) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553853078) (lf 7231754255613330292744) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3244301)) (node (node (lf 7822230220957683957892) (lf 6641539521041959993372) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 1044920335097200652) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668560) (lf 127552879132686) (lf 140752589668560) (lf 140752589668560)) (lf 3408207)) (node (node (lf 1302559) (lf 7896017198347805163550) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 393243) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 140751448047696) (lf 16040960235) (lf 16040960235)) (lf 1144003925214478352))))) (node (node (node (node (node (lf 155655) (lf 89620398800920) (lf 155655) (lf 155655)) (node (lf 855771350710796430) (lf 8265006123018195828766) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 126458200121538) (lf 16845832248) (lf 126458200121538) (lf 126458200121538)) (node (lf 59930162339885) (lf 135255768875116) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 79174032212100) (lf 963886881576763476) (lf 79174032212100) (lf 79174032212100)) (node (lf 90671650296583557193433100) (lf 11677532206) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436448785) (lf 135250333057072) (lf 5436448785) (lf 5436448785)) (lf 17114783975)) (node (node (lf 9346855575561) (lf 918813493921644560) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 139651667968076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272585) (lf 7231763262812585050120) (lf 6510272585) (lf 6510272585)) (lf 3490065)) (node (node (lf 47830836387863) (lf 86871887822876) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559197) (lf 1130534357749841932) (lf 12953559197) (lf 12953559197)) (node (lf 876647) (lf 747675606690611214) (lf 876647) (lf 876647)) (lf 3342675))) (node (node (node (lf 1089541) (lf 864777994370547742) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 9371954882630858309662) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 90170355744804) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 9445777891021384646692) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143965709) (lf 6346364587667236257808) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 105565196386356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5704933395) (lf 936856485035114564) (lf 5704933395) (lf 5704933395)) (lf 2089211)) (node (node (lf 114908697043081) (lf 85772107743256) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107989973884518550) (lf 1130481580922486792) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1827027) (lf 9445471630853560107016) (lf 1827027) (lf 1827027)) (lf 3473695)) (node (node (lf 118208171532423) (lf 7527082315773431414812) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564847) (lf 936833944174329870) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 11006246948) (lf 7852597349) (lf 7852597349)) (lf 3162467))) (node (node (node (lf 11074183301) (lf 11544059948) (lf 11074183301) (lf 11074183301)) (node (lf 7046750245) (lf 9371756731943835041836) (lf 7046750245) (lf 7046750245)) (node (lf 59928551661581) (lf 828753601303609382) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753462198480) (lf 1062950674377408560) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 112711552868493) (lf 85771570872336) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719377) (lf 954868679756546112) (lf 3288719377) (lf 3288719377)) (node (lf 117112149942421) (lf 1130534361642156102) (lf 117112149942421) (lf 117112149942421)) (lf 17249067201)) (node (node (lf 46731190509587) (lf 783709902878392344) (lf 46731190509587) (lf 46731190509587)) (node (lf 516157) (lf 936833943771676680) (lf 516157) (lf 516157)) (node (lf 1008927826794610844) (lf 7674737322161552801800) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3424565)) (node (node (lf 101715094462613) (lf 7822338307344378200092) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231151800) (lf 1130517865612050452) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 13288128560) (lf 15369543845) (lf 15369543845)) (lf 3277175))) (node (node (node (lf 11208351879) (lf 12885450816) (lf 11208351879) (lf 11208351879)) (node (lf 7046897673) (lf 9371900847131911159852) (lf 7046897673) (lf 7046897673)) (node (lf 8707854109071898083468) (lf 101165472088112) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443416757) (lf 8707908139066776682552) (lf 16443416757) (lf 16443416757))) (node (node (lf 25840603750407) (lf 94567664025616) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638579221) (lf 13690830920) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 1130533264412213352) (lf 47834326425623) (lf 47834326425623)) (lf 3326211)) (node (node (lf 99516071190661) (lf 10201137176) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466539) (lf 1130493675819008012) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 130851279847436) (lf 14967038111) (lf 14967038111)) (lf 3342661)) (node (node (lf 33537050976269) (lf 9371720695450234617886) (lf 33537050976269) (lf 33537050976269)) (node (lf 46734412128261) (lf 1130517865746268182) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911015) (lf 134153572876356) (lf 16040911015) (lf 16040911015)) (lf 783715955024183312)))) (node (node (node (node (lf 1204357) (lf 10200834072) (lf 1204357) (lf 1204357)) (node (lf 8191210140077751713934) (lf 954849988058873886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453701) (lf 16845946950) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307900154029) (lf 140753863966836) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1006739467) (lf 14228676692) (lf 1006739467) (lf 1006739467)) (node (lf 846771849111306380) (lf 112161863598126) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 1130511270958104632) (lf 53331750395977) (lf 53331750395977)) (lf 16577798329)) (node (node (lf 44533509398543) (lf 112159850332176) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424645268) (lf 9371954912317672259668) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510256153) (lf 82472499068936) (lf 6510256153) (lf 6510256153)) (lf 3326229)) (node (node (lf 10268893331) (lf 7527046286976412385308) (lf 10268893331) (lf 10268893331)) (node (lf 864795044384964764) (lf 10403037198) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925349) (lf 130851816718356) (lf 1925349) (lf 1925349)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 10940039198) (lf 1409392645) (lf 1409392645)) (node (lf 810742502000967812) (lf 7822203208151649861676) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7047094345) (lf 882795697320525860) (lf 7047094345) (lf 7047094345)) (node (lf 16040960233) (lf 936839987327270950) (lf 16040960233) (lf 16040960233))) (node (node (lf 81000834017453136398098436) (lf 7526956208386795044880) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384971407) (lf 12080185396) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 1062957274601717828) (lf 14295916691) (lf 14295916691)) (lf 115457138711704186634616894)) (node (node (lf 114358941237388) (lf 7895918115857467949080) (lf 114358941237388) (lf 114358941237388)) (node (lf 3825639449) (lf 738675560167014408) (lf 3825639449) (lf 3825639449)) (node (lf 1728715) (lf 9445480638052814864392) (lf 1728715) (lf 1728715)) (lf 3326245)) (node (node (lf 1253401) (lf 98966515908636) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 1130533258372415502) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 127554355527716) (lf 7315693605) (lf 7315693605)) (lf 3309929))) (node (node (node (lf 1543577607) (lf 11677319203) (lf 1543577607) (lf 1543577607)) (node (lf 3825524745) (lf 105564659515436) (lf 3825524745) (lf 3825524745)) (node (lf 114912724082829) (lf 891803996086911014) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986913395) (lf 1044942872669356080) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552966797) (lf 7084261372214724771856) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 8265060184905422045248) (lf 35737416605713) (lf 35737416605713)) (node (lf 1098999269653364932) (lf 1153059506604736582) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2105569)) (node (node (lf 29139004465157) (lf 95667712540696) (lf 29139004465157) (lf 29139004465157)) (node (lf 417835) (lf 1130533257969762312) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 9445777875628221857800) (lf 8523620447) (lf 8523620447)) (lf 3350935)) (node (node (lf 84122707067016) (lf 9371900838335818137628) (lf 84122707067016) (lf 84122707067016)) (node (lf 140750441906360) (lf 1130534358286712852) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986815079) (lf 15972810800) (lf 7986815079) (lf 7986815079)) (lf 3416479))) (node (node (node (lf 13356032135) (lf 112155286896707) (lf 13356032135) (lf 13356032135)) (node (lf 11745468587) (lf 139649520484396) (lf 11745468587) (lf 11745468587)) (node (lf 5436399631) (lf 108862053597232) (lf 5436399631) (lf 5436399631)) (node (lf 13798732086116386390102) (lf 8560226106682844512324) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 96216999387275) (lf 8264925050528321617936) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 14227767368) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 1130538761970434152) (lf 135804653068487) (lf 135804653068487)) (lf 3547567)) (node (node (lf 117108525670533) (lf 9371864807339775852568) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056363) (lf 137998104920076) (lf 2056363) (lf 2056363)) (node (lf 8657838161) (lf 828739301008605196) (lf 8657838161) (lf 8657838161)) (lf 3293511)) (node (node (lf 1279055281468424204) (lf 7895990176750040891422) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 97926681115941660810297348) (lf 1130534358420930582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 127556637229126) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 79169669586960)))) (node (node (node (node (lf 1204359) (lf 85766739353628) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 7822338308443889827870) (lf 417827) (lf 417827)) (node (lf 5436416071) (lf 16846225512) (lf 5436416071) (lf 5436416071)) (node (lf 1067481769849749676) (lf 9445480653445977653284) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624254603) (lf 1144031966183538774) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 9371900848231422787630) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632368042000) (lf 1130517868027969592) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 17248886969)) (node (node (lf 10035244958226898321416) (lf 117657408552976) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16577405079) (lf 139652339056726) (lf 16577405079) (lf 16577405079)) (node (lf 1549285556453179416) (lf 101164197019656) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3375389)) (node (node (lf 118208171548823) (lf 9371720694350722990108) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523358271) (lf 1130494775464869902) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 6125057704176870785044) (lf 1990887) (lf 1990887)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 783720904101576748) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 9371729710346070769708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 630859) (lf 1062939682415673380) (lf 630859) (lf 630859)) (node (lf 16040927441) (lf 7674674288259443916838) (lf 16040927441) (lf 16040927441))) (node (node (lf 95118293049483) (lf 5829873768000938803216) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071952929991475342) (lf 9371864822732938641460) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5704933445) (lf 1130537660042870852) (lf 5704933445) (lf 5704933445)) (lf 9445881521099734106302)) (node (node (lf 1543675923) (lf 6641602569237720039448) (lf 1543675923) (lf 1543675923)) (node (lf 1515701) (lf 85221278351368) (lf 1515701) (lf 1515701)) (node (lf 1663131) (lf 1044909887320358920) (lf 1663131) (lf 1663131)) (lf 3506477)) (node (node (lf 1677910025) (lf 7822284264148849655836) (lf 1677910025) (lf 1677910025)) (node (lf 11806208975238779568176) (lf 1130493676355878932) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 140748495257636) (lf 15906709733) (lf 15906709733)) (lf 3342701))) (node (node (node (lf 2617368583) (lf 12080930868) (lf 2617368583) (lf 2617368583)) (node (lf 3288637449) (lf 11543314476) (lf 3288637449) (lf 3288637449)) (node (lf 114912724033677) (lf 1044926383417786406) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056519836713138) (lf 1153030364848504880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7527046286980976582794) (lf 9371657637358869921808) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7717953587) (lf 8265096213702441074752) (lf 7717953587) (lf 7717953587)) (node (lf 9003002017000365523092) (lf 1130533262801600592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371)) (node (node (lf 99516071190675) (lf 98966247473176) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548467) (lf 1107970729612066824) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 90169349013516) (lf 6376054815) (lf 6376054815)) (lf 3506497)) (node (node (lf 101165338624136) (lf 6420241643651337650206) (lf 101165338624136) (lf 101165338624136)) (node (lf 680003) (lf 1130494776001740822) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 108863999754296) (lf 7449927751) (lf 7449927751)) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 1335368) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772016811) (lf 7527136368864564609070) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879407054918) (lf 127553751547952) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2023667) (lf 9445669823322025230406) (lf 2023667) (lf 2023667))) (node (node (lf 96217938911371) (lf 7822230214356251344912) (lf 96217938911371) (lf 96217938911371)) (node (lf 99517816152213) (lf 1144031961552699464) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917328870719638) (lf 5460866824533992112136) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326217)) (node (node (lf 7822122132367603810436) (lf 139648178307096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575925) (lf 1130512367516958732) (lf 4362575925) (lf 4362575925)) (node (lf 123709958095056) (lf 101164599672846) (lf 123709958095056) (lf 123709958095056)) (lf 3457357)) (node (node (lf 990895282651873428) (lf 810734799177547806) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026937276964839618) (lf 16845668388) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1908965) (lf 140750776959046) (lf 1908965) (lf 1908965)) (lf 963849490866397200)))) (node (node (node (node (lf 1335435) (lf 10469531676) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 116558836432926) (lf 1466531) (lf 1466531)) (node (lf 4899528713) (lf 16846274670) (lf 4899528713) (lf 4899528713)) (node (lf 8523735087) (lf 1153011673150652452) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 17046986878) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 9371954891426951331886) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101206673) (lf 1130534360702631992) (lf 15101206673) (lf 15101206673)) (lf 135256306679992)) (node (node (lf 10035389090457605734408) (lf 6420169582758764707864) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1107989974287270054) (lf 130852286586990) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1810643) (lf 130851011411976) (lf 1810643) (lf 1810643)) (lf 3490077)) (node (node (lf 10671546515) (lf 7822203199355556839452) (lf 10671546515) (lf 10671546515)) (node (lf 1581247) (lf 1130504671069667342) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 130851950936086) (lf 1925283) (lf 1925283)) (lf 3473761))) (node (node (node (lf 13221568645) (lf 918828887084204067) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 7822230229749414133804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1107975678689460260) (lf 1679437) (lf 1679437)) (node (lf 17248919761) (lf 882806686598234160) (lf 17248919761) (lf 17248919761))) (node (node (lf 95117487743109) (lf 7084252365015470014480) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719405) (lf 117659824472116) (lf 3288719405) (lf 3288719405)) (node (lf 5704818709) (lf 1044943975603830854) (lf 5704818709) (lf 5704818709)) (lf 2105473)) (node (node (lf 14161207443) (lf 8264916047727113371672) (lf 14161207443) (lf 14161207443)) (node (lf 106115288703129) (lf 882790748243132424) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101304989) (lf 7305793433487435923464) (lf 15101304989) (lf 15101304989)) (lf 3522863)) (node (node (lf 3825410069) (lf 9371810766343270563868) (lf 3825410069) (lf 3825410069)) (node (lf 11806492703664705568816) (lf 1130504671472320532) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15906676933) (lf 135251071254566) (lf 15906676933) (lf 15906676933)) (lf 3309941))) (node (node (node (lf 10134560903) (lf 107215269199936) (lf 10134560903) (lf 10134560903)) (node (lf 7046733833) (lf 112161729380396) (lf 7046733833) (lf 7046733833)) (node (lf 8117504253868195217548) (lf 1071947981182058534) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662517) (lf 1153056753127964720) (lf 16443662517) (lf 16443662517))) (node (node (lf 25840603766799) (lf 774698305577123856) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308936883) (lf 117660629778496) (lf 16308936883) (lf 16308936883)) (node (lf 5839151127) (lf 1107999867945271376) (lf 5839151127) (lf 5839151127)) (lf 3260675)) (node (node (lf 117110136283283) (lf 8265006119719660945432) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 1130481581190922252) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 108861046964236) (lf 15101321431) (lf 15101321431)) (lf 3195205)) (node (node (lf 1286299) (lf 7527046288075924013086) (lf 1286299) (lf 1286299)) (node (lf 1613893) (lf 1130504671606538262) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 108864805060676) (lf 16577798375) (lf 16577798375)) (lf 702640711203520528))) (node (node (node (lf 84122371432583) (lf 963882476215304259) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055082509) (lf 9371810776238875213870) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879004368910) (lf 130852286480432) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 16577781975)) (node (node (lf 783713206245908618) (lf 7822284257551779889168) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702591025317) (lf 116561923440716) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 7305541231908302716936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293453)) (node (node (lf 7822230220957885309060) (lf 7084261378811794538524) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074909) (lf 1130531059214909452) (lf 4094074909) (lf 4094074909)) (node (lf 140752589652176) (lf 129751902421006) (lf 140752589652176) (lf 140752589652176)) (lf 3457359)) (node (node (lf 10551960965571011592206) (lf 8264952079822667284510) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 1269808) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943819) (lf 130857453863016) (lf 16040943819) (lf 16040943819)) (lf 1143993478645571600))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 83567716098072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 105563719991326) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117661100425350) (lf 13154607172) (lf 117661100425350) (lf 117661100425350)) (node (lf 13429720636300764741676) (lf 134156391448686) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 83572078723204) (lf 1008922877850550356) (lf 83572078723204) (lf 83572078723204)) (node (lf 90673421184014633310388236) (lf 1144009971320029230) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6510223433) (lf 140747891277872) (lf 6510223433) (lf 6510223433)) (lf 17114783959)) (node (node (lf 26939175854093) (lf 1008885487811231760) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759956) (lf 8265105231896812109908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272537) (lf 8559928836122088685576) (lf 6510272537) (lf 6510272537)) (lf 3522833)) (node (node (lf 10256524826167014998022) (lf 9371657643955939688476) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685058221) (lf 698139315632504846) (lf 12685058221) (lf 12685058221)) (node (lf 942183) (lf 82473304375316) (lf 942183) (lf 942183)) (lf 3178841))) (node (node (node (lf 872488965) (lf 86866250981406) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 139648580960286) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028805) (lf 137999715532836) (lf 7047028805) (lf 7047028805)) (node (lf 17114718383) (lf 9445831934216913190948) (lf 17114718383) (lf 17114718383))) (node (node (lf 42334217707533) (lf 6420151563962208682000) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 918833285130944564) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438002440724053245970) (lf 1130517868833275972) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2056435)) (node (node (lf 79724123619464) (lf 9371648634557661675544) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515577) (lf 698140414741495816) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 747672308155727880) (lf 1827019) (lf 1827019)) (lf 3490079)) (node (node (lf 14429708439) (lf 7822230220953321111580) (lf 14429708439) (lf 14429708439)) (node (lf 1564831) (lf 1130517865209397262) (lf 1564831) (lf 1564831)) (node (lf 7047258181) (lf 101166076067876) (lf 7047258181) (lf 7047258181)) (lf 3195235))) (node (node (node (lf 13221666949) (lf 13087637548) (lf 13221666949) (lf 13221666949)) (node (lf 3825606695) (lf 7527136367765052981292) (lf 3825606695) (lf 3825606695)) (node (lf 12249124497688531386436) (lf 1130504672680280102) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140753462165712) (lf 1153022668266995760) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 95118293049477) (lf 9371648630159615164432) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622097) (lf 12885491776) (lf 35737416622097) (lf 35737416622097)) (node (lf 134705007206597) (lf 1098987171132375110) (lf 134705007206597) (lf 134705007206597)) (lf 17249067233)) (node (node (lf 29139004497941) (lf 7527055291976643887128) (lf 29139004497941) (lf 29139004497941)) (node (lf 499755) (lf 1130517864806744072) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 8560181037701221892104) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 101715094462601) (lf 112160655638556) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620231151800) (lf 1044920335634071572) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 13959299120) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 13087801408) (lf 13355835527) (lf 13355835527)) (node (lf 10920724719606016802824) (lf 117659287601196) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 7449747531) (lf 138001057775664) (lf 7449747531) (lf 7449747531)) (node (lf 134705544077493) (lf 7674737355146901635140) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2080497671) (lf 9371720687753653223440) (lf 2080497671) (lf 2080497671)) (node (lf 31339638464533) (lf 1144026463994478664) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003799) (lf 1071984265065775208) (lf 65426781003799) (lf 65426781003799)) (lf 3350935)) (node (node (lf 117108257235077) (lf 1143997876692123672) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466523) (lf 747682759690207244) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 135249326424076) (lf 17114587295) (lf 17114587295)) (lf 3162439)) (node (node (lf 10478020865789331144716) (lf 7084333437505344225310) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681115943860034904130) (lf 1044920335768289302) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781959) (lf 135253084520516) (lf 16577781959) (lf 16577781959)) (lf 783705504496336912)))) (node (node (node (node (lf 1335429) (lf 10939990040) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 963857187447832606) (lf 303139) (lf 303139)) (node (lf 4899528773) (lf 13959913552) (lf 4899528773) (lf 4899528773)) (node (lf 15906676941) (lf 747687701318516772) (lf 15906676941) (lf 15906676941))) (node (node (lf 2885787659) (lf 1008923977362178134) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763674276) (lf 7896161322331974303790) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388905489) (lf 891813891691561016) (lf 44535388905489) (lf 44535388905489)) (lf 17248985321)) (node (node (lf 26939175837705) (lf 9371864802941729341456) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819308695) (lf 139652204838996) (lf 12819308695) (lf 12819308695)) (node (lf 5704851481) (lf 90169080578056) (lf 5704851481) (lf 5704851481)) (lf 3162391)) (node (node (lf 118207768879251) (lf 7822194192156302082076) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 16845488142) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 134150351650836) (lf 1876163) (lf 1876163)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 10603749406) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631049378) (lf 7895990184446622285868) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436416009) (lf 891802896575283236) (lf 5436416009) (lf 5436416009)) (node (lf 17248936173) (lf 1044926379994775590) (lf 17248936173) (lf 17248936173))) (node (node (lf 86321394720907) (lf 7822104113566684741648) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384938639) (lf 1144013269854912564) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 1130533261996294212) (lf 16309215443) (lf 16309215443)) (lf 115457138711704186097745982)) (node (node (lf 114358941237384) (lf 86871619387416) (lf 114358941237384) (lf 114358941237384)) (node (lf 4362543129) (lf 1130493675550572552) (lf 4362543129) (lf 4362543129)) (node (lf 2056403) (lf 882780298319101960) (lf 2056403) (lf 2056403)) (lf 3457321)) (node (node (lf 13745439023113) (lf 9371756723147742019612) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 1071941932995690510) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 129753378816036) (lf 7852564549) (lf 7852564549)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 11678277678) (lf 2617319431) (lf 2617319431)) (node (lf 7046897703) (lf 9371810775139363586092) (lf 7046897703) (lf 7046897703)) (node (lf 112713566560397) (lf 1130512369261789222) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896979) (lf 1153029265336860720) (lf 7986896979) (lf 7986896979))) (node (node (lf 6346382602072256233604) (lf 7526983229984559317008) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477585) (lf 112163071557696) (lf 4362477585) (lf 4362477585)) (node (lf 990909030104334484) (lf 1044949473161969744) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105537)) (node (node (lf 46732801187861) (lf 9371729699350954491928) (lf 46732801187861) (lf 46732801187861)) (node (lf 352283) (lf 1071941932593037320) (lf 352283) (lf 352283)) (node (lf 6510338079) (lf 78074720927756) (lf 6510338079) (lf 6510338079)) (lf 3375425)) (node (node (lf 101165338640532) (lf 117658213859356) (lf 101165338640532) (lf 101165338640532)) (node (lf 565315) (lf 1130537656821645332) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 16509747248) (lf 7047274567) (lf 7047274567)) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 112163272884296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 8264952088618760306734) (lf 11611234443) (lf 11611234443)) (node (lf 7449747471) (lf 138001997414448) (lf 7449747471) (lf 7449747471)) (node (lf 1684411689229664342) (lf 9445669822222513602628) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 87420906365063) (lf 95667175669776) (lf 87420906365063) (lf 87420906365063)) (node (lf 93089501971846011145191444) (lf 1144030862041055304) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976533143) (lf 1071986464089030764) (lf 122609976533143) (lf 122609976533143)) (lf 3178761)) (node (node (lf 117110136348821) (lf 116558433779736) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056347) (lf 828747552983023628) (lf 2056347) (lf 2056347)) (node (lf 1585337444088922192) (lf 8707691942095406694412) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3342663)) (node (node (lf 103914386137229) (lf 8264925058224903012382) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115943859833552900) (lf 1130537656955863062) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 129755660517446) (lf 1908841) (lf 1908841)) (lf 918813493921603600)))) (node (node (node (node (lf 1335431) (lf 954848888547205148) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 112160789856286) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 15838961772) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 828752495148138532) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 15033720928) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763625100) (lf 117659421818926) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206733) (lf 1044936279022436408) (lf 15101206733) (lf 15101206733)) (lf 140753999134952)) (node (node (lf 10035389073414974177288) (lf 123154966773776) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16577355927) (lf 139653010145376) (lf 16577355927) (lf 16577355927)) (node (lf 1549291054011318296) (lf 107761266884616) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3391773)) (node (node (lf 10268893319) (lf 7084333436405832597532) (lf 10268893319) (lf 10268893319)) (node (lf 4228243487) (lf 85221681004558) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 738671705970737172) (lf 1892547) (lf 1892547)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 878297596391964716) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 7084360466799689891884) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 1130533259848810532) (lf 15772262603) (lf 15772262603)) (node (lf 17248936145) (lf 8560118003799113007142) (lf 17248936145) (lf 17248936145))) (node (node (lf 112710479093899) (lf 6346382602065745772560) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664260750) (lf 7896161325630509187124) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933397) (lf 1130538759554515012) (lf 5704933397) (lf 5704933397)) (lf 9445881521099733975230)) (node (node (lf 5570224147) (lf 7084324427007554584600) (lf 5570224147) (lf 5570224147)) (node (lf 12953526425) (lf 137997836484616) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 1152996279987863560) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359023)) (node (node (lf 3825410071) (lf 7896071240443822080028) (lf 3825410071) (lf 3825410071)) (node (lf 96718788228421268288241712) (lf 747682760227078164) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241477) (lf 11140464678) (lf 15638241477) (lf 15638241477)) (lf 3285391))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (node (lf 7046832165) (lf 1144008871808401452) (lf 7046832165) (lf 7046832165)) (node (lf 121509793800333) (lf 1130531060959739942) (lf 121509793800333) (lf 121509793800333)) (node (lf 1675403390463279188) (lf 1062977062656868400) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 7527046286980775231620) (lf 6420241635954756255760) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11289920812058490978322) (lf 116561118134336) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1098999269653250196) (lf 1071971070926241872) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3187075)) (node (node (lf 117108257235091) (lf 864774696171208728) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548459) (lf 1130538755527983112) (lf 1548459) (lf 1548459)) (node (lf 1040479) (lf 91268860657676) (lf 1040479) (lf 1040479)) (lf 3522881)) (node (node (lf 1269787) (lf 6641602572536254922782) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 85222217875478) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 127555697705016) (lf 7986798663) (lf 7986798663)) (lf 3506559))) (node (node (node (lf 4899086345) (lf 589891) (lf 4899086345) (lf 4899086345)) (node (lf 8633859947400709554314) (lf 7822284274044454305838) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322848423588385046542) (lf 138004279394352) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17114783975) (lf 9445777909713082318918) (lf 17114783975) (lf 17114783975))) (node (node (lf 96217938911367) (lf 98965710602256) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573477) (lf 15033172040) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553951382) (lf 76974940848136) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178765)) (node (node (lf 7822230220957885309074) (lf 6346391615862070296604) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575917) (lf 936833944040112140) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668572) (lf 107761669537806) (lf 140752589668572) (lf 140752589668572)) (lf 3539277)) (node (node (lf 990895282651873420) (lf 7527082316872943042590) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 954875284410613892) (lf 11141341222) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925227) (lf 130855843250256) (lf 1925227) (lf 1925227)) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 774708756708950046) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 9371900839435329765406) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 16510050422) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718443) (lf 8560118002699601379364) (lf 17114718443) (lf 17114718443))) (node (node (lf 24740957888523) (lf 17046683715) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026184060943) (lf 139649654702126) (lf 61026184060943) (lf 61026184060943)) (node (lf 123159329734800) (lf 1130537659237564472) (lf 123159329734800) (lf 123159329734800)) (lf 140753999036600)) (node (node (lf 79724190736521) (lf 6641530511643681980440) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287270038) (lf 698134917183275016) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1810635) (lf 135249057988616) (lf 1810635) (lf 1810635)) (lf 3522845)) (node (node (lf 118208171532435) (lf 95667980976156) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575599) (lf 882790748645785614) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 135249997512726) (lf 1990819) (lf 1990819)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 918828892922937388) (lf 10000375941) (lf 10000375941)) (node (lf 3288653861) (lf 7896017206044386557996) (lf 3288653861) (lf 3288653861)) (node (lf 59928820162629) (lf 1153011674963247140) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248886993) (lf 891813885987192880) (lf 17248886993) (lf 17248886993))) (node (node (lf 112709673787525) (lf 702640711539064848) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622125) (lf 123157382692916) (lf 35737416622125) (lf 35737416622125)) (node (lf 7852433429) (lf 1130531063107223622) (lf 7852433429) (lf 7852433429)) (lf 70927023611969)) (node (node (lf 7748434236364146507923) (lf 94568200896536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 1130511267736879112) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 7674728314962298044424) (lf 14832804045) (lf 14832804045)) (lf 3244337)) (node (node (lf 3825410057) (lf 918820090991411228) (lf 3825410057) (lf 3825410057)) (node (lf 11806492703664571351088) (lf 891797948303196180) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15906676901) (lf 140748629475366) (lf 15906676901) (lf 15906676901)) (lf 3342709))) (node (node (node (lf 11208302727) (lf 954868679756505152) (lf 11208302727) (lf 11208302727)) (node (lf 3825606665) (lf 9371864818334892130348) (lf 3825606665) (lf 3825606665)) (node (lf 8707800064226900869260) (lf 1130534359494672422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 134706483601589) (lf 7305793459875714990136) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080514063) (lf 7527046280379342618640) (lf 2080514063) (lf 2080514063)) (node (lf 1466515) (lf 123158187999296) (lf 1466515) (lf 1466515)) (node (lf 7986667591) (lf 1130538760359821392) (lf 7986667591) (lf 7986667591)) (lf 3285391)) (node (node (lf 86321931657349) (lf 105563317338136) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564843) (lf 698139315498287116) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 114358605185036) (lf 17114603743) (lf 17114603743)) (lf 3227973)) (node (node (lf 1302683) (lf 7822194193255813709854) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 1130511268676403222) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 114362363281476) (lf 15638257863) (lf 15638257863)) (lf 734173610343907344))) (node (node (node (lf 84122371432581) (lf 13691543628) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416805) (lf 918829986596061230) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 138004682096688) (lf 1712209) (lf 1712209)) (lf 2023655)) (node (node (lf 783713206245908614) (lf 8265006115321614434320) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103915996881045) (lf 9371900864724097204300) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510272597) (lf 8559919828922833928200) (lf 6510272597) (lf 6510272597)) (lf 3375377)) (node (node (lf 1237015) (lf 711654507863588892) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 1062934733606715404) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 135249460641806) (lf 843877) (lf 843877)) (lf 3539279)) (node (node (lf 10551960982613777399830) (lf 98966650126366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 1007664) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 135255500439656) (lf 16040943787) (lf 16040943787)) (lf 702645109250031640))))) (node (node (node (node (node (lf 1106053) (lf 954846689523949592) (lf 1106053) (lf 1106053)) (node (lf 999903581552459926) (lf 9371810767442782191646) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 126457193447558) (lf 16845930564) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906726093) (lf 135255903092846) (lf 15906726093) (lf 15906726093))) (node (node (lf 83572548509830) (lf 14228414548) (lf 83572548509830) (lf 83572548509830)) (node (lf 90673421238059478307602444) (lf 7822338317239982850094) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436416017) (lf 140754333728816) (lf 5436416017) (lf 5436416017)) (lf 16577896681)) (node (node (lf 44531361898509) (lf 9664266256) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002839869819446395028) (lf 117661971955796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839069209) (lf 81372987424776) (lf 5839069209) (lf 5839069209)) (lf 3195157)) (node (node (lf 10256777027746147745798) (lf 6641602571436743295004) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685058205) (lf 698140415144149006) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 101165002326036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211609))) (node (node (node (lf 2483101701) (lf 918821190502998046) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 7084333445201925619756) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899512329) (lf 828752501791981604) (lf 4899512329) (lf 4899512329)) (node (lf 140203773485231) (lf 828753594659766310) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42334217805837) (lf 6641512492847125954576) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 954862082686779444) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430150867) (lf 1044942876092203076) (lf 14430150867) (lf 14430150867)) (lf 2056427)) (node (node (lf 936828446616682632) (lf 6420178589958019465240) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543157) (lf 10402988040) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 7231871349203642138632) (lf 2056415) (lf 2056415)) (lf 3522847)) (node (node (lf 14429642887) (lf 7896017197248293535772) (lf 14429642887) (lf 14429642887)) (node (lf 2089151) (lf 1044920335231418382) (lf 2089151) (lf 2089151)) (node (lf 7852630117) (lf 108862657576996) (lf 7852630117) (lf 7852630117)) (lf 3309923))) (node (node (node (lf 13221798021) (lf 1144008874291871788) (lf 13221798021) (lf 13221798021)) (node (lf 3288653833) (lf 7822284272944942678060) (lf 3288653833) (lf 3288653833)) (node (lf 12248998395249496195084) (lf 882796796832153638) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140753327947984) (lf 891820483057057840) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 112710479093893) (lf 6346391609265000529936) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477613) (lf 1144019866924679232) (lf 4362477613) (lf 4362477613)) (node (lf 121510330671253) (lf 1130537660177088582) (lf 121510330671253) (lf 121510330671253)) (lf 17249067201)) (node (node (lf 46731190542357) (lf 7822203197156533583896) (lf 46731190542357) (lf 46731190542357)) (node (lf 516147) (lf 1044920334828765192) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 9445624753240890982408) (lf 6510338135) (lf 6510338135)) (lf 3391803)) (node (node (lf 101715094446217) (lf 9371864809538799108124) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441922748) (lf 1130531059751780372) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 15570108464) (lf 1892455) (lf 1892455)) (lf 3187075))) (node (node (node (lf 11208417415) (lf 1144019866924638272) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 123156845821996) (lf 1400875) (lf 1400875)) (node (lf 5436432399) (lf 107762541953072) (lf 5436432399) (lf 5436432399)) (node (lf 1103514964915290292) (lf 8560181070686570725444) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3154370575) (lf 7084333429808762830864) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864357) (lf 963886874261880904) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 1130534363923857512) (lf 65426780905495) (lf 65426780905495)) (lf 3482023)) (node (node (lf 117110136316053) (lf 7896125281440327368728) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056371) (lf 1130494775330652172) (lf 2056371) (lf 2056371)) (node (lf 1144037465621446814) (lf 140746884644876) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3211591)) (node (node (lf 1279038238836817932) (lf 783713201413275678) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926090784102505085681668) (lf 1130531059885998102) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781927) (lf 140750642741316) (lf 16577781927) (lf 16577781927)) (lf 810727102260609040)))) (node (node (node (node (lf 1597573) (lf 10201096216) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 10603790366) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 16846028880) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 6789149506826970382372) (lf 15906676909) (lf 15906676909))) (node (node (lf 5033271307) (lf 14362632278) (lf 5033271307) (lf 5033271307)) (node (lf 1062944631225090188) (lf 8265096203806836424750) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 1130512370469748792) (lf 53331750395921) (lf 53331750395921)) (lf 17248985273)) (node (node (lf 44533509398541) (lf 116557896908816) (lf 44533509398541) (lf 44533509398541)) (node (lf 12416508055) (lf 123159664394326) (lf 12416508055) (lf 12416508055)) (node (lf 6510157849) (lf 91268592222216) (lf 6510157849) (lf 6510157849)) (lf 3277079)) (node (node (lf 87421443301511) (lf 7895981168451274506268) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362592303) (lf 738675560569667598) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 135249863294996) (lf 1876131) (lf 1876131)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 1144003926154002462) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 8264925065921484406828) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 1130512369127571492) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960209) (lf 1153012772662280230) (lf 16040960209) (lf 16040960209))) (node (node (lf 95117487743115) (lf 83572547584016) (lf 95117487743115) (lf 95117487743115)) (node (lf 855780147877691534) (lf 8265060178308352278580) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 1071964473856475204) (lf 14430134419) (lf 14430134419)) (lf 115457101795695841518534718)) (node (node (lf 114358941221000) (lf 9371657641756916432920) (lf 114358941221000) (lf 114358941221000)) (node (lf 12953526453) (lf 747682759421771784) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 891787497708060680) (lf 1728667) (lf 1728667)) (lf 3375405)) (node (node (lf 31337759301653) (lf 864776895194464284) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581121) (lf 1130534357884059662) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 130852890460196) (lf 7852564517) (lf 7852564517)) (lf 3244397))) (node (node (node (lf 4764803079) (lf 11677491246) (lf 4764803079) (lf 4764803079)) (node (lf 7046750217) (lf 918828887084433452) (lf 7046750217) (lf 7046750217)) (node (lf 121510062301381) (lf 936839992360697894) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443662515) (lf 936857579513495600) (lf 16443662515) (lf 16443662515))) (node (node (lf 7526974222789667537028) (lf 7822131135164449013776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681342992) (lf 9371864829330008408128) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098999269653364884) (lf 1130531063778312272) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17248821441)) (node (node (lf 83418980840614172431630340) (lf 7527082313574408159256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558540946620442) (lf 1130534357481406472) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778327) (lf 81373255860236) (lf 778327) (lf 778327)) (lf 3408193)) (node (node (lf 828746454143238280) (lf 123155772080156) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 581699) (lf 738675561106538518) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 17180917808) (lf 7047274535) (lf 7047274535)) (lf 3383707))) (node (node (node (lf 1122313) (lf 116553870278723) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 98967723868206) (lf 15772000427) (lf 15772000427)) (node (lf 7449698319) (lf 114359611818032) (lf 7449698319) (lf 7449698319)) (node (lf 17114783987) (lf 9445777908613570691140) (lf 17114783987) (lf 17114783987))) (node (node (lf 96216999387271) (lf 7084360451406527102992) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593222676) (lf 1008923970718318664) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 1130534364192292972) (lf 135804116066455) (lf 135804116066455)) (lf 3211529)) (node (node (lf 117110136283269) (lf 117657945423896) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227824150015983770) (lf 882790748511567884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345474257) (lf 90169483231246) (lf 141302345474257) (lf 141302345474257)) (lf 3375437)) (node (node (lf 846763051944411276) (lf 95668115193886) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377247941) (lf 1130538756467507222) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621353597059760200) (lf 130855172161606) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 918841536031588368)))) (node (node (node (node (lf 1597575) (lf 963856087936163868) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 9371864810638310735902) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 16846258284) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735147) (lf 1044925280483147812) (lf 8523735147) (lf 8523735147))) (node (node (lf 13624270987) (lf 15033172035) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 9371909855430677545006) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 1130531062167699512) (lf 123709085556881) (lf 123709085556881)) (lf 1153056760913526968)) (node (node (lf 10035389090457605750796) (lf 139647641436176) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16577257623) (lf 85221278965768) (lf 16577257623) (lf 16577257623)) (node (lf 12765696389844098957338) (lf 108860778528776) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3440925)) (node (node (lf 118207768879239) (lf 783712101901647900) (lf 118207768879239) (lf 118207768879239)) (node (lf 8523341871) (lf 137998239137806) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1153002877057630228) (lf 1892515) (lf 1892515)) (lf 3375457))) (node (node (node (lf 10000343173) (lf 810742501865848876) (lf 10000343173) (lf 10000343173)) (node (lf 11745419399) (lf 810742495758942252) (lf 11745419399) (lf 11745419399)) (node (lf 13758980235) (lf 1071946881670430756) (lf 13758980235) (lf 13758980235)) (node (lf 17248919785) (lf 9445777892120896274470) (lf 17248919785) (lf 17248919785))) (node (node (lf 112711552835723) (lf 6420169578360718196752) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071961176664227982) (lf 116560312827956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 936857584546742342) (lf 46734814781461) (lf 46734814781461)) (lf 9445881521099197104318)) (node (node (lf 10134659219) (lf 7527046284777389129752) (lf 10134659219) (lf 10134659219)) (node (lf 1581241) (lf 828747552714588168) (lf 1581241) (lf 1581241)) (node (lf 15101305045) (lf 7231952413996934955016) (lf 15101305045) (lf 15101305045)) (lf 3457327)) (node (node (lf 31337759285257) (lf 8265006121918684200988) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705601592) (lf 137998641790996) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241445) (lf 101166210285606) (lf 15638241445) (lf 15638241445)) (lf 3482023))) (node (node (node (lf 4765048839) (lf 105564055601216) (lf 4765048839) (lf 4765048839)) (node (lf 3825508361) (lf 7822338316140471222316) (lf 3825508361) (lf 3825508361)) (node (lf 130305886822541) (lf 1062940781927301158) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724904574675183108148) (lf 1153049056546455600) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7527046286980976582788) (lf 6641602564839673528336) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1482931) (lf 9371900858127027437632) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 1130534362313244752) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 99516339626131) (lf 7527136356769936703512) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548443) (lf 1153006725885853704) (lf 1548443) (lf 1548443)) (node (lf 778271) (lf 9395634188) (lf 778271) (lf 778271)) (lf 3547567)) (node (node (lf 237595) (lf 7084324430306089467934) (lf 237595) (lf 237595)) (node (lf 1630403) (lf 137998776008726) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 130854232637496) (lf 6912794663) (lf 6912794663)) (lf 3539327))) (node (node (node (lf 4899151881) (lf 1597512) (lf 4899151881) (lf 4899151881)) (node (lf 1417261) (lf 8265006131814288850990) (lf 1417261) (lf 1417261)) (node (lf 12322920488879407054862) (lf 129752774836272) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 17114783959)) (node (node (lf 711647915559436422) (lf 9371756716550672252944) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916265447589) (lf 1144037459110920264) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 6789032397843495747592) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195149)) (node (node (lf 7822230218758660702340) (lf 6420178592157042720796) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575901) (lf 1130517865075179532) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942032) (lf 108861181181966) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359055)) (node (node (lf 8117414155484147122316) (lf 7822230222052832739358) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878448541828) (lf 16845684774) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449976939) (lf 135253889826896) (lf 7449976939) (lf 7449976939)) (lf 9664225296)))) (node (node (node (node (lf 1597587) (lf 878296495940796446) (lf 1597587) (lf 1597587)) (node (lf 3557138469) (lf 117658348077086) (lf 3557138469) (lf 3557138469)) (node (lf 5436416069) (lf 17181925504) (lf 5436416069) (lf 5436416069)) (node (lf 16040943791) (lf 8707691955289546227748) (lf 16040943791) (lf 16040943791))) (node (node (lf 42333143932939) (lf 5756068777307456864272) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 7527136372163099492404) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 891820488761327684) (lf 5839167571) (lf 5839167571)) (lf 140753864818872)) (node (node (lf 114908697059469) (lf 7526974227183351070744) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107986675349635222) (lf 1130480481410842632) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2056413) (lf 140746616209416) (lf 2056413) (lf 2056413)) (lf 3359007)) (node (node (lf 14429642899) (lf 7084360458003596869660) (lf 14429642899) (lf 14429642899)) (node (lf 12953575583) (lf 1130511268139532302) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 1153003976569258006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 918841537910636588) (lf 11074117765) (lf 11074117765)) (node (lf 3825524773) (lf 8264952087519248678956) (lf 3825524773) (lf 3825524773)) (node (lf 44535388872717) (lf 91269867372582) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753462198504) (lf 936849882931986480) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 95118293082253) (lf 7526974222785304559632) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365777) (lf 9371954894725486215220) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 1130533262130511942) (lf 64327135043605) (lf 64327135043605)) (lf 2105599)) (node (node (lf 1220629) (lf 9371720692151699734552) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 891797947497889800) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 8560172030501967134728) (lf 14832803997) (lf 14832803997)) (lf 3326257)) (node (node (lf 10330428896601853558792) (lf 10469572636) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 141300197728441) (lf 1130512368053829652) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 12348489776) (lf 16443547845) (lf 16443547845)) (lf 3211639))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (node (lf 7046897713) (lf 7896161321232462676012) (lf 7046897713) (lf 7046897713)) (node (lf 8707854109071898132620) (lf 1098969578946330662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443547861) (lf 7674728341350577111096) (lf 16443547861) (lf 16443547861))) (node (node (lf 3154255887) (lf 7822194185559232315408) (lf 3154255887) (lf 3154255887)) (node (lf 1990835) (lf 9371954901322555981888) (lf 1990835) (lf 1990835)) (node (lf 5839052823) (lf 1153059507275825232) (lf 5839052823) (lf 5839052823)) (lf 3293443)) (node (node (lf 99516339658901) (lf 9371810764144247308312) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564827) (lf 10403020812) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 127552744914956) (lf 15101321375) (lf 15101321375)) (lf 3260741)) (node (node (lf 1269907) (lf 7895981169550786134046) (lf 1269907) (lf 1269907)) (node (lf 42336097181701) (lf 891797948437413910) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638257831) (lf 127556503011396) (lf 15638257831) (lf 15638257831)) (lf 711647910458277904))) (node (node (node (lf 684626317392527492) (lf 13690830915) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926672416781) (lf 954858784151896110) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448841) (lf 134150821412912) (lf 5436448841) (lf 5436448841)) (lf 2023639)) (node (node (lf 783713206178758790) (lf 105562780467216) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 117661435084876) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167561) (lf 78074452492296) (lf 5839167561) (lf 5839167561)) (lf 3408145)) (node (node (lf 17044108140563) (lf 7526983236581629083676) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953559221) (lf 1130533258238197772) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 140747018862606) (lf 942181) (lf 942181)) (lf 3244369)) (node (node (lf 10551960982613777399822) (lf 9371756724247253647390) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5839069255) (lf 2056240) (lf 5839069255) (lf 5839069255)) (node (lf 9224444023324234301610) (lf 140753058660456) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 783709901133471768))))))
set_option maxRecDepth 524288 in
private def p27385 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ae10a822a840b0774102420b83ba082a101c1dd04050fde1ea83f687e70f541f94fa3874e3c5206bc6a301ad3bee1ea8efa9f43114c1fb4f9f86c60d7418d4f9d831200827acc53f02ed0a562d287611eb10a3e147835505293e6e33f869a9f3304fc0e647498a2e0d3c3a487909eb300cc7ac4f9780be3e562f08ef488ab16ec22a4eaf87463aba3a4c79f0e911eae28d84f08ec31eac3b04f938ac23c2a787c54b1e1d3e4603f800901f13d1e2a08f469eb30f342d28f589f1f1c541d94f8d879e3e327a1c06b1dbd131e2638f4287d70f341f54f8d89be10027c5c0930a693e0e09981b1030d13ae0e38f8289d313ac2744f898a7a133a7c3c5dd080f0f5c02f84069f0b16b425f86569ee309fc2d484431ee13e0e01b80849f031b142ae85768e8b1f3c3a2834e9eff0e8436383c69efb04cc0d884bb0066053a7bdc67f063d13560e0808489a3134428d84d49ef319fc27b43f987aa0fe27bbc53f03e13dd61b182ae9ee700cc25d813307d6061c3ac870d8f8e1c3222ac3d5008211527b8c5f70c09115e255853488ab115c1fb444d88aa113429a44e989d214d27b7c66f0b3d3db60278f668f4b1f243d2858689f300a425c84f90caa1b8637087609ed71c0c3904f2784e60dba3adcf270eb53da601484f89ecf0f3c2ea84dd08013d961d68f638aca05ea3b5c76b0f571eac2f74f618a4a11623d5c7950f5513e61e685ad09720faa27bc4f70a4613e27afc04503913d760358eea9eb7129c27a4f5989760faa3d1c3d50f450c862ea84e708010c7e18f835b06413d5e00381a888070f5c201470f8f6a1c3a185c065080d0c1e1858353060d3d560c9856309e93d4e0b0853f099d19ae2c3866b0f4a1f243df4f5195463d3e1b9837514813d3628f8519074e1ad2782c6791e093d2e10a803f04553d2609b81709e8f006405a8ea48e631edc3984f4584d20a92119c5c304653d0e26185349e830e8c18c4f3f8d9615e274ec2a50d423a7279ec13702ed3cee36680889e730244068457b82b23ce22bcc57b0a3215e279cc53f077507d60ed81f49e6f02440674f358952194a3dcc7c90f713cce04880f69e63086413680209e5f0e741e04f2d802a167a795c2d706dd3ca610b85e30b3d3c9e3e486ee8e7b1f0439e47658eca1f1c37642e5993a0b945e643b5871e0ed2792c377076d0fa61e683e89e471f1c3b24f219e423c8c6dc823d1b553c8e12a82491b413c866d18dc7048636d278fc3cd0b4a10841f44f1d826e05ca78dc433088d3c660c985630415035e2b283ad0d6d034e069800901ad3c5e24781169d470e947514f158d46158434286b49e2707641ca80e703fd0f2e2b683b9040f1e743cf875282f70774103417582ea002c0bd43c9842a00e42e082fb046102261e583510791021e0448007010d1b6602283f4803f12bc00f801309ea13cc2f284068daf001436c86d6881301a42044f118d4619bc35a85230ca53c3e2b686ad1e1b1f343cb47118f8a1c42204c3d709de17942044f0b87561ae2784c5b507e53c1e19c869c9e0b0e9c35944c58982131429a4f0385be0dba780c53d08bd3bfe331869a9dfb0b5c18d4789808a05da36ec6dd0f12144a35cc6a30d713b3e1ea8215008e00823ddc4a70a69000e135828a8003000c0008ece8e0f1f2438346e18dc21eea5d6cbaf175a14d277dc5c3008e0fda77cc7950ec13b3e0a78ecf0a251ca63c387c90e5125862ee8ef48e5712ec4b046e58dca1caa385c6e50e1502660f080989def1ed43c4440587ae101277ac3d7080d3bbe2f085e905613bae1eb8eee85eb0bd42e0864f0ccd1bae393856d0dd61e8238fceeb0e3d3bce30a82b49de311d4750c6e70e451dee750877a9ddf17a42034e838a763a0a776c38903e53bae3e787969dd305ac0ac802082cb05540b280209dcf09ac15a41f38a7e07ca772c53d09993b8e35d856c9dc30f5c2044edf87ae17a42044ed583b63b5276ec383078d3b6e3ae86f98f821be2769c1db1da51dde3e787768e131ed438447af8f821eba767cecf0e0d3b663e4875a9daf1c0c3cc46e78dce1dea76ac5411da70e0c0fa4ed187023aea767c7c90f0d3a162a08e848d671a8c3594ecd83ba078407b4ecb843e2aaa764c26b05613b1e0388d109d8b05bc1f884d49d870e041e0433b86763a32760c32306c60ae275fc0c703e93af610c821b06dd3aee13582909d730164041800901ed3ade3738701022d1c563a787038f961c52374c753022e1ba43814eb5870a0a2a104c0f504113ace064822305253ac61eb85e100d2101a757c2d71d553ab61bb89be9d5709ac1c2836e9d530e1c753c15f07753a960fa81f1070e05da751c1dd0322081a3d1c5bf07f103f606d8d7081f703ec00880fc8eab1bac3aa473b8dd61cea36ac6d50f46161a74ece9d0d593a863db87d29d3f0a9474ec7d30e6f1edc39b47358f9e1cd274dc13700413a660ee82089d2f129c2674e958e9a3a4e3e7871e9d231f54392c79f0e491f363e787cc9d1f0d4c18d4e8d86fe0f02745c38505193a261dc8e878f9a1f3c3a64e8583b6032c741c38903e93a061c7837703ae0af41dc80a10ea607ac38dc6e90e3539fe0eb80a103d6045c73ec7150f961bfa1dec5490ad907ce0ed816103e50eee0ed81f286870ef41a183ba9cf7075c1bb81e89cf307642a6839103f939de2ff83690a69) (q (ReplayFast.packedGroup 6 0x3bce06c8ef2a1771ce415250b9867a0f1285bc5bd045942d633c86b4a1671a8457c47398e4a1ce2858c383209d3e0624a85391f0142be29b9036a15b0e0c1e250ab8e6a0a92854c0c11da9428623e90a0a14f15743608574a14b1afc851c6251e0911262198448a143156c2bb509f846e3d0284ec60f213718242cf509980fa04ba84bc3930d55425619383b49f870e6c7e15093871202fc0f7815102ba01ec79890709f3305f47cc5091817602bc010508f85ae0c12846c52508bd422e24d812ea11310dc22f845b210f16ec1fc50858cd205f418f50618d964182222c4330889420e0b384cea0ff14ec83f50818d8a418283fc6b7077600f40598151004141f62df83f6a0f718941d582b100c60ad2839c38920e541e6255813ca0ef09047165075846e03bc15750738a76409a838c0bf03de0a44145815d20df16f4118506d82be0c12835c381207541a625384f2a0cf02fc0f750658d9a4172831c3410f89418624d8578a0bf059c182505d8682022282dc05901fd40b6095812f0516016481650598c22030c14850579d4211da82ac39b20a70cdc1e050518abe3a8a827c39b066e0f12819c3a92065413674881fea0971794201420181ce155c350861b08ee1de43be86e70e821c9c3e9820109ca1aba822c55508664112824c61b0d59411e0a281e8a08b1ab43bd8476a0870e8436483c6a08305b41dd503f867a022281ec7470fa940ee1ce83c6a0731b3c81850378ab615d281ad02f088d40ce07887c6a06314dc2ba473b8e761df2817c7730e3140b601c8084a0571704116502987b214d2813c0bf03e93a361cd832f1d19409619b8088a047010c115502182fa19a418e501f8b6e08b280ec53b03e9406e0348404a0330e6c19a83c49e2f029406d82bf03fe3c5c80bc7010e45145625d85151dee00cc3af83eaa02b16dc01c822e9d37018474d50138ac605ea808c0651f293e9625f8fa48f23170c3c84fc780c63f1a807c74d077140262e19008a007010c801500d8ac63a62805c5c3008e3f6a17fc0430b820bfc11845fd80820fd2276c4ed1dc109d62fe8274a013011c1fc50078b6a1e42802c0471fb9132602284c88f2301043c847838ee61e0a801c5b720030be41184fff80d625827fec06912c13fee2ee830a869f16c41a74ff9886a17fa7fbc2d706393fd62f4823a8ecb1d9403c4ff380ba02127f8c5c104613fbe16b83a306393fb628c84f49fd70e1475d4fe9818611727f3c18d0279071602d81c501093f9601c805d1fb93f8e2db822e9fc33e544b0864087d712ec1f54fdf8cc613427eec5df0b6e3f6e11d82311d5e08ba7ecc5c304613f5e1ae82909fab170c1174fd39f1a137c36ec6dd0ed13f4602d81c500fd3f3e01c822a9f9b00ec0414fcb864a0732231c15f070e15041dd445d88ba14742314fc98c2219027e3c2ad0f6d3f161d2831c8ec316943b04f8d80aa3e327e1c33507813f0616b83009f7f179c11d4fbd85be3c627ddc2730b3d3ee61cf83c69db716a4045802f04fe02a476d83e89f6f0e9c1b74fb58b421daa7d9c7031cf53ec61aa81f49f5f16842f747618ec238427d6c7a90bdd3eae1ce83c49f530eb42b28e989f4f056c09e4e11805e38427d2c5ad07d53e8601d8f738b6a0fda78fc38307753c6e1cf82029d8b0b6409e4ec180ba020a70ec2170042383e16e813c8f831f0470e8e0f0492385275fc53d1adf1334295845a8eff1dfc3ae47a38f4635ba752c339063d1f3e2af82048f473a3c3e78da8899313243d14e8f80be10123dac05f0f6939fe21b8098985f30b461785349cef0e8c760434f887e0fa2171ce8f078509e613c82e3069d384621f8f1e8f9f11ac6d347cb87460c6a3e4c0ad00411f1e2af8e988f8b1b3c04447c38a7607c23e0c7c11c2e091470847c1849a097c70647b78bc608ea384c70900091ed62ee8ee08f4f06c47b9479f80b23bd227cc42709f11e760ed8ea48f2b0df473f47938d4e39da3c8c3d51f410c861e783208f1f120478d478d8a7a3b120f4c1d703d107fe0ec81fe8eaf150475f4221841a08820f5c1d703d507960eb81e483cf075c0f343e5879a0f921f3c3cd07cd0fb61e683ec8403076410041fd83b207f20fdc1d903f510061e7840084130ea410446af8d421aba355c6a10d551ab635086ac8e4f1d5c393471d8eae1c72382c7570e091d1e3cf87468e971e7c3ce46e38e961b8a39fc74b0e7d1bce3a586f28dbf1e5436f46fb8f2a1bea3b9c7b70ee51cb63db872c8e031edc38047438f8a1d0a3a0c7cb0e810d3e3e5834e8ee31f2c3b847818f9e1e023c5c7b50f851dfe3e0877e8db71f2436d46f78f921bda16ac7c705a91b4e3e386d28b0f1e9c2c345178f26145a3c1c78f0a2d1e063c585168e8f1e4428b47418f1a145a252c78309491b6e3c084a4869f1d1c1a742d58e820b52002c6db00091b4e36980048dbf1b7c00246e38dc600127bbc1db1eed3db62f084029e6b106c7b6430b87ae0c2a119c21504653c663528f349e27077478c4f098aae3c4a36cc3d50db13b0e1ce8ec29d070f5478446b783b63a0a09ec1df0279194e352865284eb086413a46b18d461ac235ac6a30d6910e635186b68477085c11d43d987b210e20f7c1db03dd07c60ed81f083ef076c0fb4231842a08c2116c215045908be10a822e87eb0f541fa43fb87aa0fea2ffc6a70bfd) (ReplayFast.packedGroup 6 0xfb430f82988ba7110c76d43ed86ae0da414885290a5e309c1878311179e30ec27a84e103660ce449c4299801e0d5c1b280430b6e407c79482990cb60c1214cc3650a5e0c4452c402388be0034007835706d20a44299852906be14841b2852f0f260a6415886e504a6098412e85d3004630dc67283ed1931174e1b2852f16c22de45b683ed8b6e177c1888b1680471484299845f0a5214bc3c9836906be0a6415886e504a6098412e883f08c20ad4011800d001e0d5c148810d0ba630441f684431ff6327a1f6c5df04fe14a429788dd07da322464f830f062213d476f43ed84fe07744ed81db131607542d48f710f621ecc37d8ef90e7e0fb440f8ef51631174e2e98ca70b523dc422184110f5b1ec477c83e88ba7174c1e7827f0bee177c4228c27191216dc2d48f710886167c3d6883b0c921b52422c5df06ca14bc1878311108a16dc58bc59f14b3443432948458a520ff429784fb18562f3c61d844309ce296241fc00d001e0d9429780471862211461346e586d20d7c14c82b10a4214a4299852f0f26117c006800f06ca1b9441f83db0b5609541288b47166e21162ef85b50622167c3488652907f1b9458e827f162e0d5c1b4829108be0d7c14c82b51832008c29981d503b614840f081dd08c22cec2d48f7108861ec43d9898b13b61bec77c873f07da03dc40fc0d9052e040405482cf011e0e441bb855703fe1c843818741096e07a2372c36906be0a6415a8c190dca04843208961181a11a460446e583c207741b4835f053203dc15a45ab8b56011c01d8b2a8b572cec01c8c2a85330a645f885ab05322cbc12982550476177c5a345ab96be1484299845f007611841ab836905220a6460c8b7d007616ac615844314520a6c40f8c208b5700ec12a823d0b56110c6538595188d16ae11e85ab006e17dc01181db1452262c30282c30f662374372807d103e088449b8145176920d607f8bac85330a6460c45958bbe08ea14cc5210a6607840ef8ecf08c2117c01c835706d20a4414c8b1d048e2d9411d85df04c22de214cc1e103ba09fc2ca84431452207c07f8298903f28a4294835f0476179c35c861b14b9165659d8247188e08ec2ef8261194d117e1ab83690522334422f835706d20a440ef835f03c220fc63b8b7d0b2a0ac410b8845004116565be81df03c220d440f8ced0536315c10b80210b2a08ea40fc83503c2077407f81df03c20a6410b802107aa207a5becc33221e2df263bc83f08be0d5c1b482910a66077c1af852103c211841ea8021042e0ac45b48299106a30cc6708b7c986709ec13f8c32853331dc14e829918b531de29985290a4214bc5c8829b17592da60f081dd01fd20fe22f835706d20a4429981df06be14840f081dd18ee2da463d8c23107e0a0423083d50042085c1588c3f106a0a7c07f8b9488bf0d5c1b482910a66077c29081e1195631dc5b49111184620fc22f846107aa008410b8c3f048618cc639483f98460a040ef81e1107e110c63383d50042163c1fb511784822cca888c35706d20a446684ce196ca2d645b0829904fa20d2668c1df03c2446a655ccd106ae0da414881df03c232ac13e827f22362d82655ccd106ae0da41488cab0a66077c29081e12222118488b883f08823384597911b845e08542c68020a2330e441db483f83be078441e883f0041110688c8441087a2dba88ccb750886328a88bc36903be0d7c0f081dd055e20d440f8021103a445c41e481f83ba20fc40f911781ce2e742218b58965f445c11e8253165d445e61082471655445688a82550492308288acc31047a314a888c35706d20a440f081df07aa00842c78cab0a6614841fb845f2222095411e863318a544460f081df1d9e2fc2670c1211d9933461ab8369052232ac0ef81e118ae3344010821519c133461ab8369052232ac62b8cd119c308f46194cd18b1a08ba655c53303be14840f0821700420f542c6846122222df4655822f186532ae1ea8cab04f620fc21f8cd104aa18cc67051118a4214cc1ea8461222209f441f9115222e09545bc51178a4214cc1ea846104fa20fc88a8b6f087a18cc5ba511587aa110c2208ca3222709543198ca6a22316341ea911104fe20fc221822f185544461178b60906b077c0f0883510660082887c27d16c11b7626e86dd1ecd402e2f4806b2015443617d822ca217029c0f551098c0e18342cf51078902029c0f5902f089144162dd85b90995440e2b1867f034a13d22fdc6a70bf614d2880c53f012e024429a835903e93f7e0b78fdea1ff06740d18020a1fb152c35081d70e8143ee13882b4a1f30b24038811aa1df09a406f90eea1ef0e942b181a502f543d61d28191040543ce2b18193040943c62b1819302f543be15f90ed872e186c74e50eb874a068410150e989121524873d0e121cb3b5c2b650e3859201d408d4287818e07da142c287068a0a12870c37d014207aa86fc54b0a9a281a738ce6b1a92104473850dd8136036409542b787563c52159c2b706ba0aca86dc1611eed42f61c390bca1b31b1486bc62521a5430e34290c2a1ab058426650d3875610e2868c53b1d51433e07390cd8c360a92865c0c103e1432636585749d3f186c74f86aea18f0e7415850c5873a0e0c1a086cf078942b61a090aca187066418e50c18732156435650bf8aba15d285ec15f03dd1cee152873b08ed))) (q (q (ReplayFast.packedGroup 6 0x116c21f812b0fdd02a60c28bfb0152009c012804b1f8e00e412a8b8f08d630b20c2cbfb0152009c012821703be07841eb8021007202ae12a8bf08153008c01385330a42009410b808f08b6012c3158fc717f62d7c1b481df06ae0784653843f01520f5c0108039051630c413d841f149d02a65d3846b1975012e6068025004e085c0ef81e1009600e401083d70155012e5fd8025004e06140258217011e0da41ab828b1dd614cc290845b0152075421f8a4f0816108465d41d5859e327a025c277055a012c0ea42ad80723342025c2ad1dd6012a156c3fd015209ec2348c3683ab2dd413d8da8830b0da41af80270bbe009411d82b50f3e02ae6068c0908d23062046cbf104a23002025c5330a5214842978b7104f630ba013cbfb0096009c88a85330a52148429789610119023e0ef81e107aa00ec010408d989608f4617404b809630342358b8a809b240c45e80a711b5012e1b4802700462fec1af8b69056218ac88a4027981a07840ef8ecf0a66148422d8215004a00e4010802716be07840ef8215007200847678c05087e102c436402787ae3022012c36906be07840ee8b5d16ca009465b80ab19aa009c15880ff08e22e8a013cb5d004a2d0c5b28cb7004e2fec4228a59011e013c0ef81e104a609746d48c911d9e400c187831119462f045f08cdb08221d92012c185004a2fec52c8b5d16ca023c011804d009610fc5b8808d015101360c28bfb16ba29645b2808f004614cc0ef85290a4214bc0f08ecf0c5601342348253186d02a60548b70804f077c0f080271d9e2c72012c025030b2d9459f80ab08d22d32055cbfb004629645ae8b650c56023a012cbfb16ca14cc0ef85290a4214bc0f08025082e108c64f8ecf009b094c617402597f62d7452c8b65011e00940268b70815311a45c0408d88d60ab45ac404d804611a45b0404b993e18ac167402597f6094c5fd8b5d14b22d9404780230a6614a4290852f004a30bc234804c804b012c5fd8b5d108a29645b2808f015207840ef8ecf193e2c6401281d5048e09746258c8d0bbe08ec1879003052e2f7c0468bbc81532d740f081df1d9e012c0128bfb108a29645b2808f009e06143b3876d1db21bdc37987b3015601e4123825d035611a416a83e70962051c41d80a885ab32bc16a8b9c815302a45da8fc7170906165ae804b17f6211452c8b65011e008c12e818485ab3f1c6234185830a0b54234846b0c5614cc1b4852906be148429781e103ba0ac441a42d583c2077c767802503aa177c11d830f052e18ac167846901522fa458d808c859f11a46574185809e00941238c43059e1bbc03c82d50eba1be40c242d5835607840ef8ecf191207741f483e70afa12c4200883b09ae2ee40d481ad17b10b3e37b81858f662e647e384691931012e0128bfb16ba008c52c8b65011e16cc13b827b00961bbc3768ed91e460614167862b03c2077c7678cd100860b542348c8d193e2ef48868fa519890b5665780a919323e948868cf0859f14cc29485210a5e30bc613804f165e0c3c1888bcf064230ea0c2c25d17f501363158c3680972fec5b28185009e01340258c4b17be0c3c0f1c25d191906165fd827b004a2d744228a5916ca023c03c824704ba06146258c2d191a0c3c8018bdf035a2ef20c2cbfb04ba11a45fd827b14b22d745b2808f004618ac0dc80a9986e32648018bc8811f14cc0ef81db0a4207845bc8b47199a32ec0128845082e0f3c027808f015209ec61882151d9e116c65389bd10d221b404e802100862f140c286ef00f2091c12e81ad18a62cec64a41859db21b5c0a183e681532de45a38ccd19762114047804f082e009429981df03b614840f0825318620854767845b194e26f4527886d0042010c1118bc5154a05140a680790eb60f9a047c1df03c210fc6538ecf0e7d02360258133035a01e437786ed0de23b6437b870d0e7a0fa41f380a90156061c0c282cf0afe160425b814d011e02340f1855307220b543a44b6594b2258460845f98b660d9429785f90b3e1a44345865296c318ac5c04b5d94b20fb46084b3b861e2f9258ec02500522dba58bc25304ba309a013c027004a2d8252ccbfb04c22c9a422c111021a2dd241fc0451e91100602784009077077c0ed804302e5207e2fc8f288f27090c6114765864206b43b246e584460a2a2d6c5bb0b5711441fb44f987ae31ac1ea8c670a52148429786910d1631fc2658c8309e212e426e888288bf16b427c44418d522b921f6c6390047008c5fd42998146293a011cc1508be0d5c1b4829100460a64372852f0a4200ec01b84cd0a6611841f6827f0882110c52b84bb0f263e545de44418a5e148401d8037099a09fc2d59113194611040878a4f14ae2374286807d126d1ece045810501511e4e299852107b610342308a4e8dcb0a6459343ed8a66148458e803b007200dc2308b7d16c209545bc863308822d745b785210a5e133425d8a5685330a645af42ad83c2077407f82ad048e2d9214cc02308be0a641f686e504c22e9c5b482ad048e314a372c2610dca329c023873f84a630c2372c10d0822174a1f6cf9504c232ea14cc253053201bc597827f08be0d5c1b482910a66077c290852f03c23b3c02185b708c209741f6910d09a6091c6238bb518be110c25f8a5687db091c621429984ba008c2ec827f08be0d5c1b482910476) (ReplayFast.packedGroup 6 0x76c1c3815f163a0c042e08681045e3c2c01f8c2c970f036c1ca8b86987703ec6b84c3784463cda619ce9901222eb2149c3850c1e0894149406780ce08ea618c5651d4530be0ab8169004130b628c81f698571c541dc4c279d2a0ee2611ce9503fd30861c7839113d930567498f08982319e43704c0986c60d541b48bce980b0d8c1aa8302980303cc0104bf582a600825f8c2db0ca50ab61568b1097d30c0c1828043045d2f9616d865b1e212f8633b8f9297bf0b640104bd98cc21a5a5eacf09072a42ea5e8c54103ed1a0e0ab80208d030eac35186830d022f3e75e8fbb06dd2f2616282cb145d2f160fa83bb007a3ce25e0c2db06dd2ef606d81fe96c32d841844bb986de3af4137859e976b08941474bad82f63a6403080f8974f3a541d94ba381ba155c0ff4b9d84460a3a178c2f106dd2e660b681f6972b120c08c48458a7e2112224c48308912e461378ff8971f1d541db4b878aa607fa5c2c39103fd2e061c480cb0521189e3138ff896fb189431f4b79874a0dba5bac26f0bfd2dc639386a886430e1c1904b6f82ce13425b6c09b03e92da61968dbe96cb167c5af823906352d861b1829296bf19cc33e859e96bb0b5c7e24b59870e0eea5abc385044a09ac1464b53814a43e25a6c61f0c46167a5a3c3951e2d2d0e3ad9092967f1a84787414f8062053a054c42701512cee0ed9100966f0df48834b3380123d1a597c3a721852cae25390d4964f12042244b258aaa43ba2e9c1050ba52c761c3906c869f0dec823402d805a0d3a1f5c03307d51b6e1e986da894b0f4c2524b1b86fa442a41ac55910692c6602f85aa962f109c7b44b1180663e92276c5e109d92bbe1c49026864314fc820405580aa0c8252cc39f0f8d1d5e0ed875684130774104458187ae1602481c0471fa908ce0238232917b0e7c87848939f1e442a434cefb08ab11541454845877607d40488ee8907705ac0fb483587321aaa3f7c6730cfa44223cfc55d074e1ad23c9c539092a15c23bfc37505960eca3b6c663099d1d961c4907e8eb702fc85e47498182436a39fc67906391cf6312872b8d7e035a386c1ff202e0462013c08b0056009a384c553030607f237bc55f0da215da378cf0d0d551b862b283ad0d691aa621985168cd7198c8414207840e15b22fcc191074a0c622fac54103e915ae05181ea8a5f1aec32145218756189435944f98aae1ad4358838d0c2a415c0ff44e78cea3dba1f6c3ad0aca035c35a86211edd0d962dc881e829f12f4175814e841b00ec04241e39b02360c1208d00811b077c0f0808c8293005c79640a983721caa047c08f114e051c45c408f829a052444f408d842a00fc010406b982a012e025808d0152023c055802300d6012c046808f0156008c054806303c609845d38cbb08e211ac672862f1999078e025808d0152023c055802300c631ac5ca847108d631ec3178c6e811f023c639825b1845023e130873e811b0234593404b8c560234593804b011e31ec12e8c98811f023410680ab164e012c011808f00d6078c031847106c9078e0f18c6a86cb2e6412e8b9480971a2c1b2808d041a02ac593802300ce01a4030808f00960fb4273847118d6091c62544e7972a091c5c8436589ce0d941af85df0645139e10680ab0046001c7f185b30462005c10a83650a5e13e417d84e689f30d7c1b2831c811f13e40478c3e89f3091c1258c6289cf194c84d40ab807e02aa106c08d0dc208345998b2b04a22cdc187808d04a22cdc3498b57164a14a41af85210a5e1a2c27a8b530d6a138431c862b168615c45a6856b0d522c42106c08d0dc214a4297820d18462c5c1878bcf0d261a2c27a8c3b09c230f429485210c7236a42b8842d0ad62bba106c25704a6318c188869306be14a427c8439190a31ec1878bd5041a177c10b85b306ca14bc6418fff0d2217443548c6b09f631fc32983cf09ce192c2d785f489f3177c10b84f90bf117d633588930bea167a370cb2f187e445c61142ad8dc23e12144c199039907560e0807e815716f4144822e811b07545fa805d01562fec01182ad011907560558c01048a2fea055c33901561bc402c805d00be016c5e88bd5170e2f7c12481d48de3008c376c03501090ab614482ac83ab2f94025847117d102ae0558007006a008a055c6ed015602140be85290a5e016402e805f0de2012c34584fb0f461bdc11e8c4f03aa2e4237bcc6f03aa2e52378d11518e61e4c61f46ed815616f4117828906d20d5c81680868157021c091802300ba18e405546d781b204922d5c123006a020a2c0c1df03c2085c03580208aff0be4267457d8ab207fa25bc00701fd10063bf83e887db31ec1238c5a87cf3c2416ace95076d0b3e0358ff483ab11b42358cc0830b0c4427a40ab97f630441248bf4815302a461f826118a502a6123824f18e5023e12e8c428097005400b85d90bf1009e384814e804b16ec01d85aa8047008c5fd8025042a085c88a4025804a012c01c802701562fea025c02717f607840ef80210b1a009412a825f010a2fc460083310461009e608802387da008c0258027011e18ac666408f804a009c5fd8023011e16f401c823104be0ccc648408f804e2fec12a8da8804f0614013804b0c2a009410b808f046a02a464f846b05a902a60f081df004e085c054802117f6012c7e38b5f021e14cc2908025011e)) (q (ReplayFast.packedGroup 6 0x440633f81991ef60b3c27b50ef8b6e0a3a871c37b029a07a263bc39918ed435638181e8a19b011c7ec42ed8e2e1d0c17650c380ea1c3285dc05901f142d6005801300fd427e32f859ea1370a441468ff1807e3fc2849c01b001a033a810c03f007a0c0278ecf1d2041423618280430605420e15a82b100c63cca83fc559073207f22bec3990af9118629e84610a56134a83bc32d0efd41b681080390601413613880b51cfd412630a80d9056506860d0909ea08f05a4114c229060d2e3e5c786aca083086410b82b0a05b08dc84f8061056535ae7218e15050235aa813d0c107321564826502186023e441174ff585ae198432d8b649e4f1a9c7934fd588fa19027e2c1a1033600827dfc53d1d2d2f063528bc09f7700f401f83068f7714f43dd4fa59a32343c1218d0c98670eb46194f9d800e03e213ac09504e90a1e2a08387050d2cce1ba83b88d070c841c381db0a82118c3ab8b330d062d62398c3a50e6105b6331853f02d932162ac83991d261f346424f93874e42d27c8c3010b820c125e4c39701be186c2aa848308661cea5bcc2d716f129265e48a4914ed05b60b68e9697d30c0c2de8be89d3f155474f4ed581363b527c2c7d50d5d3dbe80b81129ed300dc0b94a49858a0afc5244f478d863042796c56304153c5e30a8c569e2309a41cb80df219938b629e845897330e54749873503fe0a942a28b988e371c6c3ea4dd584b238b2672cce50639181e30e86069a2714b428f84cc99ab33546898db7049e3752787c4831c19385e38a83b69c1b037c08b4d219a42385c83b8d329a433484127825b1c193c361bb8f0b828e07a277cc05900ba0aba779c195213d3bae16682c314ed3b7e69a8e2f0482386a690cd2104863492399c38504461cca1e2c39f07893b6e2b181a30415079e05181e69d9b149405980989d6f09146934bf1895a19c432d8bf09a47352c12a8d229a87103c6a14b1d87322c72695cd2b1a6a09246a54eab85ae0c62753c38502d203140f74d8380fe33b401b81ee9b03098c59c825f1691098e59a8c6504c631d2678cc651882092c59a4ced806a0202672c5e700c608ea66accd5049a092c68c4cd59b72098c68742f385e60dba668c0591f2132ae1c2822302d20c02653c2d70cf20c6a5ccc6150871032e0658add067a2e62646c03505152c7613582af1d92036430a8b1d0af931be11c82b087830e7c1e04bfb80ba3efa5ccc0cb15ba1b34065808915b92d5e01b8306963b3a4486048998c1e2d5a399c0c505150a9e30d82a68e6319fc0d2831c8e5f14fc5cc46b9890e0462153c0df054d032e16680ca8a670b5c6338eaf0d4a14ca065c33301962da44b8468581ba155c38642a1a14a2c52142cfc706350a0e34286b8843b3e3c0f240cb85420e4c44a8899050a076c1c3815f0196299c1ba82cb19aa0cfc16b8b1d0602198432d821d05062a641d18b650d4e16445e7428384d23394397828281970b3419f828502be316c1c381db11322254150839305ae31bc58e8a210cb614cc54c8bbd01b61c8c38080cb160207bc04d8117091a2bd2299c2d71d5e0e8c3538b64850b273c5fd8a6701420ddc1428cab0e321c045338c8d15e90a166538bfb14ce0b2c19f89cf06ee0a841c986a119da1c6438187010e621d3c1dc86bb0a660d541d182d7139e299c050833f1132225414286610cb62d345b28af519822c04303c6071ff10a16533833f060e087448182850c021a7c7f18af5007e33048718b0108fa1172299c3a305ae028444c88950e660c1418082670cc2196c10e8b4d16ca0a14353860119a214cc2ff4ceda1c2299a653c9cf17f6299c165833f05420e4c54c826905ae329c672ce930e6a2ef451085f9046a186c1514ce18cc6059c18347338142075c3998283043a0c041688745194f1c4c87047338e661c6c8704bfb994e0b345fd4ca7870a0cfc4e7837711322254150839315320b1416b8c6718de28842ac8bbd01b61c843818cab0ad60c141808b010cc618440f5809b15ea402403a845d08fa1c32154d00908b90a86150833f194e040458a83ab05ae0aa433c89cf063a06540c88a2107222e8c06e872119c23abc7668b8a99c3299c66dc70321c10a8619f82d7162a2a641d38b2f0cf20b141c78b0f063a0c6c0c882351442036c5c387231d261cdc3a682a1054e0d1430a83b90d763c1266ac09b014a07dc2a08b00985b03643ca46818c220a3a1f6c0d70c3a0fb2154c2d703b60e1c65383a306de3abc0af833106022c742e08b1511321a0418d82a918593346180836f043a099c1414ccd9746331606e8c52998312348714cbb985615aa65bcf6b0ad532be0508d56995704fc0f44ca78d462c52651c3770ad5327e2aa90489933016403081ca971f2e3c3eb4c958e9a32467498ba2991b121c8714c8987222e8a642c835204207f2641c74f077131fe31280d698f70e141d490bd1d4e02cc06285190a3e082461e802098ef4304779857c97f72ffc5fd4c738a3242325fdcbfb1d5d31be0ee83a503220c745af8c6b8d4e09bc1b74c67870a08943308302977b15645de4c63831e3e725e8c0590105032e0658bd098bf1afc6bf4c5b844a19841834c578d7e3c12629ceb70e45313e24387949897062483c4c4780ea121c3864c43894e3d4a61fc39503fd30f60ef82d91d55300607a8c00850f05a41434c2d85ae) (ReplayFast.packedGroup 6 0xa440108e310455014e8dc8c12804f083c170808503560f341b585310242048c5d48b7b0132014c010919102622f1c25d8026a37308542db91268f231a9c35283d7237116b6023836b06b21e442d68290a24f1a9c35283d7224d47ce22183e8a3e3106464751efa3de10542108ca0a3df32e42078ca4a3db10642128ca080af314402b8cb88b4f1a9c352821507aa170c2cf43e58b4e12e421e83e4a3d717342e78c4c892716942d18cb2880310f42d484010925461e02e9186a3d31dac7c651e78b7e3a5a8f2c6bd212d3eae366833d1f553e161c181ee8bab13742ea866c9b433e9412d824f1b411c962ac83971e12186c3928f84a3c7126430886429fe30e442a683ca9fa7037424491788443157c1cf817a806300c42d782209ce70bec7f847879fa6137c2c285130cae1ee43c344d580b600dc26a4e6d9cda39cc20f8e68a3c310346f34e6d87fa104c73651df847e38ba8eec1b309be144a3d6c443005e1eb47b84e619cc2103472f4e6d9cda10347394c2b985639ea3eac7d5212d476e696840d1a5d15c629185708de3152c37851d98a7a132a8ebc05d0475475629c8f610ae13a5e29b8e96a3a70d3c7b58708a21b44341a146b387561aca6d4c21f1b5147462ee8402a39f039c82b51cd86f607a28e0c0630b29329e1998ca6a0e30ddc8e043c587060f12625c1551895189e1398626993f0e5c64f44ed80d213b21abc36900d618041ab829084030e641004959871241c23d3c3cd0f4d25564ac8ac30a1625524acc50f0a1225628e5cad70a16257a8e4c30309920c028e3c37d03d547160cc8f78a3871c6c73d51c186fa292a7f3cfe715e213f45754fe78a0614245834ce1867e338275bc011000e0352441c5030a12220a718c1531fcd34de75b8e31048e34da75bc25d1d6d38a66968e29049638ea8dfc54b0a9a234a8dec3910e113c961c88f24987f036c61f51bb8f3215b28dcc5e90b3d463656a84fd15b5042e2a687130e063a4c3cc81ff021615b2081c103231a33fc0868d4ca36f01041fb45c58cc217125b0cb6107e9171611285c4a36b152c1e551b386ee0f2a8d8c069040946be2c48ee0a35b14ac28e84cea2fb0df40f447d5a2fa1f52378c6f10ad946ae15f8a4c94670b141658a32a2eb04e40b94d21842a45d261bc385051a30dc14842f19a420bc463a8b352353093c6204d8187262cfa131cd8104c51cbe1c3872e85b312ac16c465d9a22371c1278db485b70b6c32e4b7983ba2de26c0cd8104ba098464b51a7985e0eea8d2c37703d545d610c828c9e3345d41668f189e733eec79c4fe7895e3f9a514c2c51451468e77d83f30db216fc1834e2b9a62092c71551a19d2a2cca8cfd19f12da1414583519f8a1613f44b74b61808e2d82449c37d058e224a467c8a10a16233a8ced18b2231466e46388b316362332375c0a312e907ee2a686eb03f546661fb800d0b3d3e9e05e802085b30b647d34fe785b23f9a8cbd021019d3c6646382c722e9197632e8f1897730e145dc4bf5807a2fd28cac7031635464e00680d48b7716ec1f95191806e2fd4042518f83163aaa8c6c109020a33d28c5c37706ea26428c4c05f230f00e404151858722308a17bc03917a10bc617b82f09f6f1a8c16b8fb6a307072c17c81d096c30e14020804516c1018603080631d5545ae11f8da291ab23548b55181870e076c5efcebd17be0dba8bfc05f025945f63a5856ca2d745ac51382c911cd235616688d491932324166917c9193232416088caa2fb0b0c4f245f5818217d28bdca830a1e252a4e9d17b13a60b14463517b857a0b2c46451798a9a0e448bbc56d0e3e07fa8bac9d70592232a8b9c2d503fd45c61c78b3313c145be28d813c91ab0b0416388d4a2db0dd4471516b85860aec46c4c778f9a3a4c13583a318ed45a629f8aeea13f196484f516796361c545994a2387260e4451151658522010c8375163920642dc7a5845c82cb05940e95161992a1dfa8afcf4b204607ba8aec16103ed2cae29f8b2aa2b714fc0fa4315862a0dba8acc0c502ba07ba081cd571a22040c6b84f9d80123e728abc03900fd455610d801d002a06a4191513f8aaa037c89f45b98b72199a8a3c54102ba451a82fc66320bd454e01a81c8822f037408b5151849e38ba41dc53f0712031441d514f81b61c325dec397177945361c0904e88ef3a8423b514b8ac63d6a883c3a3220d452610f8da2a28f031c0f85145832207328a1c671095a13c2699cd33083234ba08dc48d02350a8e35786690545450613482bf17913ee61c18fb8970318445c0513f8c3611da89ec009003205da6c3c1451b0d32de65b8ba2a27719dc7ad51398e023c3a176c37b028a0bb41a751378e263a4c890513585be0c6a899c62f051d2e3e1c98b8ea2631334267865f07ed44be74987cd18ed32ee1bb8cba86971c0c87142d18652385c1a742a386960b4415144778866120c23b512d85ba0c72895c39f22530e041e3510da21a1d32374c6e906850a0e1d38282a24f17742cf512586a60c72891c3a520190b8e1cd86c30cf20b8a155c6bf182109d6155827485470c6c11a82a299cb01bc08a45f9a1ea064467285f8a2430e645d1511f851616f4885511d846e0aba88dc26b1d76445e1469115807e444e2db8230a2230b7c887c6591e314436749857ca21700e411851079d261f34642836318ed)))) (q (q (q (ReplayFast.packedGroup 6 0x2a42db80250d4e0dac352835906c208542ec859f001e3f8c3188c710522337c126824f99260f0c1d8885a849b052424980a90a3e14b48018e731786134c66c84bf1115052624980a90eda009435386a5042a0fa412685b70bb205242cf800f1fc608c4315836b06b20a44127843d10d9093e007851f18f20a547e38c59048e2d2c08e8ced1d523cda126c49305ee10f421f824d19c602ac5bd424d87d2124c17b843f049e184c055824c8c270fa424982f7087e1b7217bc3e90c260bdc0558b7b08d6093c5ad42f78c260fa43b08c7516f611ac5d48fc718aa091c5a4811d05ed1d861f486130dbb093c23585cd004a2eac2ea8b9704be2e6c188830f17622e247da8054849f3f1c333803f049e310413086dd1661093e01f824f04922cd436ec059023a020a333cb6b04922d9a309c4930c2600943338c748c27184c24980a90eda009404d836b06b20a443338ce304fe293a309c49308d60fa401285bd0cce31d43098ba91f8e3152309c49301521db428f852d048e09145a48c9707922ca467484d3178e12fc57d45d597522e5c1248b9287d3124c054876d004a1a9c10a846907d233bc05585bd0c262e0c21f85d519ce199e2e687608bab1a9443685f121390fa62348493004a16a421e85d5169e013c01483e90ec63b6437987a90cce31f4088825d048e01e464d8c5d20060c3c5e581ad17d5199e67385cd1f5d1756300846901521db4320803906d60d6480a911308d62ebc148858d80b200e428f811d1e6e3aa48ab4493815232942ea8ca90b1a32b431584928b1b02a465284930b1a18042ea8ca90b6e1a9c1b586a506b208542ec859f001e08bc14885d5195216dc10a86a50d4e17642cf800f046208bc7e38c49029202a43b6836b0a3e31a41238b3d023a455c7548c368b1b02a42c68ca48bab02a4652846908d632c45cf8fc70ed116362358b9e892711a465840018d4a199c343869105c2337464984bb000100be01791f2852b11ac5d5424d88d62d6a054c58d004a1a94126829519522d2402784930b820bfc6898bc70cce02a40dc84bb05f6073c36e8c9719d6092c18b8c548927163414a8ca9049a2d240128ce909722c5c3ac875f1e463bdc79a91dd19d62f9c18b91fc852b09343dc858d049a1a94131829507d7170417f82fb1a26199a14ac52d0a3e132c1268025052a2d441308c80852b12e4575424d8b1a093417f83c918260fac14a8bbb04be2eda1f5c58d049a0f246454295804a163460985cd052900060dd84dd00021b72126c58d182614b428f84cb004a1734249824d19660fac7c68bed0baa0c3c630824919011756126876a87d700943b38ed907d62f342ea876ba3de32722eacb2905f242d42de80532045093624985cd004a47a42ea876b049a311412f8c40849b09341248c648ed71dac5e9824917ad1dae01c81c48ed331241248c688bab124c2e6852d0a3e132c012876b17b63e343b4878b17ba12e465a864b0ba92f7626f852707fa14b4278802515cd2f6e29383fd0a5a147c26584930ed613c40128bdb061e2fbc5ee84dd09722b9a5edc4930ed6163434d476b8b9a009418883170ed63e345ed825f17ad1dae2e680250ed5300e8f88c02a3f31ddc89f51f184be2ffa8f7c25f190147b60298086a16b00e417c81c7216a05da3dccb3d04c231a232ac5a50c9617bc3d487b90ca940063b5805499731eb45bd4c8b9952322c12f8c689653010c800458d8be216dc01286a70d4a085443b859e80a70dac1ac858c804b00940298c0b08362ca23b6c5310a3e116c05584588aff147c296876c804b014c01c8025222643342bf91ed1979163609182908aff0094866840d180d00962c6805900a6009400b86a70d4a08542bf91ef23f232e45d08cbd0b6e47c42cf51f98b1a014c012857f23de005c35386a5042a47e42db91918be2167a2bfc58d00ba00948c8920300b215fc900520388263142900c413174915fe8c880250b4e11ac2388cd70bb215fc609519180a6163401285a700b232e45d09191197a47c62ec846d19850cee2348bae804b014c1b583590676021c0918c0b23e2103c6038903004a0a422d6c5ad120547c6029858d00b2017402d801706c21a9c3528367042a48048f88ba8a403302c35386a5042a304c2db859f0bb211c460d433b86c2163402d805d002e014c35386a506ce085419d9191197a47c62db859f0bb60c8a8c8c58d00a60174626857f849a15fa19dc419067515fe029851f0a5a47b48f89009079215fa19dc58d00b6017419d8c130bb60d841b3832286770d841b5858d00b20174157807b002e1a9c35282150b3e16dc1128c75067623522c6c03900a60dac1ac919107aa163411791fb0b560a448f68639197a103465451f99952102c66751918072020c1b58531232248042d581210131464601c808506ce14b410a8021240216ac8fc9191031604f2900c039010a014c28f852d23f643343359008a3f747ec20f840d197147ee6508413194947e61b58359045608c42de829080a7014c60391fb23f246241b583591206416477d51fb80a646e48fd8ca923ff46e410a85c30f2247f662a824718e947ee0298261049e47ec7ae8c48a3f708542e18791188147e610a8053167a170c8fac791166246e48fa8b48a3ef2cc48fac2491669014e212805282630f5c1b5853106b2085458c80850132) (ReplayFast.packedGroup 6 0x10a46a142b986fe3eaa127c391049d0ab61d4817a853f028c81a429586fe0f1a131c393076d093e19683b6849b34dc714422f80ba13aa107c383207507562af8574838f37ac12a8dc2830b06146cc84e11be1061626f84dd1b3905260a48d89097236320a4c4bd0976378a054c46b1af9014e77d80c31205009e02380010b02402a012d0cd0cc64022000c001004a303a000c5ad000100960128001219a240c77d900900a60dac1ac80a902ce009a054c35906ce198c18240538002402477d80250b8614b4017c3c900a5009e82c8086804b00040128027005e47fc00085a7197a177c6368247189900be0138025015200048668027042a170c3c885ed005d009e00080250b8608548fa8b40804b00042d385c307aa1a9c35280250bbe3ca4000890308fa3f2477d40258002169c0138025120606142ec814919c506160128001120611a467781498c223bea013c5ed0002433401791f6804b11f400085a70c0200940ea81c7004e2d0401281d5038e2d2459a8185004a071c00085c307aa1a9c3528f290291071e0ea8001120618041b583590522169c12681c70bc6083c65e8c6d04923132107c1c70002240c300836b06b20a4411785a70bc6075423585d4838f0004481860106d60d6414881c7041e08be00090cd008e0f541b3852d042a08ba0e3c001120618041b58359052209340e38cc2849b0004481918901863bea0e3c6010002240c1b58359038e0a42117c059023a0244799807f1d9e318c5fa813c838f00044818efb018646240e341d58002240c300836b06b20a4401285a7219a46e42ec81d51f424024061808702ce15fa107c46b067507565a0814988d22d3a098c71b193d014e5948f88805f01bc1b5836d06c2098c13082f0804b180423e80010b4e00948dc80278bc21902012c025183611a460540258002169c2f185d9004900060a48f5d000205248dc8025849a47f2000c02708fa1db4000802506d60d6410a802f0b6e46e46508b41007240548898131197e0a4421e81d51986163402941d58d4e1a942ec886d0b3d04c600091b9194216dc013847d0eda009435386a50d460854055862b16e618dc661843f199621b42cf85db08823322017c02f0291014e2368ba0805f0854017813100a62d2c2de879123ed06161248b3080a7014c60b83d70d4e1a9410a85bd0f22167c2f08c7d04923172029c21500a632b42de87910ed1014e01285c9004e16942f787a91db2384402f803907ae11f43b6821500a602ac2de87910ccd014e1ac851f16fe014c2368baa826300bc1eb802708fa1db401286a706d61a941b0821519c632a405585bd16f61e442cf8c75087e31542f08ce705620a6c53e402f805e304c603813100be08543c885c10bd23b847cd85270a5a0c3c0c24131804e10f42d0860107ae11f43b680250d4e1a9428f852d042a19042f0859f0b8204c46208c6109960f9425c81d50eba160c3d786470d9a18141638ac88263173c12481d5190100be01783d7004e009435386a5042a2d245a78b3d0bc2167c2e08b51026207567d787a91db20f92098cb490b9e172c5988b550622098a029c11d01223cdc03f802102a20eea017c6010c2a3f54013c001004a303c0138601005e04c40298cbd19522d242d48bff163232e414a4053a3722d0480a863300a6071c6614131805e303c0138001004a1a9c352851f0a5a08540988ca1197a0f342d485b703aa400c1178bbf09a6331c58884bf0eb2083c445859e841f171c2ec85db0bbe330c6648c4d0bee192c10786d483ab0004647800104ba31b2098c02f237231d41238f5d18a900be0988c0f049e00ba02bc05b03a900be2f68001005e302c14a8262805f00bc14a8b351eba015a14acf97183500be01385a1000200945a0802f1db21ea42f785cb23d60c44664424f800202a47ae824d84c246a2098c13117fd08be35283ea838f00e430a802506d6149c1b0918717a2020c6268ba10572016c14f88e9041603744f34131981e009c3008149038e00e402f91890242014c09891af045d071e0e382611679071e60780270b4200943d681c704c22c7c7398b510b92009425c865516aa09241888b30838f17b413141498002302a017c0011942009c30080250792331c5888bbf038e0be48f69022804f00040128027194232fc2de8c6d0c7232f40a48b41007208c4170825f191e0f2417c8cc7005e2efa0a4c639197a02a61308c6c804f08541eb91b9015232a467185bd0f2231d462a8247169200e402f9189004e08c2054cf5d17fe015e1248bf6805f169458882ad1db216147d64001829202a42498001199e16942e6802518e2097c1248c9318a20c4466e830f20022f8a000c149092602a401285b7005e0bfc5e18d13000100be0548149004a16dc01786a70c6e1a9410a80570bbe167c00782310666337c638835906c2093a02bc14901523364017862b19ae31c4249802506d60d8428f852d18a20ac414d82451926400c5e184d3097e29fa017c5b70292124c054876d07fa009435386a5042a334c1268cd7052a167c2ed85df19ba314402b802f16ee44546388247168a16342388ba4805f16a401787591e463d9a14ac00f1fc60524054824d0eda0dac1ac8291052a337c17b869319250bde63885b7001e08c400b836b06c209741228b4518a2163415a8594852b02a4297824d8292)) (q (ReplayFast.packedGroup 6 0x1b044284bf78abe2ec407682048e3f448438f8ba0802f076400b400f81d2003a5fac4af033a13d25f9c6bd168920fe19f81cc88d70ddc23582628997133c41f84ca8413157c1044bef8c362cfa5a7cb4f0e992fb67498e7897d715843584be78abe1f1c007817a97c714ec81b4bdfa39e3c22428c53b217d2106420821f10a12f76048803d001d2f6e74c8bd786a207d22c8c59106660b5c2c9858916c91e7e33c879e97ab01942024bd3822639f40f54bcf8cf23c1a007c00f1d352f3600791989797003c8d34bb9801e2ee20b2c00f02c92f1e0078bde9787003c8c04bbf801e2fd25ddc00f185d2ede007909e9767003c7e24bb1801e318a5d7c00f1fe91a0e00786829757003c6004ba9801e2f3a5d2c00f18112dfe0078c7a87db003c1f64533801e14ca422c00f1089139e00784e68fdf003c3f7481f801e207a1b2c00f06c91d96007876496d7003c84e4b65801e2d925a6c00f16992d7e0078b5e96c7003c87f4b43801e442259cc00f1dd12cd60079090965b003c5a14aa7801e387241bc00f1e61167e007859e8043003c010468d9dea16441ec44598ac219dc35843c382422f421b3c3331df90ba617383c31a2d0b9e213841b1bb50b9601d83f4838307045bf8c028383304c0e08c1f16fe0b94346851f0a5a0d9c2da84cb05d232041738b3518d212e42138aa685d300041748b3904a22cb21b3c00106ce085c22c8ba505d22cb222cc21719e10d9e00786a50d4e4642174c00104a6097461442e580020d641b382e48383304c5bf8c1f00020d641b381c105cb1a3418141c1983e2dfc60982e900b61a341ac851f0a5a0b942da803b1f420fe426781c1010217d47a442e5801e0d6435282e500021a9c1b585310a3e18dc31e85f30be20a3422c883709aa167c5b183bb0036464a174cc1f16fe1a2417442e585c21a34172803706b2147c296868905d2016c0e081371e9202040bb85f51f42132a173c00118ca30941738c8085d30d9c1b0831c85cb00041728c2918720ba45d94837946e20dc89391fa85cb0b9417382eb17752d8e0008b63184a2dac1408c78974b094411e8c4496ff2e945ff4b6380022dfc5b18c3496ff09f413d8b7e974b2e94609825500022fca5d2c693183d2d8e13f8b62974312241de410b87220ddc0f587030216320a5cfc3290eb12e6e25384ca80c3003c1d1826b05ae3abc61e81e106ae4084010806122392e5e02389031fd63f625c9c00f01623e9a3e4c00f01721f22046c00f011a008a5c4c00b1ead197632e8b891a32091c6dc4b8984c209246874b83a1c627721a1c327058e0d0a5bdc13f1cf52dde64f8e911e112dce1988fee96df0c948834b67859a0d0a5adce7b04c604fc7e54b5585962cca5a8c0f121e92d3e3e68c9e9697028c6a74b4981e20ea47734b4586e62d121f2ce930f9a39e41f291e4968b0ca41db4b418aba1ac2131c37704c52cf61ce8ec896631b348a64b19817e0a2a17bc54b05ed2c4638c870121f1222e1c190548f831f04445825104aa08f471a488b911608fc6ea43c58d9a0f12474c3831f851eb62d487ac885f1b347dc4415882a10bc69d488d8d9615da445ce270486390223bc55708ee3c22442c4771745220e1c186bb207521de366820e90db03c48914865866a3b0a42dc6bd1b011ee65d391bc8f5f386c71182491c251ea62b4849c8f1735043c58d468f47036481342ff81e20bfa3c8c09b02551e2e2078d4a8edb0e3c1dc476b80020dac1ac828c8ed3314c0ff476181e23ea23acd1bd1d2a446239fc3771fe117061c485c08dbb0e8436e471b883a34f236ec6c321591b5610f87a28ccf0ffc23943c187560f0232ac2c71665184e240856c8c0b0eb478a45f79c4a396411e8e388bdf0e0c7bf45ed874e0cdc33c9125209d17661ca91d28bab3c2421980e70902415a2e7c395229d17360008fda8b9719a42e4c3a503223fda2e3c66316dd170605f8eba8b5b0e3c1d945a7843e0b1c70a45a58d7e3e8a2d0c2bd0b1b09a42c2c0e717a90f0631282b4867b0dfc19e83c08b07150406081f68b03150486544df85ae0e9c39f449388223462235c71503d111061cf90b887cb05f433484f687af1aec82e433b874e329a17bc48f0ad908062a591e4802f10cc2418200801f21dc17b833b0d9a417400b800f01090f561cf900c85ef21941f286bb07ae104c22083d505ee11aa1eac3d7083211041f283d50c7a377a1ebc3d508820f5c6ed444187ca1aec2068425083e0f5c17b8dea87cb110426f83e5092515fe1d88dc28a5f37441d88dc089bf14bc26f43e58676005c275800f038a020c1eb83d50d221a2c24d84d109ee0f92297c425081a0f5c6f544df87ae0f546ef84191bb5124e24983d71be60f548f044bf8abe12ee29d857489270f5c2498dd307aa10346e8449387620f54249840d1b81124e1eb8dc2888311041eb840d083e37a2220c3d707aa39b42358441001e005c19d83d707aa071427586910d1613dc268857907c9110622083b11c8e104c724446b87ae0f542358e6708563992235c419082639aa220c3d707aa39842098e5c887b0ea487843eb8a320eea1f4c3811efd0f96441888d09fe221219dc3d50676106c1e1c40d1a290cee19d83d707aa109c6ed433b87ae345a17fc3a91d310be62348e0685ef0f5c17b8de90c7a37ca17bc40d07aa379c31e8ddc85e3) (ReplayFast.packedGroup 6 0x30745e88d1d18b2017401382f90b9931660548dfd188b09246dd4bd1815209846fe42f99be2178c62240a99b9a02a46f88f871a3a3ffc5e840a985f235f40548c591bed02a617c80a898b318cc622c4711c0d0be617c805900c634745d2cdbb048e37321e1c2451bb10be66e682f91b620f0c68e8c1d174a2f461238dba8787011c0428b1917a2402419f8f871be2311470386310cc61a6217ccdcd05f237dc1298d1d00760f0a17cc23d1b7637341298d1d1f0e3f1c17c8df098a3094c68e423d847a3732622c46908e237dc0908d7c985719cc16f831c97af0814101851917ad308e09981af030d307e01c8ff2982b077c59a835697eb1af44ae4bcba19a11725d7c6211e092e7e35f8c57067219e430e8621176e1a624acc3770e9a1d3c74987031cf206c40f4488f8666223a3eec75b12b11b0e24487dc8bdb0dcc5cf444186fe1102210c6c30bd90bc621082f0968f15345a34ba5800240125cdc0011fb92e4619c8c6080af00dc02b4b658ac62fd25b0c5371735137e19984de80630bac018483d86ba20f259ec0011fc92c662db910a8c17182c5c8489b87462d92447c3a3175d221e2dd8b6090fb0e1c5e54873814a3302153c397054d14ce1998532908f0e5c74f4843867e417a171c33705c520f61b58ba487db1afc1f6465385be194a41cd1070e9920ce1c88b54903b0e843618f14801f3d8c0078fa8903309ac5c047e199c2240c2e340f98436085c07c46c1982a1e5a340c6d11f7118b6061868080971b04598804b0b372184160884c8097166c43086c1042e2cf4025876b0c5a307a2cdc6c1059a1fd410c82150f46166c1bb88188b3731c4415823f0b36226a3d1c3891631166e10b82150b3615cc1a88325048a094469087c10c6e384a360c3bf10721b0416087e1106631c411f881d108e0e8c2cd45738ae644622cdc21704320ac415786150f450a762be829d2181090e10b859b107a38bc1218e56907b08f412a8e36905f1c0c3cc8ba0901b0ddc1c8854d0e7e0ee40838c22847f085c10c823e8ff30b2c657404b873a012a3f1c3771855125e16284968fbb0afc06f87948e4b0e4c392479f86f615aa392c6bd23691b0616682c91071165e31782b2892f1ebc06d8c5286330ce4880423f8756314207cd15506720c6a07bc6bf0dc1033607c80f7019a0ebc2cb8c5906a2311207cc3af0666165a07bc0cd01f203341d78597067e08542ad88190432418436585790aea1e4c631851b212613c4334867706323ad400a801b01ee424c24b87250d8208fa392c7dd0ff21c943f146c18142028c41e4497842e0aca18cc217042a18cc3e040f98326418407c40cd819a06a6360879e819b03340d4832d101906a610a83af0b2e3384447888709fe21ca066c819019a414441783af0b2e0cfc1bb888f113620ac2a881a9063205f419f821704363d04392884c863307f4749874d20c20ecc16687f48353154410b821b042a19a418f831b02fa0d440fe83010e4204fc86a40cd875e165c10b821b066631641a88319003a00540d483af0b2e31641c2884310320ebc2cb8c59070a003400d887d019a31641c2800d0036125c06a8d5890fb028405387f5092e21f263ac55d21b115ce3a68e930f9a31d224bc55f092e14e42b94c4d8d961e4a624cc4d1ac231246a9827d1aad31e615e83b298eb15f482490c098e3085c10c83a90b3931b62a586ac979b1af444d485781420792429c7530e962e82401c217042a386c8ef8e44877f0e6c1df47af8a9a30fa1dfc7af077e003400a8084877f3cec82983bf20b917de10b82150bed1ebe366905307060dfc3d7905d10a620640a2880c8f5f003400e905d02e2210c10b821510a6087c6ca8d93048e34222cec0f1055d166e10b82150f5d163e70f8e4304f635b2025c21904360e04690804b06dd033e83080ce85d30fdc26640cf8b2e1b3c067800d002a02042c7800d0af2125463183f705d221ca2cbc59718d90ed674383b48b2f033c080800d002a0204365859b0b2e163c2ce8579092a318c5e682e91006215c1668ec681f3157c00a801b0f9e05ec1d480f882f337846ed80d188e235d2067c33901a231c435d857918da04040068015003605e40ea849501ee020c067810282f331b4080800d002a05e404181d281a331b40808015003631c435d853b03aa03dc2bc8217001a085424a8083048218e408180d107123482638c6cb18e109066d08fa51b7209046d54c71842e08546d98dbd047a373a3e5c21704361f2a0bcc00d003a05e2636d0610fe905e629b853b02f131a629b90a698cb1b043024c638b2e005477a482f87220e4c4174c6183323dea168c37b05a131762b0913a98b3003400e821b042a0c0c180866302e5311610b821b0cfe0c6a066c0cd1ab131066208c44847f085c10a8d531aaa08fc6ac4c558722458207ec2bf01f9314631282b0989b31246d6827b1b913126140827f1b45311610b82151b4a36dc11e8dbe9883085c10a916b1b6930e605280a3132530d615a881f055d30be24088cc9853032c4824c27856a41045d54c258022001c06742d585aa07f260dc5c71df633825fbc011000e2fda182c2d706620c1260bc38f057a459a609c391058a309c61f4c0f87521f1a23cc54f090e0ffc23c4c0b982a1c4a604cba309123312603c2c51c19300e1d480f1040530061d48be697ff))) (q (q (ReplayFast.packedGroup 6 0x227437d882910de0e4c83087b48df71bec29d86cb206e224427f88748df741843de86fb0f62209237dc37703ae0e4c35083d307a215643c086fb0e2605f48718e7b1e16328c3f3813f107e1f623dec6a107a60f4440887db03b215643a0872122411ed63f8848d0e17037438547b18f3e1f7a3d6c38f072220823d3c2bd071e1e0a3cfc48d053d1e1e3108b408f070ddc1948f8f069d1d9e073870a8ecb14ec1c486b709ce0eea3b1c483053d1cc616b87308ebf0b5c1988b2e8ebb327c2aa903c8e4f1b4489441858a72061214fc3cd07a20a7c651470b879e0f442ab8ef103fd1c1e3c184468df707641e983d10a2e1c9c0fe46f9858a32ea132c21f04c91bce23e85788ddf158c83446d381be0e3c244854907962e841a290ab0f2d1a6e1618a788d2716bc4a0468b8196245201fc26b06a60b741468ebb007e0082344c6891cde104473a468988521074734429d9d261f3414e468785ee1a0e76b879e8caf0dcc0a2864b9c2e07922fbc43303fe1c8439187710e021b9c2238115082211d22f4c3ed1f6202622ebc15107d9174e2af85b1860205ea228c4510b7516be1cb848917dd168e3088ed08b3f0b141e5459b86ea1c922c8cc29155114ce1c481f48a2703c4159411d823a33b2006c00d182913ae0068b9e801f003400744e7801a2f7226ec00d17ed13560068c00898300345f344b9801a1642030c00d00c10fb600687c887d700345c943bf801a21f20b2c00d02c90c4e0068bbe861b00345dd4307801a2eda180c00d17650be60068bb085d700344474243801a1a0a11fc00d1755086e0068b7e843300341f64217801a14ca10ac00d1089078e00684e6838700343f741b7801a2daa0d2c00d113505ce0068b4c82e300345af414f801a2d8a07cc00d1685033e0068b38819b003459a40a9801a1d92025c00d0b3d0086010800d815200340258c40801b1f2c10b82150f821a24006404b801a1aec025859b04ee0efa054c00d042e08543498f20803b07bc0f883510a3205ea00dc61b0b1900561968892801b00348a683be801b218407c801d059a0b1c02580a9019e033400687f509360faa006c00d0432005400d86a307562f0a054c23f015103e62cd801d9882007419980ce803b310400e814f042e005410a801b09d63b7c054882b047e03fc0f180e7109900760b8880301f2053c006801d0abe069481884bf02e5069617c886082e305c410b821b066630441d280cf064602a4345824282e3053c10b800d003a08540e18c1106660c3418981a502e2033c0548c871c36090c76f8e5b036e1ed442084dd1ca5053e0a782eb01f303e405442eb819e0ccc0678217043608543e08301060e0d44343831a829f085c0068015042a365c70d824310063b7c348868b0bee396c17584bd0b5e192c32b87bd0e1602140e281ab1b3e04cc0a7446986e61c9221fc3971d3903e61d380f887d715e405443c3870e17d217cc0cf21a2033207ccfa30cf2304407c4249864e224a11ecf5903dd06de0ed83891d7902a6054889482131f347498559021207f20d6c3ff1a2d06162af849511190426842883481532f3443040799206010c268404f960615ac4e840498d7a245a019c6cb206d00be09980510da500b60168dfd005e37942128032808f0fac0bd4033805a37f4019823d1a3900ce0168dfd006613046d84033808e00cc6dd802d1bfa00bc01c8dcd04be37641e481c5045e0614268814909ee2b9a023c047006700b46fe82491b9900b60168dbb015200b46dd80331a3a3e1c6f885d716320b84024802f1bca013c02d8d9d1f1a1d9c3838f7d1b1e400c18f404f8066347458c8039005a36ec042833f07863732024c0331a3a00bc6f2840d1f0e37c2019cba5005b37340198db1005a3142019c033005a347460e8dcd021a04246b28d7d007e018c5cd4033835a00b468e802f1bca0be46c780331b9a013c6be8049036e1d8c379842700f106de0db8dcc809f06b40168d1d005e379417c8d8f00663fec6f88411009e01e43778ed9036f00b468e878704ba37620d6c02d1a3a0be46c781b7035a37641878d9c805b00bc6f282f91b1e00cc60e8b3d1b6212e46b284691afa13546e68d7d1aca37dc0178de5087e09ec3d986f90eba107c01644d5805e379401986391c06110c1408dcd0f66135437d8df10f623e5c7b88e0689ab00bc6f2840d0ba511a625c8d65005e379402e8fc71b9a381c2348df71ff618e46f88e03081a1eb2234c4690a2512e602e80350b5612e408e8ec0897335f402e8df709721354289c9611be113566ce8051005e379460e8b3d1b6216c417c8d8f07fa102c0c287a68973307459e8db1061e168a17cc4d51a3a12e426b8f43030a0c3c17c44d58972135c3da84d5030912e62f4869b005e37941878d9d0f0e1d7c77b86911c12109c0d984b90a251e1e0178de50d222c5c704469b845e34722f4c5e905f234722f4cc1d167a36c42d1cdd904a23732260c2551b990be66ec825d1b9908f61308dcc815308f46d8402f805e3732023cf5d1b7500be0548bd118b236c42e1804720123bec17c802f1dfe08c217ccc591b62402425885e91be202a46fe841905f235f45e880590b86011c2608e090b461a6c0e28231010a367417081ab0f0d17a65e880a91bfa101c2f48c4497a32f4468e42f985f236c462cc0a904aa37f217cc5c3008e) (ReplayFast.packedGroup 6 0x186c82b4815867e316a37bc53b03a914e629c84950ded204e1c98375193e0af4744480f8902194630d885a8bcf09ac1d586250a423b2484186510bce06dc75d480181ce35fa3fbc391057a468478447e996361eb676b861280f308ac81580788f0f09ac1d18eaf163a2f043b58239036d1dbe368820e8d5b3a4c3e686ac8ebb14f41f583f11add171e06c90f287a71e5c30943d18d9a44aa0f3c3d111221dbc0f343d190621e1a1b0c17d18b9079e44e83610356171c0f34361901e1e1c287887483cf1e1c3ae81e71002143c42c41e78f0e0d840f383d307a243f43d6871d0e9e0ddc1c983b71cf606ec407475d8eba1fa43c3854b06c2079c1e983d121fa1e642b687210fa21c2c41147e98f0e079c1e983d121fa1c843f4817d1cf220b23f4c3d307a21e1c0f390fd06c20e4c3d6871d1cf604fc3a783771f960eda3aec1e70f0e0f4c1e883610f5a1c7487e874f03221fa46018b5b06c2079c0eb875c8fd31e1c1b081e707a60f4487e87990fee2e843f447f78f0e152c1b081e707a60f4487e87990ada1eb438e874f06ee0e4c8d283b9021e1fda3aec75d1091171e832880e86c30d8444e85c70d7641943d6871d03ce203c1a7903f10a91eb60f3878703ae0f4c1e886a10a96145a2e3c5c710c50d8635d83608d2f1a5c2f9865300950f3e18386970be644440254361879e0f4433c8f9318223c142a28615105a14844278f0901ce0d822e3c7870d7a1eb43c385c7111213f444846b583c61ad22e3c7870d7a22743c386bd102a204a2e1c33f0b8e338433185c30d32078c60d861d0c16240a40ac7ad0f0e141444847ad8f5a227237cc67b0ce2012a377c3371e750f361c786f883cf079c1e6889689cf0e7c2b1881707a911ee1948c5486c33a8423d41ed83da05ac1b084e7042a019437747b58ac6053c10543cd90360f34444850910e9031e05a80c700410f361e6889d0f6a204e275880e8f6b1414409476f8f5a20521e6c53f06422154415882d0732209440783cd03ea3b4c1a8835510c61af45a28b770e9a44bc42743cd813620b41cc81d90a961a841e683d307a21ed43fb80c10ede21fa412c82b105a0e6486d88750a0622445958c430b7e01041fb8749104920ae41588911063140c43a482b90ea143c40781f306a243c2007c3ad001d1ff60f990db06a60d4405c80ad0ff91f662c080c10a82451c0a887d89053057c71890bd07da065c03d81ca803b0074879815d02a21fca379c4850ad90d862b184a70a7e076c1028e9917b6053c1b08f8a8d5b1bcc35648278712419a00ec19321e243cc00e835b06a203b41dd916f07d920963da87f68edf1e043b7878e90431b3476e481789ce05ea409c813102b224440e8862902722443d6c6770ac2079c44b83cf07a21afc86b84590dc2213c3d68615105a1524073847b1d4207fa07bc67701ed20460c9815f107d2026257819d02ae3b12403c62108b120162a484749007062c0ca83ec8ffb312c3f982f904051fee3f98bd68fb307d41a887f304062f6c0c787d905f11fd687a87f38fca03a401047b589121ed23f6c16103e6451c3f647f199221e5a3f7c2cb0722325459947eda1b60d4c05a8c4b05f200841a88c9904051fae1d4823f04051f9e3f283a50a7e080c74c819b0a4a0fb42f487de8fcb03b487547df819e3dda3ecc5250bd11e1e0f388968eeb1af41db444f86663fda14fc6bb1821079e0f38891089e0a7c3ba850120c620123bac4ff053d1c1e134873a853f1dd414f870710ce31a442e47758e0e222444e855d20711c1e3839063089d1c1e22781e70e0e1e1c43747078d9e40c42af882d0af211f438383990f69075636581d48e174304379c46d0af9079e0f3844f853e218a0f3c3cd089e10ec0f388750d9e379c8578e8307ea37fc01d84311a3d079e2ad86bb09761bcc0f386bb0e0f15e424d87f683cf207435d844f079a0f44080870714b222f406c90af0e16028c22387750e0a1c7408a81e70fb2203a385c813102a14343fe4707913a1a842aa87070e162042383c3cd07a60f440eb80a30e0d113e2ad844f0d7615d429c887e8fb710d402547d98fb201cc3ed81470fe11f66409814710dd113e367855b079a379c2ba90af0af2113c1f986d910f216fc6c884bd1c151c2e1cc870a853f41843ec86cb053e12542bc479f89c220d214fc29f10d61fb443d879f0a6e13fc43c479f853e21ac36581d50f3e209a3ecc29f0ab6313443f47cb838214d23cfc391090e1c2a3b1c403080a162400383f6853f1e7c14f8c65053e1b1442887628f930fdc5b04763853e157436290d70ec51ec60348ef48f3f0a7c2ae86c521ae1ec43cf8763a1021d8a3cfcbff053d1e1e3c3850d0a0e22023c3c80709fe20223b3c6c50806412c3c347638f5a1d8c3b3879f091a1c2c40847678f5a1f7c3f2847f0ecd1ec63d8829f0d8a12fc84087c90ec61f2c27f87f08f971e7c27f88148ec71fac3b188128f931fcc438879f102d1ec6634829f853e1f24365857908fa126c3d887fa8f930e4c79f847d09361ed43fb47bd864a3e623dac70b10591ec641883910e1517962f2830a853f157c14f86fb8a6e432214fc6fb0f621b2c830829f0fd51d7635083d307a21d7226ac3890d6e02cc1dd80c509a91ec637d86cb20c212fc3fb879f103513ce7aa84f30cf60c2a14fc4bf0af2204c23e829e8df7)) (q (ReplayFast.packedGroup 6 0x2bfc40c89cd101a042a29cc6bd0f2e0e8c8974529961e244c08d8adb092e086c50f854d072209ac1e080d903fe1c8474987030e9a1e5c29489cd06ee328c1dc8aff0d761844303852116fa17cc0f1452987561a8c50f854d04d6244c0ed881907122bfc1b7848f1dc6179a10dc4890a921cf458986bd072614e457f8cbb079627341b9821b1575125e587891315b6046c54a855d143e17bc2a687af0e421c0c24b89cd06ee39ec609813f0d7614a455d90e309d62c1a294c6a3102a0e9c7c982d718ae2f9429486211771125e4898b0f15b62a542ae8a1f092e3a1457f44978f5e3a4c3a687210e060e3c2478ca3092e273404d858715760dcc19383b28b0f1cbc7f3455d952a2c3c489878305562c4a29cce85139a0ddc3928c31162511de3f5852302a2383a14fc393053d10e61c49158878b0d041e243a187060b461a08f2e83cf1b7c2c341858be618fa08dc913012a046c0c281e705870b3456d41e792de0b0c54a8c75162612543b786d10a72273450f91210e421c0c15c85a3157629940a2837b10ad0616489809512de0b441d08adb18ea2c4c1c98185143e03740f38ba28743244c04a896f05a2046c63a85391626287c06e81e722410b4654a896f1226061450f80db05a202547c0811a830b046c0c2809485a32c4c5de81e78e461c040f38af08237244c1d08adb059a25bc48983a115b60b4435d8aff012a046c50f839108722a5423b8b130ab2120c06e870d00e62bc223bc55d21a6185406e8557110910e608d8a1f12260b4457f80950d920e9c2ae80db0d7610e430a8476823725bc48983a115b62bfc34089cd1946028c38c870102362bc2340c2d10d7612fc04a43a195fe25bc04a891307421a0450f86e9139a0b0c54a8c751626028c24180dd00e21caa374c91307421bfc431468192260e8416886bb073e0f1c1c082c914c90e8616886bb15fe02544898681143e0e8454a839d0dd22c4c37f89cd01460efe24180dd077d1bfe3b780948dd320ac43089cc87430e84364cb13177a1c8c373913e87430e8441586ff13991a0657f80950d02273448980a305a21b240698d568d930e7c35d912885a3244c3648adb059a1b2456d82d1143e02543748c75162625bc489832d01ba4432374ca1f152a06a45bb8b1285a325bc48986c915b602540ee86e905960b145328a9518ea135458989cd07260b4410b8aba8dd3244c3648adb15fe025437489cd19760e4c0d48b128dd3244c04a896f15fe1b2456d8727152a13546078a65108203640528abb09060ca437447278e4e1dec5894727879a27341c78fa91eca1d9453280a5166644e43a846c995fe1cb43648b13012a244c433839d0ede2734051872690cf287c5bb8a948d93287c04a891307421b2441589cd10c231d4489886385862a52430c6ff18ea2a5237fc0a31e1e036c37e86ff17321c0c1a2856a8e5b25bc04a86810e5a2732393c6d10e4e034c6b346b98d4a3c0a26ac53b09a9079e03986b8805f079c017400583ce0012371c1e70dc5161e0f385868f4b079c3d246df83ce1b7a42ec26d060121161c8838f13d51cce1c488448e5b157c3678441206205d46c88145028e2ad22d1c2b90702184413585a3222e191a064c3a903ba18441c2826b11323fac5e0876b019205cc61e8c26823701cc08d472b8afa405c08a43bf98a615f204ac095161d0a7e1c78a9681fb08fc826409581fa244c04a872d15b625bc1df8b13053e0efc58986d30e7a2a52369c2c50da6185439543bf8f062a5424483a907261af442c8a6504d6206457f82f71b021e8430a87551d920ad45f9806301e62aec3998bc30a3e0efa42cc2cb0b351e0e35e85ae812b1cb407e8adb139a244c42a8b130e7a244c4b7885516263ea406c885914ca0eb42b281dd152a0e3c162878315760e145d680951f6d216616584890f2921561bb84890f0f0b34392472d8e5a2c3a3bdd13f0ef6327a396c0fd1e8e244c4b780fd0e5a1e1c21789cc8f0f12245988a6501420ae455d8b11069d1cb6589891301fa2a542d78913073e1aec89490b110b103f607e8b0e86e30b2c11ac4890b3503f607e8855214a08d2132c385064a018211aca1f01fa244c42a8b1315b61af411a8a6504ca0dc41bb8373139a2aec0ed878684cb09ac1c883a3225e0b34807423595b61af41c8896f05962ccc3a6874f0ea23a4c3e687030e5a41fc2be820121824384285817d01b219a430a89cd160e39dc1908235157601c4196826490ab2b6c50f8913152a043e06d82c518750416085880d020a043c8bc45ef943e2b6c54a8b130d7a2dda07ec0fd161d0ac615f801a81fb03f42f7839d0c4a1b1c3598f7f01120d5418882b08bdf287c48985ef01f9213e16491488bdf21dc2f786cd20d517be4e68b1314ca0dfe89b90e081fb244c42783e901fa24ac4a48939072a0afc5a386c31812259c76a892081fb213c2f780fb07d2244c42a83e912263dfc1bf885d01fa143c540485d931e28b451e87af1ed60d3a42cc9cd152a1b0c5324855930227ac36189de909f244c445896f143e273454a8b13177a1c84381834f1d1a2aea426c0db072a01c4161870c90930d4c2fc48458a7640741dd803d0ba521061c3901d0a762d640b485d3874a174c04887c6906306dc01f482d8c361204822482b8706410a412c2bd0035208e2a5881b8902205e2198f0901ce) (ReplayFast.packedGroup 6 0xe1411184551fbd0a4e33085f30d3d009e16b867f0666069c18184f7004e3dea07bc10501ee43dc431891681ef0414144862101ee1afc14980fb116e200445945fb84de181a2dfc3f30b7e221a249c6650e4d01a625384f100d23d6a229c61123b2182c7f5804b08a617c4320438d8ac6077433184a71f1214f48ec878d0382131c2fd8890820b0e3445388a105120414308864b1fd504160828ba10f321c0c249464b813620bc8d2438d914e2284082837710a618bc4f7429397e20ddc1c286770d7e3c545f5880706b60d741c6861d00960894330829318ce0c2404d8325027e192a453c731051122861448621115a229c450861104d63fac44c8bf102e60e8c84148a197423f4c4508976914f22b41448621019203dc45348ad8c423f4c4c1828917e218845d087990ee20e1407b88a704d60ea444c8173056a1acc61b82230c02000c04d8b271389229e4e885af133922863cb8e930f5e260a44ec5490866120423a4871a1c61c0c3a7888c8edb039c8bc462f858a1db2234c2cd08d10a2631788ff0c5e0a2424289068513188431782890a9a15b43cb8e931cf21e843aa87990e0621c41b9888d864e4462438c17d11720ddc73d9119027e0c940d781cd114d0a26310862f11ea22342a4856d0f321c0c73d834f027e21c44508339051121c6447808f032621c47bc489b9df60a3a446d0f7116518be244862f0c4243dc44b8895112e22347e9854b0ada1e843aa87990e06283c4c1850f1cf6098c496813f064a0a2244ac89515c1225e25385610cee317435f8beb1d6213c2317c4890c5d22367e98a248c5f188487b862f111a2b1457085090e3e2802446c88d0a123f4c50d46b1958a142456a462f8ac219dc35f8f150d6237e41a8835d0c5e18cc84d8694912b1c7c502489389ea13c40cb8f94912310dc0a7872da29619ee33d872c8fab152c3ea46c9a0120a3a279c1930ac613ca1e6c6c90799223e2539102911b283c08289be8927328c50a441d883a22342078492911b37ac2148d16883b376c6ef841d1a290f365638a8515ca0f344e04889955a27040a68aec8e1f1c3c05b8020811f023c46088ad028a23ca442c389004208d40ae81f6910334e471982471c7d21fe31e8cd490fb1204485487b85220a3c021883690f315348bb46218b4a1882437c6351f4520ee0d3819f004118863108e8510de20ec41689070a1e22ba43ad1c510e33d745c8486f921e21ae284890690c7218c468473186661cc2433c327076d218e5bb88ec90c31204455485788da15b2416c82d1655214628d8fec905b41f46214815844a3014149470f8e1e0082406c39317e51fc66338bb885e70004179478b86ba0a4a38dce7105e21c6c7324227844e0a3a3b7c50f0a162bb23b2c4ad09e91a26344878a8bf717ec305472d894e0c1c37c872787de4762387c8371cfd1c361968b668dd3147404c44af803212bc814468183322dca2d1c1970b4508d605982348c4318847e98ae10c423f4c34086208dbf15343f8856c8d030e647428ba31d261e5c17b8acc8c431b7c31090f7144a3a143408321125a28541c982f70f421d545a289fc8d033a1449686810dd2076c37fc21713f91ba62d789ee8d030e4c5a287530e96142c34046dfa1ee2812364c5af14e11ace2b183a91d3205ec0ce823e8d030bdc50946219d0a14e487b8a05142a289424789fd0726152c1b982cd079517be253853d0cd5179e3128be08b4706340104587890224322aec39501ce20b229ccea70a7112fe473839501ce12fa29cc15f1c6242f40598021032e20fa294c397105907b61c4853f0a6607b41dd4049809223fa25fc8e7120220b447c4091887243cc0c984f716ca3d54032851b00420244299449780ca00821bfc013000e05da168c7af01b63dba161c48319990876194814504390a9e30a858c854b2e6c159424b83c61aca11ac0c50041061e0c380058e1e001208dc3331fdd044e08d906502260b0c489421b875209ac1c48439008e1fac11f82f91d9a3a62023c18902a2011a089c11b0436418c10d811314ca046c4898adb0496287c11a8b13054a0dfc4e642a5872229948688abb22423a4c3a683270efd08d64898adb0496287c10d811314ca31d454a80db046a27346278af08497044c532821b1226092c37b89cd092e1b2c54a8579181e11f4616424b8436044c53289130d8a3ea47c080d915fe120c3ca8851139908d65ff821b82364194587811314ca244c56d821b046a2c4a10dc9130226299408d821b1862287c3f786bb2145086e0898a65152a09a41c789130556287c06d87af0e461cdc78b82a48227046c832821b12262b6c1688b130726044c54a824b139a0ddc1538a1f0ab203746238af0854f2c4c12589cd0abe0ea4607817b01b2406c6268af11b862bfc20d80a317a5092e40c84d50d6e2bfc50f809b077d044e5898393092e287c06d8bbd0e421c8c74987030e021cdc3a684bf139a0ddc65183b315fe12543088c4d18e6026c153824b022512fe35b8e8501363c3c57f44979626157c3658c4d097e2bfc4e68ca323f21c4a168c21b17fe273416884971f022bfa24bca1f15b60ddc63a8a95071e32dc48942d18436414408d421b8236086c1c082d104362c3c08d8913152a125c58983d70b5d125e1f4821b961e046c4898adb092e09ac10d8a1f0a522c4c35e853905ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x359a440cc9f122d1bae05286ea871b0e348bd472787360cdc827835319090e3604f881d071a1c9c87b887f925e143c5084869993e2892431c60f176919962f18066845319940b78228848b0914403c50f0a1629fa3ffc9e3163626123eacc39118a029c47247a58a92184a3bac37514b5009e41b80268caf0e4c3ba42fd8652195a179c2fd05e5170e35f85c289f30dcc27c47718046044a3b6c6bf100d047602c811c89730e8c25c42d587220b521f2c54b07c901861c28060887f036421f40f7871e0e4c1c889f0813f03dc04f8651890a2b8a2c3c4890b0d0c262408acc81ef120404fc09f0d7603dc18486bd1f462a72184ca7901ef027c07b86bd061225cc301c6bd07f7143c57c41098ac224b4084896887c30ca41b98c7881ef43dc07b8a05159a208c57040f7a1ee027c1f086bb0ac219dc50280f70a16225c56443e3963629321f0c92912ae0f84411895e87c3158449486bb021319dc07b409fa1ee135c2d283e107c6027c4a589ef0a9a0e442b687a10eaa2d1454e8a6f151605b43ea885b072215342b687971d2607f40bf917900a21e6426b884b15220b5c199810907f628c4222c5d10d421dc40ec843301c2185c3a0864d0cda079c3df84450c061e921fdc16d1522212c2e886a10a9a07646338cab07f610cc070861708e21d0432682cf03ce0cb472e409f813e27bc2a683910ada1e5c3cc87a11d261c0c3aa81fd035e267204fc94d013e249a099c32906e62e3a04fc3910a9a25143ff891b0ada45e43cb87990f423a4c381875503fa39ec8d2826302660144611802b013e00121f1ca7907c30f8432883e10b4a43dc3b68a24835f0ddc73d81af22310f862d2886321ee437c360856c83cf0f8c1f081e690c743dc2d290df0ada1e5c3e68c9f140d20c63d489e0871b0e541c64207840e0eda404cb1b069e28d2400c73115811ea61c782bd16651e2e05282bf1e1d1c9e1cb8bee8dd300dc09241698ac620240b480b9015a1fcc0a7820482d3158c40481690ff6053c3f986e882d30e1c0b481ee8e1f289c0528a728df346ac53d46e99d320d743748bda8d672fc4330804a8d27462c27c8f5085d341c40f5408d84d6023211ac87f0469008e01182e92299192e16f804a84b7096c70d46419df621a4146424784c2091c71b462184c2094c711408d846e1884046836e8c430b7c11c88308c1716cc87746058a323d822e2c363027a20da141c5610505020625385bd0a7202022dec03b006e133229cc05b00be41a2229c0dd01be27c21afc35f09e908d64408e2b04ba08d21afcffd09e10ba63668022810709ac77c808300723232145c65f05d10a266128cec848b251c2848942846b09146944225852216f41454105846e069c7bd4027804208d404c4023804e008c35d85c5070a2fc402485390d46158433b8f1508a61844742835b06ba0d7c44b85f3044a19845ec878b020a0a222e2c02700461aec2e280490ac2435c30288971d0a23d4476890f11a2230c2fbcc0b21c5171601380230a731aec024856121ae181433b890b10fa23b407b88d089f30dec4dc44558a122b12013c027089a21d44ae444d8a1e2b1205bc431084a34f2013c0230d7a113401386110912152405b89d106ee115427c8a2519121c8438181eb03d2026c09f8feb153a0b142e78091109a01bc19281d312e513e601186bd089a02dc398845593a22b040f6888f144a32243908703069e21d44b940b79d0a009e22680230d7a2c0c0138a25016e2b0464487210e06328c4e8816d03db2c342848af8816f008c35e844d004e28941c88b0306e602dc65b89d0816f008c35e844d004e28941c8854d1606123c1c480b7161a14fc5b680dd0bee2be205bcc8901ba1c8c373889d07fa1af428591c512e502461c880b6804f008c22686bd1606123c35d81dd01222fc40f689d11946028c38c87010ee6301c2248a9d0c02226401341ed8d7a05b429c84548123008c35e844d16062b041b9809113a2013c05187190ee61e3c0f6888f161912fe16683b283db0f7457c40918cfe07b401186bd089a024422ac76f12e5113601183098d763e8a144c5c506120cfc8ba844c816f0b1405b40f78866039c27c40b7974e1eba013c17301ed008e013828917e2190401180b711fd114e40385fb009502de0138023114e02da1c6c0e710f102de07d82a51afd009e0138289113202dc2538bf10cc605cc22986bf051202dc01380230c420e341e6c89511fd0e36135856307523a643598455186d02de01188ff00460e34013828911322fc40b9860b0df218447f580b704d63a2c08289550b46460c8c484f6871b122414480270ad2070424e8c0d1d5d0c160b386630609009e18c838d0512192c01186bf004e12fc39888ca871b0a2432583cd004f129c1c28663071a3e248ec878d01f6056c013870e879b008c31086bf0d26143c1e646938d26257a325c02311fe1afc01191cb15aa142c34942a581ba037c4f240f784d60e147f5828d186e18fc61282230549008e01180f705122fc4320c89902e61904308860b0c7e17c4025464197e222640b987a90c0f191432185f1036d04161c28eb2804703dc14488990d7e18840828bf102e6008c30880c90c163fac8df804b013617c47e4847d0ada1e6438191a51185008e07b828911322fc40b983850c42085c16b8333205a07848cb802288ab) (ReplayFast.packedGroup 6 0x300c169c5190fca1f9c0cd83ed0f3a049401b81f0856f31dc570411b978205ca085c69d063a0c6c2f88066813f042c04f896880c3085c1b68060813f042c04f83d3013e179c08d810b073a0f7c011809f056e04141698b0307260cb41db87530a161d2c5d089088237042c1ce83df0046027c15b810505a6129c881811b07f6285c7e9890c87f70fec19488f11fa627d21fdc549076e2e3c3a687531d261d2c2b6848908da15f446643df813e179c04f82b7020a0f7a08dc3930722285a082c67f0746076c1c3833309720b5c5f8811b020a3c9c025819f05d63e448238021060609c417943df82160f7c1ce8775013e2c0c436854b15620ca44068b8f0e9a1d4c749874b142a215c2be43df813e010c15b42d386ea0dcc51c42b78216027c1ce83df05a61aec35e82b7138d0b4e1ce82d302160f7c45f802313161fbc87b897e87bf042c1698023073a034c04f83df0d761af415b890d0ff229721efc2d302160e741a390f70046233487489da85a7042c04f82d307a71aec15b839d0d7a2c0a169c09f10da0b4a1cec10b0dde2b32169c6ef02162b344e2850f068e28220dac9371156439c48f417f89de1a5209ac3fb14d5042e87b810b026a24b20acc16b02b206d209ac09f0bce042c4b9817f02160b4c5fa84810a9a1aec04f839d127a3b7435081d909ae202c49180a7163610cc59b87130e321e043008e930eee1dcc83f857d0f1e258c028813501b20384259840d07be11cc3718615094a18fc15a86490be217cc41e42ed927a2c6c49142d396622fd20bfc17f021625cc08584810732027c2a6856d0de21e5c3d086690eaa3a4c83f817d18ee046c883895d1e9e0bb20bfc10b12e6027c1ce86cd1dba15340bf893d090215b43cc9195124505fe1ce854d04d62272085c10b0d76027c15b817f02160b4c177417f82161aec04f82b702fe0b4c1e9810b07fa11142478b530e021d44570839120ed11161fe80a505920efa1fec02314d6008c1fdc6bd14950f4e085817f05a601221dec6bb2049042e08585e7013d042e0bf810b07f60f4c1de43fb821605fc011879b0e0223442478b5313c1042e2a68613021605fc011809f0f2e1e84749875510ee0fec8908a6b10662b821fdc91711fe45b45b7865687a7123c61742ed864a195a118c3a31e55042e0bf810b04620ef424788d08463042c0bf802301a6027c3cc82ed0e0628148cd86cd0dd5042e2a68613013e05fc01186ef0f2e1e843aa82310faa245c570810b13a108c674980230462462c5b791188463448447f417f813e05fc35d82b702fe0b4c0d7c603089905fe3d283d30f421d540bf81af013e08c41ba85e7144a0cb432b423193c2010e0ed838904d602fc10b87a3044a07bc021823087a705fc1698a04849f05ac0acc159030303ac077802082ff06bc169809f02fe153433f81810c250006000808c83030e442a687970f423a4c3aa8e7903fe2d140be80d902360f4c7a8824e82ff153430985e715c21e5c26b8c770f2e1f3486088350ba23a4c83f817f030215f4350854d0f32076421984810f02193433687bf0db6292c42f844487c70dd453543d38746076c1c4826b017e170435c8225186906d61d182b321f608dc06741af813e06bc35d82b705a606d4177ca050d7a28920dac09f0d760adc0da844d0d7a274415b8391002a29aa0dac54d013e1aec15b844d07221af44e881b50e263a4c3bb8e7903fe05f406c83a31dce1854219848108e60ff47bc41b58d7a1aec15b834f1e1a469473d8ac1161a026c09f83850cc6000c77d84d0835f027c16981af036a28143d282ed8bce1e643d087030eaa1ffc4c1832d04c506d62a686130f2e1e84749875505da39e48c581b522310bb63cb87990e06179c176910706660bbc4dc4061866601821a3c377068e256488c8713036a2fb20d7c09f05a6179c0d787a50f3228144c18703069e469404d83570dfd06be2a6867f035e184a1a3ce7b06ee25640dd9118835f0e8c3cb87990f423a4c63b87030eaa2b841c88e79168a05f40d7844f13590bbe3d087550f321c0c3cb8e93101206bc73c42ed87c626ea169c09f073a20841a38983068e027c1e9839d0d760a544fe834f0e2e1d0c38887190ee605141bd8b310cfe0cdc82a89e106a6029c18e817d0f1e0cac10f81bf05da0bbc169845e868f027c1e986bb103a0fec4e8839d052a20745608b3114d617541a3832b043e0bb21fdc3fb0e4f143c4df43fb813e0e741e986bb052a2cc433f833720aa0d4c18e817d20fe1c84381834f163629021e9c09f07a6260c2a482b90f5a27f21e9c3fb0a9a1b3439383d2913b44bc1e947ad8f5a0d3a411c12b025a00d406a481b81b214a204fc09f22f50aee76e835d1d1a208a04fc09f103a0aec4b9809f05760fee40e83fa8bab153440e839b0cfe0cdc82a8edd06a60c740be81fd0a1e1c843818b1b13810e362a685d485770aec4b4850f15c50aee40d809f05761aec76e839f0a960e34240850f102e283a411c383017e1e8c8b28f84903743dc04f8b310a96208c4c189e10866120430d80a716361c4c38c87770ee611cc3c7840d141d0e362a5881b12590aee1c68a8b113a027c36682bb1b9d22761c68a8b013e0e3444e881d16052276366889d2256296a44ecb771429225630d8485167d0e36240838c91232be42878972910f1b0c4e846eb8dd6)) (q (ReplayFast.packedGroup 6 0x237c4098910812b274453590e1122d013e04a804f14de23b40f9833f018a07242314491870a0cfc0ee83a505ae17246338c6b02e1118e4ce8a9d059a0ddc3928491150507ce19f84630d7a2a744768a3104320b2c33084891f5203640f987951339118e4768a3108c60aac54e446385960e4c599874f0ea61c0c3a590e105ee26742318a8a809f013c2e588f48da719cc88845cb85561b84102c6bd1581013e1028095009e0cfc06281c9075e01241c7891711860ddc2e582010acb1f5c3aa85d4840b025402782050d7a0e143b881c9060a1ba2102c095009e1dc436981c98aca0cfc10c866118662052062c15f217a2d6406280b30a320be410290bb03911b4e2d783e38a062be2027c04f11ea013c04a833f075e0f8c35d8049052608621f1c095067e0f8c36982bd11c51b4e1c7916d07721d343e68880809f013c36986bd05562b02369c3af1ea21b4a027c095009e0cfc1f1c2190d7e0a4a0f9c4631e7242f2027c0950f06013c1f18811070e044c0f986e989fa2c321f1c3af110e04d2027c78307c60b141c786e9009e20441c3811303e6151c1e5848f09fa2bf2027d18b0c5e1d3c381804e8dd3118c8c586d390a618ba2b4c6631f7d025604a85690d7a0aac4b94569915e252c36985af12e5025604a85690dd223d204ac2ab0ad21c1435e880101291c1615587050dc229ba382c5690dd31cc404ac50501291b862d78ac0875b12640618611179618b201ecf49007a1ba213ac3910f71035e0ee86a3075a035c3708fa904ea3d9206ac12d024a126406a46ff8932030409546eb8d7e189432246658932458a2d8c18b225910ae1d285b0862b117478083ef0fb504f61a9813c84eb09d418a40b7885602dc332442b883e10ac2168d3e8dcb36140d98d068b8b01141fb44b7801212da05dc0bb1739088e147829104460d7413682f902f6080c29180ed02a617121add0f31c621fca189c2f90a3614640bd820506b603b43f9831302791b6e83681c88d8f0ce42fc46c5864e169a360c5e11de91abe07590fa8ccf0b740aa9078830f12640c346498ab2205a0c3c3a50fca080c0c3812a8c330e5c86746179e963f3c092418783360faa0a1c143030d184e39c8f448bc73dd419145c190720eda2bbc5c11e11145e13587dc887f3a8c87a8545087d009e05f87f30ff6063c01344a382ba07c2250d0db02c2200c0e6434b864e36fa109c07b0041054e0a981630041084610882130e890b7e3688be28587088c010420984d20af487641e78c36039c38341098a9e10cc23f8666806700cc4b883370f8900ce4b88109041225744b480330aee0e4c16188af125a1354166892306ee328c381874f076601840f342c3806615dc2ac8393115e03742418963059a430a019cc7512e610cc2aa9073124640cc49681d918ea25cc1c986a10d96126c14e806112a60b0c30f817302e20b7c887896d21c61c4c38e8e930f0241fc24f817d006621444b742c380c2254c1d1826b056a181c06c867305be07fc8878721069625b2104c20912d10a762f9860f0c8d08264ae8971021208244a582c3115e120c14e42c3835225ca14ed13f0efa1c142f18c06841325c44a5849b0582371423f896283cf0c9c4a941ad87261c4c381829d190504264b8810912d2257449e81e7041222bc0d6892316361c64380887312c5082616588ae835b14ec36581e7115e029416184a1206e08240d6896289430efc49642c398ea22bc29d86cb058640dc1048965035b021c089840500ea06b2161c0a5125e0e4416141e792d225740f3893c888f184c20141e7888e15dc1c986a12066248c405892d03ae2c6c05385590e261c6438e8e930f9a1dcc83f857d02fa0144019851b0a3214dc4b686a90866038424f84a3094225bc27a86690d5e186430b846d03cd00ce819892d0ab2248c0eb86a1006625bc21984db0a2d15de63a8972891b0fb40fa44478a76126c36585770ab625bc4b1847f07fe37a45ea85e10c9104264b8844712d2252c084848d126a257c8a088a8891b042449e88af057a09a45e48972821325a44ae894b055624f41c782bd0d8a22bc4968963014a036c24687690212154c0894447a0c225c20f3c1e7088d19b63018d668ccb39ac2138d488c933bd4185917e8c272f542f0c5e11eba0aca301c603014a028c48c4603913e029c45145e38136028c35b89228bab0b041dc43038d7e0c0a2e8c32906e60eca2e0ce950b1b0dd41c78c7889df0af478b858c89bf027c282836f8a1e2bc219dcf050676199426f430385ae0e9c33c83330a42042a171c6bb05c508563f287e701d208543ef80cf06a602e41f6830120f100fe1d2838903ba00fa179c663070a07741d2833305ae423c846830318d6319c179817106dd12ce53287a9152911ce2828a9488430e145bc42a5854a03ec62f42e385c619e462b84210bc61484033445f8d8e4092006c6a3075630f41358385078241ec075800d019a1b945e3444f8c4a2d22222c6790d7e3d3457743fd8a9a1b0430943fb8d7e3e4a118c27104610f7e1a188e482af02fc1c48ea70a6607bc3f2851f02ae20dc5bc43d38a0a2c4a1b7c85d16b9085e0ee8216811b236458d88ba807f09ac01f86b90c1e06dc0b98c6e807f09ac1d2838903b63aec146876b016602341b782af01ea00fa1cec50502250b4e1d28e9905a6080a18dc0f105fe) (ReplayFast.packedGroup 6 0xb840f682b90e7a198c16b83210342034c49e807f12ba040c186918b058e1c9445842d185b605ca0b7c33305c207b40b785ee847f1914168416f8cc60ea416b84b9033605bc11f8e990a461fac1d4830104e210dc87d82af0c3e0c5c329869701f2069431a867a82df14f41f8816f08c2134c25480f885a303c416b819b03420b4401046458a7a0fc40b782290bf6118426984a9186911861f8816f1f7611821b7c4df06dd17be2f78621813e467a2d1c09f0226151c26f85a28bdf0b840f6862101e2061a259c36306aa30142f78be9120612ca310c7310c0b07dc089425b84b61884691425b9cae096c69a42479a56091c8a88e56834703c41d48f2d034606743da82d187d60b422fdc36306aa423203fc07f22ae2d5a2f7d08d1e39168e18680d30cda06d2259c6050415046e1d481dd04d622641c2811b16910dbe06981b50c063572186c48910c10b461388e7e85530fc47724287861a07ba136c489115d07b60f6805f0447140c4b141f789ae467a0f9c04f125907b6282805e83d304b4095807b07d5072603e8212818b234406289e080bf3a3402f416d8c86191409dc5f101f10316874898280bf050c02780c515b6017c50f83fd0d761af419d8b1280bf017c57f80c580be0c6404f40b596ee271a02fc14300be02d456d80c50d7a2c4c7f385c306de25ba062c11315b612645bb8f0916263a4c35f874d09661844061813b10c617ec63986b4816b017c0a180b5018a16940e485ef03e5031606286bb0b4a088c4dc8f0920e21c8438181e9027e15a456a8f0b06322572062c16d018a072635e85a503d903160b686b0816b1b8402f8143016a17bc15486b316ee1fdc53540b58d6602d4370814300be013c13681c9068e1cb205ac71d050e15040b683870dc2017c0a186b30e720cfc414815f03ee026c05a85a3039e01bc46a82d110d6031239cc7070a161cb65bb89728e3b05b4154470796ee2c32370c14300be1acc29c42a98ee21264154453996ee2b82111c38504461dc202fc04f00be287c35d8fa305dd04ee1ae835120b21dc202fc04f143e013c0a1805f0cc61e3409d8539112e17bc5028831169e21fa29cc3850ee2184482c80c3106e12646398539025d0aa6154877080bf013c0a18a0500be1b8424c86b30e0a0aa441847058e9a1f3443446e18046274c8b8874d0d661f3464f86e08d672fc435f86770eda116430e86b3009617cc34a405f8786017a374c4990551017e1438541070e281401189d322e21d343a987cd0e961ba4718833f02be07dc05a80c70b46073c02f84f70cd219dc1008a1d0a122842374cba1119d09b61c2877120b2030c24c826d0256416c09746e191a6261474089e2828711cc537405180a2050a36dc2d7070e057c85e88030db511ce37086e908e51b8623987e10dc11ba61c283050dc32a442848a828d5b054c0e945c98a9a1ab20a1c37d238e02740f4802b028511ce5378e8d08e60c0c273c5c914f111ce4a5804f08e627bc53c8347133911ce1908806801f1264007443f90923f0a05dc7c11f9e3352027c04f01762a8c19b80bb009e3cec551406380c643aa05dc491017510e624289ae886b4504566435b8a062b0a19ec5411e3e139c0fa41bb890a2b120a3c56303ba0d6c35384350f7502ee02780bb067a113205dc33d12b9013e02780bb14dd003e0608581001e00dc097404f828e30c40274109875a0e2c06b404f817608140dd81470176013c23984391582327c30d87d30dce10fc01389a3134e04244d0443f993e1f4c373861b087e28e451e8109146d10fe15e8269087d10e600e90f3135a206c4d14027904e2bbc21c81510a3a009a239c0bb03760b042a48377071e0ee48d9874d09021f3464f8ab2837702ec10280bb009e0eb456088131481051e05d82d90376051c02741bb817606ec16cc4df12a506ee05d8205037602ec0278ac1102611cc28582d9042a26aa239c91d1d0a24ca16cc9a51d0a28ea0ddc0bb040a02ec5608377071e186c0dd89528553030c30882a90c59056e26f894a8177124405d873108e6252a09dc2d902b604ec7c4467b87de38b2314c46518d9172e38184852375172635e8a9c8acb0af47a24491874a0b5c19885f888c7204c4c843d3890a2bca05dc2ab0175066e0cd82d8828f126410c86bf0be6183432340bb809e051c05d86bb0d7a0f4c248816287a70e14111c611093241648f1864704de17c431440bb828e013c05d8223062627441bb838f0582118a111c22306260f4c40789c487a70ddc1c78565193d088e06183850c22088a0b1c4df12e502ee05d816286b7158c331872d094e19ec34a81a312c213c20b1c97310020f4a05dc147009e02ec26f880f12d102ee0618611093202ec095812f01da02120a3c04f028e1af40f9816316261f8437441f38d7a22420a3c04f028e07cc189cea9217a02e4056831283e7172453585c90b95058e1ad816303e5172e1c7861b167e121452945c9a3160e3c15e881308c715241e5848515f107ce1ad819300fa072a0a3c04f028e0e1c2fa84df03e6137c4098972828f051c0e4c991102627420a3d18b028e137c0e481f3926e203c49f41c9982e204c4b54147828e24f40a38a6b071e186c0dd41478f52051c5a78972828f204c282838f057a1f8c0a3813f039215a458641c98a1e2bca0ddc54b171e31b40dd91c2818b))) (q (q (ReplayFast.packedGroup 6 0x2340aa854705ba11dc16e82d114820dec4718787039911de16888e514ba290c341856c887b02344c982dd116a4194168898708d22622046d0650a8e10f487381d702aa0b7416884770ada1e643d087030eaa023458d917d238e09e44864477a1ce23c447780a721ca469221ed065087a26e442c89d0887b0b7421e88c482ab0554244906502aa11dc1688a6b148211a4525447782aa12240aa854721ce10fe28189be82ab055416e88e284f30de435083930b3609e432b443d85a20b742a3856d0f421d5421e8343117510f64778437858e166a0aad06505ba23fc16e8917031e14f416e81911d460ce4409852302aa23b20e6c2d1148a1a1c51a415583a216f43f5815503990b765a88339086d0a7e183869e831f30c423b818f053e0b7421e83c5087e122442c853888ef10f4586443f94ea2c94523418f831e243c21ec18f09fa0bfe87b811285bb0a7c09ecea303220ce416e851902ba454c0f840fd86724512023d147008e062407e82f8808f0ea43f5817b02a2011c291813c85bb3a8c0c88476831f0a7c0c78ea30fca0e9419c85190bf20d4c16e848c831f0bfc60180f10a3214940c7818907da17a4251802087bf1cf4027429f986210fc45e843d07be0a7c26984930a9612d214fc29f07be243a21fc43d07be10fc8748a60892743a4523443f887e0f7c14f8492887f0a7c21f81128a7316bc515443f8a8e10f41ef843f09a612d61c984b489a743a4531443f8a8e10f41bb81d707be0a7c16888df122223cc350839306860c9c163874d0ea62e3c8d987cd08ca080426c8746887b27241efc29f087a0f7c21f90e30e061e6427e8113117a11ae5d088fe887f118416888bd11de43a451a43df887a0a7c1ef843f08830534193846a887f0e4c2a584b50726152c16888d7058e118c8d943df85a210fc22087030e9e1e645d083de896b122416691b288c70e4c2a586a106ee075c3f183b9096a1d343c087cd0c51110616888f721d2290a21fd0e311ee4384521443d887a0a7c4e884d3132110f621e829f08c10cd63d0875506850a7e6188b51074a0a7c19a843e886f0e94220429f88c62d4414f853915aa3a8c2a2804f06f615a451584370fd22a1a2b4cea30a8a186c1938b8e886f0ce424c856905ba10da2b4cea30a4a14640c887e50fea0fac03e8f5f08b514e6751854508c62d4414f82d11526298c56b82bd071e46cc3f184851111118e14f8b511336272c4c6881320ca26ca14fcb5108c6419487b804f21c61c0c27e874f06f62b6c14f886688c741945a889b913a2118c4ce44d391862c944ce44b396a2013a254c2d11581124e83288fa88c313f40894441832207442fc807d05ba1fd221bc3a50d8d0f962e389b4879f20f42ff436f8c6a1aba0f4c04118e5026604c81e901de0fac84c802085a30b84168804f06de01fc02f84fd0fc2286a1b7c36f05c20b4402f807f09ae170c7f3436f879e0dbc17082d100be140c23983950a8e0f943d4874d1d261f340fe84e104022be21f2c2e105a214e423943cf85c20b4403f805f09fa1f84530436fa0ca01fa18bc7a10eaa1952168c07f0fc20b42181c6bf21ad0bb619886da85d7189435f864285a301fc0cd8fe6857315b42e482438e9a195211fcf5d07c908c638f8992842f1c7c52641e19fa61c7c4dd419b8cfe1a020b7c4890dbd054e16b8ef302a6051e0f0823081eb03cc07a86ac811b023447c407f80fe0b8403081ec80ff0c0c03f814709be0b840cd81ec80ff0c0c0a38163028e05bc190807f09be24b419982d705c207b41d181e3990a1c4c176896882df18840a3c2e103da051c15c816f0d7606d41d585e717ca435c29085230cea03e431381e30926467a0b7c2e103da05bc0a38217044625ba10bc147047e0c842b4813f12e6152c10b41a582e60b5c19984b9034a03e441e8ff8842f258c2e58216847f051c114c96d0a12258a0b7c6bf02dd085e49e917d1245051e17081ed028e1aec28782b902de06820c2c21715a905be1d586250a422f9433a80f90c4e0614125414785c207b4282850b028e0c840828b06828f051c287816f068e26fa0b7c50f00fe283a0a3c2d10899026613880eb086e02c404c407f85c207b403f814705721cf40648228828f0ccc03f816f05c207b439e8147057206d426f80f10cc60ea411f41a1958a1af457c414780fe0b840f6814709be06820cdc2b90369051e03f86bb02de0b840f6873d057206d40a3839c82df01fc17081ed057205bc0cd422989be06d20b7c2e103da01fc35d816f07861264078833304520ea425982b50c3e1a640e181710be6191a114c6610cb605cc0b6416f80fe1aec17081ed02de08a20d0c1a10e7a06d20b7c2e103da05bc07a824300fe05bc06c82d1055606d409a804909120b6c3ca850b05962b5216dc9d10d7a26e2168c2e1057207b2114c4410335085e35e8b0c836b2fd44b941a180fe1aec17081ed07520a520cdc4df17ea1cf40b1416f85c207b41d48e990ac61812081c4b90cc2196c175883d01f205cc7fc407f85c207b410b83330bde05bc26f82e103da198c03f80f11e721524186872f036a0dbc2d186030c7a357c6ab825f1ab101fe17081ed00fe300c16b82e103da06842f7819b097201fc33183a90206008413886af055e187c18b83cf0c623bfa081c2290bf60abc15a831705a101fe2f7816f09be) (ReplayFast.packedGroup 6 0x8244f74005837613ac00280c50a92063c168859b0e061e64184856c800b023400281e101f642940f080c5031e085c0e741e1839e03140e681550377001406281cf01b22b841cc81bb10f1073e06280e283270e641ca8a7a831f26e4062c1cf031e03142a6800501b20e440ff8e930e9a3c947e9819305a20c9c46b41cf818a063c2a6800501b20e440ff8e930e9a073a062c08d018a064e0c7800503c2064a0e7c377039d07862a680d9072207fc749874d1e4a0784193858683c30e441bb854d01b207fc749874d039f0b1c1dc4193846602340c781cf032627bc60b8a14832702340c989db0f4a1e843aa90a503c1064e046819306861d3c3818b1b1429064e168835b1dae064a0e7c18f0462073c1008233811a2782100c233011a13ac100874f0f52172427e89e88467050c15e838f06ee02341688549079612144f941cf811a073c118c18f000a05540468549046207843a9874b0ada12144ec41e1811a278c16889d506ee0782118c0ef01d6134c04683430e9e1c0c8d2809b1cf604fc24c82d1040214f475f823307e2008425582c7043e0c9c2d384cf0d1e386a0c5c18b0ccd063e00280d909b215341c881ff1d261d340c7918b0772124c15e8990831f153406c839103fe3a4c3a682d1031e261c4c9837303c30c9c32b418f8a9a0e440ff8e930485055635f84990c4a1484337816c800b023400281e1031e10fc0aa823111fd10fe45d823112f5063e0f08005031e3f4c35f8d7f01ce10e685288ec831f063c0f0808d000a0dc427584390a722e8221cc2d121d227521b8c08d11a1063e0f08005031e230c118c0dd18bd063e046800511660b444bc8ba10f421d540c741e1811a001411881e102aa085e47f90e9042d092e3898703087a46ea0f0c8bb03c225ea118c08d000a08c41bb824b06e23f4c471437193c6231c2448f190e49092e118824b000a0b442a6831706e211dc13c43719fa6245a18bcfd311e909e60eb856d0f321e8438187551cf609e48d2424b846243a4046800511a108c60468005049622d411889748497001412587ef000a230a125c08d11660dc44c2415593ae43a44654005862e055400281cd94f209245624005839a092c00241cd82aa073421c808d21be292c184856d0f321c0c58d8acc887305544dc43d394f6092456343c1872e22520e6c155039a292c24c808d21be06ec2b687990e0613320e6c2d102aa267c21c81cc862f038c0aac15509d6001215cca7d16ee2b9205ac0b51331092e1e082730c4a0c0c35f85230a32092c2f991050c7d064e3d289f482ab064c1e982b9087e0c5c52d87a506ee02343d0875502a90c5e2a687e915c6153418b86f2887f0b44520854d05a21fa455843d3811a0b4426c89fd13c215241e98485141d0f4e2b687990f421d5438191a51cf6075c58d8279142d0d6e4ea8b1b13e9064e00284eb0325073e0e78a2510ea27ac40989de839f073c28189e7102627620e7c5031421064e0e782b90a9a12640c987030f3215b41c887131d2607fc73c87cd03b20bac385887507a50bae2b6850309b642cc2338780857310fc43a89cc83d708fc2b941cf893202342a484d903261c0c3cc856d039e121443a8a0c839f140c50741ad867206540e74005800a06b40f54249872a039c242887883d70d6c43a8ad0835b001407184fd035a0b440f58aa321c61c4c7498f0914f107ae2a68aa321c61c4c3818e930f9a1e642b68adb0bce1c2c57041ad800a26e2071c08d1409027674987cd0f3e41fa002c44108c600142c38a6106ee21c2028c3fd0285001623180510572027407180050b45038e25490a50722092457e409d85d616cc002c6a106ee0e442a681d90f520af40d6874d0fc607ac74987cd0422052c0a0809d1cf207fc35584e101c600147c145b385d60ae42d1ca9106ee0e4419c83270b810bae15c82eb09531fdc54842eb89322c341e082730c4a1bac35f82eb0b66092a15cc391029a0b1c3f1405188c60b4455b87f705a213f41c8854d0356050c2d184a905721a841bb83910a9a07643cb87991d2608443818e7900a207fa2d1c62517c22aea2b4c7a10eaa2232236c3350f49118e4c8856908c63a4c23244638ad20e442a681ff1e12118c2b6846d08ca1f34860849313a1118e19a8568862f0e4418b4441811a118c22089830a72171c2a485a30ad9171e87184fd0e061d3c2e388310b9316944f545c78606158450f444188c60dcc04684d9144a11044ee82c70e4a168e2428a0a88c7023416889f713aa25e427e837513f20b1c23189ff0bce0c62231c4630e49134e04684d28b37166c52390e31469166e58d917d1592053454f458785a229022b4c2d1135514e63cc83350e062e0a26cc08d1305134e16889fc899b1e448e344a39e12050a249c6bf21462672191c3a7064511de21e84658e9a0d0a21ece930f9a1c2a100c70321c6286a0e6c989093219946d441938f2246920c7c34312e905561a18327233a195c4f1408d811a13ac0c7408d831e023416e81130ac6064c33f8f5a81fb058429f8f53099a197c8db408d831e02340b080fc811b055404681cd09120b7424088dc839b07348749065087a0734046815509020b7416888f111f20df42a3832706862e3c3a6874f08ca1f3487e84d9040110f604682dd02aa161a0e6c08d09120b740aa808d090222fa046d065087a)) (q (ReplayFast.packedGroup 6 0x78411141e381c6073626b8fe6831318740b1c5230d2d056e852815a81fb03f486d415b8d76083c28281b509fa038c0c2414d93560d1c4fe40ed8a0a03b207bc6bf18ae0fec33c8baf0c3a31cc1838fbd01f103b6015822281cb03c437f40b58056257204ec02b1295014605a809d111607840158973013a01440f0802b07362cc482a833706a6078a04ec09d016b429401581e1016a25a2062c0e722e502d6028802b07fa056a04ec09d0056058a04ec02b03c22574015807f00a2027c0f080b5129e259c1b9809d0e9a223205ac02b03c2027c4b7805109020e64350854d03b215b437884330f2e1e0474984e51cf1014637780c500a2085405a405180a20312066c02b1259031601580c280a300ac03f80c505b21d84072802b03c2257404f81e112de151c02880cd03c2058c13c893c80a3078448c892500a210da072c02b03c22d24227861512ba078406681e110b625ca062c02b013e07840f9896f0a8e25744a580c50ada03362408968818b1e843aa81888187078449640b58056078404f896f005607da045c0ed1e36016c09640518902247a015d065000a00bc1a180c50a9a00ac184856d0f2e001401790a5056d00be06281cd0057033485280c5019a014400286e9018a08c405a80cd00a210ec002802b08fa030a015c54d22f21cfc2b687970f323a4c3818e79234a39ec015808b0f661bd40178f091095014685280f70a9a02d42b680510f2e3a4c78487990e0639ec0a1814d1521033600280cd0686031407280f789021942066c0c501ee03343748004819b033405a854d0ada1e5c3cc8e930e0639ec251814d0e0e2a4207bc875018a039423e80f7000a030e29e80c30c220eb4780852b0cd503de06280e5016a306c07b83270902121455240f787220ddc2a681d722320b548b9874d0ea61d2c24082eb15fd03962a680b50ada1e5c3cc87a11d261c0c3aa8e791cf61ef479240cd890a120415c40518a9a02d42b687a10eaa3c9460d832700a1031600280cd16a20d0c50280cd16a21524062856d0f421d5407b8c1b016a42945a88a2513fa0c9c13140cd81ca001406684eb01ef283c2848a1a81cb039417084b3042602d4502837701ee1c142ea40e5800a0eb42a482dd018a15b43cb87cd10d227ba028c0511561038623780e501c21e0437184e50c9a129205ac005016a2cb405f8aef0a2e04bc092851908fa0364103821910f20e6415d83fb07a5089e33b889308b108661038005016a009c15d8a04840f001405a8027017e0e242fa8b2d025e11f409280d915de45e428b82070d7e14647c9420793de28542948a2483130dcc1609094816b001405a80cd214a4194012820703122654124897a840f265c4be83fd1379062605a90a50d7e26741608dce819b08647d48f6501da03a4307818905f203341134167983616fa05ac207000a00940b3898313a202d42ae899c82cf0014012820720ca12cc27c835b02ce26ec4ca89af0a52140c1f24167840e12cc83284f913a2059c4ce435b9332271c4d88167993e0b0419383b4804b1844316830d0dd2030c24c8fe91e0200940b391ac840f2744002854920ca0d0c1ad89c509f226e42408393064e081a1adc9ab00c200121a1c6110c5a0c340618fea82a70cc40a9433d87220eca19ac55717bd0c6e51986f8839f001c0e7430d875a1992181cb5106350aee36682ba85ef0c3401941938722064a176c75b05d909de1c1833c84872d442484233828629b2118c2770009085e0d5807e83db0b840f6405f85c2017a109c2e108e5082621d84de83c306ac26f41df83be12ba0e7c00b0eb9045e2a6824b122d023643a811280430d548974005a0ca07845258005042607840468a0511fe1534247856d0f361c0405282c9022d00160f08021000a073c1048ad503c21152109c1e100422b320f0c231042e084c0f08a5305a23d3c2a6848b0ad215b2118c23103c2008400282d1041228dc2848a3a8463078453281e10a06294a10bc1e10042296a109c08d13c207860f0821306ea12041638ff08427078404682d108da27f20f0c1e10b4a00840468a15031e2c0a104c16116563ddc020882c84030e3c4f741e183c213ac7f341e183c2023401087ef144a0e4c5aa87530e960bdc50a41e1839e044c1b882d1122e23d404e8464839f3f9c00280e386721282062c4811429008607180c5004211aa071c1cf018a008404687971d26038c50288ff0a9a30fc2b0830314f1038e01081130f2e3a4c07180c5039e23fc2a38c3f214a29e2071c0c501c5073e062808d00420f320c0c5030225031606282d11e9e08cc1c88a4103021d3443341819d260604062808d191227820c0c0c50042238a062c0c50fde03140108181039e044c33b86bf0bce2fac47686150b41073e27581bb89fa243a0c0c0c50302063e163839106ea2ccc7f8843d0e9906060108916818b00841b8848905a202344fe8549066a15b2010c02114960014010808d0bea0d542c08151228e03041688499024e19940c08a05154629e45bb821f031e2b82010c0050bea0d542c08151228e03043a48541011a03141c8802101b2060443c847d025e01ec84480fe804339fc010807b0249031604689e1011a00142fa83550b0205448a380c105a21264093866501b2060406289fd043e063e35f8db2818b152406241279cfe084c09340c5944a) (ReplayFast.packedGroup 6 0x254a011c025062d003e01181e1001e05542f3839c801f0aac07a800f004a008c03c8b450e9e1c0c1a780950b4a273204ac0250bda260a011c2ab0046009404a802b00a203b40aa86bf05c20eb407c40958d7e009485280fb1afe025407140f7891230ba071c8d101be27ba04ac0250d7e429407d8d7f005f03740f9402388be009485280e3005e2572007c10b004a008c028815501da003c24c80c101ea03dc2d280948217009401180510d7e0b841d6815501da003c01580f501f324b4093896f0c2a116204ac025108a2d143a6850b1d2628647848a8c80470aac01180f501f2025444b8181141d025601280050a9a025449e87ef115d03e601180f506e6009474290a50ee201e42a380f911a228544f7848f0b3d03e601281e11fa613ac457409586e60ca42f682d506c2044a011c2e1004a03e42b086770046025400285410d7e116478a83510eae0eec1bf8f3d02ee04e47ca84fa81f3009407c8005233d03e607a81131d0a151c8528373004a056c03c856d07961e5c3d08e930eaa0edc19280f911a20b144f740f98d7e07f41d3867918ae0fec5d7817d01f103d62d2845f01ea00940768ada81eb0aac071d0a508be23fc01282a4813f00947428004812b009404f8023000901e61c8820080bf43a45204049804a0014874893c808f00948548050804b0ef4085807901c601fc0128c1b012900961de80790216038c012807f067e017c177804f075201240648047026a0b6c87080a109121c64380820702263c4c06c8ce501e9042e852807900be06144fe86bb0675017e08583bd00f20094071807f00be050c0cd811280bf042c1de807901c6081c02f4143840e042e0a1810b00fd050e0c68079004a1aec0d081130ee2179c22c81430c2a065c52041a18a0601e4555418d804a063403f875f0226170c27e8204832f0afc0cb418d80f2009447a418580f21aec63f804e818f031c0fa4079877a063403c8095830a14240d0409181ae343203cc091004a01e43b8818d03c501e60c68091026a009402482e100f2213a048c091110606340d78095004a1dc41d781e2812b06340d783af004a01241b986bd026a025416587030e9e077c0da8329067a141417f82ee83bf06bc0c68025075e0684281808c835f077c0c683bd035e06341de82db004a012409a90e10e263a4c04882090226129c570912105de0ea42798f1284130634103c3bd03c5024604881df877a063401281e30ee102461de818d09ce0ef40c6813501220ef40c681af835e06d2048c2090d7a077c0c6809116060afc3c587010ea20422048c18d077a081c04882ef0fda0614012831908c1024610481df06f20242104c3bd03be082421a8207077a063410782ef0fda0c648c6420f84120ac40ef4209877a0634570420783be06341de81350d860b6a0fbc33902e21a720efc20703ee143c0ef4207831a00941eb8048840b009448741f7804a22ba0f9c0e711d9077e0128906839b14fc8ae41978f5e036c1ca8612831b0b8c155818d004a042c2d281130a0a25720c6c0250216063445788d103c210e419485771e12238c3908e850e060d3c461418d804a429407d818d059a35c20c6c0df01ba27ba0c4c373064e12fa085c6bb0215056e244887c8217315c30e8baf067219e41d390a5179e042c2f9864a82130dcc19385ac81230c9c04840d79e96408c0f840c3873e404a012c3bd004a030c084815b013e01fc1d6813501ae038a0adc0c3004a21d4084cadb0d7a2c4a012d0a5004a030c02f86bb0212050c0e68abb013e11641d686151546168452041098b4a0094061805f12de082456d8329152a2bfc1d68a650b1a1d343a78e930e063c241a78a1f001e2732012c0c300be04240a186bb039a2aec1ca84590c2a2a8c0738f09071a1c8c5588737004a159452041098b4a042415580c3143e2a540ad8aff004a06220adcf170719042608482ab01862b6c44b8a05137229e42fb8ad482130aac06186bb02b604243a485f506a23c547f3410980be1a8c0848a1f152a06248b48fe6831313bc532415b81861aec0ad85f506a23c5456d415b8186017c35186bb02b604262b086770eda116478a810910a218741a884f709ea2bbc0ef81f5059e12b48af83ed009601ec2f9824082b7030c56d41099e2a0d442b0818d032e0fb40fa851b044d030e37780c280cb101480d80650405038e1028aa281af056c24c830d1b51030e0f1818901c6030c03f80d7072242940848499075a1a4c0f991bd0e423a4c381874d03ee474c78582e9156e026c07b41f7933a26ac1f0899083e73c5c0934109831207ca06bc07f040e05544dc895d1546176453c40c383ee062407186bb018607b40e68109041e0eb41c580d7125a27bc3d389e0841f1aec0c481e1182224b2084c923130604240f040d7875a035a103c1e112b9030e35d8c7f02aa030a0fbc2ab1409073602789fc831313ac0e640f983120c7c615831d06ca0d4c1b182f50519038e07c80e303ee42a428281b483ef03e40f080e30d7642c40da41e38a0606820adc4850341038e071906501f213f40c241279296168449e40f9824e078c00784990a8203040ad84d70d76315c1fd8679175e03dc2928c7308b618ac07c90870d2a193c0038b8904760c8a093c1e3093203048a385f50b020d4c1a8835502a2049c19c8c570cf20a120f1c1e303e7)))) (q (q (q (ReplayFast.packedGroup 6 0x1454c80178036005c36584bb0af2283c291849501fa13fc50d4017802e043c00d86cb097615e44838523092a03f4010c4ff121d006e002801706e6245451082c50aa6036c6098b870e461cdc3738021162a00ac00d8a668057001489f86191602099c5c04021800a1aec782861508f22bd200bd0650042005c7428025092a292c2bc86bb14f22c9447f4025800a2b7200bc021140a23fc53c80171599008600280250706008458a86d1203100864158020804b001456e8bff15c1008600286dd1629003e1a8817a800b009400282d100c2013a002c6ef000a013c010800f10da00940768aba8043003c01280050056008403c844d004a0014007802b12a5001601f8005001e009402f8048800b003c3b880050a0a254a002c04f004a00144328047007e003c02488551545012600788f4808f003c023403f801e00844d5400f8092009401f804f001e0144287834f00d22be42a5824b10da283a034c02501da2bc2028c02500a21264076837b03ae00ac027800f12e625bc2a5807f0962022c8e6813f029605040e789630346121449680690ad9022e012802b001e25cc2a5804f049621b4496407f804a00ac1144049807e0094015807e807f00fc0458025013a027c3b88049105e0d3a04fc505044502760078025115e1414285834f0226243c253811722062342045c03f00ff00843938922807f0094002807f068200fa03fc07f013a022c09a85030a8e009425a8ac48117049c09a407f826a140c01089be80d31e5c3e68e930d420e642be907f218220d410880e0807f3b0c0274021807e085c010850f1555011e0078ac080430094023808b0a9600fc406874d0f9a425c334804f03c2008403f80e5013e141408984a70ac63d6c034814f019e0aa2010c03f0042143c507409f807e143c2858aea80ff03cc8264021808e0dcc01f832903c2013c012854d072244648b9874d01b2413403f809f01821264094808b0ae60174067858306a2008204fc04f007e00940238373065244643a685ed022607ac045c0c7007d01fe027803f03c22064012854d008e0ca41b9850b072245cc06c85ed042e022c06084990252027c2b9807f0932297c18686d4813f003c3b7803e8117003c0238025007e1534194837322321d4c3a5850b009e078440c874d011610f42b6408b94c611ec488407f804a011c01f832906e6446411f874c808f222c226803f807e022c04f839300fe011c0808025127a2d543a9874b04da027c012854b0ad9022e03f888b12b900fe02783a3013e152c03f8047020200941358819007e0bdc2b68797225e022c5988928813f03d403fc04700fe02d404f80c3009e0094002821b01170e4c027826b071204040ed8025074603dc59f86151d92022c84182370472002400182250b99030e0128005009e086c4748a04816b01fc0278025000a086c07c407f813e011c012871f00fd02ce13583a30d7205cc045407f804a3f4c03f408b84d60e8c35c8ec9047200040db828c80ff076409a8025001e05bc24480dd17420d240fd879700fe10cc4748ace80ff1ddc2a3878109c62012023c04f00fe0094015804700a203944964047804a01fc01580510116011c0278819031e24f2023c02500fe011c05a408b804a01fc01580f480ff22bc0458025000a0e240e680b302c214fc027826b00fd022e0dd813480ff0e8c0c588851df206b2027c6ef0266022c03f804f01860314085880d0e9e1c0c1a7899c818701fc062810b0262030c10a81330356022c1224133811604cc4a58135804a001401587708267022c01280ed026604d4832891b114a43a45988930826b01fc2178133818a0094076810b018604c603f804f091211a2085c08b14f1030e476808b804a03142d7813303c2031403f804f004a042c09a813101da126404581390a7a327c3e88703069e273406184a707aa06743f983eb0b7a04ba09cc0250a16327c3e88703069e2722098c0250262230a09ac133021601fc0f0827721521414489410b826603142a5807f009e009409a810b004a327c3e88703069e26e209ac07f026a085409980c500fe013c0128c9f0fae1d5440688fe826b04cc0d580c500fe013c09a87d70eaa20344aa4133818a00942d780c5026600941e08962826b009464f4133804a00ac0028771024f140c48340cd83223a92063c1ab018d031600780c500fe141487b8b12818b003c4b9809d801e0094002802b07c61dc203fc09d13de0274012807f005607b44fe8127019a031404e8025130604c6098834e824f01fc012802b03da02744fe80cd018a152c04e802500fe042c0238a048217186c09940cd813a01fc01280cc818b03e404ec0c5013a143c541409d818a009404e807e818b00945bb80c5004a01fc01581ed001e25cc5608c0b069d03160128b77018a003c4e840c5804a2ddc03f8047072a1534012802b03da003c5708973018a2b0207ac00f12e503161b98329018901fe03f89ef004a03d42d7807f01f3003c51240f580fe2342063c00f112101fe012807f0e3e003c54e8395004a05ba03fc07f11da00945bb407f922e003e012800f05a201fc35180f5075630f406340f5801e008e35f833a801f003c1ef8025004603b400785a51575008e0078023001e117c5514023804627f2063c3850662051c0a982d71f823bcc161409586a6031a03cc025029a) (ReplayFast.packedGroup 6 0x7a61f983f903d21e4a0fac51b0ae1029605289c30142295a07bc0f7006507ce292857483db0cb4195813c835f17c433e8623047217aa088c3af031e07e41d7810100c603ec06e81af022235c20d7c39103da0ebc0d741ed992a17420f5d0092391078e839807e83c3153c35441df88660cd2099c3f723ce0fd2098c133027a0ddc098413386e60dec09941d999b6042a06fc0dd01be06720eac0c5055d074614e81730c0d06c60d88194828f0b1c04540398072051a0afc15f033220fa0e2c5e1080d06f67778ef482eb40c40ba40cb81962ea2060c0c11ad506ee0dd81bd1c32097c71041bd84b2094472a41bb9c86398c12a8e1e83730e8c83a41b38746178a0d8c071059a06c43a88701172906c61668063009e04240d841ad80c6013c23d809503721d4438081b3035906e6031804f065216340d8c1b1032d06ce243805e83630b3403181b1009d06b6031804f08f6025403882cd023203640d641b18e1a174435d839318fe030a0d6c1012246044c283805e831f009485280c30726018c03c804e830b018c027802506720b341a541838f922d840228e96814f029c46f415d8f5615d2087c10f024e0e5c08b410f87260e3c08741498be217cc065411184660b1409e40a5814602944c8410d8d42030a07cc327028102ae055871b05e2105207bc6e5037206c468540ab8e3602ac211840b1a8902ae69f84171ccd02661bb821c80df476c213841b1c8d0156699841b08623942029c4dd0abe14ec2eb815d0fe62f6a026c5bb0d9100e601c808b13c21b2c17081ab00a614dc81890af20c215e429184950226060c0268b8909963d24145404d81a626446a8850705320132029c99114c2438c3898e93035214348308a552242236a01cc08b20c2157c37d855f05c206ac0ba8991028a313406980390a1a298201cca4f1696236a018c15301ce08ca016c05f07ba05ba014cdcb005237ec130825504be346c6d78dd70072307c1e48311045e07140d58e05005a362c6cd84e1097a063c7ae87851bde3c8c20c80548053372c60c80291c02014c68d8b3d1b5e09f41288dd7061e0c44348822f1b3600b47028d8b09c206c425e80310e52063a029c0291c02372c037825304ba03dc0558daf1bae37842db8b29084e16a40d68d8a805318e431b809900a63d742bc8d1b1bc20b9c01440f7837a06cc6eb830f1b3502ae6e58d1b00a6401c31c8d631c02043413f80ab08363d746f740ab8156418424c889b01ed02ae46d80f9051e125477d40539b96346c6fa842d0222014c79f80f880a7346c6e5812f00a6074204cc5df00ba08ec0558de10b6a00ec7d08fcd010a02641fc40ab9bea0f6c20f8dcb1e7e306459e8daf04a2375c117869109a205240c240299a3600a46fa8dcb022203e40dd812f1c0202ac0e8c2531b5d073e5a7862e800b00146104033800a00ca0e6c0050b2106ee0028400836b001451141af800a3baa0d6c0050a29068e002893a83430014517419d800a27b20cbc005153106560028b00832300144e7418f800a14420c6c005160906160028ae8830300145694177800a2a3a0b7c005161105860028b0a82b7001456c4155800a2c3a0a9c00513f5053e0028a02829b00144ad414b800a2b2a0a3c005147d050e0028aae828300144a8413f800a2ae209ec005154104e60028abe826b00144b84133800a26da098c005135104a60028a88824f001453b4117800a2b7a087c0051535042e0028a6881fb001457b40f9800a241207bc00514a103d64dc80a3159903b60038013016708f4299406b8c02183c03580b281cb30942d5409983160262070c00520c22b7206dc173107a0ad2066c55f0f8e2cec26040cb8d4a1a9c02540c786ee3e3c78640c586a23f5a061c005162903062c7827d04fe35a205ac09d004902a60028abd075a0c343628a66813b001404e9061157a2c041d68a67061a0ce4362409da0c20b740028abd1442001457a8b0f013a0ffc54c8327088e0ce46e9409f858236fa04ec5531e1210cc1ff847f01ce3bc2023c017022643cc02390f0812b0014510408d8aae2e12045c00514cd020e04180051491020e00288fd11c20af4475407f802e023202fc00515e900865ba804a802f005c8688050802f017c00b90c5010601fc02f86cb0976148c2bc849501fa151429d81d517fe00840458afb14c2286c58680a5059a0efa045c49f09fe42cc5078ae315f244840ec8b7080ff017c36584bb0a4615e424a80fd00fd020e02f80170712020c05440218042241a041c3a30672065404181d080ff2b1427f8ad480bf001455e80170742001400b805f004a24540028393027a288403ccc891d261d340c4405f800a0a8400bc05f21a2005c537806980be418c02f86f700d2017c868801713fa043c551406980be434400b88f480c70014065405f802e013c028c0050d15013e0028abc80931f3c0bd804786a22f1200bc0170dee001454c80170dee0014023801700920b140278b1500a2299c134805f0a82037c4238669074a064419c80cd063a16c4031809480bf001402380170092013c1628b1500a2299c8a08b0080a300142a886a11d0a3bb45808b09093e44fc5e484330ef20d343a0404f9862005a024c005078a2b72023c017007f1bdc015c0051229006e15f8a44802f005c00d86cb097615e45418523092a03f427f8a908037)) (q (ReplayFast.packedGroup 6 0x19fc4284099825202641d18f5d0cfe0d9a04cc129059e0ccc7bd8ffd05ae0ccc33f8129059e0d9c1a8809f1ef6067c04c815f0a86126437480b71ed241b20afc3330cfe3bfa094c5190a3619fc278409fa39207ac29e8efa81330ccc0c0853b1d1a150404c814b1d1a05a40a785a5020a045c093861b039a077a04cc1610a7e15048d1853b02be00cc082832d013e05dc09481cd0132397a0b0c161037f21bc141416182c21aec33f80918a32146c04841618a7614fc0c0854102d2057c01981050236286c0bb8b7702c1060629d80508263060404c814a807b030c02781350ab20ca401e40df8582065a011c0250b4a001409886bb175e30448528023013a100c015811301f6037c0fe41318b4a001415586bf214a008c04e802b01f6037c6bf4005a14a001201ed1851e490016011803d05560094011804f0322008c0df80050262065c04a81e923a605520f4cfa30d760f9a0f2ce4d1ca6069469a40a181421da20dfc1351f0200ca0dbc1b3031234b20d8c1f5039e07a20bec0f31b8503e60d8802481eb044404a4021836e0082038c3a304d63be2035c2cd0592292a02fc2cd004a0b241668a4b059a08941d2821903ba09ac035895d00e213544dc8aa3065613e40a2805f01ea15ac0f28acd0136125407c845c81eb13544dc8aa312ba05142af83a50e321c5c3808711037e05f410580d9189a2b3407a822280bf18043088acd0ad640bc02f406b9d5e0e145e0806b0ed50896166869a8447120c08a421d839e3452001c00306a23b9a0eac59704d6075210dcd17031234520e5c0170225024e04981ca812f14dc2539069012e14d210cd051030b41940c241cb88960f620d3c1a71a6206cc72741a7834e072c697413f81e604fa10bc3450b09084e67b825919f908468c58023021e0ee43a687cd032e327c061420f8f9a1cd415187448413031477341f78c1207da103c35d223e0312102c2051bd606246ef42058356073c6ed420181ba07f60798d7683f700ec1fa8537226107ce28e81f283eb392c0c48e5083d306ac72341e7843e013a006c42700190746214800c839f1094006407580ea00320e6c47f0019072e216800c8383141c00641bd89fe00320d9c41b001906ae20c800c834f104c00641a5882200320d0c40f00190626206800c82bb10c400640e38aae038a066c16b019903b61c480ec81eb03d40ae404d8bfa01320a8c387050d014e0a8805282130b040844187a1ea0b4a034c29700d1058e080807e82bb038447f40e3872e079a000c3a3000101be2da85c480ab00340378e8300a900be01780e2829b069c07782370365051e16382c10341046e286800c820719c43b240ff8ab60572039c073001903de1658a288033072c07b40138032004c07f40b7816e0032079c3ff001901ae135860f00d603cc61a40fd87523bbc0de844706163b6a07ccb97051d00560618025011606541c9801481e300343448efb04b50326330865b01b501de03b800c807b07b407c814c80731bbc07890f5206603c40c38033007a046c01c80c9065a051c6df40c9a066009201ed03316a203c40c3803303da300c181803d007206446c3804e80730ea40788e99180640cc5a883030666061c18780330a261674276826b04e2185c41180390602165c31980c902463122064c00d024a010420e40ab81560032051c41d001902661ee800c812f025c24b400d8dde0032048c35f0d39017e0518448801b2b1400681a900bd003657c805f012207f407e8907012206ac04c8a53072632244128e9315061d343bf8189064a003455540918132294c07e89070726258c196877f0e9a3a4c0e680fd120e0264529839312c60cb43bf874f0e0601c4043805f21c226fc29d80c91d960242064c84100bd026604c8a0f0192058c4df40c986ee017c04c8a0f0abe040c1c982cd0382258c19681a501920eca0e0c05f013207f2064c71503e9026604c80c915560e1435d81030726017c0e78a83058a2ef43908e930e061d340e089bf1d5a328c1d98ae3064a184424a832d12c60a4c8ea830503d1070606481cf1506156435d810300be14ec0f18963109a42840e840c982060324507855903823ab46098a83039f02640308aaa8383026455581c103b6073c7578a82839f03245bb8a0e8193040c02f80c915c6073c4df84d50ef62a0a0e7c0c915c6040c1c982cd1975032604c8aab02063a140648ead039e2a0a04cc05f013207ec0fed051141d026604c8a0f03f7040c1c98078839b4484507409982060e4c02f855f12c6058c4df8099034b313402f409995c6028c166809882c71ccc02f4103920e03f6830805e801b03f4389874d12c60e440e690d1137e0ddc006890719461aec25c829315c606943c981030b3219cc0b1400d801a0ee416682c711b503f67498c89120d00360e0826503f6070475781db137e3c943a681fd00a231dc00680fc83fb070475781db137e07ec792874d03f609ac1d18c75225e2be20fdc1c104d6108450741f599462b8a0e8c1f503a2017a0fac32d15e2017c3ac81fb1d5907460fd89bf04020e640fe86bb06ee0cb4578849b0e1209d4390850105821c0c5758a830a6e07440fa865916f6133a100c377065a044c13a82cd120d07ee1cc820102261c240fd8e930e9a06244834201a0e607f61968a5306ea0b1c13a8af083f72aac190850115d5) (ReplayFast.packedGroup 6 0x4c02e85950f6e04847ae801d041a307c02881c71b4d007624c80050026475c2c4805d0b2a1edc0908f5d067201f41fb80511ba6370c12f8dea8027126c24c80051662014c23e80130c6618f42ca91c1000e04947b980bf0046009c19c80231eba012400e80291ba611c46b94027806601240cb807705823442009c49900263bec0138033006301dc6868d1904aa3442013c0131662126c24c8167063202d2009c047000b001474680050702004c091820720a5001624d800500ea001401380670936126423e8055006208ca002c49b0016004c091800500f601f419c803f0c7600da01fc385052203148c78836806f218c1c2803f006e0a4201fc26f02e23e7a01bc63903ed001624d802700ce126423e8005012a030c0ca8649032d009e0098123093612641c48027165a45a401b8033010a03b401f809915dd004e03f82bb00ce126c0cb807f017e126402c803300ee126c04e80131a4a0b0409e872f009a04c4693401380fe02fc36b847d0936126402c803300fe003c041809d017e01dc03380130e5e01340228d2c81070b04041814e8027003c24c803300ee126c23e801302a6020c680409d80fe003c05f805900ce0b840928013871202fc25b80130165020e160814b08660a6c19a407f893611f424c806700b201fc01980770016020c018809d004634441608048813b40fc19782348063002c0a1803102a610cc1ca855703fe0cd4391861b0dce04e423a8005103a04fa041cb3100ab002c0c880330046043c02a804880ff126c033819680b3126c832805900eb2e4405a40598936126402c406780ce048409181d480cf197431c86331d920acc08f80c480bf126c832805f004901960788f5d048d017e030805b90ea027202cc33f1836059c022824c80af0b5c1ab86390bbe0524062806718561fc2029c49b0015014602881a101a23782028cdfb08e235e2024c127022e052c324814e808f3d740514045805a0652013c12303dd002e15586ef008e002c0198049001e00540c8400b804a0124023800b007200ac04581ad0269002e024808b001600ac0878025008e0144013877f0e9a1cd43a78083008a07640078190808b3c440cb4027809e0ca409a400b804a002c10a80492316043c0a380270d760114108874d061a1f346d1810b193e065a013c049004a051c005821523160644087804700a60c94199804f07660c343a78da30e060d3c013405380160124369888f074a015c8e8805280af12640b686470386183440f83670175014e0248025028e002c24c86d3074a17c409d8315016202f418080a91fee3aac5fd81a68093011c00580490056014c10a803905e600cc0128191021e013c02ac1451cf61c0c3a7805480a70bcc1d64049808e0404005888f02260e9403280f3010e01d468b404785ba011a022c1470771002e022802b0dde002c87b8048801705bc09a800b0e6214040aa400b808a00ac029800b032204d400b80c30dde00940b78f0d0e061d3c01c8197072e013c02ac0df0ba1011608086ef0089014e015808b0dde003c0c8837d02de00e40cb8269002e030c0868025057a00940c881d70072065c1cb83a521ee155430d8049026a3c340638713064a083a024c24301690116023813502de011487b85010225011e0c2802a808b01440158045012a05bc0278191002e030c87187131d262ef40c78196808b00940158163012a00ac0888134803b00741d8815e803b079400e852f034a344201fc11b0382063200ece3d0afe394a00bc01d002e00fc1d784450045005e01f802b0b4a0aac1d780230226005c07a8134803b007401fc45f00490076155809501160b1c8528c57054e065a007c00f0dee00741e18050803b1bdc007801d1d0a0152013c141043e068a00ec00f085e1bdc015805f003a021c03a8d10803b1f6403f400f807e00740f1855f0a76011c02987c3077602e405682f9001d007601f802702c6007402d802a803b00fc0b1802b007201143fe8313003a2fe45fe8195009e05bc0cb8155093e04243aa81e0807f00fc024805100161f9402d803300ae061c074811d02a1015e03b8d108093210401fc033007e0124039810100ae10bc02f8d10809300cc21781ed007e017c6df8049007e04041d280f9023a00d47e88202807f012401f80bf00b2015202dc039028e011202cc0b90ba5012602d80cd0d6e14ec02b80d7020e012402c8cf51a1a09ec471405980ee00ca024c0cd0d6e016c02480571a221f0c80e8351026e01640068dc0820f033402d805701f300cc217805f1d8d0336217803300b600ac02f8d57093a371408380f880b7016c005805580aa011202dc55f0a7640743e18bdb06a203a426080372115012629d855f009101663c484c30199015e02c805b00ae33b43e140598abe1f3c0bd805906a2360a02ac039028e085487b81571b460c341168fcf0b12100c02a415783ce022a097c53f0af61232085c10b043e04e2022c42f0049009e03f800b871245a44138aef017e009c28c815706fe44f41d290f70856002c01b804510f604bc31c8065014503de0d981ab031234446e38fa11b81006e07b801a82d3086c00681b31bb504a635d856f0f9500462e284c70b1204a40088ef482c3412c7b6901b1ced057e68f8de7034a37ca094c58b07de0f6205bc1ab1a2d027e10e8d188133418402880990332))) (q (q (ReplayFast.packedGroup 6 0x35ea01dc0030002021a011c003007200cc039800101f633fa008cb21164600e400389611a06073c682400b8b261ec408140038046000443a8113004600ec01c80031f4201bc19c81d2800741940348003004600ec319863910ea00040e5803900b60394005805b10ea008c00081cb0072039401d91d10c6618e448580451d720042005c21900d63ae41044003804600ec31e805f0c6618e400080590672419403488d50c160a3c06285f10006002c010406990ea008c01d91d1007203dc6e1405b90ea00ec8e8816880b321d4011803b23a200040e5803901ca05a201dc875002e00ec19c869d0d3e412c03480a280770ce400b802300721a7c02c803b20f9016643a8e8f0409004607981791ab6110c6f6400980e23462003c7630082004402d8009000e3bd4346858907e6131402c401180221b6203ccd77034235e2006c09f02ba003404f407597120062006c00d1bbd01c60ae80b680db010401f808080d313240e940679aea073c6bc404b809605cc1e74023802e00da002c023000901960fd800480c7025c002406185be001202fc1f30009017607f800480b704cc00240598306001202bc175000901560d4800480a70884002405194b20012027d01d0009013681b8004809342bc0024047a0620012022d0510009010e3e780048083156c002403f8a6e001201ec55f000900e624a8004806f15e400240358aea0012016c53b000900ae2ee8f5d06160aca014c6cf0009009e00285270a3e15d4298836d0a5a04a2012c6b70009005e3658004802b00540db8e46802b06dc0068d2e800b005c3778004801719cc89a4005804a00540c88005018600ac07082ed026a0cb4002832102de00ac1768135001602542808155020a065c30d8f091d261d3406f821706790096002804f0016025401580e1004a065c7848e930e9a0422012c01503220014027802b01c20004021808b058e087c6d190cd1f9e407c11590b70156001c7f04015800a00a4027802d026a051401580e10016025400080270d7600e4784808d032e0364096812b006e00d40388025002900e67d98720806f00140158001025a1bb40954027800a04d4027800b012a009c015803d21ba0bf2016c0050056038402d8029800a00ac07080c300160254014808b104a065c01682c705ae0cc477984b903363b840be8154805b001401580e1026a0ccc1638b68805300a409a800500560e140708377001602541998061032e3c2439087031e1605bc3318b7b211d00a61c282d700c20c644218155037a05ba012d06f2226191a002c6ef004a0014031800b009e01e404a4005804e0e441c790a50009009e00581b48047070408d89130ab642bc25d88c0803b19244764013a14a07e4000801301f600742d287670402044a00ec01300021254485800111da000423e855701ce10cc78487230dce11d407985a51225004e009801d07d2008a00ec01300023a1424e4013800200ac06e847d037e022c0cb81550aae0afc1ca8013026a01a40508190802701cc2e7400580160672000c49b00021bbc01240018002126c0458005032e09a40058095072a039c2ab8499032a10cc23e814701c61cec78b80c2800b001424d8499008a004c24d849900021bbc002801d10ea0ce4223808b00523a0c013849b1c8e14bc079815a8053004c24d849900021bbc002801d0672022c01282c70a5e114401f80368027126c24c80010dde001400e88750672111c0458029002600b401282c7007218ec0d8803f85ca3bec2fe81bb1b46095c1408212807339341728064805b18f474180271c99004e014849b093200043778005003a21d419c844701160e8c1ed8131058e0c9c01c863d03ca00b400981428073007443a844707b6126c24c80010dde00140458131058e06c2014c49b093200043778005003a21d419c8447011600dc0148131058e391471e863d0342390201bc4511df617f4060402989360004377801d0672022c71d8027858e009200ec49b09320014019811b02dd005604582c703ce368a009c5f10c6600040909015056a032460240058746009c0148027000a07141d186d3035e036c2c58013031600e41b781c88027126c00981910dde429400084990029001600e8037000a18d4311861f00730ce414f40378c66001600e83a30d5e009c15982370009007601380130746000424c81251d6e1b0400e80d50082028c014c63305660ad411c836306aa0da436985f3019500760138499002600040928eb70d820e8c35786330039009e00986ef0052126c85280010932009a014c0eb01de048400240278322005600a8032803b007401940138a7e004c08f824f03e1004e00983a303720abc15a861f0052009c2538125017202b441d80cf154d00a629f812321b607c40b58084804f00e424d90a50ace14fc0ed812f024a0d64049845707d9004e29f81db214a00e424c849b06aa0dac138827307b2009c091811f01720eec0978159046e18cc00981610ace131c051402786aa456a009c14d107613a4036400586720592001c595000e444c19980568003000402f80128003004c00280010242048c60f91330005000624c8033000a3d74000801d81463bec018400180020d4424c8013000a3d7431c86331dce047c1478efb02d1000624c801304d600147ae8641014618e475d911b1d1602bc0004013800a) (ReplayFast.packedGroup 4 0x812003ccfd163e06ac0e78cfb000e33e2006c013007600440068633005605a200dc0410c6600ac2f985f12286012a009c00300723bec01d8033006200e4001863d1d0601bc7b9804900e900460008013003623240018039006600440008061003b0704089401b80360004017401b803a000c01c8033002601cc23e811900360154512401b8dfa1ddc50a913f13dd004e001803900660074039847d0dde004c0c9801b00460c6c342402380220e2400e80130036114c3778193000600e4019807308fa2e8c39187010046045200dc01d00360042011c09b009d006e00986ef0326000c01c803300e600b423e80dd0d0a1cac04d801b058a0b2c2998a308037004c3778193000600e4019807308fa0374395809b0d0a009438786490035007600088d10026000448b80010072242c23e801c80230004017800101f6000c01c8033004600440398b8d171633fc0038f8700cd0046011800101f600e40018b8d1716001c6ba80451a9a30941448961002207446bc4045971600e45c680071aea000448584431af618e403340238046011400080fb000600e401980590382244a02ccd7700b206cc67f405980da0b92022c045000203ec01c80031a9a35dc6ba8289034a33fa022c00101f60114011c03b0045011601c8001121635d422180790c72)) (q (ReplayFast.packedGroup 3 0x10c156801f0bca33447ce806309ea45d400c4007801a00f480891b11f290016006803d000a00e431e803500be00fc7418007002601742ed8639000218cc006803d0be6006c0084013801a3ff47fd80428023000c0439143002a008446a40078072000c01980010039001600680390002001c485839f00520a541e880d3007a000c0198035007e015c047808719e6046c0538004800f00341cf8029078e0d5401c800100a2014c0448003000e18cc7fe830f218e33447ce8f7302d1001e006839f00520f1c1aa8295007200041e880510006034c01e81dd006600d428d803f00ae0044003811b01490046668806501fa) (ReplayFast.packedGroup 2 0xb8037000600e401980770002003c0064001800600e40008005022607040194005800a003401e8039002e011c003800905ca0812004c0050012001e00b800d007a011c026800300023d740058007002205fc31f84090b72024417d808704810046013800d007a077401c80030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27385 : (runProg 6 (evenMask 217) (s27385,get4 s27385 0) p27385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h46 h62 h80 h88 h91 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4079,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z750,Z5261,Z750,Z750⟩,⟨Z1789,(R (R Z6306 u16 16) u80 80),Z1789,Z1789⟩,⟨Z2734,(R (R Z7479 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z189 u100 100),Z4651,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1114,(R Z5545 u100 100),Z1114,Z1114⟩,⟨(R u39 Z2032 39),(R Z6484 u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u91 Z3038 91)⟩,⟨⟨Z353,Z4858,Z353,Z353⟩,⟨Z1354,(R (R Z5809 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u44 Z2246 44),(R Z6736 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3395⟩,⟨⟨Z517,Z5067,Z517,Z517⟩,⟨(R u93 Z1528 93),Z6086,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2494 49),(R Z7083 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4199,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,(R (R Z5305 u62 62) u126 126),Z908,Z908⟩,⟨Z1830,Z6350,Z1830,Z1830⟩,⟨(R u120 Z2818 120),Z7552,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z261,Z4734,Z261,Z261⟩,⟨Z1169,Z5603,Z1169,Z1169⟩,⟨(R u45 Z2089 45),Z6536,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z386,Z4915,Z386,Z386⟩,⟨(R u91 Z1411 91),Z5958,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2317 109),(R Z6794 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3462⟩,⟨⟨(R u91 Z555 91),(R Z5117 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1583 93),Z6136,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4346,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z992 20),(R (R Z5441 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1940,(R Z6404 u88 88),Z1940,Z1940⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7637 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z288,Z4761,Z288,Z288⟩,⟨(R u20 Z1206 20),(R (R Z5652 u62 62) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2170,Z6586,Z2170,Z2170⟩,(R u124 Z3296 124)⟩,⟨⟨Z465,Z4968,Z465,Z465⟩,⟨(R u124 Z1458 124),Z5996,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2364 109),Z6847,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3553⟩,⟨⟨Z593,(R Z5156 u100 100),Z593,Z593⟩,⟨(R (R Z1653 u80 80) u88 88),Z6202,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4546 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1008 20),(R (R Z5492 u62 62) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1975,Z6440,Z1975,Z1975⟩,⟨(R u124 Z2987 124),Z7697,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u39 Z315 39),Z4808,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1307,(R (R Z5752 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u44 Z2199 44),Z6654,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3326⟩,⟨⟨Z498,(R Z5014 u100 100),Z498,Z498⟩,⟨(R u93 Z1492 93),Z6046,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3639⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5220 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1729,Z6262,Z1729,Z1729⟩,⟨(R u113 Z2613 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4099,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),(R Z5268 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1817 u103 103),(R (R Z6314 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2764 120),(R (R Z7486 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4667 u62 62) u126 126),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1140,Z5554,Z1140,Z1140⟩,⟨(R u39 Z2039 39),Z6494,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z3083 124)⟩,⟨⟨Z359,Z4869,Z359,Z359⟩,⟨Z1358,(R (R Z5845 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u44 Z2253 44),Z6750,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3417⟩,⟨⟨Z539,Z5091,Z539,Z539⟩,⟨(R u93 Z1534 93),Z6108,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4227,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z929,Z5422,Z929,Z929⟩,⟨Z1834,Z6360,Z1834,Z1834⟩,⟨(R Z2839 u103 103),(R Z7568 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z270,Z4740,Z270,Z270⟩,⟨Z1187,(R Z5612 u100 100),Z1187,Z1187⟩,⟨(R u109 Z2115 109),Z6548,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3216⟩,⟨⟨(R Z402 u88 88),Z4926,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1425,(R (R Z5972 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u109 Z2321 109),Z6810,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3489⟩,⟨⟨Z560,Z5122,Z560,Z560⟩,⟨(R u93 Z1593 93),Z6148,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4379,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z996 20),Z5459,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1948 u46 46),Z6412,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2893,(R Z7644 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z292,Z4770,Z292,Z292⟩,⟨(R u20 Z1213 20),Z5718,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2182,Z6596,Z2182,Z2182⟩,Z3300⟩,⟨⟨Z475,Z4973,Z475,Z475⟩,⟨(R u29 Z1476 29),Z6008,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6857,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3595⟩,⟨⟨(R Z612 u80 80),(R (R Z5176 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6218,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4553 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z5502,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1983 39),(R Z6456 u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2999,Z7740,Z2999,Z2999⟩⟩,⟨⟨Z328,(R Z4816 u100 100),Z328,Z328⟩,⟨Z1323,(R Z5769 u100 100),Z1323,Z1323⟩,⟨Z2229,Z6664,Z2229,Z2229⟩,Z3337⟩,⟨⟨Z502,(R (R Z5027 u62 62) u126 126),Z502,Z502⟩,⟨(R u93 Z1496 93),(R Z6054 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,Z6948,Z2435,Z2435⟩,Z3647⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5228,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1735,Z6278,Z1735,Z1735⟩,⟨(R u113 Z2617 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4123,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5276 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1822,(R (R Z6326 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u120 Z2776 120),Z7495,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4687 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),(R (R Z5570 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2048,Z6502,Z2048,Z2048⟩,(R u124 Z3093 124)⟩,⟨⟨Z372,Z4888,Z372,Z372⟩,⟨(R u91 Z1395 91),Z5856,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3434⟩,⟨⟨(R u91 Z544 91),(R (R Z5100 u62 62) u126 126),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u29 Z1556 29),Z6118,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4251,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z933 u84 84),(R (R Z5429 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u44 Z1838 44),Z6378,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2871 120),Z7578,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z277,Z4750,Z277,Z277⟩,⟨(R Z1196 u88 88),(R (R Z5623 u62 62) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,Z6556,Z2136,Z2136⟩,Z3258⟩,⟨⟨Z406,Z4952,Z406,Z406⟩,⟨(R u91 Z1442 91),Z5980,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2325 109),(R Z6821 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3531⟩,⟨⟨(R u44 Z569 44),Z5139,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1624,Z6164,Z1624,Z1624⟩,⟨(R u49 Z2532 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4446,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1000 20),(R Z5468 u100 100),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1962,Z6420,Z1962,Z1962⟩,⟨(R u113 Z2934 113),(R Z7654 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z296,(R (R Z4782 u62 62) u126 126),Z296,Z296⟩,⟨Z1254,Z5732,Z1254,Z1254⟩,⟨(R Z2186 u108 108),Z6610,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u120 Z3310 120)⟩,⟨⟨Z486,Z4986,Z486,Z486⟩,⟨(R u93 Z1484 93),Z6020,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3617⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5192 u62 62) u126 126),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6242,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4567 u100 100),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 Z1082 93),(R Z5532 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1996 39),(R Z6464 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3028 124),Z7770,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z334,Z4829,Z334,Z334⟩,⟨Z1335,(R (R (R Z5777 u62 62) u100 100) u126 126),Z1335,Z1335⟩,⟨(R Z2236 u108 108),Z6690,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3353⟩,⟨⟨Z506,(R (R Z5049 u62 62) u126 126),Z506,Z506⟩,⟨Z1500,Z6066,Z1500,Z1500⟩,⟨(R Z2482 u108 108),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3672⟩,⟨⟨(R Z719 u80 80),Z5234,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1756,(R (R Z6294 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7459 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4182 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5292,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z1826 44),(R (R Z6334 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u39 Z2804 39),(R Z7507 u88 88),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z244,(R (R Z4704 u62 62) u126 126),Z244,Z244⟩,⟨Z1154,(R (R Z5579 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u120 Z2072 120),Z6518,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R Z378 u16 16),Z4906,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u91 Z1407 91),Z5919,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2313 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3455⟩,⟨⟨(R u91 Z548 91),Z5106,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u29 Z1569 29),Z6126,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4326,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z980 91),Z5434,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1920 u103 103),Z6392,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2878 120),Z7631,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z284,Z4755,Z284,Z284⟩,⟨Z1200,Z5638,Z1200,Z1200⟩,⟨(R u44 Z2150 44),Z6572,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3263⟩,⟨⟨(R u65 Z441 65),Z4960,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5988,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u109 Z2357 109),Z6831,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3542⟩,⟨⟨(R u44 Z580 44),(R (R Z5146 u62 62) u126 126),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1630 u16 16),Z6190,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2553 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4515 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1004 20),Z5475,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1971,Z6432,Z1971,Z1971⟩,⟨(R u124 Z2975 124),(R Z7686 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z300,Z4802,Z300,Z300⟩,⟨(R u93 Z1286 93),Z5738,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2192 44),Z6620,(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3320⟩,⟨⟨Z492,Z5005,Z492,Z492⟩,⟨(R u93 Z1488 93),Z6030,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2398 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3632⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5212 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6250,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3975⟩⟩,⟨⟨⟨Z163,Z4595,Z163,Z163⟩,⟨Z1098,(R (R Z5540 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u39 Z2002 39),(R Z6476 u88 88),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 (R u91 Z3032 91) 124)⟩,⟨⟨(R Z349 u103 103),Z4850,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1347,(R (R (R Z5788 u62 62) u100 100) u126 126),Z1347,Z1347⟩,⟨(R Z2240 u108 108),Z6721,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3375⟩,⟨⟨Z510,Z5060,Z510,Z510⟩,⟨(R u29 Z1505 29),Z6078,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7076 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3682⟩,⟨⟨Z724,Z5241,Z724,Z724⟩,⟨(R Z1762 u100 100),(R (R (R Z6301 u16 16) u80 80) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2708 113),(R (R Z7467 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4082 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z771 u80 80),Z5263,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6308 u16 16) u80 80),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2753,(R (R Z7481 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4652,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1116,(R (R (R Z5549 u62 62) u100 100) u126 126),Z1116,Z1116⟩,⟨(R u39 Z2034 39),(R Z6486 u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u91 Z3043 91)⟩,⟨⟨Z354,(R Z4859 u100 100),Z354,Z354⟩,⟨Z1355,(R (R Z5816 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u44 Z2247 44),Z6738,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3397⟩,⟨⟨Z519,(R (R Z5071 u62 62) u126 126),Z519,Z519⟩,⟨(R u93 Z1529 93),Z6088,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2495 49),(R Z7095 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3706⟩⟩,⟨⟨⟨Z35,Z4211,Z35,Z35⟩,⟨Z926,Z5306,Z926,Z926⟩,⟨Z1831,(R Z6354 u88 88),Z1831,Z1831⟩,⟨(R u120 Z2820 120),Z7556,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z262,Z4736,Z262,Z262⟩,⟨Z1170,(R (R Z5606 u62 62) u126 126),Z1170,Z1170⟩,⟨(R u45 Z2090 45),Z6538,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z392,(R (R Z4919 u62 62) u126 126),Z392,Z392⟩,⟨(R u91 Z1412 91),Z5960,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2318 109),Z6805,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3464⟩,⟨⟨Z556,Z5118,Z556,Z556⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6138,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4362 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z993 20),Z5442,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1943,Z6406,Z1943,Z1943⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7638 u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z289,(R (R Z4766 u62 62) u126 126),Z289,Z289⟩,⟨(R u20 Z1207 20),(R Z5710 u100 100),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2171,Z6588,Z2171,Z2171⟩,(R u124 Z3297 124)⟩,⟨⟨Z466,(R Z4969 u100 100),Z466,Z466⟩,⟨(R u29 Z1468 29),Z5998,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2381 u126 126),Z6848,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3566⟩,⟨⟨Z594,Z5158,Z594,Z594⟩,⟨(R Z1654 u88 88),Z6204,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2558 113),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4547 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1009 20),Z5493,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1976,(R Z6450 u88 88),Z1976,Z1976⟩,⟨(R u124 Z2988 124),Z7718,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z317,(R (R Z4811 u62 62) u126 126),Z317,Z317⟩,⟨Z1310,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1310,Z1310⟩,⟨Z2204,Z6656,Z2204,Z2204⟩,Z3327⟩,⟨⟨Z499,(R (R (R Z5019 u62 62) u100 100) u126 126),Z499,Z499⟩,⟨(R u93 Z1493 93),Z6048,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3641⟩,⟨⟨Z688,Z5221,Z688,Z688⟩,⟨Z1730,Z6264,Z1730,Z1730⟩,⟨(R u113 Z2614 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4113 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,(R Z5270 u100 100),Z776,Z776⟩,⟨Z1819,(R (R Z6316 u16 16) u80 80),Z1819,Z1819⟩,⟨Z2770,(R (R Z7487 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4668 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),(R (R Z5557 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2041,Z6496,Z2041,Z2041⟩,(R u124 Z3087 124)⟩,⟨⟨Z363,(R (R Z4874 u62 62) u126 126),Z363,Z363⟩,⟨Z1359,Z5846,Z1359,Z1359⟩,⟨(R u44 Z2255 44),(R (R Z6764 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3420⟩,⟨⟨(R u91 Z541 91),Z5093,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1552 u126 126),(R (R Z6110 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2507 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4246 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z930 u84 84),Z5424,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u44 Z1835 44),Z6362,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2867 120),(R Z7570 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z273,Z4742,Z273,Z273⟩,⟨Z1190,(R (R (R Z5615 u62 62) u100 100) u126 126),Z1190,Z1190⟩,⟨(R u109 Z2116 109),Z6550,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3234⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4931,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u20 Z1427 20),Z5974,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2322 109),Z6817,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3496⟩,⟨⟨Z565,(R (R Z5125 u62 62) u126 126),Z565,Z565⟩,⟨(R u93 Z1594 93),Z6152,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4413 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z997 20),(R (R Z5462 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1954,Z6414,Z1954,Z1954⟩,⟨(R u49 Z2895 49),(R Z7646 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z293,Z4773,Z293,Z293⟩,⟨Z1215,Z5720,Z1215,Z1215⟩,⟨(R Z2183 u108 108),Z6600,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z476,(R (R Z4977 u62 62) u126 126),Z476,Z476⟩,⟨(R u29 Z1477 29),Z6012,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),Z6873,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3613⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5177,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6220,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4555 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1070 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1984 39),(R Z6458 u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z3020 u60 60),Z7742,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z329,Z4821,Z329,Z329⟩,⟨Z1327,(R (R (R Z5772 u62 62) u100 100) u126 126),Z1327,Z1327⟩,⟨Z2232,Z6668,Z2232,Z2232⟩,Z3339⟩,⟨⟨Z503,Z5028,Z503,Z503⟩,⟨(R u93 Z1497 93),(R Z6056 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2452 44),(R Z6971 u88 88),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3649⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5229,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1736,Z6280,Z1736,Z1736⟩,⟨Z2626,(R (R Z7455 u16 16) u80 80),Z2626,Z2626⟩,(R Z4011 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4151 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5278,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1823 44),(R (R Z6328 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2785 u126 126),Z7500,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z4692,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,Z5571,Z1146,Z1146⟩,⟨(R Z2056 u56 56),Z6504,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z374 u16 16),(R (R Z4892 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u91 Z1396 91),(R (R Z5862 u62 62) u126 126),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z6782 u16 16) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3451⟩,⟨⟨Z545,Z5101,Z545,Z545⟩,⟨(R u29 Z1557 29),Z6120,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),Z7202,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4314,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,Z5430,Z934,Z934⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6382,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2872 120),Z7580,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z281,Z4751,Z281,Z281⟩,⟨(R Z1197 u88 88),Z5624,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 Z2138 44),Z6560,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3259⟩,⟨⟨(R u1 Z408 1),Z4953,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 (R u91 Z1443 91) 124),(R Z5982 u88 88),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u109 Z2326 109),(R Z6823 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3533⟩,⟨⟨(R u44 Z574 44),Z5141,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1627 u16 16),Z6180,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2549 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4462 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1001 20),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1963,Z6426,Z1963,Z1963⟩,⟨Z2942,(R Z7659 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z297,Z4783,Z297,Z297⟩,⟨(R u29 Z1261 29),Z5733,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2187,Z6612,Z2187,Z2187⟩,Z3317⟩,⟨⟨Z488,(R (R Z4989 u62 62) u126 126),Z488,Z488⟩,⟨(R u93 Z1485 93),Z6022,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3618⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5208,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6244,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3884⟩⟩,⟨⟨⟨Z159,(R (R (R Z4582 u62 62) u100 100) u126 126),Z159,Z159⟩,⟨(R u93 Z1083 93),Z5533,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1998 39),(R Z6470 u88 88),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 (R u91 Z3029 91) 124),Z7775,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z340,Z4831,Z340,Z340⟩,⟨Z1341,(R Z5778 u100 100),Z1341,Z1341⟩,⟨(R Z2237 u108 108),Z6714,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3359⟩,⟨⟨Z507,(R (R Z5056 u62 62) u126 126),Z507,Z507⟩,⟨(R u29 Z1501 29),Z6068,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7071 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3675⟩,⟨⟨(R Z720 u80 80),(R Z5237 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1759 u100 100),(R (R Z6296 u16 16) u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7460 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4183 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5296 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1827 44),(R (R Z6336 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u39 Z2807 39),(R Z7511 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z247,(R (R Z4730 u62 62) u126 126),Z247,Z247⟩,⟨Z1155,Z5580,Z1155,Z1155⟩,⟨(R u120 Z2076 120),Z6520,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R Z379 u16 16),Z4907,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u91 Z1408 91),Z5939,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2314 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3456⟩,⟨⟨(R u91 Z550 91),Z5108,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6128,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2517 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4333,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z985 u84 84),Z5436,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1924,Z6394,Z1924,Z1924⟩,⟨(R u120 Z2880 120),(R Z7633 u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z285,Z4757,Z285,Z285⟩,⟨(R u20 Z1202 20),(R (R Z5641 u62 62) u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u44 Z2151 44),Z6578,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3264⟩,⟨⟨(R u65 Z447 65),Z4961,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1451,Z5990,Z1451,Z1451⟩,⟨(R u109 Z2359 109),Z6839,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3543⟩,⟨⟨(R u44 Z581 44),Z5147,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1631 u16 16),Z6192,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2554 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4516 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1005 20),(R (R Z5479 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1972,Z6434,Z1972,Z1972⟩,⟨(R u124 Z2976 124),(R Z7687 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z308,(R Z4803 u100 100),Z308,Z308⟩,⟨(R u93 Z1287 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2193 44),Z6622,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3323⟩,⟨⟨Z495,Z5007,Z495,Z495⟩,⟨(R u93 Z1489 93),Z6032,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3633⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5213,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1712,Z6252,Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3979⟩⟩,⟨⟨⟨Z172,Z4599,Z172,Z172⟩,⟨Z1107,Z5541,Z1107,Z1107⟩,⟨(R u39 Z2003 39),(R Z6478 u88 88),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z350 u103 103),Z4852,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1348,(R (R Z5800 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2241,Z6722,Z2241,Z2241⟩,Z3378⟩,⟨⟨Z511,Z5062,Z511,Z511⟩,⟨(R u29 Z1506 29),Z6080,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7077 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3684⟩,⟨⟨(R Z746 u16 16),Z5242,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1763,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1763,Z1763⟩,⟨(R u113 Z2719 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4083 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z772 u80 80),(R (R Z5266 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6310 u16 16) u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2757 u56 56),(R (R Z7483 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4656,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1118,(R Z5550 u100 100),Z1118,Z1118⟩,⟨(R u39 Z2035 39),(R Z6490 u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u91 Z3044 91)⟩,⟨⟨Z356,(R Z4863 u100 100),Z356,Z356⟩,⟨Z1356,Z5838,Z1356,Z1356⟩,⟨(R u44 Z2249 44),Z6742,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3399⟩,⟨⟨(R Z533 u27 27),Z5072,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 Z1531 93),Z6102,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2496 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4215 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,(R (R Z5312 u62 62) u126 126),Z927,Z927⟩,⟨(R u44 Z1832 44),(R Z6356 u88 88),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2822 120),Z7565,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z263,Z4737,Z263,Z263⟩,⟨Z1172,(R Z5608 u100 100),Z1172,Z1172⟩,⟨Z2107,Z6540,Z2107,Z2107⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4920,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1413,Z5966,Z1413,Z1413⟩,⟨(R u109 Z2319 109),(R Z6806 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3465⟩,⟨⟨(R u91 Z557 91),Z5120,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6140,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2525 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4364 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z994 20),Z5455,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1945 u46 46),Z6408,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7642 u88 88),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z290,Z4767,Z290,Z290⟩,⟨Z1209,(R (R (R Z5715 u62 62) u100 100) u126 126),Z1209,Z1209⟩,⟨Z2179,Z6590,Z2179,Z2179⟩,(R u120 Z3298 120)⟩,⟨⟨Z471,Z4970,Z471,Z471⟩,⟨(R u29 Z1470 29),Z6000,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,Z6850,Z2382,Z2382⟩,Z3589⟩,⟨⟨Z599,(R (R Z5163 u62 62) u126 126),Z599,Z599⟩,⟨(R Z1655 u80 80),Z6210,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2574,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2574,Z2574⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4548 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1010 20),(R (R Z5497 u62 62) u126 126),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u39 Z1980 39),(R Z6452 u88 88),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2992,Z7733,Z2992,Z2992⟩⟩,⟨⟨(R u39 Z318 39),Z4812,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1321,(R Z5760 u100 100),Z1321,Z1321⟩,⟨Z2205,Z6658,Z2205,Z2205⟩,Z3328⟩,⟨⟨Z500,(R Z5020 u100 100),Z500,Z500⟩,⟨(R u93 Z1494 93),Z6050,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3642⟩,⟨⟨(R Z692 u16 16),Z5224,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1733,Z6270,Z1733,Z1733⟩,⟨(R u113 Z2615 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4114 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5271 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1820 44),(R (R Z6318 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 Z2772 120),(R Z7489 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4676,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1143 u88 88),Z5566,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2043,Z6498,Z2043,Z2043⟩,(R u124 Z3089 124)⟩,⟨⟨Z365,Z4875,Z365,Z365⟩,⟨(R u91 Z1392 91),(R (R Z5852 u62 62) u126 126),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2257 44),(R (R Z6779 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3422⟩,⟨⟨Z542,Z5095,Z542,Z542⟩,⟨Z1553,(R (R Z6112 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4247 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z931 u84 84),Z5425,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u44 Z1836 44),Z6366,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2868 120),(R Z7572 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z275,Z4744,Z275,Z275⟩,⟨Z1193,(R Z5616 u100 100),Z1193,Z1193⟩,⟨(R u109 Z2121 109),Z6552,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3235⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4935 u62 62) u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u20 Z1430 20),Z5976,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2323 109),(R Z6819 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3512⟩,⟨⟨Z567,Z5126,Z567,Z567⟩,⟨(R u93 Z1595 93),Z6154,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4414 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z998 20),Z5463,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1957,Z6416,Z1957,Z1957⟩,⟨(R u49 Z2907 49),(R Z7651 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z294,Z4775,Z294,Z294⟩,⟨(R u20 Z1218 20),(R (R Z5723 u62 62) u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R Z2184 u108 108),Z6606,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z478,Z4978,Z478,Z478⟩,⟨(R u29 Z1480 29),Z6014,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2386 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3614⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5181 u62 62) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6224,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3880⟩⟩,⟨⟨⟨Z139,(R Z4556 u100 100),Z139,Z139⟩,⟨(R u93 Z1076 93),Z5516,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1987 39),(R Z6460 u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z3023 u27 27) u60 60),Z7747,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z331,(R (R Z4824 u62 62) u126 126),Z331,Z331⟩,⟨Z1328,(R Z5773 u100 100),Z1328,Z1328⟩,⟨Z2233,Z6674,Z2233,Z2233⟩,Z3351⟩,⟨⟨Z504,(R (R Z5040 u62 62) u126 126),Z504,Z504⟩,⟨(R u93 Z1498 93),Z6058,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2459 u16 16) u46 46),Z6987,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,Z3651⟩,⟨⟨Z714,Z5230,Z714,Z714⟩,⟨Z1737,Z6284,Z1737,Z1737⟩,⟨Z2628,(R (R Z7456 u16 16) u80 80),Z2628,Z2628⟩,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5283 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1824,(R (R Z6330 u16 16) u80 80),Z1824,Z1824⟩,⟨Z2787,(R Z7501 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4702 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1147 u88 88),(R (R Z5575 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 Z2070 120),Z6510,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R Z375 u16 16),(R (R Z4896 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u91 Z1402 91),(R (R Z5868 u62 62) u126 126),(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z6783 u16 16) u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3452⟩,⟨⟨(R u91 Z546 91),Z5104,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u29 Z1567 29),(R Z6122 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),(R Z7203 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4316,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z5432,Z936,Z936⟩,⟨(R u109 Z1905 109),Z6384,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2874 120),Z7582,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z282,Z4753,Z282,Z282⟩,⟨(R Z1198 u88 88),Z5632,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2140 44),Z6564,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3260⟩,⟨⟨(R u1 Z421 1),Z4955,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u91 Z1445 91),(R Z5984 u88 88),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2328 109),(R Z6828 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3536⟩,⟨⟨(R u44 Z575 44),Z5142,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1628,Z6182,Z1628,Z1628⟩,⟨(R u113 Z2551 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4463 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1002 20),(R Z5472 u100 100),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1968,Z6428,Z1968,Z1968⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7673 u88 88),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z298,Z4799,Z298,Z298⟩,⟨(R Z1278 u27 27),(R (R Z5736 u62 62) u126 126),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R Z2188 u108 108),Z6614,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3318⟩,⟨⟨Z489,(R Z5002 u100 100),Z489,Z489⟩,⟨(R u93 Z1486 93),Z6024,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6933 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3619⟩,⟨⟨Z618,Z5209,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6246 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4583 u62 62) u100 100) u126 126),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1091,Z5535,Z1091,Z1091⟩,⟨(R u39 Z1999 39),(R Z6472 u88 88),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z3030 124),Z7786,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z343,(R (R Z4836 u62 62) u126 126),Z343,Z343⟩,⟨Z1342,(R (R (R Z5781 u62 62) u100 100) u126 126),Z1342,Z1342⟩,⟨(R Z2238 u108 108),(R (R Z6716 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3372⟩,⟨⟨Z508,Z5058,Z508,Z508⟩,⟨(R u29 Z1502 29),Z6070,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7072 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3679⟩,⟨⟨(R Z721 u80 80),Z5238,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1760 u100 100),(R (R Z6298 u16 16) u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2681,(R (R Z7464 u16 16) u80 80),Z2681,Z2681⟩,(R (R Z4042 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4194,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z5297,Z883,Z883⟩,⟨Z1828,(R (R Z6342 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u120 Z2815 120),Z7516,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z255,(R (R Z4731 u62 62) u126 126),Z255,Z255⟩,⟨Z1158,(R (R Z5586 u62 62) u126 126),Z1158,Z1158⟩,⟨(R (R Z2078 u100 100) u103 103),Z6524,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z380,Z4908,Z380,Z380⟩,⟨(R u91 Z1409 91),Z5954,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2315 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3458⟩,⟨⟨Z551,(R (R Z5113 u62 62) u126 126),Z551,Z551⟩,⟨(R u93 Z1581 93),Z6130,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4334,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z990 20),Z5437,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1936,Z6398,Z1936,Z1936⟩,⟨(R u120 Z2883 120),(R Z7634 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z286,(R Z4758 u100 100),Z286,Z286⟩,⟨Z1203,(R (R Z5645 u62 62) u126 126),Z1203,Z1203⟩,⟨(R u44 Z2152 44),Z6580,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3274⟩,⟨⟨Z455,(R (R Z4964 u62 62) u126 126),Z455,Z455⟩,⟨(R u124 Z1452 124),Z5992,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2360 109),Z6840,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3547⟩,⟨⟨(R u44 Z585 44),(R Z5148 u100 100),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1632 u16 16),Z6198,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2555 113),(R (R Z7422 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4527,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1006 20),Z5480,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1973,Z6436,Z1973,Z1973⟩,⟨Z2982,Z7688,Z2982,Z2982⟩⟩,⟨⟨(R u39 Z309 39),Z4804,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z5745 u62 62) u126 126),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u44 Z2197 44),Z6624,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3324⟩,⟨⟨Z496,(R (R Z5010 u62 62) u126 126),Z496,Z496⟩,⟨(R u93 Z1490 93),Z6034,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3635⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5215,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1723,Z6256,Z1723,Z1723⟩,⟨(R u113 Z2604 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3982⟩⟩,⟨⟨⟨Z178,(R (R Z4614 u62 62) u126 126),Z178,Z178⟩,⟨Z1108,(R Z5542 u100 100),Z1108,Z1108⟩,⟨Z2030,(R Z6480 u88 88),Z2030,Z2030⟩,(R u124 (R u91 Z3034 91) 124)⟩,⟨⟨(R Z351 u103 103),Z4854,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1350,Z5801,Z1350,Z1350⟩,⟨(R u44 Z2243 44),Z6725,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3392⟩,⟨⟨Z512,(R Z5063 u100 100),Z512,Z512⟩,⟨(R u29 Z1508 29),Z6082,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3688⟩,⟨⟨(R Z747 u16 16),(R (R Z5245 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1765,(R (R (R Z6303 u16 16) u80 80) u88 88),Z1765,Z1765⟩,⟨(R u113 Z2720 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4095,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),Z5267,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6312 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2763 120),(R (R Z7484 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4666 u62 62) u126 126),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1121,Z5552,Z1121,Z1121⟩,⟨(R u39 Z2037 39),(R Z6492 u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u124 Z3080 124)⟩,⟨⟨Z357,(R (R (R Z4866 u62 62) u100 100) u126 126),Z357,Z357⟩,⟨Z1357,(R (R Z5841 u62 62) u126 126),Z1357,Z1357⟩,⟨(R u44 Z2251 44),(R (R Z6749 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3413⟩,⟨⟨(R Z536 u27 27),Z5089,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1532 93),Z6106,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4219,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z928,Z5420,Z928,Z928⟩,⟨(R u44 Z1833 44),Z6358,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2828,(R Z7567 u88 88),Z2828,Z2828⟩⟩,⟨⟨Z267,Z4738,Z267,Z267⟩,⟨Z1173,(R Z5610 u100 100),Z1173,Z1173⟩,⟨(R u109 Z2110 109),Z6546,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z401 u80 80),Z4923,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u20 Z1424 20),(R (R Z5970 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2320 109),Z6808,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3467⟩,⟨⟨(R u91 Z558 91),Z5121,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z6146,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u49 Z2527 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4366,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z995 20),Z5457,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1946 u46 46),Z6410,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7643 u88 88),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z291,Z4769,Z291,Z291⟩,⟨(R u20 Z1212 20),(R Z5716 u100 100),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2180,Z6592,Z2180,Z2180⟩,(R u120 Z3299 120)⟩,⟨⟨Z472,Z4972,Z472,Z472⟩,⟨(R u29 Z1473 29),Z6006,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z6855,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591⟩,⟨⟨Z605,Z5164,Z605,Z605⟩,⟨(R (R Z1656 u80 80) u88 88),Z6212,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2575,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2575,Z2575⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4551,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,(R (R Z5501 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u39 Z1981 39),(R Z6454 u88 88),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R Z2997 u126 126),Z7735,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u39 Z320 39),Z4815,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1322,(R Z5768 u100 100),Z1322,Z1322⟩,⟨Z2209,Z6660,Z2209,Z2209⟩,Z3335⟩,⟨⟨Z501,Z5023,Z501,Z501⟩,⟨(R u93 Z1495 93),Z6052,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2433 u103 103),(R (R Z6945 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3644⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5225 u100 100),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1734,Z6272,Z1734,Z1734⟩,⟨(R u113 Z2616 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4115 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5275 u62 62) u100 100) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,(R (R Z6320 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u120 Z2773 120),Z7490,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4686 u62 62) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1144 u88 88),Z5567,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2045,Z6500,Z2045,Z2045⟩,(R u124 Z3091 124)⟩,⟨⟨Z369,(R (R Z4887 u62 62) u126 126),Z369,Z369⟩,⟨(R u91 Z1394 91),(R (R Z5855 u62 62) u126 126),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u44 Z2260 44),(R (R Z6780 u16 16) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3427⟩,⟨⟨Z543,Z5096,Z543,Z543⟩,⟨(R u29 Z1555 29),Z6114,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4250,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z932 u84 84),Z5426,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1837,Z6368,Z1837,Z1837⟩,⟨(R u120 Z2869 120),(R Z7577 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z276,(R (R Z4749 u62 62) u126 126),Z276,Z276⟩,⟨(R Z1195 u88 88),Z5620,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),Z6554,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3237⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4936,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u91 Z1440 91),Z5978,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2324 109),(R Z6820 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3527⟩,⟨⟨Z568,(R Z5138 u100 100),Z568,Z568⟩,⟨Z1606,Z6156,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4415 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z999 20),(R Z5464 u100 100),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1961,Z6418,Z1961,Z1961⟩,⟨(R u113 Z2928 113),(R Z7652 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z295,Z4777,Z295,Z295⟩,⟨(R Z1225 u56 56),Z5724,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R Z2185 u108 108),Z6608,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3309 124)⟩,⟨⟨Z483,Z4982,Z483,Z483⟩,⟨(R u29 Z1483 29),Z6016,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6902 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3615⟩,⟨⟨(R Z615 u108 108),(R (R Z5185 u62 62) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6238,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3881⟩⟩,⟨⟨⟨Z141,(R Z4563 u100 100),Z141,Z141⟩,⟨(R u93 Z1077 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1993 39),(R Z6462 u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z3026 124),Z7758,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z332,Z4827,Z332,Z332⟩,⟨Z1333,(R Z5774 u100 100),Z1333,Z1333⟩,⟨Z2235,Z6676,Z2235,Z2235⟩,Z3352⟩,⟨⟨Z505,(R (R Z5045 u62 62) u126 126),Z505,Z505⟩,⟨(R u93 Z1499 93),Z6062,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2475,(R (R Z7068 u16 16) u80 80),Z2475,Z2475⟩,Z3671⟩,⟨⟨(R Z718 u80 80),(R (R Z5233 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1755,Z6288,Z1755,Z1755⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7457 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4167,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5284,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1825,(R (R Z6332 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u39 Z2801 39),(R Z7506 u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4703 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1148,Z5576,Z1148,Z1148⟩,⟨Z2071,Z6512,Z2071,Z2071⟩,(R u124 Z3100 124)⟩,⟨⟨(R Z377 u16 16),(R (R Z4903 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u91 Z1406 91),Z5875,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z6784 u16 16) u80 80),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3454⟩,⟨⟨Z547,(R Z5105 u100 100),Z547,Z547⟩,⟨(R u29 Z1568 29),(R Z6124 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z7237 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z979 91),(R Z5433 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u109 Z1906 109),Z6386,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2877 120),Z7622,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z283,Z4754,Z283,Z283⟩,⟨(R Z1199 u88 88),(R (R Z5636 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2145,Z6570,Z2145,Z2145⟩,Z3261⟩,⟨⟨(R u65 Z434 65),Z4957,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5986,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u109 Z2356 109),Z6829,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3540⟩,⟨⟨Z579,Z5143,Z579,Z579⟩,⟨(R Z1629 u16 16),(R Z6188 u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2552 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4514 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1003 20),Z5474,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1969,Z6430,Z1969,Z1969⟩,⟨(R Z2970 u60 60),(R Z7677 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z299,Z4800,Z299,Z299⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5737,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2189,Z6616,Z2189,Z2189⟩,Z3319⟩,⟨⟨Z491,Z5003,Z491,Z491⟩,⟨(R u93 Z1487 93),Z6026,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3620⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5211,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6248 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4584 u62 62) u100 100) u126 126),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1095,Z5537,Z1095,Z1095⟩,⟨(R u39 Z2001 39),(R Z6474 u88 88),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3031 124)⟩,⟨⟨(R Z348 u103 103),Z4837,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1344,(R Z5782 u100 100),Z1344,Z1344⟩,⟨(R Z2239 u108 108),Z6720,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3373⟩,⟨⟨Z509,Z5059,Z509,Z509⟩,⟨(R u29 Z1503 29),Z6072,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2485 u80 80),(R (R Z7073 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3680⟩,⟨⟨Z722,Z5240,Z722,Z722⟩,⟨(R Z1761 u100 100),(R (R Z6300 u16 16) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2682 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4043 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4196,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z894 20),(R (R Z5301 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u44 Z1829 44),(R (R Z6348 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u120 Z2817 120),Z7517,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z256,Z4733,Z256,Z256⟩,⟨Z1167,Z5599,Z1167,Z1167⟩,⟨(R u45 Z2084 45),Z6534,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z383,Z4912,Z383,Z383⟩,⟨(R u91 Z1410 91),Z5956,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2316 109),(R (R Z6792 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3460⟩,⟨⟨(R u91 Z554 91),Z5116,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1582 93),Z6132,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R Z7342 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4336,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z991 20),Z5438,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1937,(R Z6402 u88 88),Z1937,Z1937⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7635 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z287,Z4759,Z287,Z287⟩,⟨Z1204,Z5646,Z1204,Z1204⟩,⟨Z2156,Z6584,Z2156,Z2156⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z459,Z4965,Z459,Z459⟩,⟨(R u124 Z1455 124),Z5994,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2362 109),Z6842,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3551⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5155 u62 62) u100 100) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1645,Z6200,Z1645,Z1645⟩,⟨(R u113 Z2556 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4545 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1007 20),Z5488,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1974,Z6438,Z1974,Z1974⟩,⟨(R u124 Z2986 124),Z7689,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u39 Z310 39),Z4806,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5746,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u44 Z2198 44),Z6628,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3325⟩,⟨⟨Z497,Z5011,Z497,Z497⟩,⟨(R u93 Z1491 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3637⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5216,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1725,Z6258,Z1725,Z1725⟩,⟨(R u113 Z2605 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3983⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4615 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1111,(R Z5544 u100 100),Z1111,Z1111⟩,⟨(R u39 Z2031 39),(R Z6482 u88 88),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 (R u91 Z3035 91) 124)⟩,⟨⟨(R Z352 u103 103),(R (R Z4857 u62 62) u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1353,(R (R Z5805 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u44 Z2244 44),(R (R Z6733 u16 16) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3393⟩,⟨⟨Z513,Z5064,Z513,Z513⟩,⟨(R u93 Z1527 93),Z6084,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3691⟩,⟨⟨(R Z748 u16 16),Z5246,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u39 Z1770 39),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2731,(R (R Z7478 u16 16) u80 80),Z2731,Z2731⟩,Z4065⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27385 ok27385)
