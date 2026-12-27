import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s20783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105559559266368) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 1135012667535917120) (lf 1417261) (lf 1417261)) (lf 44535388872717) (lf 14020088513050675347548)) (node (node (lf 9731907717) (lf 9371756716550672252944) (lf 9731907717) (lf 9731907717)) (node (lf 106114751766673) (lf 6493920524759159963662) (lf 106114751766673) (lf 106114751766673)) (lf 761931) (lf 3309863)) (node (node (lf 114910844559503) (lf 6641611587432091074604) (lf 114910844559503) (lf 114910844559503)) (node (lf 106115288719541) (lf 8781587017975575740452) (lf 106115288719541) (lf 106115288719541)) (lf 7449927719) (lf 3408225)) (node (node (lf 10773348923200854310916) (lf 1144009971320029230) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575599) (lf 8707800060372300988486) (lf 12953575599) (lf 12953575599)) (lf 7315726417) (lf 94569275613228))) (node (node (node (lf 1089541) (lf 1135019264605519939) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 1144026463994560588) (lf 130304007577741) (lf 130304007577741)) (lf 5436432455) (lf 9445881521099734106302)) (node (node (lf 9887652990688889487364) (lf 79171280240656) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482805) (lf 1153035863346249742) (lf 1482805) (lf 1482805)) (lf 16980353229) (lf 3359031)) (node (node (lf 10182981059645083369476) (lf 7084369473998944649260) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581241) (lf 9076626843361478115376) (lf 1581241) (lf 1581241)) (lf 15638257833) (lf 3309941)) (node (node (lf 10847144907794593103878) (lf 864790090139303988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151800) (lf 9076897092324469669996) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 68727329415253) (lf 864785697394393132))) (node (node (node (lf 13221601413) (lf 1144052852273938499) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169894) (lf 1130517866685792292) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6510223377) (lf 3416479)) (node (node (lf 1140973575) (lf 9372080975723843518480) (lf 1140973575) (lf 1140973575)) (node (lf 134702591025317) (lf 9076861015148939018260) (lf 134702591025317) (lf 134702591025317)) (lf 1892547) (lf 3195205)) (node (node (lf 12416376981) (lf 918828888426643500) (lf 12416376981) (lf 12416376981)) (node (lf 1466539) (lf 8781713125362212110384) (lf 1466539) (lf 1466539)) (lf 130307900154029) (lf 3383707)) (node (node (lf 97318121824421) (lf 7527136373262611120182) (lf 97318121824421) (lf 97318121824421)) (lf 97926681115941660810297348) (lf 13798700558169410289718) (lf 95668450951214))) (node (node (node (lf 11208302727) (lf 6641611572038928285712) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622097) (lf 1153022668803866632) (lf 35737416622097) (lf 35737416622097)) (lf 133055068520594) (lf 3277079)) (node (node (lf 9346855575561) (lf 105564391145536) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730988573316399126) (lf 1153051257046138902) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7852564517) (lf 3375445)) (node (node (lf 157234323701774) (lf 9371756733043346669614) (lf 157234323701774) (lf 157234323701774)) (node (lf 16980091061) (lf 1153035866164822072) (lf 16980091061) (lf 16980091061)) (lf 8523735087) (lf 864770297789153296)) (node (node (lf 6789194545579406164104) (lf 9372080996614564446262) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535120453641) (lf 2105589) (lf 918834384642531382)))) (node (node (node (node (lf 1138821) (lf 1135014321366990912) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 1135019264605519944) (lf 59926403915789) (lf 59926403915789)) (lf 100344827939109294114947084) (lf 114852565098911132447113276)) (node (node (lf 1138699) (lf 819734302656217104) (lf 1138699) (lf 1138699)) (node (lf 864788446912544912) (lf 6494001589552452780046) (lf 864788446912544912) (lf 864788446912544912)) (lf 1810635) (lf 3440941)) (node (node (lf 114910844559497) (lf 7527055302971760164908) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953526455) (lf 9076861023945032040484) (lf 12953526455) (lf 12953526455)) (lf 16040927463) (lf 3195235)) (node (node (lf 125905692598437) (lf 9298077843139431333934) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 1153051260267364422) (lf 17114325167) (lf 17114325167)) (lf 1657385143260479568) (lf 105564391891008))) (node (node (node (lf 4630585349) (lf 13087014996) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 138546787385428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5033746447) (lf 17249067261)) (node (node (lf 11610988683) (lf 918813494592765968) (lf 11610988683) (lf 11610988683)) (node (lf 31339638464533) (lf 1153052356020912142) (lf 31339638464533) (lf 31339638464533)) (lf 193520556802128) (lf 3277113)) (node (node (lf 1220741) (lf 7527136367765052981292) (lf 1220741) (lf 1220741)) (node (lf 499755) (lf 8707746005082144538672) (lf 499755) (lf 499755)) (lf 15906726091) (lf 3342711)) (node (node (lf 127005338443943) (lf 98962489540660) (lf 127005338443943) (lf 127005338443943)) (lf 565315) (lf 16443662517) (lf 918828892922937388))) (node (node (node (lf 1105927) (lf 92368641196048) (lf 1105927) (lf 1105927)) (node (lf 131403519221927) (lf 1130534364192292972) (lf 131403519221927) (lf 131403519221927)) (lf 6510223437) (lf 3383707)) (node (node (lf 3154239499) (lf 94569275064364) (lf 3154239499) (lf 3154239499)) (node (lf 9002857885867424759972) (lf 1153011674626949142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1925283) (lf 3260743)) (node (node (lf 1220745) (lf 1135001672419541036) (lf 1220745) (lf 1220745)) (node (lf 4362575925) (lf 9003083061446384140336) (lf 4362575925) (lf 4362575925)) (lf 139104127393965) (lf 3506559)) (node (node (lf 101716705222823) (lf 918834384642572342) (lf 101716705222823) (lf 101716705222823)) (lf 125357547602052) (lf 17114783927) (lf 107214061436974))) (node (node (node (lf 13355835527) (lf 7527055287578597376016) (lf 13355835527) (lf 13355835527)) (node (lf 4362477613) (lf 1153030365385375752) (lf 4362477613) (lf 4362477613)) (lf 64327672045589) (lf 3473695)) (node (node (lf 44531361898505) (lf 1135012670488936512) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 7305703376888051138596) (lf 135801968320663) (lf 135801968320663)) (lf 15638241445) (lf 3359063)) (node (node (lf 6510092305) (lf 819750796135940142) (lf 6510092305) (lf 6510092305)) (node (lf 1564735) (lf 7674737355146901635140) (lf 1564735) (lf 1564735)) (lf 140203773452463) (lf 918813493921603600)) (node (node (lf 8560118009301034123400) (lf 105559559307328) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 57729259970569) (lf 2105577) (lf 1135007172595253302)))) (node (node (node (node (lf 1204359) (lf 10939531336) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 138546787385416) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 121510062301381) (lf 9445872513899808129212)) (node (node (lf 13624254603) (lf 864770298124697616) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 1153018271159943182) (lf 3691421747) (lf 3691421747)) (lf 1126021967398977738) (lf 3408175)) (node (node (lf 936845489248239752) (lf 9297942734051098345516) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1515703) (lf 9076590809066900946982) (lf 1515703) (lf 1515703)) (lf 16577847527) (lf 3260777)) (node (node (lf 125906229502117) (lf 1135002771931185198) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 8781713142954398154832) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7986913395) (lf 13087604832))) (node (node (node (lf 4630683653) (lf 139646433148995) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 139646433230934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1504262754050588686) (lf 141304291885248)) (node (node (lf 11611021453) (lf 79171280338960) (lf 11611021453) (lf 11611021453)) (node (lf 93089501971846011145191444) (lf 7231952420594004721684) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 106994141370981130044981282) (lf 3473723)) (node (node (lf 5838659603) (lf 9298023798844391161900) (lf 5838659603) (lf 5838659603)) (node (lf 1007659) (lf 8781541988576371720240) (lf 1007659) (lf 1007659)) (lf 1941613) (lf 3375485)) (node (node (lf 100617059360903) (lf 918833286473154612) (lf 100617059360903) (lf 100617059360903)) (lf 1614019) (lf 1135041812513980596) (lf 94564442988588))) (node (node (node (lf 4764803079) (lf 7084324422609508073488) (lf 4764803079) (lf 4764803079)) (node (lf 7010555477762724118670) (lf 6493992579054663139336) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 5436416017) (lf 3293449)) (node (node (lf 96216999387271) (lf 95668786692142) (lf 96216999387271) (lf 96216999387271)) (node (lf 1499191) (lf 9076590800270807924758) (lf 1499191) (lf 1499191)) (lf 1876069) (lf 3391821)) (node (node (lf 12684796045) (lf 1135001672419639340) (lf 12684796045) (lf 12684796045)) (node (lf 8389107765) (lf 7305793459875714990136) (lf 8389107765) (lf 8389107765)) (lf 1135037413930401964) (lf 774698305241579536)) (node (node (lf 128104447402121) (lf 918834385313693750) (lf 128104447402121) (lf 128104447402121)) (lf 13356253318) (lf 16577896681) (lf 878307492533633076))) (node (node (node (lf 1188959098322862084) (lf 9297942718657935556624) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318524526761) (lf 1153049057083326472) (lf 97318524526761) (lf 97318524526761)) (lf 12544308438262509879316) (lf 3178789)) (node (node (lf 3288473609) (lf 139649252048968) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 7674674287159932289060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16443547845) (lf 3359067)) (node (node (lf 1351843) (lf 864786791738638382) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 8707800059272789360708) (lf 8523358271) (lf 8523358271)) (lf 139654017663150) (lf 89619862126608)) (node (node (lf 3020251147) (lf 918839883542921280) (lf 3020251147) (lf 3020251147)) (lf 7181279307) (lf 1153056760913526968) (lf 918839888039215168)))) (node (node (node (node (lf 1335435) (lf 112161125564492) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 1135019264605585484) (lf 130303739125925) (lf 130303739125925)) (lf 130305886822541) (lf 1720444884832141374)) (node (node (lf 24740152582155) (lf 864770299735310352) (lf 24740152582155) (lf 24740152582155)) (node (lf 12282388627) (lf 8707800029585975410702) (lf 12282388627) (lf 12282388627)) (lf 8389402717) (lf 3244337)) (node (node (lf 12013707411) (lf 7527082324569524437036) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 9076861025044543668262) (lf 12416622761) (lf 12416622761)) (lf 16577781927) (lf 3375473)) (node (node (lf 8412526037914533249156) (lf 7527091336166825705524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728433) (lf 8781713156148537688168) (lf 141300197728433) (lf 141300197728433)) (lf 16443662515) (lf 810742501865848876))) (node (node (node (lf 11074084997) (lf 139648916504672) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 882783600545136654) (lf 25841409253391) (lf 25841409253391)) (lf 5436448785) (lf 3285391)) (node (node (lf 13758472325) (lf 1134986279256768528) (lf 13758472325) (lf 13758472325)) (node (lf 93091568025198314593222676) (lf 8707745989688981749780) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1876163) (lf 3408193)) (node (node (lf 12282159251) (lf 94564443029548) (lf 12282159251) (lf 12282159251)) (node (lf 1548459) (lf 8781587024572645507120) (lf 1548459) (lf 1548459)) (lf 7315497005) (lf 3473789)) (node (node (lf 8486322024707362447522) (lf 1135006070466150452) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 46734412161093) (lf 69826975031351) (lf 1144008874291871788))) (node (node (node (lf 4764917767) (lf 774698306516647952) (lf 4764917767) (lf 4764917767)) (node (lf 1450033) (lf 1153018270757289992) (lf 1450033) (lf 1450033)) (lf 14027423888) (lf 3358995)) (node (node (lf 95667176464522) (lf 98967321575476) (lf 95667176464522) (lf 95667176464522)) (node (lf 65424767508503) (lf 1153030366324899862) (lf 65424767508503) (lf 65424767508503)) (lf 7047258149) (lf 3359055)) (node (node (lf 14765490324) (lf 810743595270570030) (lf 14765490324) (lf 14765490324)) (node (lf 1581245) (lf 1153029269094957112) (lf 1581245) (lf 1581245)) (lf 8523735147) (lf 810727102260609040)) (node (node (lf 128105521160357) (lf 100062001266742) (lf 128105521160357) (lf 128105521160357)) (lf 44535120453701) (lf 17249001657) (lf 98962489499700))) (node (node (node (lf 1188989885118226438) (lf 7527082309176361648144) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 97318524493969) (lf 7674584201973245181964) (lf 97318524493969) (lf 97318524493969)) (lf 65426780905495) (lf 3326245)) (node (node (lf 97316511015053) (lf 11275075670) (lf 97316511015053) (lf 97316511015053)) (node (lf 1405158271937331252) (lf 7674737337554715590692) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 7449944167) (lf 3490139)) (node (node (lf 1351717) (lf 918829986596061230) (lf 1351717) (lf 1351717)) (node (lf 516143) (lf 1153051260133146692) (lf 516143) (lf 516143)) (lf 7449976881) (lf 1134986279256612880)) (node (node (lf 15772000427) (lf 105559559405632) (lf 15772000427) (lf 15772000427)) (lf 1053954476615417994) (lf 2089211) (lf 107215269298240))))) (node (node (node (node (node (lf 155659) (lf 107215269396544) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 1144019866924875840) (lf 24741897609229) (lf 24741897609229)) (lf 100344827939109294114947140) (lf 14020088513050675347516)) (node (node (lf 11342520453) (lf 7084369458605781860368) (lf 11342520453) (lf 11342520453)) (node (lf 106114751733905) (lf 6493929531958414721038) (lf 106114751733905) (lf 106114751733905)) (lf 680011) (lf 3326247)) (node (node (lf 97316510998665) (lf 6715398563727063498796) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639157) (lf 9002947946860493013028) (lf 12416639157) (lf 12416639157)) (lf 7986798663) (lf 3473761)) (node (node (lf 10773348927598900822020) (lf 918829987132964910) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114341567) (lf 1153035867104346182) (lf 17114341567) (lf 17114341567)) (lf 7315726385) (lf 95668787241006))) (node (node (node (lf 872488965) (lf 1135019269370642508) (lf 872488965) (lf 872488965)) (node (lf 130304812884133) (lf 1135019264605683788) (lf 130304812884133) (lf 130304812884133)) (lf 7449747527) (lf 9445881521099733975230)) (node (node (lf 9887797105876965343236) (lf 1134986279256653840) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638579237) (lf 8781713106670514438158) (lf 31339638579237) (lf 31339638579237)) (lf 1810637) (lf 3424567)) (node (node (lf 1243039680132456452) (lf 819749695013699628) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1515689) (lf 1153022671488221232) (lf 1515689) (lf 1515689)) (lf 15638241449) (lf 3162487)) (node (node (lf 10847144912192639614982) (lf 864790090944610356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231151792) (lf 1153055660864077932) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 68727329169461) (lf 864785690951942188))) (node (node (node (lf 11074183301) (lf 864783497096069136) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 828759096714264624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 663569) (lf 3449251)) (node (node (lf 3154255887) (lf 783720904437121068) (lf 3154255887) (lf 3154255887)) (node (lf 134702859460773) (lf 1153051256911921172) (lf 134702859460773) (lf 134702859460773)) (lf 1892515) (lf 3293509)) (node (node (lf 1237141) (lf 9298077842039919706156) (lf 1237141) (lf 1237141)) (node (lf 2056363) (lf 9003074054247129382960) (lf 2056363) (lf 2056363)) (lf 139104127590605) (lf 3408255)) (node (node (lf 101716168335525) (lf 864791189650931766) (lf 101716168335525) (lf 101716168335525)) (lf 125358017388738) (lf 17114783987) (lf 107214061240366))) (node (node (node (lf 13355786375) (lf 6715398548333900709904) (lf 13355786375) (lf 13355786375)) (node (lf 4362477615) (lf 7674728314962298044424) (lf 4362477615) (lf 4362477615)) (lf 64327135158341) (lf 3326231)) (node (node (lf 1140973581) (lf 918839888374759488) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669491) (lf 1153055655092715542) (lf 135802102669491) (lf 135802102669491)) (lf 6778560549) (lf 3391829)) (node (node (lf 532497) (lf 7084369475098456277038) (lf 532497) (lf 532497)) (node (lf 1548461) (lf 9076861034940148318264) (lf 1548461) (lf 1548461)) (lf 909359) (lf 878307490117713936)) (node (node (lf 8560118009301034123428) (lf 918839882200711232) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 57729259986953) (lf 17248985273) (lf 100066497658934)))) (node (node (node (node (lf 1204357) (lf 1144019869408149568) (lf 1204357) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 1144026463994478664) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 100344827939107644646129676) (lf 9445872513900345131228)) (node (node (lf 1006739467) (lf 819734302790434832) (lf 1006739467) (lf 1006739467)) (node (lf 864788446912512144) (lf 7674593210272011567118) (lf 864788446912512144) (lf 864788446912512144)) (lf 2056413) (lf 3457325)) (node (node (lf 792713258540826760) (lf 783720898799976492) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953526455) (lf 1153051257985663012) (lf 12953526455) (lf 12953526455)) (lf 16577798375) (lf 3309923)) (node (node (lf 125906229469349) (lf 9371864819434403758126) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 1153055658313941062) (lf 1581121) (lf 1581121)) (lf 1657385143260479536) (lf 13087604808))) (node (node (node (lf 2483134469) (lf 138546787287107) (lf 2483134469) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 139646433230932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 7449665551) (lf 141304359002305)) (node (node (lf 13758472331) (lf 918813495263854608) (lf 13758472331) (lf 13758472331)) (node (lf 64325255864357) (lf 7674584206371291693076) (lf 64325255864357) (lf 64325255864357)) (lf 843877) (lf 3309881)) (node (node (lf 1482901) (lf 864785692092792876) (lf 1482901) (lf 1482901)) (node (lf 516147) (lf 1153029268558086192) (lf 516147) (lf 516147)) (lf 15906726059) (lf 3449251)) (node (node (lf 100616656707719) (lf 1144013269854912564) (lf 100616656707719) (lf 100616656707719)) (lf 581699) (lf 16980549861) (lf 918828887084392492))) (node (node (node (lf 1006706695) (lf 1134999474738790416) (lf 1006706695) (lf 1006706695)) (node (lf 105015240155279) (lf 1108015258960576620) (lf 105015240155279) (lf 105015240155279)) (lf 53331750395921) (lf 3178761)) (node (node (lf 3154239495) (lf 1144008874627416108) (lf 3154239495) (lf 3154239495)) (node (lf 9002857885867424759956) (lf 6494001593950499291158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1990851) (lf 3293511)) (node (node (lf 1515669) (lf 1144008871808499756) (lf 1515669) (lf 1515669)) (node (lf 4362575917) (lf 1153052358302613552) (lf 4362575917) (lf 4362575917)) (lf 1135037413930598604) (lf 3539327)) (node (node (lf 97318121824393) (lf 100062001168438) (lf 97318121824393) (lf 97318121824393)) (lf 5839069255) (lf 16577781943) (lf 1135002774548742190))) (node (node (node (lf 11208417415) (lf 783705505637187600) (lf 11208417415) (lf 11208417415)) (node (lf 3288702993) (lf 8560226073697495678984) (lf 3288702993) (lf 3288702993)) (lf 64327135043605) (lf 3490079)) (node (node (lf 1140957193) (lf 112161460944968) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 7674638258362913259556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16443613413) (lf 3408215)) (node (node (lf 158336117374992) (lf 9297978763947629002798) (lf 158336117374992) (lf 158336117374992)) (node (lf 4362592311) (lf 9002902928456405270596) (lf 4362592311) (lf 4362592311)) (lf 139654017663206) (lf 79170474893328)) (node (node (lf 8560118009301034107016) (lf 1135012667535720512) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 57729796874249) (lf 17248886969) (lf 1135007169977540662)))) (node (node (node (node (lf 1335431) (lf 13087014984) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307602444) (lf 139646433230920) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 130306155323589) (lf 9335178535360133824700)) (node (node (lf 13624270987) (lf 7527136352371890192400) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 7674674275065304383502) (lf 12282405043) (lf 12282405043)) (lf 1810525) (lf 3457327)) (node (node (lf 1543675923) (lf 9371729710346070769708) (lf 1543675923) (lf 1543675923)) (node (lf 12953526453) (lf 1153018272770555942) (lf 12953526453) (lf 12953526453)) (lf 16040911047) (lf 3309929)) (node (node (lf 6641602578041397330052) (lf 1135002771931267118) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691389105) (lf 9076861048134287851600) (lf 106115691389105) (lf 106115691389105)) (lf 7986896979) (lf 138549740724348))) (node (node (node (lf 4630814725) (lf 138549404860512) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1144052852273938518) (lf 1433647) (lf 1433647)) (lf 1712209) (lf 3187075)) (node (node (lf 13758505101) (lf 1134986279256752144) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025198314593337380) (lf 7305739396888977145876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1892581) (lf 3522875)) (node (node (lf 5838659591) (lf 9371810775139363586092) (lf 5838659591) (lf 5838659591)) (node (lf 11585104751533025017898) (lf 1153030368069730352) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 8389501029) (lf 3391869)) (node (node (lf 127005875364007) (lf 9298077846437966217268) (lf 127005875364007) (lf 127005875364007)) (lf 1630403) (lf 2023543) (lf 107213927219244))) (node (node (node (lf 2617368583) (lf 774698305577123856) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 7674584199774221926408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6510223377) (lf 3326217)) (node (node (lf 783705509597364358) (lf 1135002774884286510) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772796967) (lf 1153018271696814102) (lf 31339772796967) (lf 31339772796967)) (lf 7315726437) (lf 3440973)) (node (node (lf 14832279693) (lf 1144008871808598060) (lf 14832279693) (lf 14832279693)) (node (lf 8389107757) (lf 8560172056890246201400) (lf 8389107757) (lf 8389107757)) (lf 9298226494919463764140) (lf 783715955024183312)) (node (node (lf 101716705222821) (lf 918834385984782390) (lf 101716705222821) (lf 101716705222821)) (lf 126457193447558) (lf 2023669) (lf 918833285130903604))) (node (node (node (lf 9740205138888510980100) (lf 9371729694952907980816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106114751783085) (lf 9076861008551869251592) (lf 106114751783085) (lf 106114751783085)) (lf 102762974726246480931749908) (lf 3195173)) (node (node (lf 5435957257) (lf 112161461108812) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 8707691955289546227748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16443547813) (lf 3391835)) (node (node (lf 1368227) (lf 864786792409727022) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 1153035866970128452) (lf 4228309039) (lf 4228309039)) (lf 139654017630382) (lf 79171280199696)) (node (node (lf 3154468875) (lf 9298077853035035983936) (lf 3154468875) (lf 3154468875)) (lf 5167996939) (lf 1024123) (lf 918839882200670272)))) (node (node (node (node (lf 1597579) (lf 112156629106755) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 1144026463994544204) (lf 130303739125901) (lf 130303739125901)) (lf 8707854109071898132676) (lf 1720444884832075838)) (node (node (lf 42332338626571) (lf 9298023783451228373008) (lf 42332338626571) (lf 42332338626571)) (node (lf 16308953267) (lf 8781587005880947834894) (lf 16308953267) (lf 16308953267)) (lf 6241820749) (lf 3391797)) (node (node (lf 1220629) (lf 810742496564248620) (lf 1220629) (lf 1220629)) (node (lf 1515701) (lf 1153051258119880742) (lf 1515701) (lf 1515701)) (lf 15503777959) (lf 3408241)) (node (node (lf 8412526040113556504708) (lf 819754094670823476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695665) (lf 9076861061328427384936) (lf 141300197695665) (lf 141300197695665)) (lf 16577880243) (lf 819749701120606252))) (node (node (node (lf 13221568645) (lf 139646433230915) (lf 13221568645) (lf 13221568645)) (node (lf 34637770711055) (lf 936826796073680910) (lf 34637770711055) (lf 34637770711055)) (lf 6510223433) (lf 3293443)) (node (node (lf 13758734477) (lf 1143993478645727248) (lf 13758734477) (lf 13758734477)) (node (lf 134702322573477) (lf 8707754996888236507156) (lf 134702322573477) (lf 134702322573477)) (lf 1876131) (lf 3522881)) (node (node (lf 12282159239) (lf 1135001672419442732) (lf 12282159239) (lf 12282159239)) (node (lf 2056381) (lf 1153035865627951152) (lf 2056381) (lf 2056381)) (lf 68726792233005) (lf 3506557)) (node (node (lf 8486285992611741450374) (lf 1144013269855109172) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55531042086981) (lf 65427854778423) (lf 810743601377476654))) (node (node (node (lf 4765048839) (lf 774698307187736592) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622125) (lf 7231952413996934955016) (lf 35737416622125) (lf 35737416622125)) (lf 1712272) (lf 3391763)) (node (node (lf 95667176464518) (lf 100066833006646) (lf 95667176464518) (lf 95667176464518)) (node (lf 65424633159703) (lf 8707800033984021921814) (lf 65424633159703) (lf 65424633159703)) (lf 7315693637) (lf 3408207)) (node (node (lf 14765490316) (lf 7527082325669036064814) (lf 14765490316) (lf 14765490316)) (node (lf 16980123837) (lf 8560181064089500958776) (lf 16980123837) (lf 16980123837)) (lf 909419) (lf 819744752043212816)) (node (node (lf 128104447385737) (lf 1135007169977679926) (lf 128104447385737) (lf 128104447385737)) (lf 57729259987013) (lf 2023657) (lf 107214464090164))) (node (node (node (lf 1188989885118226436) (lf 810727103401459728) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 106114751783057) (lf 8707800028486463782924) (lf 106114751783057) (lf 106114751783057)) (lf 1540295949585891398) (lf 3162407)) (node (node (lf 114908697059469) (lf 138549740404832) (lf 114908697059469) (lf 114908697059469)) (node (lf 171527639580724) (lf 1153030367264423972) (lf 171527639580724) (lf 171527639580724)) (lf 7986815079) (lf 3539291)) (node (node (lf 29140078338053) (lf 95663149350958) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341871) (lf 9076897070334237114436) (lf 8523341871) (lf 8523341871)) (lf 7449944145) (lf 1143993478645309456)) (node (node (lf 11745452171) (lf 1135012667535818816) (lf 11745452171) (lf 11745452171)) (lf 1679437) (lf 2056435) (lf 105558888177728))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135012670153392192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 9372081002112122585152) (lf 26941055082509) (lf 26941055082509)) (lf 100344237589254090412032012) (lf 14020088513050675216444)) (node (node (lf 11342585993) (lf 819734301850910736) (lf 11342585993) (lf 11342585993)) (node (lf 864788446912544936) (lf 6493992582353198022670) (lf 864788446912544936) (lf 864788446912544936)) (lf 1558312547454173258) (lf 3375405)) (node (node (lf 114908697043081) (lf 7084333445201925619756) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639157) (lf 9076734923155465437220) (lf 12416639157) (lf 12416639157)) (lf 7986798631) (lf 3490145)) (node (node (lf 99517413531813) (lf 918829987267182638) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 1153049061244076102) (lf 12819292335) (lf 12819292335)) (lf 7315529777) (lf 98967322124340))) (node (node (node (lf 1409359877) (lf 5772050499) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 1144026463994642508) (lf 130303739076749) (lf 130303739076749)) (lf 5436399631) (lf 9445881521099197104318)) (node (node (lf 9731940491) (lf 1143993478645612560) (lf 9731940491) (lf 9731940491)) (node (lf 64325255864371) (lf 9076861011850404134926) (lf 64325255864371) (lf 64325255864371)) (lf 2072797) (lf 3178809)) (node (node (lf 1220755) (lf 819749696624312364) (lf 1220755) (lf 1220755)) (node (lf 516157) (lf 7305793455477668479024) (lf 516157) (lf 516157)) (lf 128108541542568) (lf 3211639)) (node (node (lf 100617059377319) (lf 9298023803242437673012) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231119024) (lf 1153056760375722092) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 13724904574675183108148) (lf 878307491996762156))) (node (node (node (lf 13221666949) (lf 92368640999440) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221931) (lf 1071953476592713776) (lf 131403519221931) (lf 131403519221931)) (lf 53331750395977) (lf 3482023)) (node (node (lf 139279) (lf 94569274867756) (lf 139279) (lf 139279)) (node (lf 134702322458773) (lf 1153055654958497812) (lf 134702322458773) (lf 134702322458773)) (lf 1990891) (lf 3342661)) (node (node (lf 1237129) (lf 9371864818334892130348) (lf 1237129) (lf 1237129)) (node (lf 1126004373065187498) (lf 9076861030542101807152) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 139104127590573) (lf 3441023)) (node (node (lf 92919941079177) (lf 864791190456238134) (lf 92919941079177) (lf 92919941079177)) (lf 112163408068740) (lf 16577880247) (lf 95663954444323))) (node (node (node (lf 10134610055) (lf 7084333429808762830864) (lf 10134610055) (lf 10134610055)) (node (lf 3288719377) (lf 1153029265873731592) (lf 3288719377) (lf 3288719377)) (lf 46734814781461) (lf 3359007)) (node (node (lf 1140973577) (lf 105564391243840) (lf 1140973577) (lf 1140973577)) (node (lf 135802505339063) (lf 7674593222366639472676) (lf 135802505339063) (lf 135802505339063)) (lf 15906709733) (lf 3424597)) (node (node (lf 794641) (lf 819750794525327406) (lf 794641) (lf 794641)) (node (lf 16980091053) (lf 1153051259327840312) (lf 16980091053) (lf 16980091053)) (lf 8523735087) (lf 107212047974416)) (node (node (lf 8560081976655523119240) (lf 105558754000960) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 57729796874309) (lf 2007273) (lf 100062001127478)))) (node (node (node (node (lf 1597573) (lf 1144019866924638272) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 6443139144) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 100344827939109294114897932) (lf 9445872513900345131196)) (node (node (lf 9597722763) (lf 819734303461523472) (lf 9597722763) (lf 9597722763)) (node (lf 864788446778294416) (lf 6789194530728616263694) (lf 864788446778294416) (lf 864788446778294416)) (lf 1827027) (lf 3506477)) (node (node (lf 936828446616682632) (lf 783720898934194220) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416639145) (lf 6789194543922755797030) (lf 12416639145) (lf 12416639145)) (lf 15638257863) (lf 3178857)) (node (node (lf 125905424130181) (lf 95663954755630) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575929) (lf 8707908152260916215888) (lf 4362575929) (lf 4362575929)) (lf 1657385143260282928) (lf 11275075619))) (node (node (node (lf 4630618117) (lf 6443155523) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 1144052852273938516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1504262754050588742) (lf 17249067201)) (node (node (lf 9731940485) (lf 9298077826646756917264) (lf 9731940485) (lf 9731940485)) (node (lf 64325255864341) (lf 7231916391796985692180) (lf 64325255864341) (lf 64325255864341)) (lf 942181) (lf 3359035)) (node (node (lf 12147925125) (lf 864785692227010604) (lf 12147925125) (lf 12147925125)) (node (lf 516139) (lf 8560181059691454447664) (lf 516139) (lf 516139)) (lf 16040943787) (lf 3187075)) (node (node (lf 127005875314855) (lf 918833285667848244) (lf 127005875314855) (lf 127005875314855)) (lf 614467) (lf 16980549813) (lf 918841537910636588))) (node (node (node (lf 1543577607) (lf 6420241635954756255760) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221903) (lf 1130538762238869612) (lf 131403519221903) (lf 131403519221903)) (lf 5436448785) (lf 3211529)) (node (node (lf 385039) (lf 810743601713020974) (lf 385039) (lf 385039)) (node (lf 9002839869819446395028) (lf 6789194535126662774806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1990819) (lf 3342663)) (node (node (lf 1515657) (lf 94564443144236) (lf 1515657) (lf 1515657)) (node (lf 8389140541) (lf 1153055656837546032) (lf 8389140541) (lf 8389140541)) (lf 1135037413930598572) (lf 92369916657680)) (node (node (lf 128104984289447) (lf 1144014369366540342) (lf 128104984289447) (lf 128104984289447)) (lf 98531217821732469624815622) (lf 1144050111280365750) (lf 1144009973803499566))) (node (node (node (lf 13355901063) (lf 783705505771405328) (lf 13355901063) (lf 13355901063)) (node (lf 4362477585) (lf 8707800026287440527368) (lf 4362477585) (lf 4362477585)) (lf 12544308438262509879364) (lf 3522847)) (node (node (lf 3288473613) (lf 11274993736) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 8560081973902582349860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906676933) (lf 3424599)) (node (node (lf 303139) (lf 7527136368864564609070) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 1153030369411907652) (lf 4362592303) (lf 4362592303)) (lf 1144045712696983726) (lf 79170609111056)) (node (node (lf 1400875) (lf 918839882737614912) (lf 1400875) (lf 1400875)) (lf 1663051) (lf 2105529) (lf 1144014371850010678)))) (node (node (node (node (lf 1597575) (lf 112155823800387) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 1144052852273938504) (lf 97318390292645) (lf 97318390292645)) (lf 114912724033677) (lf 2089087)) (node (node (lf 909820592747806859) (lf 864770298930003984) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12148170899) (lf 7674737325460087685134) (lf 12148170899) (lf 12148170899)) (lf 6510321749) (lf 3506479)) (node (node (lf 10109185075051545919507) (lf 7084360466799689891884) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 12953526453) (lf 8707800042780114944038) (lf 12953526453) (lf 12953526453)) (lf 16040911015) (lf 3342697)) (node (node (lf 8412526040113757855906) (lf 1144009971320225838) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744817) (lf 1153051260938453072) (lf 141300197744817) (lf 141300197744817)) (lf 7986896947) (lf 139649252352126))) (node (node (node (lf 9463472261) (lf 138546787385411) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 1144052852273938528) (lf 26941189316623) (lf 26941189316623)) (lf 6510223437) (lf 3195139)) (node (node (lf 112711552868493) (lf 1143993478645710864) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337364) (lf 8560117993903508357140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1925349) (lf 3350935)) (node (node (lf 5838921751) (lf 918828887084433452) (lf 5838921751) (lf 5838921751)) (node (lf 1564861) (lf 8560226095687728234544) (lf 1564861) (lf 1564861)) (lf 8389501005) (lf 3416479)) (node (node (lf 127005875298439) (lf 9371864822732938641460) (lf 127005875298439) (lf 127005875298439)) (lf 1663171) (lf 69826975260759) (lf 1135001675037114412))) (node (node (node (lf 4764852231) (lf 7527046280379342618640) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 1153011673687425032) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1712332) (lf 3195149)) (node (node (lf 79174434898054) (lf 864790095776448564) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339772698647) (lf 1153022669743390742) (lf 31339772698647) (lf 31339772698647)) (lf 7852597349) (lf 3457357)) (node (node (lf 12617678988) (lf 9372080991117006307372) (lf 12617678988) (lf 12617678988)) (node (lf 12953559221) (lf 8707746009480191049784) (lf 12953559221) (lf 12953559221)) (lf 1135037413527748780) (lf 878297594512916496)) (node (node (lf 97318121808009) (lf 9298077847537477845046) (lf 97318121808009) (lf 97318121808009)) (lf 126457193447558) (lf 17249001705) (lf 98961684193332))) (node (node (node (lf 9740205138888510980100) (lf 7084360451406527102992) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318524526737) (lf 1153051256106614792) (lf 97318524526737) (lf 97318524526737)) (lf 65426781003847) (lf 3260709)) (node (node (lf 82209907429028706310520840) (lf 1144026466813460556) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1515577) (lf 7674728330355460833316) (lf 1515577) (lf 1515577)) (lf 15369543845) (lf 3440987)) (node (node (lf 1400995) (lf 9298023799943902789678) (lf 1400995) (lf 1400995)) (node (lf 516151) (lf 1153049061109858372) (lf 516151) (lf 516151)) (lf 7449976937) (lf 107212048171024)) (node (node (lf 11745468587) (lf 9371864829330008408128) (lf 11745468587) (lf 11745468587)) (lf 614411) (lf 1040507) (lf 918841539252813888)))) (node (node (node (node (lf 1597587) (lf 112163273048140) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 112156629188684) (lf 103915728511141) (lf 103915728511141)) (lf 8707854109071898132620) (lf 14093884496544902529086)) (node (node (lf 42334217707533) (lf 9371810759746200797200) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308920467) (lf 9002947934765865107470) (lf 16308920467) (lf 16308920467)) (lf 8389369941) (lf 3424565)) (node (node (lf 46732801122323) (lf 810742497369554988) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526441) (lf 1153052357631524902) (lf 12953526441) (lf 12953526441)) (lf 1908841) (lf 3457393)) (node (node (lf 1368103) (lf 864790089333997620) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 9076870070726705397868) (lf 869299194305118384) (lf 869299194305118384)) (lf 9224480056519836713138) (lf 819749694678155308))) (node (node (node (lf 10000375941) (lf 139651063988320) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 1071934784895041550) (lf 61026049777679) (lf 61026049777679)) (lf 663625) (lf 3318163)) (node (node (lf 7527046280383705464964) (lf 1134986279256850448) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322573461) (lf 8707908119275567382548) (lf 134702322573461) (lf 134702322573461)) (lf 1925351) (lf 3547567)) (node (node (lf 100065692762246) (lf 1144008871808401452) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564851) (lf 8707908134668730171440) (lf 1564851) (lf 1564851)) (lf 139104127639757) (lf 3539325)) (node (node (lf 8486322021408760414342) (lf 9372080995515052818484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 46734412128261) (lf 13798732086116386390102) (lf 819750800632234030))) (node (node (node (lf 9597689991) (lf 9297933711458680799248) (lf 9597689991) (lf 9597689991)) (node (lf 26941189365777) (lf 7305739390291907379208) (lf 26941189365777) (lf 26941189365777)) (lf 14027423888) (lf 3195157)) (node (node (lf 95667109314694) (lf 918834390816620598) (lf 95667109314694) (lf 95667109314694)) (node (lf 93694038668630720082395158) (lf 1153035863883120662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7315693605) (lf 3457359)) (node (node (lf 120958896734348) (lf 810743596881182766) (lf 120958896734348) (lf 120958896734348)) (node (lf 12685058221) (lf 1153030368606601272) (lf 12685058221) (lf 12685058221)) (lf 8523735143) (lf 819734301515366416)) (node (node (lf 101716705222793) (lf 1135007169977778230) (lf 101716705222793) (lf 101716705222793)) (lf 40136939708425) (lf 2023609) (lf 1135006073083625524))) (node (node (node (lf 9731907719) (lf 810727103535677456) (lf 9731907719) (lf 9731907719)) (node (lf 106114751766697) (lf 9076861010750892507148) (lf 106114751766697) (lf 106114751766697)) (lf 1540278906820018198) (lf 3211559)) (node (node (lf 97316511015049) (lf 139649252048992) (lf 97316511015049) (lf 97316511015049)) (node (lf 171528109367350) (lf 8560226089090658467876) (lf 171528109367350) (lf 171528109367350)) (lf 7047274567) (lf 3318163)) (node (node (lf 55528894341157) (lf 95663954657326) (lf 55528894341157) (lf 55528894341157)) (node (lf 1040447) (lf 1153055658179723332) (lf 1040447) (lf 1040447)) (lf 7449944113) (lf 1144003925214478352)) (node (node (lf 15772016811) (lf 105559559422016) (lf 15772016811) (lf 15772016811)) (lf 59928551710789) (lf 2056427) (lf 107215269314624))))) (node (node (node (node (node (lf 1106053) (lf 1135012667535679552) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 112156629106760) (lf 59926672416805) (lf 59926672416805)) (lf 100344827885064449117683724) (lf 14020088513050138345532)) (node (node (lf 756683911430455428) (lf 7527091316375616405520) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 797232803100295312) (lf 7674584203072756809742) (lf 797232803100295312) (lf 797232803100295312)) (lf 1827037) (lf 3391789)) (node (node (lf 114910844559501) (lf 783720897994670124) (lf 114910844559501) (lf 114910844559501)) (node (lf 106115288719529) (lf 1153035864822644772) (lf 106115288719529) (lf 106115288719529)) (lf 6912794663) (lf 3514795)) (node (node (lf 95119098552453) (lf 918829987938271278) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 9076861042636729712710) (lf 17114325175) (lf 17114325175)) (lf 7047094321) (lf 100066833752118))) (node (node (node (lf 2483101701) (lf 6443139139) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 9372081008709192351820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 7449698375) (lf 9408965512754617893054)) (node (node (lf 95117487743115) (lf 918813494458548240) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987412517) (lf 1153051256509267982) (lf 64324987412517) (lf 64324987412517)) (lf 2080991) (lf 3211577)) (node (node (lf 12147925139) (lf 864785691287486508) (lf 12147925139) (lf 12147925139)) (node (lf 499763) (lf 8560172052492199690288) (lf 499763) (lf 499763)) (lf 16040960235) (lf 3252619)) (node (node (lf 96218610196615) (lf 918833285130944564) (lf 96218610196615) (lf 96218610196615)) (lf 1153027620096901296) (lf 16980549875) (lf 107213927022636))) (node (node (node (lf 13221798021) (lf 92368641114128) (lf 13221798021) (lf 13221798021)) (node (lf 97318524477583) (lf 891820486613844036) (lf 97318524477583) (lf 97318524477583)) (lf 5436448841) (lf 3547567)) (node (node (lf 3154255887) (lf 918828893258481708) (lf 3154255887) (lf 3154255887)) (node (lf 6936804533563976614036) (lf 7674584207470803320854) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1925315) (lf 3162439)) (node (node (lf 1515671) (lf 94564443127852) (lf 1515671) (lf 1515671)) (node (lf 1548349) (lf 1153051258790969392) (lf 1548349) (lf 1548349)) (lf 130307497500845) (lf 3473791)) (node (node (lf 128104447402149) (lf 9298023804341949300790) (lf 128104447402149) (lf 128104447402149)) (lf 1026932878448541828) (lf 17114783975) (lf 95668451147822))) (node (node (node (lf 11208351879) (lf 783705504831881232) (lf 11208351879) (lf 11208351879)) (node (lf 35737416605713) (lf 7674737322161552801800) (lf 35737416605713) (lf 35737416605713)) (lf 64327135158293) (lf 3408159)) (node (node (lf 26939175854089) (lf 105564391342144) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107859607) (lf 7231916400593078714404) (lf 101717107859607) (lf 101717107859607)) (lf 15638241477) (lf 3473749)) (node (node (lf 794689) (lf 7527091332868290822190) (lf 794689) (lf 794689)) (node (lf 2072765) (lf 1153052358839484472) (lf 2072765) (lf 2072765)) (lf 140203773485231) (lf 918823943845543952)) (node (node (lf 8560118005452542083208) (lf 105558888218688) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 44535120437257) (lf 2007225) (lf 107214598307894)))) (node (node (node (node (lf 1138823) (lf 112163272884296) (lf 1138823) (lf 1138823)) (node (lf 90673421184014633310388236) (lf 139646433132616) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 130305886871693) (lf 9445872513900345000124)) (node (node (lf 11476770955) (lf 9371765723749927010320) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 8781442890692871716878) (lf 1466419) (lf 1466419)) (lf 1827019) (lf 3359023)) (node (node (lf 936845489248256136) (lf 783720899605282860) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12416639145) (lf 8707655927592038826022) (lf 12416639145) (lf 12416639145)) (lf 15638257831) (lf 3211625)) (node (node (lf 99517413499013) (lf 95663954772014) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362543153) (lf 8781695128555888640080) (lf 4362543153) (lf 4362543153)) (lf 1657384043480219696) (lf 11275624544))) (node (node (node (lf 2483200005) (lf 13087014998) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 138546787385430) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1504246260973486094) (lf 17249050817)) (node (node (lf 95117487743109) (lf 9371864802941729341456) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987297813) (lf 1153018271562596372) (lf 64324987297813) (lf 64324987297813)) (lf 843843) (lf 3391803)) (node (node (lf 1237015) (lf 864785692898099244) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 8707755012281399296048) (lf 417835) (lf 417835)) (lf 9224444023324234301610) (lf 3219847)) (node (node (lf 127004935774343) (lf 918833285802065972) (lf 127004935774343) (lf 127004935774343)) (lf 680003) (lf 16443547829) (lf 94568939520044))) (node (node (node (lf 2617319431) (lf 6641602564839673528336) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 1153003977105915912) (lf 131403384938639) (lf 131403384938639)) (lf 6510223433) (lf 3260681)) (node (node (lf 96216999387275) (lf 95668786495534) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424645268) (lf 8707655918795945803798) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8929278100447367282850) (lf 3375437)) (node (node (lf 101165137297544) (lf 1135001672419557420) (lf 101165137297544) (lf 101165137297544)) (node (lf 4094074925) (lf 1153056756349190192) (lf 4094074925) (lf 4094074925)) (lf 1067481769849749676) (lf 774708755769425936)) (node (node (lf 128105521160359) (lf 918834385179476022) (lf 128105521160359) (lf 128105521160359)) (lf 15436669122) (lf 17249001717) (lf 864790088998453300))) (node (node (node (lf 13356032135) (lf 783705506442493968) (lf 13356032135) (lf 13356032135)) (node (lf 11215908654132681342992) (lf 1153035862943596552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12544200348022960848916) (lf 3293473)) (node (node (lf 5435957261) (lf 11275075656) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 1153018272636338212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906676901) (lf 3490135)) (node (node (lf 319523) (lf 864786791604420654) (lf 319523) (lf 319523)) (node (lf 532543) (lf 8560226106682844512324) (lf 532543) (lf 532543)) (lf 131407344877742) (lf 107212048089104)) (node (node (lf 3154485291) (lf 918839882871832640) (lf 3154485291) (lf 3154485291)) (lf 630859) (lf 1908921) (lf 107215269199936)))) (node (node (node (node (lf 1204363) (lf 112155958018115) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 112156629172300) (lf 95119232770189) (lf 95119232770189)) (lf 130306155323533) (lf 1720444884832141422)) (node (node (lf 1155085) (lf 864770299064221712) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 1153030365788028942) (lf 16308936883) (lf 16308936883)) (lf 6510321741) (lf 3522863)) (node (node (lf 10134659219) (lf 810742495758942252) (lf 10134659219) (lf 10134659219)) (node (lf 12416622761) (lf 1153035864956862502) (lf 12416622761) (lf 12416622761)) (lf 16577781959) (lf 3285391)) (node (node (lf 8412490009117514285188) (lf 9372080992216517935150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171377) (lf 1153056758496673872) (lf 106115557171377) (lf 106115557171377)) (lf 16443662547) (lf 783720904101576748))) (node (node (node (lf 10000343173) (lf 138551552344160) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060967) (lf 792711607997562894) (lf 61026184060967) (lf 61026184060967)) (lf 663629) (lf 3219847)) (node (node (lf 11610988677) (lf 79171280355344) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025196665124454420) (lf 1153022669609173012) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1990885) (lf 3375425)) (node (node (lf 10256777044238822162438) (lf 94563637723180) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548467) (lf 8707800048277673082928) (lf 1548467) (lf 1548467)) (lf 8389500973) (lf 3441021)) (node (node (lf 6715398561535624495238) (lf 98962489638964) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1728707) (lf 69826975162455) (lf 1135014320024813612))) (node (node (node (lf 2617434119) (lf 774698306382430224) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 8707655911099364409352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14027423888) (lf 3457297)) (node (node (lf 783705509597364358) (lf 98967321378868) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424767508519) (lf 9002893895968383074326) (lf 65424767508519) (lf 65424767508519)) (lf 7047258181) (lf 3490125)) (node (node (lf 14765162636) (lf 7084360467899201519662) (lf 14765162636) (lf 14765162636)) (node (lf 12953559213) (lf 9002893914660080746552) (lf 12953559213) (lf 12953559213)) (lf 1957999) (lf 810737552788455440)) (node (node (lf 128104984289445) (lf 9371864823832450269238) (lf 128104984289445) (lf 128104984289445)) (lf 126457193447558) (lf 2105591) (lf 98966986031156))) (node (node (node (lf 1188989884648439812) (lf 810727102596153360) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 106114751783081) (lf 1153055654153191432) (lf 106114751783081) (lf 106114751783081)) (lf 65426781003799) (lf 3309861)) (node (node (lf 79724190736521) (lf 11275075668) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558581) (lf 1153029267752779812) (lf 35737953558581) (lf 35737953558581)) (lf 1892455) (lf 3473755)) (node (node (lf 1466531) (lf 9371810776238875213870) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 9076861041537218084932) (lf 8523341879) (lf 8523341879)) (lf 7449976913) (lf 1134996725959720976)) (node (node (lf 11611234443) (lf 105558888316992) (lf 11611234443) (lf 11611234443)) (lf 13758980235) (lf 2072827) (lf 105558753960000)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135019267223158860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 1135019264605601868) (lf 97318390243469) (lf 97318390243469)) (lf 8707854107422429315212) (lf 141304358887615)) (node (node (lf 42334217674757) (lf 918813493921644560) (lf 42334217674757) (lf 42334217674757)) (node (lf 8929043885775664726162) (lf 9076734911060837531662) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8389369933) (lf 3506485)) (node (node (lf 1243022085866012676) (lf 9371756731943835041836) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12953526441) (lf 8707691961886615994416) (lf 12953526441) (lf 12953526441)) (lf 1621353597059760200) (lf 3482023)) (node (node (lf 10846928735012479320070) (lf 7527136372163099492404) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9445602264933595545776) (lf 1153052362329145452) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2007157) (lf 864785690750451747))) (node (node (node (lf 11074117765) (lf 1144052854756982908) (lf 11074117765) (lf 11074117765)) (node (lf 91276186993368266130636814) (lf 1130534357884059662) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 794705) (lf 3350935)) (node (node (lf 1171471) (lf 1143993478645809168) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 9003074038853966594068) (lf 101716973625493) (lf 101716973625493)) (lf 1990887) (lf 3178821)) (node (node (lf 10134659209) (lf 918828887621337132) (lf 10134659209) (lf 10134659209)) (node (lf 1564843) (lf 8781695110963702595632) (lf 1564843) (lf 1564843)) (lf 139104127639725) (lf 3359103)) (node (node (lf 8486322024707295297670) (lf 864791188845625398) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97926681079912863791333380) (lf 13798732086116386390070) (lf 864786796906020910))) (node (node (node (lf 10134560903) (lf 9371720687753653223440) (lf 10134560903) (lf 10134560903)) (node (lf 3288719405) (lf 8560117987306438590472) (lf 3288719405) (lf 3288719405)) (lf 5839167571) (lf 3293461)) (node (node (lf 1187857) (lf 100066833203254) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 9076861016248450646038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852564549) (lf 3539279)) (node (node (lf 188431) (lf 9297969756748374245422) (lf 188431) (lf 188431)) (node (lf 1548469) (lf 8707800052675719594040) (lf 1548469) (lf 1548469)) (lf 1040495) (lf 864780748316999696)) (node (node (lf 128104984289417) (lf 1144014369366736950) (lf 128104984289417) (lf 128104984289417)) (lf 57729796874311) (lf 17248985321) (lf 1144013272338382900))) (node (node (node (lf 11342520455) (lf 810727104206766096) (lf 11342520455) (lf 11342520455)) (node (lf 97318390276241) (lf 1153051256375050252) (lf 97318390276241) (lf 97318390276241)) (lf 1540295949585891350) (lf 3227943)) (node (node (lf 114908697059465) (lf 1144052855092527228) (lf 114908697059465) (lf 114908697059465)) (node (lf 171528109367348) (lf 8707800041680603316260) (lf 171528109367348) (lf 171528109367348)) (lf 7047274535) (lf 3375457)) (node (node (lf 10773132750418740527108) (lf 1135002771931070510) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575607) (lf 8560226107782356140102) (lf 12953575607) (lf 12953575607)) (lf 7449747505) (lf 1143993478645571600)) (node (node (lf 8633859947400709554314) (lf 1135012667535835200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 42336231399437) (lf 2072701) (lf 105564055797824))))))
set_option maxRecDepth 524288 in
private def p20783 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c1a65ac7010951329e57e8a5315f20f8c27e8cb504b232dc0a1865315561ad401280f10e2a31bc4228a4109a2135c0888aff18f62bd2363c05115fa0f8c1d586c70a062c142e98b0309aa31a438986fd0ca2329a65cc4d518d132de57e83e3194d32d657e82590a3a092c0f546c795fa0f8c363872d0c96329a659c72700e132c60368678995f01a46254cad87662f0a1e9c3b300de0f4a2d2c4df08d61692655c2d7184201e2654c01701b91ab63a086ad066518e60b78638994f03c4000466188f20b643304ca580ee1c9c651c2d5190d32860b98708993f0d5c1134c9d87620f2264dc4b50add32664488c9786b2055264ac3590739324e16a81a298f70ec40208c4880f305bc03c46cb87560b6c2818c8718f61b2a624c419078d1c8e2e184ce8e431ad439441bd82e606f2361c7210d851416396872280f7023407c80d680f31414624400180f2000403d4c918a4e15ba647c097022132361c782fc99130ec46444c8583fa0d1257ecc8515f9322e580842b150d322602283c8990f05bc28381a2990b17a45834c3f82de0b5461f80788c7308d40d04575849218e202fc57514a6017c02e8c83958e32060af8a868aeb2bfc06f80e501e22a1c5758575160231fe12680d898af05bc62b4c7d8e26147a392c2d5055a30843924573800e00542b94c7b8dfa1a021dfc221017a0fec20c8af500520efa269c007001e134c57f84d704422bd420c80bc9483134c28f470d98521c32125c5ed160d054606f80251556045c0148af507621b240108a4101e203945758a87011a007c0bb817502a20d141258c5c98f308dc0d04c7798962a1a61bc3b3186d31d60378bf88cc3140c330813698e713c461c4c7185b61c92364c027004629e2330c6610d91140e2818479079931be63480510e2631b603b82f38dfa1942178c2f1067a0bca07bc03501ee316a611c16d18451c960b7872497d705bc0d0872700ed1c9627f805703451c5e1d983ce8cc31c5c33042cf80d20f4a166c2cf066e0b32384c06f17d516f625885bd0e121cbc392463d8916121c1c386228aab172431e45518aaa12d42a84c6b8e721a2e38f868a98d313f428f4c6783de090a632c4f50335318e221826b0c811cce0f7856104860b9639987350d210b8e17282e30689318604e8a7a98bf0e141754c578cf6031c0d04bb9848617d45dc468798ae1a1a62ec08d01a5316e04680bc9673157c5a54b35966e2ce42ba8b3498b30a44619c33318661cc262bc7350e8531560b98c538a3206fa206c381081931463a586b386661af435946a38e8a1cac3514c4f8c3e31361c0856c9897023406a41f782ea07dc00f4c4985ae068a623c3810739311600984ce98870a4c1a24c4182de0b6c0388c3f83461c9e2b8864a8ce719cc397864c8d331c9c34c4c3d8ae21c3261dc6c70e5a192a372c72b0dc92ed62f98bb498730ec461bc03b079130d619986b718671d043564c3186da0e42617c34d0c0530b624c860098570ea41df4c298e5a1b1a0c0c16d0301180e2f986028c0317cc3004c258bf63092613c3a909ae0f941df4c258b2e1242611c2a909b200bc0c14c2185f619ec39686a4983f0fbc24b840489030d4c29d8606881b07d41398254880f101c240840c983b12542544611893e14d45da43a7894218421d2c3a7066a0e9260dc0450789306600b801101a918de00286370c690f5e03683d6982f2ebc37f4bd784e62f5a1ebc3b30a2e0f5a354c3890c4d197e26c81808c7b0e1c310411f8cee047c31e865e8c7305cc28781cd037518ce35286a90c6618e439187110b8212b428f42c389e2011c10e82c30335305660486a69827080414446278bf2189a608c7170d51303e1d88171008e007a32ec72f0cb91c8631e8720981b13d402383c698171bf43614c098e5e19ca33cc50d17f518fe31f8678980f0ecc1e84c05830e007a601c01702792eee32286688dbb2eec36e4c0182e606fa5ffc1f504e2095236cc6d90e821bfa5fec1f504a92fee1d983d697f30ecc5fbc51b07ad2fd60b9851b037d2fce31686291401136e26b84db0b1d2fc63a086d88d571aac17f4bef8bee18425f6c72f0d812fae28d81bc8dd31d0437446458c8a1b72377c7350d0d1bb638386ee8c87190c3764be989462f9e1ac815a974f128c5d34be5894a2f92310c5f90c412f961b3815a97c7149c2a64bd584ee2f5239fc73f0b192f8634e872b0e6d2f7e0fa8252897f12fc262856a97bb12cc25a856a8e7f1cfc3a0871897b7163438ec6450e392f665d787308c2f17d42af861697af0d5c1ce4bd5863a0e725d4c31317512f4e0ba817706892f460fa822c979f17dc1b285490c252f363248390979706141ae822697931ae434dc7350d352f1e1da83b709212f1622f847e97672ecc2c74bc380da0f4a5e0c53704212efe1498bab83ea0d741a2464997621ae2320c5f306a614dc2c687190e36192432086d90e662eaa5dec35f025605622b9c4f1079115c6396867a81b715c425e857281b3036400780da8d771d2c1c886478c8e1aea34bc6470d2d186e2fa861a97732ee430d4bbb8e3e1d1a5dcc7470d271c7c3494bb784861c64347c7410d1d2ed62c6860717671c6c5d8c7350e6519963a086648cd71d24383866a975f1d0439f4bad8e7e1d1c32486450e621b745d5c607090210c25d4c35507392e9e05d836302b5) (ReplayFast.packedGroup 6 0x198637e866e8cb71c7c36a46578e3e195a32cc72b0d39184e39a86128c1f1cd4307460d8e6a183232ac7350da118963a08624822b1d0408a46518e821a8231dc72f0ca912c638584b0890b1bec24246358dea1212319c6f70909189637884848c471be424246138de61212199c6b10665183e3578332822b196408a460d8cb60452002c63b0009182e262854c8bcf016c64342cf87660b3a2e0c17118c90e9e2fb83a68b3b0ec460d459187022f5a161c171058501b60368c068a5f17ec2ce41ff82ea07fa28cc5f90c45145e2fc8624837705cc0dd41b982e606e21fcc3b507f1066e0b8819a833305c40cc419582e206520cbc171032d0f161d883c489f717f429744f78bee183a269c5f70c1911862fb860a853f05dc14f43b7876e11820c9c171032510762fb8612878f0ec41e343c387620f0a20cc06f17e90f5e1d88c0c849712845e74231882a0f1a0d1c341067e0bb202fc1a501b1016602f814500b105460e580fd010d03b627f816f02a2068a02cc05f0496018456380ed00b22fe457c40ed80be092c0308bf901d908ae11583390461092e1258ac715ca2bc457e805f02922aac3928cb687ab144c5fd43d189da31ea1e7c385177d04de10080a081db04dc07643c987ee107209bc14900bd03b61258af115562bf457c84fd00be03b41ed8af518e62c0c0a28ac70226320c2c882d908f204dc2e087210cc503b602f80ed028a2b1a03cc07902a330f428f40ed95e22aac57c805f02260f44582815115ca018407683c915f214641e743d1875619821e7c17319710f265788afd15d60e3c1e783c916090f3e27e82d908f218cc17e43c995e22bac1c788e10bae0e920a8cafd0d961c943638b0481db2aac0898af115fa2be41d5805f010a03b40e58ae502de06fc392867d1606057c3978c73150e18d457a8031000a022406a40ed80be02145788afd0a3a2bac0f1838f01da320402f808518ba093c580857d15f903b653c80ed1931017e5298afd02a20fa41f18af515f20ec46618a5315fa05441f48af507620f8c57c805f008a0f2425983ce80bf294c57e815107d22bd41f18af900be0ec4620405f94a62aac0128ac715fa294c0a883e315f20fa457a83d5160a0f44034806f150e2b9402f8c7087a32bf4529815107c62be41f48af507620f421eac3b10a2e0f3a02fc67b0e5a192c038805f01c213b463d8a7885d31cd437141b780da2fe20a8c15109ee2bac52982e9036e013c38481c915c906de0db8ac7028e0ba21e0c46b077f0ea41e041b785d22bf41eb8ae509fe0efc5828c710d061ad438a851f09aa06da1dfc3bf02a2145c1ea43d7877e054428d83d4877f0ba457e86510dfa1a041df8ae518e2177458243bf98ea0542174c1510766294c6618afd15e20ba458284fb02a20efc28d8ae500f21a0c58386b50e2a147c26a85e116050ba627b8aeb14a60f5c027804d00962b945638a87048e0ba21ebc1510a2e0efe1df83d582a20ecc5298afd000201dc01480250d922bd45558c1b07aa106402f43bf82a20ecc5298cc302a20ecc32886fd0d020efc03683d7160a01e466044ad82de068a1dfc6510dfa1a040a883b315fa2b1c0df8ae500de2fda0dfc16f09fe324a0a8caf9049605420dbc5e7160505460db8ae515e2294c02881510ca212b437e8b050d0201e20a8caf1036e2b940df8ac714a6014457e84fd02a200041df80650d7e2a1c3968c56877f294c02883ab02a2000403b8007077e1b22256c16f15fa13f432986510d6a1bf438a8681034208cc5208aff0ac62c042888c90837f294c0288afd09fa0eac6528c3f1946008436480df0cfa1cbc36083bf018a31da0dbc1bf14a613dc57588ed158e01ac6298b05191605cc57e84fd0e2a1ca42698c69037606dc256851505a21c342df48ed837e2f0c582847911d92f0e0b981bf14a601441d584f715d614645e186b50ca6000403b802100521b2457a8c490e1e1cbc36083bf1973134c0dd4bc38a3205cc57e84fd0e2a134c0dd8067150e10ac5808a4119222bfa0dfcafd0a3a079c52981bf00d62f0c645c6b50ca6054263cc0e100e90546028815098a7134c1744bc395fa1c5465c8cb68e1b157c58042e980d605cc1748c52837f2bf428e81e714a601441d58ac71786000403b802100521b2457a81bf160a140c3868c48837f05cc1d584f715d6146463c8c490e1e1cbc36083bf037e134e123824919150efe06f84f715d6294c57e800f09a60efc02f4c7981be069406280d9150d31261d88afd09fa31a452084d118922bfa5e1ca53158e2bf402883ab0ca61ad436687150a062c1463484d50d8f174c58142e782e60b9a0a8c00102a201da27bc24b09ed15ce0b78c7889ef1b1c52984f7155632ec1d98bc30ae532ee65d8afc8ae7009457883b315fa2b1c0268cbf07d22bd42b98cbc997f0ecc57e80770ca21bf4340857d197e2c0428983d4998701240278cc197ee2b92641cb050bae2c1a27bc6c70766294c0a18ac7009a13dc6418021005201a457a83d509660f22620c06d07a113de1d980f100e2194437e8681197e0f5427b85170a362c146208ae4997f2bf4037806915ca329c5434cbd87aa32ee289857d160115ce57e806f0ae62b943928b028e13013c384817315c91c26027804d15ca2b1c173c2e70e11329e27f86388d8f294c57c86c7194e2b1a65bcb030bc2)) (q (ReplayFast.packedGroup 6 0x1b12070c1d30582066203dc10917362e742be8b450c9615c40168a73009a00dc0248a7d173a03b4552842b01c22e1c58c807b17f103b6080845a806f03b401b8ade839313d40e2c047193903b60848b9b005a29cc1f181c4806f012453e802d14e6115c011804d00e200b4539810917360f8c5c3864b0ae200dc03dc10917362e74037806900f500de0168a7302122e6c1f1803680f72c640ea8aa4809304245cd802d14e601241f583e917262ddc0208415078901260848b9b173a1c3c0168a7301da012c552804f16320124123807a81db04245cd80ed161213640e48b9d09f200b4539807705e631f2079c0f3172503b65ce8109173608c455280ed01f61b12076c0ed170e08c46578aa484630e6c1188b4487372e740848714846300b4539804b039208c4146c0e500e908c60168a73009600fc0848b9b173a192c17985710e26146c58c81d5847a1afa0e4cb9d02122e6c0168a7300522ddc0138b0909ea08c436240ed973a03b42158423154a03ec5c940ed83aa0084020803f007a2ddc5848ac1005a29cc0288c6d02122e6c5ce8ba50afa2d1426b86810cee03b40b68b6304020e6c1468289039208cc35f8b1883ab2e7421381d48a372e740848b9b09f2087c0e0819709a2147a213c02d14e6146c5c9872d173a00b4539805102122e6c27c8653084e0f3428d8b93012e292c03b864d17da30243938b77082a316c100816d161213d41e3472789ae1c9a366c4f90a3d194e28d8b93005a29cc02886cd0ca601dc0168a730e5b009c0148b0916ee1cae27a82308e53139c118c04104611c9e1df8c2b0936117c2b9c4090cb618ca280c5010ae51c960ec84e9057e0662390c2ab0e4119fe016807114e5143628682ce81c3140401180e10cfd1c8627081828e3f0a4c1774711982a0bea385cc1302fd1bc60ce8b6315be0bc416a88da8d33139c5bb467f847a01d439381a08a37108c5ce4457805a03ac53943c199622b7a137c3c1174108165b181dd8bd62e920eac42b154901ce61d8072805b00b422b40a1811602820e2c06d170d00ae0158205030100b6016811e82a317945d040ed80620aa40c1403380ae0b54256402d805a2d140198b8700c60542019c033163207145bb80ed07be2e4c22d805b09fe00b45a280df01fe04145528a7d046a18e41c7867f0d3209bc10281dc81db07145bb8c73174213540198b1900b603b20e2c0331632016c26b83db01db03b416a814515bd00ce01981c516120754154851a8ceb1b9431a41d583aa146e0a48ac083ab00cc0e28b0902122e6c61186f10ce900ce0848b9b00660524560870b11ae0754259851b18722e1c1ed8b768e170ab41548ba1161200e4279819883ab01840de81bb070a00b45a2803305ea05141778337071e0e7446a403383aa00cc2f28b9a806707546398b7705420bd426b803316121c7c5c383db18d21c44378cc11005a2d141c782fe8067135c03080330de1075617a81d502920b32378cbf9170d00ce01983db0de2060a0eacba105420bd40168b45149a1c2c5cd84d50e3e2e1c27e838f05fe3044388851f07b607545bb471f838a018428d8ca1028a06ec149838505dd1c2e0ed803900c21c2a378cc090de117362e68ade8e2b15f45cd470f8afa2d120a8c57d02a11c362c38b928e17143c27481bd037606641e781968e130d5c1ce833f04591b26628861c8d8b15ec5c945cd82be2a9222bc14d16c500b60168aa5028a1c120eecb0903ab13d461c415187aa2e7208fcb9b021317a45d2409b884a2e4a016c05d0136077c5cd811f16ee00b41ed8037980e2e1a016c11f16ee026c0ea8b0903be2e6c0848a7d005613640ee8b6301fa00b42e6803717262b046118677181630ac1fd8456823f026c0ee8b6303be2e6c0e58b1918e605240a28708813703f402e809b16ee00ec043409b8136008401c803716122b04271814d028a2d8c56f82a90226047c0c1409b81fa0174043402d81fa01740168b9b03be021a016c3a90212135c53e802d029205340a28ac116c62b7c089815116320bc40b78057037e19f45f686371856026c364410982121b145c9470995be2b043928ba08e0f04ac1af84a302b10426084805d18951b1602e8587168a15ec5ce863f849a01ea2e6c039006e00d45848ac114fa1004362857b0b0e18fc5ce8ba5168a308c12680fd16c607742e6470582be2b7a37ec24f0a2a300235ac24f0d691bee2d384ce84370c241ce41ff843614ac0ff46f985260b1a0fec1fd099d1bde29681ff811e07fa37ac4a30da11bce1c383448de31c3c63445cd87360a2a25fc4bf0b991b8e26b851e8daf135428f4401805a100226fc4df077d1b560b388910da30d640ac46cb8bd20e92364c2d511b6021444246c780c6301a1fbc3f701291b06477844911d5014e0298ca68d7f13fc0d044018802309a35ec0a5003d1ad628a81ba8d6317a457740c9819218da357c5f317591a860278bea8d3b0f8c63746118be6184203cc4ff00f11a0e1a98bc084630ec4118415180ce0542281c3ab0a05197e02d8ca282db05b432f44818be6120233dc435183d18262f9860882ff05b40bf418382da060a0cfc16f033d0f361d583cc834305bc0d0461d8bea187230cc5f50c3118162f986048c0f17cc303466d8d7a19b2311c7070c4519be38387048cc71c1c36b46538d6a194a002c6fd0009) (q (ReplayFast.packedGroup 6 0x23460740a1806601940348b87005a29cc0508b9b07c6028c01b808b1632141c56f804f01c22e4c0df82bf1582009403b864b0ae2068408985e706e600b453983e3009e0afc560802500ee193432e82c117420a840908467024506fe0168a73006601a45c380a11736001c0cc84d1033f13d45bb816f80521a72091c02d14e60f8c28383ab009e05bc01980bf006e155c52582a1057e0b045608ba1004a01dc326864b0cba18dc2b881210342161c23481f30842090c34b848481c300b4539803300d22e1c0508b9b07c600dc0458b190a0e019456f804f01921a042f380e10002192c61481350799047e5f6804f02de00a426b8637077e30ac1fa849b086203a6322863281c300dc019808b163201a45c38507005a29cc02780a117360f8c0648681034208cc06f80d8819300b453982f300ee00a40118b770e5629f2051c0370066022c3788b18814300dc019808b163201a45c3806515be001c2748199054217bc5b1865f05aa3082045c0670d6901be179871309fe147a019c03302861732029c6ad0d0a0842019c06f163200b45398aa500962b0401280e116c6014c06f807100662b7c0648aa5005a29cc0258ac1004a03845b1805301be01c4326865d01162e6c05080a316ed039e01f8196814700b4539802502a211ac1568122814301bc58c802d14e603845b18ac1004a2a94025805301be01c432585710c722d140458b9b0c9a302405082051611028627380370a12075c292408b80de2c640708b63005a29cc552804b1582009402980df00e2192c2b88639168a193c608864d1812308c58480e716ee011c27a808b1726028c17f82a10142066a051c02d14e62a9456080e116c601bc58c80530096009406f80710c9615c42568639168a19346048c231612039c5bb808b17260fac27a804705a6068411d823904660bcc38980370aae2934525851f09aa2e940508ba103360b0c15d80a3012e1bdc1a2838d0c3e0ccc356860f0d161cc43a1820b0c0618742d6895481472a9456080e116c601bc58c802d14e6014c025802501be01c432585710c722d143268c0918462c240738b77021a022e27a8047005a29cc012804b01be01c4326863b020e29f404580a307f60f1a073c02d14e62b040128aa50096014c06f807105e61c4c0ee40c98a0e13fc5c38cb1173500ce32585710c9a05bc01982d5022612bc064819e80a700b45398aa501ca014c5a28ac101d2039c1c5802d14e603845b1806f16320094552804b00e2193c1798c110e2606fc584811f16ee0bfc15082ad174213cc0ca81d7173613fc0eec3e90dc5047e023811f0b8106fe3278c1105520bfa08fc2a105fd03a60738ac1005a29cc0708b63004a2a94025820106ae014c5a2811f00e21934604817f1612087c0aa40a1805a29cc5608025154a012c07480710c9a18ec100821f014229f20bfc2a902fd039e0298b45158206fc268802d14e603845b18025154a00dc0ee8b9b0a120a34292864d0c96075c60485711612039c15482330e15077626884d709b22ddc0e28b08837f2b040168a73004a2a9402581bf01ca01c20dfc06f163207745cd8ac1005a29cc0708b63004a2a94025864b0ae206fc56f82e70d3a2e1a173c0370a2632b20eec053168a2b040168a7301c22d8c0128aa5051a19343258c090ae2077411980e6851b00b4539804b01ca19fa073c06f163200b45398aa500960a340d04053958200b453980e116c601bc58c8025154a012c073823500a601c45cd864b0ae218e4146c19f0a0e0b541e08b8683bb0a2c14481d70402060458440e1958200b45398aa501ca07745cd8053168a01bc58c84ff005a29cc0128aa500960a3403a82f30e261b8c5bb851f09a2136426a8b091742011c070428d805a29cc01b83e3170e144c656870480a701bc58c802d14e60094552804b01ce32cc029411f805a0394539406f80de047a137c599053d0816390815083ab193c6088c8c839b32345b141b997da00b45398023036e18ec09b8194836f134427a84f304de2dda076c0370a2a00b40ea8a7280f7010c27982c5033101be01b851500de01ea04dc6eb08f501be04d8b77005a2a9403784251726115422d84150215026e27e802d14e60f8c0378b45154a039c0258a4b0052135c03a864d0c9610942148bed18522e4c61583cd07f61c9c04b810b08b101be01b82490a2a2a940768b9b0aea0734003806f00d606e45c38231036e193c608828d0ade036c2968387040a0b4417a82ef05fa0cdc149838b03320a14145822f020e026a146cc9b006d08c60168a7307ba1a6429240ed806e1454552802d14e603b40db81d587c601ea0dbc02d14e6012c0ea8a7d036e2c24013828c836f00b453981c1043e00fc0cb84f516ee0406014807681db00dc1248515149a03b458481c1037606e400380db0ade0e1c25a852d032e066410e8c4281db00dc28a84d9009201ee1e98b8680930bcc389802d14e60f8c6344037820201ec56f802d14e606dc0168a73009229f401b871305e603b2080cb9d006e04245cd81011612136436641d58046012c63c4101806e2e740848b9b09f20404179871303921b8c5bb41d383860b9a080c07b15be00b45398101036f013c0288b19036e2e1a080c037005a29cc0248a7d01db008c075807480f700dc0168a73009229f4011804d00ee2e740848b9b00f6) (ReplayFast.packedGroup 6 0x1cf432387370cb2047c15c8391051e0a440bc82591396089c19f81f702760bac0d588ee85e70bd417983cd02ce058c100836302b62f940aa8a0d0926284408d812b13520a441e044278a6a108e1c886490c0d10862af81b6880314d430143cd85e60bd40dc831b133a0a441e643f58c0e01dc20142df8b720b7c1eac6a30c310f4e1f78402879b267419989eb13ca12741cd83c18b46047a1dfc35d13d204ac0b2815501622242199c36513d2129402483328737046c1b18155016227a4199c1651121047e1a8811f0c090bf65d7861a85e706e417942f98abe186a179c2f30622272a179c167062226fa161c7ef02ce204a0dcc35705860a040dc838306420e72173c0b102aa08b4113812905cd06e616181b91426086c50a828106ae12640588a0f02aa046c09589ab06a2168c30287370cb20bcc1ce833f06fe089c4e6817905220ada179c2f506120ad414889cc85cf13bc0cc42c38372081415fc3830c5a0afa160cbb30c010afe1ab8321074108165098165114906e61ab83210b22081412c828103720a36317823397ca12941108bee837308cc0dc88a084670df40b28867114615845d3861b113e1d1c224853517b508162c88357074a0e74317833f06fe06e4119896512fa219c4bf8499174e02c44bd897902aa089c29a811b025605e44ac829106a2168c1028606846716441d2862f03720df42b0861b0e861d245d8866f174e08cc29887090162228c29a889e84670e943178233051a282415dc449092e12a2146c357073a0cf424c8c2d0c0e167c1a88231134e08ee22484a884670d5c1ce833d142208cc5d38a068467127c29a86070c020d442cf89a9046304ac16541b986fa05944be8a11174e15841328a07089a06e2076c35704e603b210dc0b117c9081639b8659056d080605888a083e70fbc21841dd80ce007a0eac561036d074e19083a4839b1abc30d41c58e76070e33784a8837f03340b041b98a6a06de39f861a8343144425f419f86fe086a0b6c5f50b720a44364415186b603c209bc0cd0bea159421886db0dbe1914309866d0e8e058423b861c82470fbc089412182f2089a08fcbe10569044e30d86dd086104265ec860481f7198c3a440f38dca11b2078c27b01db0e041d140eb8b721862064c31d05060e92051c6970dbd0286376874880ef198c39d405f8e72196c20440498162056a01bc1f90a9500ce0d28250805b0dfc18483a0804b13a401c819680431c841558710800704240018033006e00b45398b9b00922c24010804d009e014456f8b19170e074c12781c101da10645b18b4505a2017c06f81d50001008601080a3170d008e08c829e80432e6c0168a7309fa0f8c03b8021005200940118b77158229f40648b9b005a29cc1f1804916121c4c17980a08193012458484f517361b5c5d082c507ae02ec0cd40a1819203cc000408980ce1bf203bc049161200b45398b9b07c601dc3278c11000600cc01b80891632019c37e81c103860b440e68b4481132e6c27e802d14e60f8c03b864b18520f340448571026a179a044c033173600b453983e300ee192c56f857101122c642f382d10d7e08cc0328ca902790226019806500922c240168a7317360f8c03b82f30e26193c608864d0c76000c01b86fd049e07040e18b4516c60124584802d14e62e6c1f184fd0dae2e8427982d1006601941c782f9054203c40448a7d011a0372044c0dd0012022409b819a80ef00b403b8a7280932e6c0018033017e00dc2ab802d14e6292c0bc802701462e1c02883e30092019c58c81e504b201dc26c80270c9a192c604857102da060c35f834f03de0282024cb9b01462e1c07d8a7d005a29cc1f180eb09b2012207dc02d02f22e6c0018033006e023431f8b4503ca093c06b80fb0e1903ae0758000814700cc0518036814313fc02786bf095a0a441b9808b848601d63498332800700dc01980a3023e00b453980031612009c04586710302080403a80df006e044c019408b80ea037c5c380370066022c58c8507005a29cc027812080eb2e1c08f80370066022c58c8507014200b453980031612009c02780bf0aae292c03a864d0c9630242b881810306179c0d0834f05220dcc0f7860f0d22097c12141218ae2068411980d8823f000c58484d9173613840a8411384d62d141268286814300cc01b802d14e6028c5c383e301422e6a051c06907a9028601b85090461000e01b802d14e6028400183d5170e0f8c5cd850909d21492001c0a1006e000c1ea8b86800700dc019808b163200b4539804f01462b0401280770c9a2fb40018b9b02262ddc0708150822713a40e240e188d6137a051c003173600dc050802d14e600cc0458b19009e010c39280a3022e044c32580e100ed044e08b80370066022c58c85710bce0b4409e4003805a29cc08980031582010c03d82bf1742066426a819e8007044c01b803301162c6428383ab005a29cc027802500ee19343258571185206841e6823300060b045d084d50d39000e0168a73004a2fb40db80a1006e00cc0458b19017e155c52581990012011c01f80d716ee29f406f84d7077e10040dc845f0006047a089c0370066022c58c8507014200b4539804f0146044c560802500ee1a8432582330ae2179c1688c0301ba00ca089c0a1006600b4539807b022e2e8426a869d01c300a40118b7714fa)))) (q (q (ReplayFast.packedGroup 6 0xe4432589a90e4a187447781ef12fa180613c85e1168d11fe15d816702c6228449c836f05861b1423f8be514220d2c134836f0a6e283424e86070e7a191c1c882f50e721a2c39885f30b460bdc47789cb010a1804393861d03de25f413c81a50bd207a2393c5c9169a2e8c2aa85f104f214846484601942214dc50986310c022d3413c897c8d8b24e4134834b1022025c05980a5015a281c29c8727142212941b386b50d8a13dc09289a9003e01f439683910d721bbc382821312fa05e4477872f864609e4388472d85ea0bdc47789cb0e5704ec0d585d705e11c9e49c80b3140e14e404b8269069617fc24f85510c0e1ce439e868b0c8e1c14109839112fa05e417a871313520aac477827916851c4e09582cc8e0b0d2c12d870488ff192c4d442bb924e0aec4f189e902ca22440598be513d6126438985370c0e11fc39d472589d6153426285b08577249c29c82ba8e2b13cc0cd471386a60d3c4f5899d0e1b129436242bb8e1a0aec4f54711834e0782387c30d0356078215dcbe5012e0fbc4f48449092e102432a870105751c364f489270e171124240464b86be192a240c497038a1202382c1ef04211bf604b810c8def117c31246f1834a0bc2090c1210c0d1bb60d281a304a51b8e29b826908cd1b7e13486d78a721b5621b84668d9b0e2428b46c582561ad2360c0b317c91ad61b381588a0f02cc0ab4205812e0552000c0fd00020d64283820502ca24e4508826b0d6a0c7434e851312fa284c1bc81ef01861afe2b08bb88d6b0c8431786a3074a1abe1c082868d470c8428dc62f07410816283835910a6228c2528be5040a18bc28d42059142129436a812b10ee2f9404b83590d461a145d78845063a1a7428988670ca60812351c34f097e219c422869d87022f52283c3590be617fc19085071142214c24c853706a6181c39887390d161a74433837904be07bc25f86ad041a025c0aa8be9025611742a8889f10ee11241518b5e8d3b141c450849910a60d4c29b86070e622ebc190835907020e8431683cd0409141e190835902ca24e429b83530d46141c4be8381074218b434e8a128a0f09ac1a9853706f207bc06184bf0d0a1a3c28346a3812e02745f48a068d430d4c29b869d86fa031422181cc8d37030c25f82430d1e1a1234cc3810d2f0c84273468186b62fba33fc37d177115d61be85b90ae919de1aa851e8cbb07bc066824288af115c39b46538ac2186e1be861a8c3b083415186ac8c0307bc12f83790bce1584219861b0e861d1c3778693097e090c04b80bf11de02140864513870618ac1d0400181fa144c317862d000218020e6c55f03991806190835909be13fc4be898112fe25e424c89070852120227fc38104f60e72000c5130c5a18bc19084df00022314478825f06f219743298499093a2832000c4df06b20de40428283033e0e7419e8001127224f449d8937126a12642b085350c361d0c5d886010572167c11889168003137c2a8837909fe037c1c5825f03de19dc5098a150c3a273424c8b1f14ae00043278c1105fe0d4c62c86068cef07bc12f83790ac2194c30d85370e86179c3778433191e1a0a289c3210a2619c61c184e68a270c841d2827b0192144c467464b82560552289c64b09260c841d282590192037c26f84a50aa2197430e8a130a26282a32ec3790ac2197449c893b126a19ae29a865f889206da32ec5610ca614dc1a986c11769194e5088a090c7f14e431f464b86420e9413d82590192233c1bc80df06b2137c0ad8159005a04ac32589cb139a248c4e4851b0c7d192e0ad88c5012e0de40f7851b0c960d3c14880530bea23c2325c379135226ac4d3863f8892179a31dc37903de158c1f780cd0147090c051843089a30e042684639819a2a3a31bc49f0c0d187e0f780528c3b229449e84df0a72282a2f3c25f03a917362cd80228b33057c5704575826a187433581608ae31ab4342820c8a5b14dc179c37d05e5147e18a83a08a3714c429b853917de228c0598a088a27112422a8b94832b13bc0ca45118b921462283c563048513fe2fa85f3142913f60d2825289eb1cc45d7837705f1139e1ac83a089c313cc277841c89bf02cc5f444d586b618bc07844d184f62ea225fc1ef04be084225ac53b093e1822257c36717dd11a624f8480865b0d2c23486b907220cb41958211056a12b632c868888d31bbc34d846888ff19bc23dc43f095111de08d846e88d70fbc204446984220cbc15a446786e21082179c60705e61cc21e0c11b0781115e3728470877f06c462f439b8e920cce337823a85730d442d186048143028423f428d86ae08cc0e941b9830a0a54163411f86ae0a3207ec1b9023e2e9c4f189e509360ccc1df89eb133a17cc2d1839b13ce117c15c409586c602c40aa812502520124244807d010a007c0fb82e701fa0252214c731175e0f3215cc4710dc20fbc31240af815e0ae21e6c37d05f10bce5d782f88573029c00f420189da3272090c6230e75047e0dc82f306c6058c0b3836f05860804450815b17ca055424584931422046c0958129024a28342f9834d1352168c30287310e6e19945d7868f0cb2047c1c782f711de272c042827f021602fc15c86ad056e07b409042b986c60cbc14782b9068a0e141c3897d142608fc30c819d02c216cc09782f085730cfc0fb813b03560baa08fc34d0c0a) (ReplayFast.packedGroup 6 0xcc56e85c9061e150c178817700ca26fc138838903ea0694019830f0a860bc419b829b00ca13cc6258189044d2efe1b283449773110c22d8b3a85d709b41328972851f006400980d281af0cbc14782eb047d004600b801101ad2ece2e48626975b2f4c1a28229174a166c0c484ce85db0a6c1764bab84da268a159c29105652ea62ba89fc95bb09c40d2838517bd17ee16c8adc853b17ec14e83448ad7130c264856a974b132c00e829e93b3277415c89d8974715842ba4ba185ee27725cec3510c6d2e6e0b8817303c52c66197828f16312e4e1f7843908612e1e2af856313290a6614c82ee96ef110c2164543861e0bb2250c4a10a851bee2ab82568a87150c2d584608a7b12841d384f70a7a150c37d439f860e0e7a5b7c45f08dd2d8e5d7865284a329cc4b48377132906760ce80bf04a12d7e17b89de968b0a444e248f1853223c20b6c3730ac205b258cc2ed033a0902105c32f0546082a16fc37705bd2c5e359873d0c052c26274822a92f7143c4bd4075852201d201ec03f007a0b1a28dc361062a146a583c3810d452c161b882f892470d2c10644f38ace248a12ac25504a6019c625400f801e001c05e42c98592134a0e5c0350395039e1af80e6807313cc01c82c681cf04ac073864a9607101c03b8468960307ec05583f695ff02f40ae4425884a2cca57ec26d04d624ba57cc4eb0a992bd60ba817304a52bc61a9826b0a6e1a0c362cc6b0c0516be06a86c489e70b1c27981968b5313bc2a641b3852616bc2d481b28bfb17f46424aeb8abe110c0db4ae5897a153249ec5fb12792b7e2d6862903b50bae0ce82ea958f15845244ac19032207400f4aab978e128c40e40e789e6039c1634511870e1442279c2c709e60b2a552c37b018e159421c83ef014518261a9821118d6182225aca35096a2892543c11b0c0126a62cf8609093a2632164c2c909de26a253ec09717d129e604e853b041d19de118833d0ced01860f181eb00c23002387c4ef17c50bf61bd82fc896b0d4c25a8c6b0e1d29ce1b9837b13bd29ae09e814e939b02a411089cd003d1426174847085a714241694a13889a09941bd81d4877f04ec1df418f86ba063c5094a678982131c2b54a53974e27c2526c3db14cd292e1ae812d016e0552364c7310a172ebc07542d38a16189a11cc2d306e60b5c11c86c8948301840de4a1584fa0e9214bc389052d284e05b8226941f0d3430242978ad2159c14b418b8b5e062c1664a0d834a0bb2505c3b9080d27a60f789e8941314dc4f5c1ef041925fe05d897e832306442d782cc93d30a3c35649e79762181a14ac2951755279658b8add05aa2d8248bc46900ee245a4e6c1e300c207aa4e5cc5d000e316a4e4c06b0375245e24f853b122d26fe00d80d492fb12cc64d49378c6e250449b897c935707e42b745a586820ce40fe40318b4a00c24d4c2c90596010c0cb49a78f5e1ecc267499d8a6e25024c0c295003d0a5e1ae8bab17a60a5c267497f894605724beca1708d2251a4bcc15912f2056a0fecbd303fa0d124b2c36d12c925ee03381bc92f300f405e496586d625a2361c6c3099e006c06b495987122ff249ec297068924ee22c8443167524de24e85370c0d24d65d88927869a18da491c569099d245e04e843908d51c3e29d870e919f0d8c05d822c918b1a2c38246378a6a18da0d9c4cf114a06cc176428b845608bc0fa828a914b17142e584ce8e1f0274108468d8812198c34645e786f6179a04ac8ef01291a8e1ad86a28d6b01fc3874513886a1ad2118c35f046108ce1b2823282ff00bc0bf41a984e206a2075c37701d50ae624e82b881c30d6c28940318062038225ac353096901261b180488b8313bc46742bd857a2312161c4f11149076e25282c2804b076c0124047808e17020d4c3890ad206a45ef4421887e1082483c15b0d7e02f2478c1a518bd23be058864a91db17241774033870a00ca475c3710ac2098c0db48e186820cdc0c2822883bb094c12a808d03b9236e0338c5491af128c0ad48d58a920e9a391c5c70e45072e03081cb010d233e01f82250335231608c826e914b01141e348a380ca04f2448c31d03c11b0e00a8c448b4b1b0c2d243df87be0002442c3e9000121de1ee8000820b0414433c035010d214e00380dc909b019c06e48458972131c2a7481187b600023a0c5a709ed14be2d3852e8e7f013c65985008a07140c131825f10a1140e426826910c90b1602182c480e701cc2814735897a153a396c54d0bca17a427b46738ce601c2393c50f03751c960d2830d03d11b160ba817304a11afe5f2803d0c010b1616287148d6b125c235461d83de031c12e821386f61afa107c2130652083a23fcb6f14d60f745bf41218be60482196c279021d0b0e1b384f68577097c07ec5611681017e24f805f0969000600080fd05860aec1b7816702c62284196847e895f12942574601894a1ad2196c59f12720d2c134861d012e02cc05280ad140e14e419689a906be04ac0ac84a51422154425a87390d161c144be860111dd0cb649c8a070a7209a42cf881105421c543628a11094a1ad408d8125003e0cb417a82f711de272c09d81ab0ba60bc2362c53904d20d2c25a87390e7a1a2c3238705072225f417a82f711de272c0428279034a078230ec93904d2167c1a58be5142217cc29b86030e621ce439e868b0c8e)) (q (ReplayFast.packedGroup 6 0xd7c096804102a9106e251841a89d705c427545178932125c45644eb82e6078225ac5f905261bca247c34b069a1ed2228c35f17a626041a2439f8166235a196c16702ca210a18cc499092e125450c405f8a760d4c02f41ad8622021429081ac85d704d40b042c5897e1a1c3294255810a0cb2126c36d0bea09a41a481ef0ca61d0c3a586ef15ba191c49182a30721091e275854e8353194c5ec8636831f2f6430341898ac62a3a071c29115b9004600880e301dd046609d81b105e103be0b188e681c70c84123406589ca13ac2f8401181c617e406f801104b20c641758afd071206241b181f5068a019414a81851796063c470852704aa0c5c14b84e513990196071801106320bac1c48afd00ca03bc310855704da271406289fd06ea04d40b086690c8a2e4c52940ef8bf20bac1c48afd06c607d41a28ba5175606a406f82590312166c0778119183225fc4ac844308b2159c2798bad09d615140b180c5140227e42d18a9c80cb004412c80e301be0e1c12682eb00ca2bf2126c359073d06b60d681e8849313945f142478ce2038a122c28f0d8506d618781a5034600ca008c01103690396277819a8023038c06f8319096a00441c482710646091c3108519048a09241268567090e123c5de86090c7a170c39982c503be116c22185fb01ca29ba162c3230be22be4162845b18e6106a123c52701c609c406f84510bb6170c12380c501be116c33b4247894609c41c48c7f048e1a1424785168b87037c46a844308b215445ca44518b8e170c1c485f915be1142344c3cb15291a163998bbd0646116c344868503cd1a26023819b09de106a342c07f0292312c0ab4609871217e41b381db0b56169c5e98345174a13ca2fdc0df08b6110c304445186ce12940ed85ab17a614f40fe80ef057a005c0058afe802312d418c80c50d0a0c8c06f8289174e037c31e800108ba11445b08aa1172e00442fd4609953e18245494685818a0c8c06f8289174e000422e863d08a22a8446d801113c919de2218aa080230044451463d82c62712304c2d71515149e0b18802896b038c2e4830f096a1bc42aa863d070e09242a183370286056225ac0df01c6155463f8319051203145d3844308b22a8218cc0e306b20e0c4ce42c58e2a17940f3425191be236417b88e684672e844dc418b8632062a094c0b7025205520dac0df177106be2a285ab09a503be2cd829e81c7038c07781af0e8208cc12881b514050946077828d035f038c0d780e312a603bc135870d13760d3c5f280970c02046c257853103b6167c1b3802d13be0a445e088fd0d3a26540f784bf01861a1434486650d1e19640b0823f05aa0ad2077c0e301de06be0b18a0281df038c077825111f903be0718a3512a609ac29b8a2b093a03bc0d781ef0d322652077c32101dd06be51a84b514fa1822077ca2b0b3e168c33b89ba81c703bc0d780e30e8208cc0dac26d1275038e07784af0a6206bc1b880e315fa2baa0d7c1af01c627142af80c5175106be0d780ef17ca02a407187ff10061afc3008125003e12bc29f81db09d6129409d83110b5e229426781b505e106be07180ef17ca1804473812503b60b1425784eb0d7e1ffc40180df064606bc62d854f0a4e157c4f8844d126d038e077828d01c5094618e8a1481c703bc583832101de0d6c016870d095e14c45f2809701be09441d282590d360a1c30081250d7e076c38a89a911e2038c0f787db0fae06bc55289b091e3158430081250d7e1c340ed8715095e13ac5f280df0f661ebc0d780c318b6153c4a08527089a23c24d4c0ef03b61c342578be501be0e941438601024a1afc38a84eb0f921f1c0d7898718b6153c22685270abe24de06f80c511e3116454d40e38bea1584071469b924a25a44cd856103de0d3c34d40e383de0a441a7808b01c6014a3a3c34f09cf0a4402940ef81de139c0b18a0089cf058c27380ef174e27c41be8649889a031432443c187820552273c0ef02c6139a399c4a302522f5a38cc13911e1139e57e837d09cd1aee35d80ea8c93157c09144e7925e14dc5754357869a0bdc15c820f8c9230c2077c32101de03b41ab83a106fe139c10789dc89cf0e9413e80ed174e234447982438a6a284a077c32101de0d6401683a113ba0e04107c9930ac2030c2ba8a2e81df0e9412c80ef06fa0d641d089470702243c2b080c30ca61d0c3a38bb10d260ae4121891d06521c1c49b40ef8e32139c29b8353074a09641ac83a1067a03bc4ae812b0c9619dc1638097135205e41074719874a037c38c828709cf0e0427347198e320d4c1d2825904ee094439980ef131a0ae43988baf01d6263a399c96913b2030c399471986b200b2107cc6b041d0bf63a1865282db07bc0b642df826a0b7a077c5610a6e0bf43428719097e03bc2c64be186c625fa58bcba7136124ee06f893a8d5f1abc1d042ab869e080c15582a3162d2f7e04b8be483e30d2415a409983e202641084bdb866e056a5ebc0b902ad2f561108288979f257417b8968978f1adc5d78b0497870d343034bc186ea0df44ef4add83de0d3c3074061896613bc03041af86ce02ac29e801f0a4201fc0d781e6937f129c24846039762180c153c6ef0c1e0a9c106499d863e0e8246ac8d5144614e44a848d58a6a26723a0c36511a916be1b287408313006400985ae80cb09c41c481f5034a) (q (ReplayFast.packedGroup 6 0x16e21d801c80570d640cf400d803a1dbc26084b907b6149418f83b10e0621145b883b317020f6c00681d110ee29b2006c703108a0ec45b8800d00b2138c10f8b9107662e041ed8b1500b6075c0ef8b370a0219f4604802b14f603dc2158a9883af00341d88703108a2dc41d98b8103c229b414183dd0ec9003610f8703108a2e441d98b8107622dc41ed84b9001a075c0cd81d9038e009459b8355162a29b411b83dd0f8613fc3b243db898e12e42a78703043e0ecc1d88b8117222dc45c683db0eca1edc1d98b8107622dc41ed82830f151d9640787a7001a006c05e8c610ec91c0e29887030c5e12ba3dbc57d166d1ece29c85e68f5b26042a547a5819a227a3c8c9590fdd1dd618485908edf10d421d880e8e8329943a08a688ec70d4c0c7c18f0c351d061ed8a708e071eb43db85391045087e10f8a668db303c42f684fe8aa7059c2a946978c5e00b210fc21f0039154e0b28762843f1a5c2a980010b621c0c10f87410db1087e26384b90c52087a3a0c44f0e27125c0b384a909021fe438087a5176223bc15c87d08e07059c3fa46d982ce20222d8c3830b611a5e2a9868981662f943f3468788a6113c3b2467788921d02293c3b30762149c23f83db0bbb0f8c53145b18c5a1a5a2a9c55302ca1dba2a9c1670036005406a845b076610fc2d8862d0fde154c3b145b187662a845c180c507961d922a9c0c50d11149e1d983b116d2241c5bf44cb8cb61c0a0a3c6d90951007600e8775002200743ba8147100620a426384b9099618bc41b8553103a2fa43838ba7012e1f6c2d887b312fe15342d1853715e22d0c0f785268aa720dc00e87751052131c25c83b107f614d4226854b10260ee422e8b70803b051c4018359003a1cc45d78553064218b427f883d0ca61f222a9c1471006154c0e9401d828e200c00e88370c5e283a00ec00d003a006c00a814710060d641cf8ac113ca20a447782b90fb5154e0a385dd1005149e3e482770f21054e2d6814d8c5e076a0a3c14d139a1f6c1c58147098e12e400e8015001a006c29386870eea0d7c1cf8ac10c962ef409588ef1392154c55f8ac30bbe054a283c39f043f086c283414d829a1a1c41b414d843e0e3c4e687db003a0054006801b029a296c5608147102619dc18d85e9156d19de1d8814b10520ee453e414d871e27343ed814707660ec4409814d0e26052c33b4713828e053418d83b30762284a0a6c3b3076205340a48ab1156a0f6c559421f843e296c40e421f8b3e087c3d98813093e11a439b86e5028e20a441783b916dd087e52d8813139a1f6c0a3801d002a00341d8801b1582192c0958829142a0ee4389821f1559054e006801d003600545608147098e12e41d983b102a602c42a989c9157a2aec55c83db1025296e4e687070fb527363438837105212740a3882f08be115a343cbe50716149c3ba80b304360d9c25284c70972273233bc6870cee297a509c6871569283e00884af0eea131c25c84df0436153a4f3c09708d710dc23549cd8a9e12bc2f0841c8fcf131c25c83b50762128c059841f009215322eec0110eea0a0c3c845078a9e12ba118c36702b905661aa89cc828f284c0ac8803023620bc409882908be051c3008479106e207424e83b904621f6c2d1846d0dca1cdc50742319052204c23c881d0772180418884c709720ec414988ef046227242a985e116f1051e4148813105e284c0ac8803023612e426587e714b61f6c30088370b62051c1dc881d08f3128c28341478b460ecc1d889e716d6051c2ee8ad708f22dea53ec5e916b1296e52d801d002a04f252ec6370a6a1ce432d840694b70c6c509811b029e02143c84a4d86c20b2a476c293070e23b2343c68707c60fa45a84a1586361f6a509c77502b2149a4f3c4b909960ec415082f70b4616c45ab46f1834a1bc449bc5db03cd056608d860106b205642518937098e12e42a5848709162aac41b8c97012e20a41d888130772111c5b8840708ba196c058873913cb11a43d9446588ca100a4ecc351179a0ae24e6c29306020b2a4e4c8370a761eca166c185059926a660b84a8933b15b4563413787de10e409b4981974e15323d6c5350a6e1eb24bfc77504d61eca304c3130c11227e062875489bb137444f49598fea0ee43fc493b8ba2188249bc81d0a6a20da483c3e9149923c632d84028e6b12cc39a4073809a01ca470c3530a6e126430348db819a1f1a38bc4b30e2d235e0038c0682030fa4080416f89ae05ba451c3e30001227e1038180865b14e429b88ac852f17e414b40ef865a03bc4244197807e087c0e0819709662722421c3b916511d062278453113d134e1ad84d28d0318bc340472784d20e4238cc3890c411bce2fa81ef18a2194a22bc2b90b46115a361c0670e4d1afe1be81608d0b1a141f483e3164906be1b281ae85d70dd4175469b861a1c620e5c1030395077657a81dc82430d34090413786fa04da173c36305cd1a661a689e68d0f296c1ed8a5c8d0b2c9c1ee8b2c8cef2d4c1ee8b5a8ce31ae41c8426784ba24ca130c26104ce244a00bc017001602f22fdc1710bf518f6252841c8c130d5462345fb82ea08a22f8c497092a27b22e1c497092a260a2cec497092a229a2cdc3d70786167427882cc8a8b12945f2808d120d04b609683c487ab126424a89fa85c30ddc1ea82e08a330dfc1c08418825b) (ReplayFast.packedGroup 6 0xe043ad877d048a1d4c2b08b1d15522d9c11c874d06a609f43a74315828a1ddc2f984c9097605c43ab83510e9a09dc13e87530a9a1d3c0f785370ee223845b28b0b0e620a8c1bc86ac845f0d8c11742fd898a153a173c49f07de121216dc53b16050b561b3863c83670c140d942ab91de0b9a010c0210bf508de1c08236854f0f94483417784be05da145c30511d902ee19f80ba8123103c048423d869e0a9a104c209055508e611e823881af0cac06b424b86562c620b6c34f02d906ce1c281b280c31394030420b864e082a0bbc353141102ee1a184b880f70d9c125854901762f8403d828a804305d40bb802105a90b660ba81770bf20e0c1a242d58bee2efa160c49f0d321ae215dc389068909761b183b080af123c386805683c7132426183831899008611880210f12097419a8145099212ec252821b073e153c0f1841c8043051410d8021051f059c3c7425d866a0532118c62f06b605360a284c90976141a0a2c145027e1dc411881450a7a0e043a983830efa194c3a185610bea17dc293875b06d21294386875705222b743a78ba70ece11240a6423184b20eca0a2c14501be04fa0f8c2f7052207c20a2c53d02ca05120a6c3f9036d051606f8381051e132426183830ada1f1c037883901860e541328561151d04fe09f816702ca1d7a09fc7ff02c61dc207ec7bf0ffe03342b1843f1535038e26484bb04362e9c2a5402186462e6c2ed80d30646154c07e84eb02e6008409f82f101c61d6c0b487e280430c8c2a98b9b09d6053406980fd028a00820a6c5ed0299078e2ef85e3173505362f48b9a80af0d241a58798805f12941184021964605cc0b88ad316262bbc557805705aa0aa40178cab00422d3c2e88b4c81fb03f413682690e9d03f63af826b0f41034e19d80d3066a05dc0b8831502560b1a071c0e301fa0d8456640fd85b60b6458640e396420b6456840d381a61e04069833b07061e54069833b07021e0c07180d304ba1e12071c0d306760dfc3c340d381a617fc19d838106fe0e0c26484c30976038c3cd87ed0f7a15b4343854d0575038e07180d3029a0cec1c0837f07060da40f180fd04be1e643d783510ca6126408440fd86760e043cb826b05fa1d4a071c0d3029a0cec1c0837f07060da426484c3063e15b45cd851d03c603f43cb87c70f82126407141e390721f7c35e87b881fb132425d85ff0a9a078c160852901f90b0614882c083c7078c2b08b4b0bbe2d22160c5f30a01097606986af0675038e22785370581034e19d838106fe0e0c0b9801302e2006407187df0f721fb43e687950d020c7417e80d30efa030c12e8a8515122a3416a8a83055204fc54040e386760e0407183b30f950bf6042868081c70bf42fa80e2873b1594066857481c70cec1bf8369073a074c31787b501c61fa21cec3b30fb9053619d838106fe0e0c0a6839d0f6a20fc3ee87e90f960d3c379439d83a60cec1ce8381070613d43dc87990f2e0d443298743176218dc0b287a909be1d3a27ac4c9097605342a684c30676313c1ce8381070613d43ef87bb0a520aea27ac33b07020dfc1c1836909ea1af2379c29100b51af61a985f30fda1f3414888e103de30ca27ac4c909761534261833b189e0e041bf84f50d0e0aec3de44f589ea2382357c2910be60da4280cadd05f90e760a6833b07020dfc1c187af10721f8c3e387d710660a441a8805a829b167c0a6433b8642140419d839c83c705cc0b881e28d1314dc29c881e8d0f14dc3f4468182e605c4448467d906614dc3d745fb899212ec5d383630a9617ea2d2c3230aa70214275453f87de15ca12bc56b04ad14f62fb836717a514a629b87dc8a4f0dfc280c35917a507ce21b81f289e7020c0c381e0865b0cb442a853510b9078e0f1878089c70a4c18182ca89af152446744cf8be612743094483880a120c2374451824a0eda1edc3db057108de18f8236848f129425781db06ca091a1fcc5310d010b6616c82d516210d8656882d71595040621b861080df00443b8404f89ae013c037810085930d842d682c886cb0d942d781af17de14fc22b404180820f441e384f108390246294809107f100360068450898f003429e41b3801a06ca260c00d09e50a5e006829683fb00340fe44b9801a16920eec00d03b911de006872288b7003445240af801a02ba04ac00d012907de00681f688af0034267401f801a007a039c02907ba01ca215c7171911018e0318bfb096630da20dc45f081b127422b403b80760f121edcb630e610d0628781d1148108a6006822d04520234602421f86820ce4163401d801a02b435e400d801a059c00e400d801a1fbc10f801d0ffa1fe422f84950d121fd43c88445183a1c4c380880905d211dc30043b58dca1b4a10fc00d0aa6007200ac44f1352194a006c015043e00321d9c62f03a5087e14084c7097202c426f821b0a960c84384401b8a9608aa00ac3b3001a007410f8015003610fc06a840d0eaa1e942b18a9b08b2128c05d8be68767059400e430186fe0c021d8c0b1044d0c06180871e846f09dc64a41df8d5e0e9202dc37b0de5003602d845b001907661c1862083af126407bc1c511c1016e26f8455001b000426084b903ae003402d80f70a49016e02d8526801b075c006801d098e12e41da83b10d0e128c1ac841b0e5a149a0ebc00d02921bd207bc5e90191))))) (q (q (q (ReplayFast.packedGroup 6 0x10408181690ee6026c40d815d17e20314147415d894a0ea41d686cf0dc208140ae82c8840b0ea41d7811b08de209a0b4c315008205940818769086a180408d876b17be0caa081c2290206091c1cc833b02d21da421a83a9075a12a42408701040a1d420b4c10307520eb40b487f3089612a424087010f46081632a8363040a101219dc39904521dcc40d833b1001057604b809d02ba0d8c3d84399848e08a408183a9075a325c04b83990ee6206c164882707520ebc36786d3175e1b94236859f0b4616c43ec883b02b203ac3f24399848e325c04b822902060ea41d681650ed210d41cc43ab8caa32d2123c229048e0e5e09583c4848f04ac0b283e284531de40b288348207126424f881a81e704e409d801c81370c14413849b1035010618a83a9075e0eac04d8229048e0e5c020882101e6325c04b810308fa1bac32a867a8207325c09781350fd600ac1848103029d03ce08d83950bea16c4420404184520c141d483af17ca1804020811b02ea11bc07986e0872f0c54114830501360ea41d6882b102a2f943008041012e05d407986cf072d03ce1d783ab075a1ba431280f308f9091e18a8229048e0c1624a84971029091e18a82290136091c37083b507520ebc300811b08de0c060b387f6848f08a404d83af07560eb4374862508fa0c0412381670fe50c065f283b4848f091c30083b4848f025c08d817501e6010421a832b105503ce1d483ab01e508a604d83a9075e0eac1d68835104e206c5f286010082126c0ba811b08de1b84374862508fa03ce523815f00d228e204dc3a9075e0eb42f980f3177a192c4778493012e189404d82290d9e1cc42d9812f026a091c18081670f620c1440d430187520eb43d183050fe5091e18087e108d21e72079c5ff0be60ea41d783ad07c60c641d8862506b21b8439883dd08de03cc08d87d302aa025c12343dd8faa2e7440a431589460c5426f80b3177a2f941ee883507c7209c07987d887bb0ec41dac167100d0ec60b383b4862b0c541d883dd02ca1de21eec70702ca0f163b580f30eb10ed63fb80f30f9d0ec641a8361904e03cc38387d881e717cc1d483af075a12742d180f2862b0c541b083b50bea180408d83b1072b0ea41d783ad092a0e521dac60102360d841d483af07560ec424a846f0dc21ba423e8165026a1dfc3ae830901c10ec60b2876a86c31dcc1a1c62f00210c5618a877310020d841a1883a86c31dcc3148010862b059c3b087f7092a0d84406845309521bfc5f8831486c312541d483af08a612a4380862905d20d840ed43998952132c202439788921012182c53b08150b0e318801080830d9c2528041005e011416183c709da0b52117c305045d0cae1d483af075a0caa04dc3af0756026a195c49b080a0ed42374229875e0eac195409b8452026a1cac67508dd09161d783ad04890e4e46b83c486cb098c1a684370ac6184219dc34d093e0cea1b0c59f08d90d0e1b882f90dba0c5219dc3a9075a113429a83f4866b10dc089432b84521bac23e431587560eb42af8b7685b3157c221811285931134202428f87560eb421c842e848f17cc1d483af075a127c31286cf0a6a102a122c49f0a6a0482079c0f30c6908e61aa8c42842f085c05e423184622dd41ee8b8484630fa41f18b6c845f0a4c5264229875a0ebc30941e3870a1bb20d9c88302ca27120bac125003900ce138803282e70d2c393417186ce15120a6c21b0d821cd4257401380260d9209fc013048d03f60098228803b004c00e40e38026131a06ec0130365034e00984c0815f004c23b40958026116a037c013015d015e00980948043004c22b401f803e004e02b80210026169409f402180260084069405780261e3c122816501a6015c058874c80af004c0ba8171193e034a00cc35f073d004e00c84c9098601bc009827b0ade0a0414184bb0f021e0c2b182310a9a078c3c940198992130c037801304f615bc140828309760e641ca82310a9a1e4c3c087830a6e158c5248bd28027015c037801304f21e22009c05700de038c3d087ff087e096426484c3002600642b787bf01ba03342b180fd0c82041c5f28804828b14dc1474057845e015c314814c80af01bc26484bb01c6015c2a68145047205cc13c824482e7096426484c3002600642b7817301ba158c55188db051f10fc24c8bb4845f0a3c3ff822f051e0df403782590842038c3d085370a72201436087f0851f059c03780e3045e15ac12c84c9098612ec26689a70abe0a3c36086d710310a3e26484bb0a9a18c433e8b9e845f0a3c40540e381c608ba147c1671071095e18d82c8829b0d9c0a64245851e1e22117c17502e202c41174145848a1ed40a285350f42137c3d442458d1214dc11c84df100908e60b3883282e7059c3e3414582ce1eba06ac499038a0ae2037c13f06b20514037801300320b6406a817302ea095a0a2c06f028a132426184bb099a091411c82d90992130c2b680c317a6158c51f423982ca1f1a037c145072a059403741e38a6e2e7a0a2c1e3028a1d7c1c98397047105160f182f5028a09641b78777069a0e4435c8bb10eee0d3431b8767174e1d3c470877083c704fc0f18399072a08e63a681450eee132426184bb04ee09f43a9854d0e9e14dc16c8bd3133a1df20f1c1450eee17cc26484c3097605cc266831506aa0e840f1837f0706) (ReplayFast.packedGroup 6 0x76c09f826f0bf90f762238a0a83e314c42cf8705095a07c2114c14d095e32442aa407f80fe0f72032c5110b921554188848d090e15a42b38229004216ac0328460891f2d7c4dd448584c62342240c55f0ae911fe06282ea88ef030c2ba44758abe1d8a0f2c84d03c911ce29d845b08d1118e364846888b7231439c433587de157c19a44578ac2063a229c53906960b12089c56107de10dc08943e98aca0fa21dac5390499044e066811285db10dc1da4095870a0694187809505d90b9e33682e688970ce40fd89788887168c159434584ea2f4215dc36305750bf6229888685c71d143218bc481e30d64078426d84da140a0ffc49703b310fc29c82fc82a30d641c185f90c5612bc3008be502a203840a68c9103fe07641a282e30b9906360c680d28417082c56e422f8b5a08ba220c35b0d2d00163068004885b142c37f44218506091220ec44909521bfc3808baf17e217d41f7855f0c2e10b423a8612881f0d2c1a48918881710a431b440589da13c426944038cc61a7a113c363016209d45e8854b06c607d4058822687f707d412e43f9819e034400f43f58cde1a521e7c563079d0fa6066867e81f70f3407d8512876b097c31d41c3892e070a1d8c49713510eae22487b280871104021435d818a0ec204ec26b01390b9e2f982e684db09b41da429f8b0a0eaa01fc03f053d08461c2821083730d740dc42cd862e0b3211cc37f047108a62e2822884770d5411d403383ea00ca104c5f304110ef618786f0877710d421d89e2800b0ef41dd800487cb271c234892087c730b42018463099d0f0614883c082bb0d340ae43dd80de2f2a1e7c25f02890f1629a8954876b0994135890484cf099c4bb4043886a224a017c19b008600fc017404f87d2013a1d8c0cd10e50ebe18e81e88737139458441f799220e6c2b740fd83ee03f202ec06700ba07a21d6cb3507562e342be8b90875715e42c18b8e844f08b4277822687530f3c441439b83f208b215dc5f903ea0aea1ccc53517850b2e2a3854100410a9e24c8495116509c62f085ed059508c62e785d90595061623f82a70bba2da205bc2310e8101fe18b8271030a01fc38840a9815202da1cbc43f01a90e562228c1c86c310d4457412386f20334091428d8c5e0a3201bc2270456139401b4347889203520e6c53503990cee1cd865285fb0eac289411f85fa047c192c16500210bf6109862f06290af615e802305aa12dc17e4091812226fa071c4a501c50a7e38a85c105a908460d2830d05d906be19282d482fb02bc38c40b7816e007a0bdc17b02fa0012071c1af07120d9c2fb8adf0c52038c0ed84af0b4e16ac39a80d303fa155415e829f002e00ba071c3670c52076c25080e30b4e08420d7c629035e004c2d7821181a6171c38c409d813a14e410842478ac6319a0f9c56303e508761c284fc8427091c109811f043a09ac4a6421d848e047c10e821304ca0c1c4c7421d8426047c136821c859b04ac16642138426091c517432b896e182a192c59f08e5084e12383150716084c08f85b114620c842c886a112990c5608f8163043904a61b18128860f0c842c84213843a091c10942c998d61a0a109c98f023e0b244a681ef018616c41098a308593263c08f80c3174e28742d882c914610c1605c8be8843b047c0b289fc808309cc3044005800a010210ac215043a0d12020c041096100160208004860301042de42c98ac214d422682650c2216341948325176d0a6e13e8244818f158c0638c62847b2ec42f9823d185d05161a98144848f059408f423b870618b428f411f8536091c11d811f10b2091c1ad823b04b218bc19086a3005a03841b48381111622ec43685f503de1c345f284af10fa025c2988746848f0a6c45c82470b6222ea123c2470537225c0b388b6848f22dc1be823b04b2091c1398ba710da22a42b0866a848f21641be823b04b214dc210409b8aca026a0b4c37102d108ee45b824704760a3e31681d2847722dc11d824680ef14ec23480770a2508ee11d886d046e211a11dc8b70476091e0b388968247159421a8122847722ec45b86530e861d245d8866f076622e424c88e110b22e9c11d88a8848b0dfc1838c9480f707d403d827109ad08a614d852e841f09e439242058ac60de432e408381061a6c03f801e82d32f1c0b940b9815602e400f401d803a2f9204dc1ef0cfd010604d8041040a05a424c85f5075e0eb40b381650c4a1d8437f839709521b4425184350ed105a60b48479093217d41d783ad02ce1894398820f068e0d8c1ac86070f4614ec3f9420f89320eb41d785f50c4a1bfc254873108f20554058843511c21eaa0b4c5f50236083c0b48300841f046c24c85f5075e0eb426f862502d21bfc11d8814840b081404d80410452046c2fa83a9075e0eb40b283950ed620ac3fb84df17ca0c1440a8097041d08a62fa83a9075e0eb430088070da2325c24984a3012e2084107c6250d9e19ea102c167008301044164169875e0eb424e867507520ebc24e846e820712bc2f082d48137010404d810302d216c43fd416982d2059c41a416982ce0d84122881a82bb11a412d820e82070104418409b82ba026c41687fb102e137c0b2876c81370ea41d783ad07f605740b484af03b614c42cf809b105a040c41241698c5e18a4406415d82ce20b2081c46d089223c43734041862a)) (q (ReplayFast.packedGroup 6 0x3e40798599154d0486487849f14fe08244c68b0b08be011c09083ff16f1089e4c9824d12a106e609381a912b90576325812b01e6053a093c99312a226e40c182c480ff01fc09381b8814714d4179401d8146239c051805d043600740a68972803b24bc29c892f04be07bc1bd85f517ca18043868125003a025c4d1803f069e01e45a28052814701740ae821b0145040e1b886ba814705cc08183710e1a089c12880a282e709a446440a3978e05cc0518390844f1804092801d062204642e985d703b5040e08185310002111c47588d082bb086c0ae420385220bdc16f415d80ba053410d815c83c702fc19a415d86e22f94386809702ba078c101834905ee2f1c1454203923a114c4ae41e3924a25a41da899a829b2f94300870d007e05340ba415d97ca1804386803f00f205d2051c349123901e6191808501e606ac49b82f080bf15841318b4a80bb0174473805d0146280429a849f00be280c0ae80231402127c29a815d00f227120aec08504fe06d44b980cd03e61b6c32a81e28147017410d805e80f310dc1f789fd12e6158c066843117760baa02fca03125e028c03c815d138a280424f85f30a7210dc02f89a30c9627e404b853f08be27f202fc43707de0dd4148820300be168c4fc420386a6127c2f9853913f2168c20087310e6e1ce431286ad0cb2196c1018465056d05760c688e68147280c09f807880cb18a40324079925e0bb44b9405d814601e402e815d0a6a28d20aec15d004607b613a81f5036a0aaa0aec5351326098c0ae89dd11f6264c13f832306da23bc15889b903da0d2417b82910722290c61a415d8a6a14c418088fa80bb017451a815d04ea07d41a686370e6e196415581b513be09d41a688ef07f628ac4dd81790b460bdc15941b584ea069434d8033061a0cc20aeca3506ca2652030c15d05f5017603081f500ba09d4155406180ba0dbc24288fb069a127c211806111de0942030c34d090a012424380610aae040207ec4470001017602e818d00470d8c4778227057602c4262802302a901861c38bb280bb018402e82631326127c180896906c623bc058898d179e0f044ae405d84fe0c8c58f838d036a18dc39c871d0602021413f804906c604a40588487045a042c0aa83d3067e0494169805d01f90c0613f830085f709fc17d41b584fe06d4180c3870b9206b417dc04906c602c4243822d1356189a030c27f06020d3431b87370cb21024131832305f601842a581f912d20d34477825d131a2f3c4ae8179088510261a686370e721c7432d849f06de021413f842305ea0bec030854b097a279c1e9c10b022210cc2c7851d03d20174600430184fe264c131832305f62774030854b03f20ac61b188ef016209740aa89b902f2046c1a482f705220ac45e48c3085f709fc1c385c9035a057602484871922189a03cc0a30aa2235403c8a350c62254c1348b4702ba265413c88fc82bb0d3431b87390d161cc42f9836d03de057425f81770d5a025c151864b13750b4613c832305832d1c04fc38f16c901e604f88c9013e028c46a8951093e2f0c39c865b00f2021413c81e388d6025c0b7c4550221027e1b780a300f223541a58269013e05bc0f182c10d7205cc12888fb093e2f0c39c865b030611aa160c655176218dc4dc864b177a0fbc21b809709261022108c07d003d078e1a582a104a205cc35c8bb10c6e23ea0b7c8d50aa2021413c8a57036a127c5e187310e722fc432d871d07de10dc1e9846b0b1e05bc04b842f017e09ba0dac323163e277417b89b91452166c4218a10813f09a41a580a300f223542a885c90006027c24f8bc30e621ce432d871d031a06d2073c29301cd06d624f85f30f1a0fbc21b83d30c4a18442c784db0b2613e42ad83010dee23da0c6c3110b9204640428279036a069434d81e10422078c067818d003d027e13488d50aa210dc47d827908aa2cda03cc07912ca028c46a809f121e264c1a5849f17861ce439e865b0c8e0a2c5e782718c96263404b824187ba000204fc0a3013d060e04b864a80f3028c46a80790aaa155c04f890f13260d2c134849f086e2ed204fc36508c101e605188d50aa2172400182d100f2090424f8bc30e621ce4345827103060db40ae82fb0d4e1a946048505013d060e0c1895c84e324740c1c12b06be0a4c138409f8be60d340f7870502ee1ab404f81830b2a12ac2df428b82e60e44131890e848326e4065c64b01e60a2a03cc2c100f2264c2f9849f17861cc44c783ef0dee263203cc5c900060e1c246856304c60d24188807912a2127c5da8447127101e6131836f069207bc25086910e36319c120824b0b1a162c0658571088e136403c44a186921bbc30782a3124512362f9846085830dbc246890f13260b040b9448d8692098c61886b9176218dc230c2ed12a1100e1428485168d028e10d80a28663034406784f3003d01fe13a81f500fd0ad606681f28147028c09f84a517ca18045de8175007e053447e413f871204fa137c08504f2042a051c43707de028c4ca8953069614e45f28097145612fc24d868c814710dc1f7826f121e0dbc2b18263019a251c0f980a309361914198863308be2532137c34b0a7218a417684a517ca18045de822903b6025c08d895d131a25a45e7859f09360a4415a840308d5053603e872e827f12943008bbd06ce04943148065029a) (q (ReplayFast.packedGroup 6 0x27d200ac70d02561c1c64b815909a2023c000812d002a025c0838a2d029a252a083c0970aa2057c0a68a2704be113c29c83b91652041c5b8415f83c625141ca84cb07b9056638687070aa204ac64b8165065a005c00780e7139619dc22e8b95153217840af8159027a2b6a073c23701cd07b61bb833481bb04ac1af8293070a037427140e7863604ac64b8707001e005c073886714d5078e1e2894480730c0c01c41cd8c961c1c00b800f027906fe4ed80eb145903762fe80dc83732cec2128a90835b043c20b810a831b0b9c05d417d8caa09020b9c0810421057600a8000829b07bc12f82c911c1051629b835308ad03ee05a822a81e7023c0b3895702ca218426f895b0b6225841be80fb0162015c14080f281f7023c0b389570b6225840b2886109be256c2e189010a7203ec23a895e81f701b4466408f81f623bc04740f781d616e409a82e281e7078c085408f81f6023c11d80f3029a126418d8707007200040a280f70932113c0a184a9085a240a07bc98b089203da0a2c143121903ee0b280f3011e08ec439870710d203ec09f84490426051443140fb811e04ac64b809702ca1c1c434823b10e603cc19680fa829b03cc047823b0636265c0b288710e0e23bc01c8989132225ac2248145876203aa079c153011f0c6c079808f02ce05944bb886511de1c1c01c890512da25c4231896281e703cc0b3816510ca23bc38389050e1625b2079c16715be25d201cc29306be04ac32580f30071050e24c88e1089e071209fcbbd091604ac189835506fe0a4c01582150df1023e0b3870d12e900f601e808f042d03de48980f7132d049e09388fe82731bfc3808baf176203ac1f289c0824f158c0a240f98e6611e41cf8125066e0efc07c4121826a16e417040bb86f206fa029c0bb04a5007602984df0039032664884b317c5014e02980c904fe239a064c053019209e447340c980a609644b98379125e00fc50089a30a6e07bc06483510be6180a070c3870b920c44065c13905310326348809480a700740658053007e26e41a6891d0a6e03244dd89b7093a0bca064c0c905ea00740908279071209442e480e102321ccc09c80f88243014c01f89b9123a14dc1b7834d04b225744db849d0c0e0b9404a40c980a600740648ba71239032612c805306de00fc4dc834d0a6e108c24e89b680a7014c064803f11f609fc4a88279132607bc17b89dd04b204841f48a34824300741c385c901c2050c23c40c9803a2e9c12c8349007e014c1b783910d6e1a3c064899304f223ea064c03f12a2096404ac0cd048d014e00e8259019209fc13c847902360254029894708362532029c01d08f2046c13c836f0692096409080530836263a090c36f06922634029c1ef0a6e17cc029409586de0d244ec83910d7226344a3853703de08f2029c0950546082402940c9824203241a488f7119223f424e852c81930324090c01d0197128c02440c986de032c2e48285003a032417a80b30946055c3998119024a03e600f80cf819e2c02064c2590191038618882ef066e0e7a065c25906de0944064c9d911ed02562f98571054a1b14106408b8016001c09e401d803a0a0413d8283119223cc17688d080130024429405d890a239a01fc21b007d00e60a78085007100fe02e84d500ba025401f805d064201741d9805d01c202541ad80c90d2e1a8c1b488c911a22e1c2fa825903de236406580cd069e022a065c8d90522237a064c05d01c223f404ac05d00db18bc064406183de097c33f80bf0bce0b1421986fc80bb1b0400e405384be187a01fc62f0a360cf412b4021812a0082017c4bd0ad205f2011c367094a1384017401d803a00fc511805300462894030805d13a601b4089898680bb018402e81ed130d0176329874317620ae450b402380a60184511805300ba274c0368023130d01b64f8826306ae285a02ec1ed00b9018647789b080bb0e1c2e488f304fe06b4030405393e2288c4a0855111aa09a40298a250c622d1c03689d300ba032c4c3406d93e225041348b4700da032e13c88f2813f0c0c073406d928227c44c38403049a0214186815d1361014e4f88a2312820dbc46a855100a6274c02e89871446250404f89b1063609a4325812b015a23cc042827905a2062c0a78a57078e281c03685e90d09027e13482f713b2285a02ec9f104d20dbc0f7805d13622ef43258493012e0b245e1405d869a0bdc11e867080a7014c0c688f280a70e1c4f88a23128223544c383110b92032c4d8856303de09a41b7834d0be608f434886b904960a2c02982090ae100fe00e89f100ba289410d870d128226c4207803f13a60a4402d8987029a23ca01fc21b0e1a2f943008175007e01e4479405d843604fc00e894113e2261c02e89d30c522f94300870d095e076c04b811b03e226c202ec6290451007602e801d013e2804205835106a6268c477892e813f017400e809f01f2044e0fa827502260aaa03fc31700fd044e1b1812901620554137812507f103e630a86310aa2235416881730da9027e02e801d013e03e447d834d0352234207cc0b100ae0dc413f810b022202fc21980f9069a073207cc3710226264a04fc6150c62154446a8403013e0c8c5b2838d01f2127c1cc81a90e722f3c32d827081f3089c093409f810a0dc41868b65013e0e345a3815d0372089c0d4898f0242) (ReplayFast.packedGroup 6 0x1a4085408f89f602ba024c04900160a0402b84df016205ba024c06d02ce002c10d80b111de044c024849306c60554051811b016e041c2248493011d041e224897501aa25ba05bc9f313da106c4f740a3933e26944d080f30a6a11241f782b50db619545d883e2811f051c15a4075869a109a036cba700150196130826680c30c3c03a402f86b213fa00bc0f312b9002e00b800b005e059442b402f802e002c00a891b005e01844a4835109be24fc1ac83210b6213fc4a581a91215018600b80648017002c036801702ca00bc2d88061011e00d442e408f82ca217a005c00b00db005c0368061005e0c841ac84ff00ca137c0478495016e0d4405140b782462442047c94307b62422036c01700ca00bc26f80610b6225541a3894480cb00bc190835909fe137c2d8862f095e1a8c1d9806d0a620da412c88cb1186231c2b0865e80c300540308165109d018600a802f0b62247c1ac832109be13fc48c812301e500d621482b8802f05940308035005e005c00a887b11660a9c2d888b5069e14b2030c02f0b620d6401a8017002a18bc5f286a307661a5c257809706d20e0412c853102ca21ec45a886b11120d3c2fa81ef09cd016e457865310d101164f482ee806b00bc2d88017001612540008165028623040ae8871046e212a005c02f0c5e076c300801500460d6419081df029217941ad86970d4600043178321006a101400583a7078500d60f38519016d002e100800b000e01145354017805e16c402d8497089212a437f8baf0e1614e40178061011e01940868421006a005c0df4035806a28ca00bc02f011e14e4224870b092e0434210834f020e179c00b410d91a6179c47f410792d603dc4cb4065805e16c400a805b00c200bc047806501e5023e1ac86d880cb0de4385863f1379018602d8be5012e07fa02dc02f09be016c18c8061143e0d6426f85b10642288427f81451309018600a802f00c2137c18c835900ca28642d88321143613fc0a2898280cb00bc2d8802f09be0194015827b072e05344c44065805e0d6426f832109fe01944b389d7028a2752032c0f7011d018626f831913660d6426f85b1064226d427f814501e5016e0308015005e054426f83590882016c0328a1b139e0c840b684ff1305016e1a7835909be27445108321052213fc02d4065805e00540a884df00da23d407b88dc80c30054017815106b2137c34b8999135a26bc07b89b480ab1584030402f805e059c032893100aa24a424b8015122a11240e28b9c80cb00bc0b38055125218045f2892b0236025c03240ef82ca225201cc165113500be0b380ef00aa00bc01c89fe805f059c01780ef020e1c2c4fd4107805e14e422f810702ce00bc077853900aa154424b801508921c2c254870105d200044d283b908de11b415782ad0bda2bcc0238b54820f03bc02a8551005e125c0b38015000204b42228c1d07721c045bc82e9008e11bc23682af16150196032800081df2f9404b81ff005f059c02a802f00f30594449402f82ce015401789f3002a267c4f683bb01a900be300811b00aa059c00a802300f2270402a816713da17c401789ee80f318045f2817500f2238a017c45f02ce015400a813501ee27d4017862912da076c05d859f0a12199a032c497088a0ee465a865505d2120a017c4a50c520d9c27b85ab0b4e17e40328389005e07f415e8600812b2a1c238407587121724506405580aa01d40b3816510a101d60b3805502ca10fc03a81d7113501d602a816702ca005443a834f0c022f940118125017203bc083826d0512036443286b506f207bc06681b3012a28dc03a410782ca225421f8c1d0dfe2ebc1e680e3113901563998479024a02cc1cf833902ce041c49586c11262005448a82b90e7619bc0af810d07f20152083c1a30d82059c0e0818b00ab01540b3810705721cec33786c107aa12a2083c10712dd07061ea814d12e9068e0b3839f067211e409287330d8202cc1fc810d04de0004219812d11d20354472418b879e03ca0afc433183904361fb821102190566042820e824f1724093414d86f2097c23d83f5012904e612f8204825b00544d281431229049e1888119070a032c00f409b84d6026a02dc05b1309023e4a2808f1315005e06d8016810f0d240434107879e24aa05ec11b0819023e1e78a26810f0bdc081403593220eac4a740178ac627844aa8373052210fc0f7825f09521bfc35681270506291200ac01509262ef2007c7070c96003c00b8bbd090e04ac1af831b071203745358035017a021c0fd818b127a034c36685d70c4d015621d800080631bec0db4015802a059c3838107006224ac4f6846906661cea018c107011e00c201cc70b13dd00c6083864b012e0054383816702ca0a84428879f125200e4490892d000b04d422f85f3089214d425481c30ae61bfc380873b07e60fc433286e90caa18dc61682eb178a11f41ee8407064e168401885bb00aa0012083c64b012e0054383870d02ce24c40ec89f2811f050c00040158476005203bc1c10345005600a87070e1a059c0478107007201dc49589ed13f6270c23189f680ef1c3400a808f020e00e432580970e0e059c096814d00ee04e407b84a9086a270203bc07713dd053649080f7125904b64e380f713fd041e32580970e0e059c0b2889b112601dc428408f8e0e059c50289330e16)))) (q (q (ReplayFast.packedGroup 6 0x560088013001600540118163000a216c1b88269109200145f283850d3606944508017015602e4041813b0779005e002885b094a22ac0b8844b0a72111c018401580160044009807b02c600141b888ab066a02fc0198848802700145008011000a002c009892f06fa12942fb88990c2a09ac25380c515d60b6429883ed0c020b542488c2508a1004e002837d113201ec32489f0802300140058011002a002c00280e302c622fa008c0051402038c501400b800a002c009801710de00144c6845f02c625cc2d88995002200b44b481350b720284075402d977a122c18d812b06be04fc14986f9013e091411c823100ed004e0058013005a00142d8838b00da054c383864b012e019403c804f0486158423b89d2809f001453989df144a030c17586670cd219545d886570d261c740274079800a223445f88ab03520c9c0b582df0cc21aaa032c00513ba22f40328a3480db001443f899b137601960618ba2807b1b24302402d8016004c03680650e0e00b40b18005036627c44fc81350079013e132844d0a6a18dc07a84070b1e0ca4027823e80cb0014005801300da00b444c888d026a019442d825b000a216c2ff82890a6e1c1c0e68551159d01960028135174e22ac458803d88be0632016c70d0089004e005831100260d6422085b1005a0dfc015803d025604fc14986f90c9601e404f8231032e150a01ec00510fe26ec4db89b9093a090c0a280648027002c036835f0256138c117859f008a00f40098163000a002c036835f0256138c2cf822f008a00f40098bbd09261c1c501813713e1004e0028899117e22c41a68012807b0d7c095831105261be425a864b0e0e00f2022c005002a0112036c005007300e44d14065962e2472022c00514021c344d14039800a058c43f400b8072058c0028045001622c443783db117d01160028039001622c44378005093a117c1b783510be60ae439886650c4a212419180cd01760fbc175812f115622345d383870b92011442d405b800a237a01cc00500ca0044005803912e61f142d88321131a265415c837d0e621ce43328baf0d1603ac30b861b12d216cc2db85b50ab20dfc01580cb04b201b4487828700b60c144c38087026603040b040878a6e0d4404c845f013a29e4197817b0262047408a406d800a0a6c4684039800a0194061800b06a200e404385b1064201b415c87310cca2ebc17580910ca6277a048c37f00560964048406d800a01b45154091800a0de42f987310e7a19945d7868f02c204bc06b86b303de194c4a94087800a031c4974039800a002c03280c306a200e42d88ba701220ae4398866505d6021c4ef81a913a502460028a2b0352285a043c00506f2030c008845f05721cc43328161025e02f403cc02b0642325c0a785d703960bc201ccba700710196002800b06a2226443785b1116222fc2d18013893a0424329400b8016004c002801582c622f2009c00b002600140b1886e8027002c00a80050bea0db4252834902c6098c32980870e861d2c5f28601111a191c04b8125062230c4424806510b602a409d81ab00b60bc42e5801280b70c443954015801600140b18263117e0e2c5f28629095e2f5406c80cd1521002e002801500b62e9c0058079117a264c30e895080f3128c368812517d2185431785f703b612bc0488597076d016e00280150016016c51188bd13261584132844d06fa030c2ba81b713ba235414d88fa80b700141ac834300b501b6002809b128d016e002886f0c5e00b41ce888c802b002c02d801480cb1bbc105405b974e09b4144861501b2036c2af8a8f018a185406d88650abe18e200ac00b000a17d450089f1113225cc1be86010ca6099422689f902361d0c3a481d508be126c17486230a620ff40d7400b802a16c40058049800a28d200ac01500922e9c44e806512ee030c14480d901b60622024c00517e6016a00ac0390092005401c405b800a004444c404981b216c44cb8a27145a0d7406d856308be126c1f781f3147a03a201cc00501b227c444c897313f21164062843907de117c24d80a303e500562d8800b800a0d0c45f400582ce025401c8165000a0254036800b174e01242ff8213002a0d84224805b114e03dc3a182fd176204fc15c8878800b002c5d3804900da126400a80051352016a002c00b012a012403685ff0426005405780f3000a22d443d8535035215841bd813f03aa0c9c4448121046a15d2002c06d015e03cc24c84a90dfe2ebc329804900da17fc0058213012a126400a877b110204fc325800500f102be024801506a2035445a81a910d50256036816500162e9c02485ff0426126400a889d112a224c22480d5095221d437f8bbd175e122c32980eb07522192036c165015e0254076804900da00e428b88ad067621c2076c0950092226a04ac0950092002c5d3859d1126107408f40af82ca012400a88c1113a0256146800a80f30054024888e80870d8c1a24039860e002a00ac049008602bc0b380150c96025c3868ba7063200e407780790a6a1124254817d0e01010e0248043015e059c0b288748087059c02480af062a002c5d385f1008603bc22f80d5095200e43808629012902de19c83f6815f02bc31680ed0015001604b8004815f0afc316838306b20e841d1831f00920a1a051ca3b01d102560ed82e90b3e0252034c6c7180e) (q (ReplayFast.packedGroup 6 0x18c5b940d9804e19cc390409381b229da046c093011a107a06ccb7d10ee2e2a06ac0270ce6137205ec0e7169502e6091846680030004095814314c90006534800116d902de53a8b8910ee2de204bc87714c100fe01f800a80f72cac599887714b1018e5378877170501860988b3280b3037c005403b863a0ebc0f5801f98ea007a00ec6b115da00ec573801d00b20f7c09f8ae900c6294200ec03b15ce007420a84110d622bb40308ae9114629440a4815680c300ec573842b00762b9c00e8411082a055a01dc6b115da22140308a50803b1ac4576801d14a200ec573806190221b1c574403b803a00ec528401d8d622bb4451888515d20e4c57340138236007403080b7002601ec04b80d5007e02f41a5803f01c212740c180b881ab00fc0708023093a0d4c30387390d16060c25f409780f602dc030801d007e035413c80d7008a192c04b80fd025a0b6a06ac013002202dc01f807b00c2007400a834b009e192c04b80fd025a297203dc11b00f6036413c806c80f7004c08d80df012a020c05b8365010d004e08d828300da004c030811b007e02dc07080d5093a0d4c03d40d58026023c05ec2ed01a902e622d860680f701ec30340b780320072030c01d0032018203dc7310d1e04e2030c061050609e400e811b007e02dc03d80b9017602f40c184728013002464e400187ce00020a1c3e1000104fe1f5800080df046c037413b82360aaa07dc11b01f5010e0588042826f046c12e401f8392007a093c55f00c903b607683ad024e0eb42bd8581168104ce09a80a882630f2c000412f8166044200fc01f000104b61dc800082570f6400040a78236044408780a71099048e21e800081a7002c08d8057016202b60888ba708a902961a683530105028e09a80a2801b04ac1af864b058e087c0a780a5015a0cf4035800c80a70e240698052813b048c04e4127967a15dc59f412186160482091c5370131048613d83851929045631880e701b6045208fc6df01a9047605a8044823723bc00e406f80de0e6a084c1090106098c06c41198046098c06b41159696042406c802b00be020a084c25f04d200e2083c05100e103de12f806c81bb039c06d805d16950256047803f0129004e08380dd01ee004c1928109021b18b40324109802a09cc350806c81ef03dc009c0dd020e09ec009410780ee037613b827d0506041c06e83250c5a00c406c86a101ad041e141827701ba03de317832481eb12cc572404b8096014454b40f383a21b0a016c079005a01b2077c01104d201b2076c29f075a15fc2c38b988037066400d40e980fa02140dd4005800a123a073c005170d0176002805c803b001400e403f800a00fa071c0051781038600288d481bb001443740d9800a243a06bc005132503560028a22818f00144b440c5800a2712061c00513b9030600289de817b001450b40bb800a27e205cc005131902de0028a28815f00144a640ab800a2872054c00513f9028e0028a2e81430014518409f800a27c204ec0051239026e00289a2813300144dc4095800a216a048c0051249023e0028950810f00144a04083800a24ba03dc005128d01e600288f880ef0014468406d800a2322032c00511f9018600288f6809f00144794045800a261a020c005131d00e60028972806b00145014033800a2892018c005132900ae002895280470014500401f887a061200bc4a30172007c05b815a80230014473400b8016047a007c0050465002e0058011001e0104073400f800a00ac0088023002e002c00782c28047001401580230022002c06e885b111a00c445f84630e0e22aa018c0110016003c015c005002e004418d800b02560644015864b177a292c243848909160b0c0fa8389052e0a540ee86a90442023a015c005002204ac5f0800b0046037444c88ab111a0d3424f802b117e00f42cf82cd109100ae0028011001622641b780dd111a04d4011812b17c222ac0158161017e0c6c0c88389052e2ffc424402b926a199a011c01700220a8402240178e1a004600280110016005c1ac869d11b1005e00280390023005c005801106b21a7401185b1000a0d4446f88f7005623f2016c00511be23f423188f28057168c24e803c80470014008800b06b21a741c086a311f5005e005801106b21a7400980170b62008c002835106b200ac12c83090d3a0e0447b88fd0f1a127415c853706fa1cc439c818f0cca2ebc345855d0ab218642d985b50232032c18288f3010e04cc06086be804700143ba8953006a251a00bc01100160d6434e8441002b001447d4013800a2122008c01302c600540098011000a22341b582f705220d4400b88ab174e216c13489d91161005e002836b0016127c29a892708461cc412c82690cca2ebc328885b01d607d445f8389026a0bac0ce82dc802b004c008801502c600140058ba710b6005c2d188b0802f001429b8c2f0e622ebc4248017160a22fa00bc7330946049c0308b01011a2f6a00ac0130022058c00285f31156127c4938731000a0fbc37b88b08027001444c80110026271400a8731057227e2009c0110026002c00285ff11320b0c49780e10622172408c891713e202e425188e717b60182009c01300210056332847e802700142f989f9093a0ae439886f707de294a008c0050022185400982c31179004e0088013002a058c00282031119) (ReplayFast.packedGroup 6 0xe0058013051e0d6400584df01a6004c0cf8003005a00aa001c0010016004c042845500750006002800700060c4400086c30a4617a4004800b00260e940008c750d86071c079807b00420422003c00100060c44002800b0a1e03a4009810b021e1ca463a8455016a17a41d2810900f500160008003062231d40d281b1070a002c090850f002614942ed80cb00de03bc03c85e900c1000e2f4800b0006004c0e9400380020d040038025038e003400e85e9000631d452a8ac915f6022c2918877193a2bda001c007001a007400280030712000401281cf0682016401f8c750032293c56a8ad900a2036406a8ae300622b8200ec01d04d204cc062401d812204d40574019800231d4006800706820064534801d14ea081c09880ae803b00140018389000e00da00cc001000a000c63a800d071200940e7800700b200fc00c8b5d00a2035401a8b64803300040128003034e04f408b8005001a0e240038059007e0074028801901b203545618031158900760008005000631d40068389000e0074025824f006500761c48059007e036406a8b8b00622e2200cc2a9004e0164083864d0c9e3024608817f04d20bfa006c001004a000c0d38005038e073c00385f90682002c009803f003a006409e81170bd22c8c5578c7505522ccc52c802f001a0262017c0590016004c00081c7003a009c083864d007230240178b4680730e2401bc03f006b0924019c5db0c4100660008025038e01640058013003a00140018389039e001c1a0803f0bd229645918ad3009a009c03880d9003219345a68c09005e2d1c018c249127500be29985370301000e00080070682143c20c8c01021201ac0338002804b001c00083410a1e25ec65081bd01de01ac001c0590016004c01f810f021602cc39480e10aa22ca45978a57159e2d1c03985d50005001e0058113001600041a0850f0026300403380a7021602d422a40018002001c02b800a8043002c009803f06c602c45d38036800f000400380850015001e010800b002600fc26f835901c215440cf800705ea0e9401785d50006009458782d700b5009607b8076800f00fc010800b09be1544070802501ee00c42f580f1000d00c601c800a804b002c0098b470bd62c7a010c001006200940778029004100c601f84e500690086005801301bd006601f80a30185001e18f8076800317bc00080330016004c00c81e1000e13942908031044a086411181870222042c1fc84550a820b2c010829d07120012018c00b002600fc38785a9065614ac029821d000900060058013003207840038001044a02b2000c0330016004c003803f0aa204240d6850d0002044420985e900f5000620b83d10001006600380310032086409d800a803300fc005819500321542018c00709ca00fc018803581ea1492018c03f00161eb40fc8136800f002c009800703c200a401a83a5006201b4086803f002a002c1a98055007300bc03b4035800e002c00981e1005200442f4800b00260b02014c03f002a002c29a8537009e03ec036400780522e9c0058029003213a4023819b000e19e40058013007e00cc2f485e5016e025c049809d024602ec2d180228067002c00986ca8053002c00986cb0bd214740198059007e0384005801316362d1c53a82c10046027c041846907ae03f439c8b790e3a00a439f8588806700cc1eb800b0026148422a810f059e00062f480008067147401f800b002a013c29a80310022249c39c80330e3a163c219800e8067002c021805c8063002c00980b10e1100ae01f8014801f004c05880570221001601f8631001e00d41a680e30016004c00280c1079a157c3a58647005600c45a5839117ba0bd4089809117c614dc1604031801609a4089809080570304005801301b6017c0634005807e18c401a800b00260014015806301ce098c0208575006100ae005803d010a001401a800f022600cc01c8481005500e60078035000a002c01e8085022600cc01f8631002609a429b8a91168e034407a8bfb00c100ce0058013014202bc0f686e3015610cc0974005807a00d4007800b017e001405080cd0082044c05786e308660952002c0bf007200fc318800f006a0d34071800b00260014019826304d2019407587431762042c31b8075023a045203ac00b022602cc0434065801600c4089802a800b00f401f8631006a003c005801305ea019400280cd006201fc015853705821c1c2a84065806a16e41c7803f0c62002c0098b4f03422ce201ec03f0c62002c0098079007a019409385b9169606845a74033869a002c0098b2302060124019813515a6050423c403d807a020400540398016021401e86c7007e18c401c80750103044c07740758016004c0dc4039801601f4040808508aa041401c403d807e18c4005801301b900e600b84a3024a055a01ac035018a003c00580a9073a00e408980a5010602ec24e8463007a027c2d180190135012624f8074801f00fc0248023001e016401f800b11de1c1c08f8094801f003c01f800b0046026408d836f0092004c3188015061a023c1c78063022603e407080b8811f0be43a58647007e002c01181690722023c0da8118801f00fc00580230092004c00781690c62023c089811900c7036c05e40018002018a04bcb5d012e2d62091c38f00f5046e1a483510045037e2f48b4680c7))) (q (ReplayFast.packedGroup 3 0x2c0098001010a0c8c08581eb03d20fe442680e503920232003c00b00260004003803f0012154422a80ec8013002c22a800e800f00040058013007e001c08988ef06c602c40fb8057025225f40aa84bd0a2a006c0a581e8800f016401f855101c2155c00180010016004c004800d163e004404281eb03d2001c0bc801f0866163438d86ef002a008c04a80d7071a27aa00ac03f01c2163438d86ef014a1844043817700890046001803f0022013c00a838d0201003601f82f506460044027801506de0122004c00301de042419180078002002c0ac8085002607a4044845504a90016000800b00262cf452b88851651) (q (ReplayFast.packedGroup 2 0x494004800d02160fe4064897d193a00140cd808d03c90016077819300520012006c00b08f204945d380b3094600fc0b9800f019e03241e440098016001c23c812501662e9c25187330e0e000c00481490019003e23c81250e6601f407f8016801b03bc005801302160fe40348079026201dc2b18b308013) (ReplayFast.packedGroup 0 0xc000800b002600fc00387070e66128c0598ba708f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20783 : (runProg 6 (evenMask 217) (s20783,get4 s20783 0) p20783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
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
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h56 h64 h76 h78 h79 h80 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s20783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4535 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R Z5745 u112 112),Z1095,Z1095⟩,Z1937,(R Z3179 u64 64)⟩,⟨⟨(R u76 Z178 76),Z4837,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1241,Z7041,Z1241,Z1241⟩,(R u45 Z2299 45),Z3505⟩,⟨⟨Z389,Z5418,Z389,Z389⟩,⟨Z1440,Z7542,Z1440,Z1440⟩,(R u49 Z2588 49),Z3759⟩,⟨⟨(R Z906 u20 20),(R Z5550 u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1581 93),Z7771,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u56 Z2852 56),(R Z4254 u20 20)⟩⟩,⟨⟨⟨Z35,Z4615,Z35,Z35⟩,⟨Z1137,(R Z5806 u107 107),Z1137,Z1137⟩,(R u39 Z1978 39),Z3259⟩,⟨⟨(R Z268 u14 14),(R (R Z4863 u100 100) u112 112),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1307,(R Z7151 u64 64),Z1307,Z1307⟩,(R u109 Z2363 109),Z3572⟩,⟨⟨(R Z483 u12 12),Z5443,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z7641,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,(R u124 Z2663 124),Z3848⟩,⟨⟨(R Z959 u20 20),(R Z5601 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1655 u80 80),Z7846,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2952,Z4326⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4731,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1170,Z6372,Z1170,Z1170⟩,(R u39 Z2039 39),Z3331⟩,⟨⟨(R u15 Z305 15),Z4903,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1348,Z7285,Z1348,Z1348⟩,(R u113 Z2513 113),Z3633⟩,⟨⟨(R u76 Z594 76),(R Z5476 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1493 93),Z7678,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2770,Z3881⟩,⟨⟨Z1016,Z5654,Z1016,Z1016⟩,Z1736,(R Z3023 u60 60),(R Z4382 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1209,(R Z6838 u64 64),Z1209,Z1209⟩,(R (R Z2133 u106 106) u107 107),Z3427⟩,⟨⟨Z354,(R (R Z5363 u20 20) u100 100),Z354,Z354⟩,⟨Z1386,(R Z7391 u64 64),Z1386,Z1386⟩,(R u49 Z2531 49),Z3707⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z5520,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1533 93),(R Z7711 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u56 Z2796 56),Z4007⟩,⟨⟨Z1036,Z5707,Z1036,Z1036⟩,Z1825,(R u124 (R u108 Z3090 108) 124),Z4479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4548,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z5759 u100 100),Z1114,Z1114⟩,Z1948,Z3183⟩,⟨⟨Z194,(R Z4842 u106 106),Z194,Z194⟩,⟨(R Z1251 u120 120),Z7095,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u109 Z2315 109),Z3530⟩,⟨⟨Z398,Z5422,Z398,Z398⟩,⟨(R u76 Z1445 76),Z7559,(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u113 Z2602 113),Z3767⟩,⟨⟨Z922,Z5557,Z922,Z922⟩,⟨(R u93 Z1594 93),(R Z7790 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R u56 Z2861 56) u64 64),(R Z4270 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4656 u106 106) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1143,(R (R Z5845 u106 106) u112 112),Z1143,Z1143⟩,(R u39 Z1990 39),(R u124 Z3291 124)⟩,⟨⟨(R u78 Z281 78),(R Z4870 u107 107),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1321,(R Z7169 u64 64),Z1321,Z1321⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3585⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z5455,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u29 Z1470 29),Z7647,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2713 113),Z3857⟩,⟨⟨Z969,(R (R Z5612 u100 100) u112 112),Z969,Z969⟩,(R u49 (R u1 Z1669 1) 49),(R u124 Z2976 124),Z4334⟩⟩,⟨⟨⟨Z88,(R (R Z4794 u20 20) u112 112),Z88,Z88⟩,⟨Z1181,Z6676,Z1181,Z1181⟩,(R u56 Z2044 56),Z3341⟩,⟨⟨(R u15 Z314 15),(R (R Z5322 u20 20) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1355,(R Z7319 u64 64),Z1355,Z1355⟩,(R u113 Z2517 113),Z3647⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5492 u106 106),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u29 Z1501 29),Z7682,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2780,Z3885⟩,⟨⟨Z1020,(R Z5663 u100 100),Z1020,Z1020⟩,(R (R Z1762 u100 100) u106 106),(R u124 Z3032 124),(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 Z1216 56),(R Z6855 u64 64),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2155,Z3464⟩,⟨⟨Z360,(R Z5371 u20 20),Z360,Z360⟩,⟨Z1406,Z7503,Z1406,Z1406⟩,(R u113 Z2552 113),Z3716⟩,⟨⟨(R u16 Z797 16),(R Z5527 u112 112),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1553,Z7733,Z1553,Z1553⟩,Z2831,Z4015⟩,⟨⟨Z1040,(R (R Z5712 u100 100) u112 112),Z1040,Z1040⟩,Z1834,(R u124 (R u108 Z3095 108) 124),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4570 u100 100) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,(R (R Z5781 u100 100) u112 112),Z1119,Z1119⟩,Z1961,Z3208⟩,⟨⟨(R u65 Z227 65),(R Z4849 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R Z7117 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 (R Z2328 u77 77) 109),Z3538⟩,⟨⟨(R Z405 u80 80),Z5429,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z7576,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,(R u113 Z2612 113),Z3797⟩,⟨⟨Z927,(R Z5575 u107 107),Z927,Z927⟩,⟨(R Z1628 u64 64),Z7808,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u49 Z2895 49),(R (R Z4296 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4691 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1147,(R (R Z5856 u107 107) u112 112),Z1147,Z1147⟩,(R (R u39 Z2001 39) u47 47),(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R u78 Z287 78),(R (R Z4884 u106 106) u112 112),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1328,Z7238,Z1328,Z1328⟩,(R u49 Z2505 49),Z3594⟩,⟨⟨(R u15 Z525 15),Z5462,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1481 29),Z7656,(R u29 Z1481 29),(R u29 Z1481 29)⟩,Z2734,Z3873⟩,⟨⟨Z979,(R Z5620 u112 112),Z979,Z979⟩,(R u113 (R u65 Z1695 65) 113),(R Z2997 u106 106),(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4802,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1195,Z6794,Z1195,Z1195⟩,(R u56 Z2049 56),Z3357⟩,⟨⟨Z332,(R (R Z5335 u20 20) u112 112),Z332,Z332⟩,⟨Z1360,Z7341,Z1360,Z1360⟩,Z2522,Z3672⟩,⟨⟨(R u78 Z714 78),(R Z5501 u112 112),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1507 29),Z7688,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2784 u120 120),Z3991⟩,⟨⟨Z1025,(R Z5674 u107 107),Z1025,Z1025⟩,(R (R (R Z1813 u100 100) u103 103) u107 107),(R u124 Z3080 124),Z4428⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4824,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1228,(R Z6873 u64 64),Z1228,Z1228⟩,(R Z2159 u44 44),Z3488⟩,⟨⟨(R u16 Z370 16),(R (R Z5381 u20 20) u100 100),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1410,Z7514,Z1410,Z1410⟩,(R u113 Z2556 113),Z3733⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5536 u107 107),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z7743,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R Z2837 u103 103) u120 120),(R Z4030 u112 112)⟩,⟨⟨(R u29 Z1050 29),(R Z5720 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u45 Z1879 45),(R u124 Z3100 124),Z4518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4602 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,(R Z5800 u106 106),Z1128,Z1128⟩,Z1969,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z250,(R Z4854 u112 112),Z250,Z250⟩,⟨(R u93 Z1292 93),Z7147,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2332 45),Z3547⟩,⟨⟨(R u65 Z440 65),Z5434,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1454 124),Z7625,(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u113 Z2616 113),Z3826⟩,⟨⟨Z933,Z5589,Z933,Z933⟩,⟨Z1647,Z7833,Z1647,Z1647⟩,(R u113 Z2928 113),Z4318⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4706 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,Z6131,Z1160,Z1160⟩,(R u39 Z2034 39),Z3324⟩,⟨⟨(R u78 Z291 78),(R Z4892 u107 107),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1333,Z7252,Z1333,Z1333⟩,(R u113 Z2509 113),Z3615⟩,⟨⟨(R u76 Z541 76),(R (R Z5468 u100 100) u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1486 93),Z7663,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u56 Z2750 56),Z3877⟩,⟨⟨Z984,(R Z5645 u112 112),Z984,Z984⟩,Z1723,Z3018,Z4366⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4807 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1201,(R Z6828 u64 64),Z1201,Z1201⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3401⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z5347 u20 20) u112 112),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1370,(R Z7369 u64 64),Z1370,Z1370⟩,(R u49 Z2526 49),Z3680⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z5511 u100 100),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z7696 u64 64),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,(R u56 Z2789 56),Z3999⟩,⟨⟨Z1030,(R (R Z5688 u106 106) u112 112),Z1030,Z1030⟩,Z1819,(R u124 Z3085 124),(R Z4451 u112 112)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4829,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1233,Z6951,Z1233,Z1233⟩,Z2209,Z3496⟩,⟨⟨Z382,(R (R (R Z5403 u20 20) u107 107) u112 112),Z382,Z382⟩,⟨(R (R Z1434 u12 12) u20 20),Z7531,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,(R u49 Z2576 49),Z3739⟩,⟨⟨Z883,(R Z5542 u100 100),Z883,Z883⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z7762 u64 64),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u56 Z2844 56),Z4043⟩,⟨⟨(R u93 Z1077 93),(R (R Z5733 u106 106) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z1920 u103 103),(R u109 (R u93 Z3147 93) 109),(R Z4528 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4536 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1101,(R Z5746 u112 112),Z1101,Z1101⟩,Z1945,(R Z3180 u64 64)⟩,⟨⟨(R u76 Z181 76),Z4838,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1244,Z7056,Z1244,Z1244⟩,(R u45 Z2306 45),Z3506⟩,⟨⟨Z391,Z5419,Z391,Z391⟩,⟨(R u76 Z1442 76),Z7543,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u49 Z2589 49),Z3761⟩,⟨⟨(R Z907 u20 20),(R Z5552 u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1583 93),(R Z7775 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u56 Z2853 56),(R Z4258 u20 20)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1139,(R Z5809 u112 112),Z1139,Z1139⟩,(R u39 Z1983 39),Z3260⟩,⟨⟨(R Z269 u14 14),(R Z4866 u100 100),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1309,Z7163,Z1309,Z1309⟩,(R u109 (R u78 Z2364 78) 109),Z3575⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z5444 u100 100),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u124 (R u76 Z1459 76) 124),(R Z7642 u64 64),(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,(R u124 Z2669 124),Z3850⟩,⟨⟨(R Z960 u20 20),(R Z5603 u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1656 u80 80),(R Z7847 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2965,Z4327⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4788 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1172,Z6451,Z1172,Z1172⟩,(R u56 (R u39 Z2040 39) 56),Z3333⟩,⟨⟨(R u15 Z308 15),(R Z5313 u20 20),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1351,(R Z7286 u64 64),Z1351,Z1351⟩,(R u113 Z2514 113),Z3639⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5479,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u93 Z1497 93),Z7679,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2777,Z3882⟩,⟨⟨Z1017,(R Z5656 u106 106),Z1017,Z1017⟩,(R (R Z1759 u100 100) u106 106),(R u124 Z3026 124),(R Z4384 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4814,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1210 56),Z6840,(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2144,Z3430⟩,⟨⟨(R u16 Z355 16),(R Z5364 u20 20),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1390,(R Z7396 u64 64),Z1390,Z1390⟩,(R u49 Z2532 49),Z3708⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z5521,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z7725,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u56 (R u39 Z2797 39) 56),Z4008⟩,⟨⟨Z1037,(R Z5708 u100 100),Z1037,Z1037⟩,Z1828,(R u124 Z3091 124),(R Z4494 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,(R Z5760 u100 100),Z1116,Z1116⟩,Z1949,Z3205⟩,⟨⟨(R u1 Z195 1),(R Z4843 u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1252 u120 120),Z7099,(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u109 Z2316 109),Z3531⟩,⟨⟨(R Z400 u80 80),(R Z5424 u106 106),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u124 Z1446 124),(R Z7560 u64 64),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2603 113),Z3773⟩,⟨⟨Z924,Z5558,Z924,Z924⟩,⟨Z1606,(R Z7795 u64 64),Z1606,Z1606⟩,(R (R u56 Z2862 56) u64 64),(R (R Z4276 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4667 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1144,(R (R Z5846 u106 106) u112 112),Z1144,Z1144⟩,(R u39 Z1996 39),Z3294⟩,⟨⟨(R u78 Z282 78),(R Z4871 u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1322,Z7207,Z1322,Z1322⟩,(R u49 Z2490 49),Z3586⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R Z5457 u106 106),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u29 Z1473 29),(R Z7651 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2714 113),Z3861⟩,⟨⟨Z970,(R Z5616 u100 100),Z970,Z970⟩,(R u49 (R u1 Z1675 1) 49),(R u124 Z2983 124),Z4335⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4797 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1182,Z6683,Z1182,Z1182⟩,Z2045,Z3351⟩,⟨⟨(R u15 Z317 15),(R Z5326 u20 20),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1356,Z7320,Z1356,Z1356⟩,(R u113 Z2518 113),Z3649⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5493 u106 106),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u29 Z1502 29),(R Z7684 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2781 u120 120),Z3886⟩,⟨⟨Z1021,(R (R Z5667 u100 100) u112 112),Z1021,Z1021⟩,(R u39 Z1770 39),(R u124 Z3034 124),Z4414⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4819 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u56 Z1217 56),Z6857,(R u56 Z1217 56),(R u56 Z1217 56)⟩,Z2156,Z3465⟩,⟨⟨(R u16 Z364 16),(R (R Z5373 u20 20) u100 100),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1407,Z7504,Z1407,Z1407⟩,(R u113 Z2553 113),Z3718⟩,⟨⟨(R u16 (R (R Z803 u12 12) u14 14) 16),Z5530,(R u16 (R (R Z803 u12 12) u14 14) 16),(R u16 (R (R Z803 u12 12) u14 14) 16)⟩,⟨(R u29 Z1554 29),Z7738,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2834 u103 103) u120 120),(R Z4023 u106 106)⟩,⟨⟨Z1041,(R Z5715 u100 100),Z1041,Z1041⟩,Z1837,(R u124 Z3096 124),Z4507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4572 u100 100) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,(R (R Z5782 u100 100) u112 112),Z1121,Z1121⟩,Z1962,Z3209⟩,⟨⟨(R u65 Z233 65),Z4850,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z7120,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2329,Z3540⟩,⟨⟨(R u1 Z408 1),Z5430,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1451 76),(R Z7577 u64 64),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u113 Z2613 113),Z3799⟩,⟨⟨Z930,(R Z5579 u112 112),Z930,Z930⟩,⟨Z1637,Z7810,Z1637,Z1637⟩,(R u49 Z2907 49),(R Z4306 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4702 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R Z5862 u107 107),Z1148,Z1148⟩,Z2030,Z3318⟩,⟨⟨(R u78 Z288 78),(R Z4887 u106 106),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1329,Z7239,Z1329,Z1329⟩,(R u113 Z2506 113),Z3596⟩,⟨⟨(R u15 Z530 15),Z5463,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z7659 u64 64),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u56 Z2745 56),Z3874⟩,⟨⟨Z980,Z5623,Z980,Z980⟩,(R u113 (R u65 Z1701 65) 113),Z2999,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4803 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1196,Z6798,Z1196,Z1196⟩,(R u56 Z2050 56),Z3359⟩,⟨⟨(R Z347 u79 79),(R Z5338 u20 20),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1362,(R Z7342 u64 64),Z1362,Z1362⟩,(R u49 Z2523 49),Z3674⟩,⟨⟨(R u78 Z715 78),(R Z5502 u112 112),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1509 29),Z7691,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2785,Z3994⟩,⟨⟨Z1026,(R Z5675 u112 112),Z1026,Z1026⟩,(R (R Z1814 u100 100) u103 103),(R u124 (R u108 Z3081 108) 124),Z4435⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4825,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1229,Z6876,Z1229,Z1229⟩,Z2161,Z3489⟩,⟨⟨(R u16 Z371 16),(R (R Z5385 u20 20) u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1411,Z7517,Z1411,Z1411⟩,(R u113 Z2557 113),Z3735⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5537 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),(R Z7747 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2838 u103 103) u120 120),(R Z4031 u112 112)⟩,⟨⟨(R u29 Z1056 29),Z5723,(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u45 Z1880 45),(R u45 (R u29 Z3115 29) 45),Z4519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4603 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1131,(R Z5801 u106 106),Z1131,Z1131⟩,Z1971,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z251,Z4857,Z251,Z251⟩,⟨(R u93 Z1293 93),Z7148,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2334 45),Z3564⟩,⟨⟨Z459,(R Z5436 u106 106),Z459,Z459⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z7626 u64 64),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,(R u113 Z2617 113),Z3827⟩,⟨⟨Z934,(R Z5593 u112 112),Z934,Z934⟩,⟨Z1650,Z7835,Z1650,Z1650⟩,(R u113 Z2934 113),Z4322⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4707 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1165,Z6139,Z1165,Z1165⟩,(R u39 Z2035 39),Z3325⟩,⟨⟨(R u78 Z293 78),(R Z4893 u107 107),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1342,Z7260,Z1342,Z1342⟩,(R u113 Z2510 113),Z3619⟩,⟨⟨(R u76 Z546 76),(R Z5471 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1488 93),(R Z7666 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2754,Z3878⟩,⟨⟨Z985,(R Z5646 u112 112),Z985,Z985⟩,Z1729,Z3019,Z4370⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4808 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1203,Z6829,Z1203,Z1203⟩,(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),Z3403⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z5353 u20 20) u100 100),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1380,Z7372,Z1380,Z1380⟩,(R u49 Z2528 49),Z3682⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z5512,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1530 93),Z7699,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u56 (R u39 Z2790 39) 56),Z4002⟩,⟨⟨Z1031,(R Z5691 u106 106),Z1031,Z1031⟩,Z1821,(R u124 (R u108 Z3086 108) 124),(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z4831 u106 106),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1235,Z7011,Z1235,Z1235⟩,(R (R Z2210 u44 44) u47 47),Z3498⟩,⟨⟨Z383,(R (R Z5410 u20 20) u112 112),Z383,Z383⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z7538 u64 64),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,(R u49 Z2577 49),Z3741⟩,⟨⟨Z900,(R (R Z5544 u100 100) u106 106),Z900,Z900⟩,⟨(R u29 Z1568 29),Z7766,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u56 Z2846 56),Z4045⟩,⟨⟨(R u93 Z1082 93),(R Z5736 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1924,(R u109 (R u93 Z3150 93) 109),(R Z4531 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,Z5752,Z1107,Z1107⟩,Z1946,(R Z3181 u64 64)⟩,⟨⟨(R u76 Z184 76),(R Z4839 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1249 u120 120),Z7083,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R (R u45 (R Z2312 u13 13) 45) u47 47),Z3527⟩,⟨⟨Z392,Z5420,Z392,Z392⟩,⟨(R u124 Z1443 124),Z7544,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2590 49),Z3762⟩,⟨⟨Z920,(R Z5553 u107 107),Z920,Z920⟩,⟨(R u93 Z1590 93),(R Z7786 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u56 Z2856 56),(R Z4262 u20 20)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4651 u106 106) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1140,(R Z5810 u112 112),Z1140,Z1140⟩,(R u39 Z1984 39),Z3261⟩,⟨⟨(R u78 Z275 78),(R Z4867 u100 100),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1311,Z7165,Z1311,Z1311⟩,(R u109 (R u78 Z2365 78) 109),Z3581⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z5449 u112 112),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u29 Z1468 29),Z7643,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2677 u100 100) u120 120),Z3852⟩,⟨⟨Z967,Z5606,Z967,Z967⟩,⟨(R Z1657 u80 80),(R Z7848 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R Z2970 u60 60),Z4328⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4789 u20 20) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1178,Z6479,Z1178,Z1178⟩,Z2041,Z3335⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z5317 u20 20) u100 100),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1353,(R Z7291 u64 64),Z1353,Z1353⟩,(R u113 Z2515 113),Z3641⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5480,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z7680,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,Z2778,Z3883⟩,⟨⟨Z1018,(R Z5658 u112 112),Z1018,Z1018⟩,(R (R Z1760 u100 100) u106 106),(R u124 Z3029 124),(R Z4401 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4815,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 Z1211 56),(R Z6847 u64 64),(R u56 Z1211 56),(R u56 Z1211 56)⟩,Z2145,Z3460⟩,⟨⟨(R u16 Z358 16),(R (R Z5366 u20 20) u106 106),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1393,Z7493,Z1393,Z1393⟩,(R u113 Z2549 113),Z3710⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R Z5522 u100 100),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u93 Z1535 93),(R Z7726 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u39 Z2807 39),(R Z4012 u100 100)⟩,⟨⟨Z1038,(R (R Z5710 u100 100) u106 106),Z1038,Z1038⟩,Z1830,(R u124 (R u108 Z3092 108) 124),(R Z4495 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4551,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1117,(R (R (R Z5769 u100 100) u106 106) u112 112),Z1117,Z1117⟩,Z1950,Z3206⟩,⟨⟨(R u65 Z221 65),(R Z4844 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1253 u120 120),Z7107,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u109 Z2318 109),Z3533⟩,⟨⟨(R Z401 u80 80),(R Z5425 u107 107),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u76 Z1447 76),Z7567,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u113 Z2604 113),Z3793⟩,⟨⟨Z925,(R (R Z5567 u106 106) u112 112),Z925,Z925⟩,⟨(R u16 Z1618 16),Z7803,(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R (R u56 Z2864 56) u64 64),(R (R Z4293 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4675 u107 107) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1145,(R Z5852 u106 106),Z1145,Z1145⟩,(R (R u39 Z1998 39) u47 47),(R u124 Z3297 124)⟩,⟨⟨(R u78 Z284 78),Z4874,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1323,Z7228,Z1323,Z1323⟩,(R u49 Z2492 49),Z3589⟩,⟨⟨(R u78 Z502 78),(R Z5458 u107 107),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1474 29),Z7654,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2720 113),Z3866⟩,⟨⟨Z971,(R Z5618 u106 106),Z971,Z971⟩,(R u49 (R u1 Z1678 1) 49),(R u124 Z2985 124),Z4336⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4799,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1184,Z6684,Z1184,Z1184⟩,(R u56 Z2046 56),Z3352⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z5327 u20 20),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1357,Z7332,Z1357,Z1357⟩,(R u113 Z2519 113),Z3651⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5494 u107 107) u112 112),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u29 Z1504 29),(R Z7686 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R Z2782 u120 120),(R Z3986 u20 20)⟩,⟨⟨Z1022,(R Z5671 u100 100),Z1022,Z1022⟩,Z1789,(R Z3051 u107 107),Z4418⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4820 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 Z1221 56),Z6858,(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R Z2157 u44 44),Z3467⟩,⟨⟨(R u16 Z367 16),(R (R (R Z5376 u20 20) u100 100) u107 107),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1408,Z7506,Z1408,Z1408⟩,(R u113 Z2554 113),Z3719⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5533,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R Z7740 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2835 u120 120),(R Z4027 u107 107)⟩,⟨⟨Z1042,(R Z5718 u106 106),Z1042,Z1042⟩,Z1871,(R u124 (R u108 Z3097 108) 124),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4595 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1122,(R Z5788 u100 100),Z1122,Z1122⟩,Z1963,Z3211⟩,⟨⟨(R Z244 u77 77),(R Z4852 u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1286 93),Z7137,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2330 45),Z3542⟩,⟨⟨(R Z429 u13 13),Z5432,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u124 Z1452 124),Z7607,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2614 113),Z3800⟩,⟨⟨Z931,(R Z5580 u112 112),Z931,Z931⟩,⟨Z1641,(R Z7811 u64 64),Z1641,Z1641⟩,(R u49 Z2908 49),(R Z4310 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4703 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,(R Z5868 u112 112),Z1154,Z1154⟩,(R u39 Z2032 39),Z3319⟩,⟨⟨Z289,(R Z4888 u106 106),Z289,Z289⟩,⟨Z1330,Z7242,Z1330,Z1330⟩,(R u113 Z2507 113),Z3613⟩,⟨⟨(R u15 Z531 15),(R Z5464 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1484 93),Z7661,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u56 Z2748 56),Z3875⟩,⟨⟨Z982,Z5624,Z982,Z982⟩,(R u113 (R u65 Z1704 65) 113),Z3011,Z4362⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4804,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1198,(R Z6805 u64 64),Z1198,Z1198⟩,(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),Z3373⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z5341 u20 20),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1368,(R Z7352 u64 64),Z1368,Z1368⟩,(R u49 Z2524 49),Z3675⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5508,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1527 93),Z7692,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2786 u120 120),Z3996⟩,⟨⟨Z1027,Z5678,Z1027,Z1027⟩,(R (R Z1815 u100 100) u107 107),(R u124 Z3083 124),(R Z4443 u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4827,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1230,(R Z6877 u64 64),Z1230,Z1230⟩,Z2203,Z3493⟩,⟨⟨Z376,(R Z5389 u20 20),Z376,Z376⟩,⟨Z1413,Z7523,Z1413,Z1413⟩,(R u113 Z2558 113),Z3737⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5540,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z7758 u64 64),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R u56 Z2841 56),(R Z4032 u112 112)⟩,⟨⟨(R u93 Z1070 93),Z5724,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 (R u39 Z1886 39) 45),(R u45 (R u29 Z3121 29) 45),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4604 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1132,(R (R Z5802 u107 107) u112 112),Z1132,Z1132⟩,Z1974,(R Z3237 u47 47)⟩,⟨⟨Z263,Z4858,Z263,Z263⟩,⟨(R u93 Z1299 93),Z7149,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2335 45),Z3566⟩,⟨⟨Z469,(R Z5438 u112 112),Z469,Z469⟩,⟨(R u76 Z1456 76),(R Z7629 u64 64),(R u76 Z1456 76),(R u76 Z1456 76)⟩,Z2628,Z3829⟩,⟨⟨Z936,(R Z5598 u100 100),Z936,Z936⟩,⟨(R Z1653 u80 80),Z7844,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2942,Z4323⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4708 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z6155,Z1167,Z1167⟩,(R u56 (R u39 Z2036 39) 56),Z3326⟩,⟨⟨Z296,(R Z4896 u112 112),Z296,Z296⟩,⟨Z1343,Z7278,Z1343,Z1343⟩,(R u113 Z2511 113),Z3620⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z5472 u100 100),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R u93 Z1489 93),Z7673,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2768,Z3879⟩,⟨⟨Z986,Z5652,Z986,Z986⟩,Z1730,(R Z3020 u60 60),Z4374⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1204,Z6830,Z1204,Z1204⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3413⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5354 u20 20),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1381,(R Z7376 u64 64),Z1381,Z1381⟩,(R u49 Z2529 49),Z3684⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5516 u112 112),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1531 93),(R Z7704 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u56 Z2792 56),Z4003⟩,⟨⟨Z1032,(R Z5700 u112 112),Z1032,Z1032⟩,Z1822,(R u124 (R u108 Z3088 108) 124),Z4462⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4832 u107 107),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1238,Z7029,Z1238,Z1238⟩,(R (R Z2211 u44 44) u47 47),Z3500⟩,⟨⟨Z385,(R (R Z5411 u20 20) u112 112),Z385,Z385⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z7540,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,(R u49 Z2578 49),Z3756⟩,⟨⟨Z901,(R (R Z5546 u100 100) u112 112),Z901,Z901⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z7767 u64 64),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R u56 Z2847 56),Z4046⟩,⟨⟨(R u93 Z1083 93),(R (R Z5738 u107 107) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1930,(R u109 (R u93 Z3151 93) 109),(R Z4532 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,(R (R Z5756 u100 100) u112 112),Z1108,Z1108⟩,Z1947,(R Z3182 u64 64)⟩,⟨⟨(R Z190 u100 100),Z4840,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1250 u120 120),Z7087,(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u109 Z2313 109),Z3528⟩,⟨⟨Z395,(R Z5421 u100 100),Z395,Z395⟩,⟨Z1444,(R Z7545 u64 64),Z1444,Z1444⟩,(R u49 Z2591 49),Z3763⟩,⟨⟨Z921,(R Z5554 u112 112),Z921,Z921⟩,⟨(R u93 Z1592 93),Z7789,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u56 Z2859 56),(R Z4266 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4655 u106 106) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,Z5816,Z1142,Z1142⟩,(R u39 Z1989 39),Z3263⟩,⟨⟨Z276,(R Z4869 u106 106),Z276,Z276⟩,⟨Z1316,(R Z7166 u64 64),Z1316,Z1316⟩,(R (R (R (R Z2433 u79 79) u103 103) u107 107) u112 112),Z3582⟩,⟨⟨(R u76 Z488 76),(R Z5454 u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1469 29),Z7646,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2708 113),Z3854⟩,⟨⟨Z968,(R Z5608 u100 100),Z968,Z968⟩,(R Z1658 u80 80),(R u124 Z2973 124),(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4793 u20 20) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1180,Z6535,Z1180,Z1180⟩,(R u56 Z2042 56),Z3339⟩,⟨⟨(R u39 Z310 39),(R Z5318 u20 20),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1354,Z7312,Z1354,Z1354⟩,(R u113 Z2516 113),Z3642⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5489 u106 106) u112 112),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1500,(R Z7681 u64 64),Z1500,Z1500⟩,Z2779,Z3884⟩,⟨⟨Z1019,Z5661,Z1019,Z1019⟩,(R Z1761 u100 100),(R u124 Z3030 124),(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4816 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1215,Z6848,Z1215,Z1215⟩,Z2146,Z3462⟩,⟨⟨Z359,(R (R Z5368 u20 20) u112 112),Z359,Z359⟩,⟨Z1394,Z7502,Z1394,Z1394⟩,(R u113 Z2551 113),Z3712⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z5523,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z7729 u64 64),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,Z2828,Z4014⟩,⟨⟨Z1039,(R (R Z5711 u100 100) u107 107),Z1039,Z1039⟩,Z1831,(R u124 (R u108 Z3094 108) 124),(R Z4496 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4556 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1118,(R (R Z5773 u100 100) u106 106),Z1118,Z1118⟩,Z1960,Z3207⟩,⟨⟨(R u65 Z226 65),Z4848,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z7114,Z1254,Z1254⟩,(R u109 Z2319 109),Z3536⟩,⟨⟨(R Z404 u80 80),(R Z5426 u112 112),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u124 Z1448 124),Z7573,(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u113 Z2605 113),Z3794⟩,⟨⟨Z926,(R (R Z5572 u107 107) u112 112),Z926,Z926⟩,⟨(R u16 Z1623 16),Z7804,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R (R u56 Z2866 56) u64 64),(R (R Z4294 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4676 u107 107) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,(R (R Z5855 u107 107) u112 112),Z1146,Z1146⟩,(R (R u39 Z1999 39) u47 47),(R u124 Z3303 124)⟩,⟨⟨Z285,Z4875,Z285,Z285⟩,⟨Z1327,(R Z7237 u64 64),Z1327,Z1327⟩,(R u49 Z2497 49),Z3591⟩,⟨⟨Z512,(R Z5459 u112 112),Z512,Z512⟩,⟨(R u29 Z1477 29),Z7655,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2731,Z3868⟩,⟨⟨Z972,(R Z5619 u107 107),Z972,Z972⟩,(R u49 (R u1 Z1679 1) 49),(R u124 Z2987 124),(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R Z6778 u64 64),Z1193,Z1193⟩,(R u56 Z2047 56),Z3355⟩,⟨⟨Z329,(R (R Z5330 u20 20) u100 100),Z329,Z329⟩,⟨Z1359,Z7338,Z1359,Z1359⟩,(R u113 Z2521 113),Z3671⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5497 u107 107),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1505 29),(R Z7687 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2783 u120 120),Z3990⟩,⟨⟨Z1024,(R Z5673 u106 106),Z1024,Z1024⟩,(R (R (R Z1812 u100 100) u103 103) u107 107),(R u124 Z3079 124),Z4427⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4821 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1222 u20 20),(R Z6862 u64 64),(R Z1222 u20 20),(R Z1222 u20 20)⟩,(R Z2158 u44 44),Z3473⟩,⟨⟨(R u16 Z368 16),(R (R (R Z5377 u20 20) u100 100) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1409,(R Z7511 u64 64),Z1409,Z1409⟩,(R u113 Z2555 113),Z3722⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z7742,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R (R Z2836 u103 103) u120 120),(R Z4028 u107 107)⟩,⟨⟨(R u29 Z1044 29),(R Z5719 u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 (R u39 Z1873 39) 45),(R u124 (R u108 Z3098 108) 124),(R Z4516 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4599 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,(R (R Z5797 u106 106) u112 112),Z1127,Z1127⟩,Z1966,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z247,(R Z4853 u107 107),Z247,Z247⟩,⟨(R u93 Z1287 93),(R Z7144 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2331 45),Z3543⟩,⟨⟨(R u65 Z434 65),(R Z5433 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1453 76),(R Z7611 u64 64),(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R u113 Z2615 113),Z3823⟩,⟨⟨Z932,Z5586,Z932,Z932⟩,⟨Z1643,(R Z7817 u64 64),Z1643,Z1643⟩,(R u113 Z2927 113),Z4314⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4704 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1155,Z6123,Z1155,Z1155⟩,(R u56 (R u39 Z2033 39) 56),Z3320⟩,⟨⟨(R u78 Z290 78),(R (R Z4889 u107 107) u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1332,(R Z7247 u64 64),Z1332,Z1332⟩,(R u113 Z2508 113),Z3614⟩,⟨⟨(R Z536 u12 12),(R (R Z5466 u100 100) u106 106),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),Z7662,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u56 Z2749 56),Z3876⟩,⟨⟨Z983,(R (R Z5633 u106 106) u112 112),Z983,Z983⟩,(R u113 (R u65 Z1705 65) 113),Z3016,Z4364⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4806 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1200,Z6824,Z1200,Z1200⟩,(R (R (R Z2079 u100 100) u103 103) u120 120),Z3395⟩,⟨⟨(R Z349 u103 103),(R (R Z5342 u20 20) u100 100),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1369,Z7359,Z1369,Z1369⟩,(R u49 Z2525 49),Z3677⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z5510,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1528 93),Z7694,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2787,Z3998⟩,⟨⟨Z1028,Z5679,Z1028,Z1028⟩,(R (R Z1817 u103 103) u107 107),(R u124 (R u108 Z3084 108) 124),(R Z4450 u112 112)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4828 u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1232,(R Z6882 u64 64),Z1232,Z1232⟩,Z2205,Z3495⟩,⟨⟨Z380,(R (R (R Z5398 u20 20) u106 106) u112 112),Z380,Z380⟩,⟨Z1414,(R Z7530 u64 64),Z1414,Z1414⟩,Z2575,Z3738⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5541,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z7761,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u56 Z2843 56),Z4042⟩,⟨⟨(R u93 Z1076 93),(R (R Z5732 u106 106) u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z1906 109),(R u109 (R u93 Z3141 93) 109),(R Z4527 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4614,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1133,(R Z5805 u107 107),Z1133,Z1133⟩,Z1975,Z3246⟩,⟨⟨Z266,(R Z4859 u100 100),Z266,Z266⟩,⟨Z1304,Z7150,Z1304,Z1304⟩,(R u45 Z2337 45),Z3569⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z5442,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u124 Z1457 124),Z7638,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R (R Z2652 u20 20) u60 60),Z3830⟩,⟨⟨(R Z957 u20 20),Z5599,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1654,(R Z7845 u64 64),Z1654,Z1654⟩,Z2946,Z4325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4730,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1169,Z6156,Z1169,Z1169⟩,(R u56 (R u39 Z2038 39) 56),Z3328⟩,⟨⟨Z300,(R Z4897 u112 112),Z300,Z300⟩,⟨Z1347,Z7284,Z1347,Z1347⟩,(R u113 Z2512 113),Z3632⟩,⟨⟨(R u76 Z593 76),(R Z5474 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1490 93),Z7674,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2769,Z3880⟩,⟨⟨Z988,(R Z5653 u100 100),Z988,Z988⟩,Z1735,(R Z3021 u60 60),Z4378⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4812,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 Z1205 56),Z6833,(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u45 Z2084 45),Z3418⟩,⟨⟨Z353,(R (R Z5358 u20 20) u112 112),Z353,Z353⟩,⟨Z1383,Z7390,Z1383,Z1383⟩,(R u49 Z2530 49),Z3688⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z5519,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z7707,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u56 (R u39 Z2795 39) 56),Z4006⟩,⟨⟨Z1034,(R Z5701 u112 112),Z1034,Z1034⟩,Z1824,(R u124 Z3089 124),Z4466⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4833 u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1239,(R Z7030 u64 64),Z1239,Z1239⟩,(R (R Z2212 u44 44) u47 47),Z3501⟩,⟨⟨Z386,(R Z5417 u20 20),Z386,Z386⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z7541,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,(R u49 Z2579 49),Z3758⟩,⟨⟨(R Z904 u20 20),(R Z5549 u100 100),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1580 93),Z7770,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u56 Z2850 56),Z4047⟩,⟨⟨Z1091,(R Z5741 u107 107),Z1091,Z1091⟩,Z1931,Z3158,(R Z4534 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20783 ok20783)
