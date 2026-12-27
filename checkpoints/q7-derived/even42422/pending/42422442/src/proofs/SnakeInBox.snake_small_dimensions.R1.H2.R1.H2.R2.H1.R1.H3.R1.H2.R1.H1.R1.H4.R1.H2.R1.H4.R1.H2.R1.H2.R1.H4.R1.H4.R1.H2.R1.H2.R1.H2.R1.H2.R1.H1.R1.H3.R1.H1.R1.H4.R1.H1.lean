import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s25237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105563317338136) (lf 57349) (lf 57349)) (node (lf 97318390243469) (lf 747682759824424974) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124496039062568972) (lf 8560262105793049591822) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1657386792662138928)) (node (node (lf 110511187370117) (lf 123158187999296) (lf 110511187370117) (lf 110511187370117)) (node (lf 29140480991253) (lf 891802896575283236) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 7305793459875714990136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986815065)) (node (node (lf 810733704834072708) (lf 123156980039726) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516147) (lf 1130534360702631992) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 1153056760375722092) (lf 8523620447) (lf 8523620447)) (lf 3514795)) (node (node (lf 990895282651873428) (lf 8855446073854818779212) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 869299194305118384) (lf 1130537662861443182) (lf 869299194305118384) (lf 869299194305118384)) (lf 15638257831) (lf 3440973))) (node (node (node (lf 4630585349) (lf 131951865233436) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 698140415546802196) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827015) (lf 7969876226739257507860) (lf 1827015) (lf 1827015)) (lf 141303419314353)) (node (node (lf 42334217674763) (lf 139654889193596) (lf 42334217674763) (lf 42334217674763)) (node (lf 134702322458773) (lf 1130500274633703462) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 9076861034940148318264) (lf 6510288969) (lf 6510288969)) (lf 2056435)) (node (node (lf 963870386017198226) (lf 117660629778496) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1400987) (lf 1130537660042870852) (lf 1400987) (lf 1400987)) (lf 17248821469) (lf 3490077)) (node (node (lf 1315079681447600132) (lf 792718755695558664) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1468229558448218118) (lf 7969669054559328321544) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 7449976939) (lf 3473761))) (node (node (node (lf 13221798021) (lf 98967589650476) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651726) (lf 1130533258775068692) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16175079625) (lf 1153029266813255702) (lf 16175079625) (lf 16175079625)) (lf 958517)) (node (node (lf 918828892453707908) (lf 9371810764144247308312) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015777091751) (lf 1130538757541249062) (lf 105015777091751) (lf 105015777091751)) (node (lf 778315) (lf 9003074065242245660740) (lf 778315) (lf 778315)) (lf 14093884496544902398014)) (node (node (lf 48929945329673) (lf 139654083887216) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058221) (lf 1130538759688732742) (lf 12685058221) (lf 12685058221)) (lf 7852597349) (lf 3359023)) (node (node (lf 10847144912193109417990) (lf 1130537656016338952) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259986953) (lf 8707836055084459556872) (lf 57729259986953) (lf 57729259986953)) (lf 139104396091565) (lf 3342703))) (node (node (node (lf 10134610055) (lf 100067638165556) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607917) (lf 1044920335768289302) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308438262711091220) (lf 8560262118987189125158) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 69826975031351)) (node (node (lf 1946329107) (lf 8855301932278463594524) (lf 1946329107) (lf 1946329107)) (node (lf 1515577) (lf 1130534360165761072) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 1153049062452035672) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224686273)) (node (node (lf 972861642219094152) (lf 9371864822732938641460) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1040447) (lf 1099005862830047336) (lf 1040447) (lf 1040447)) (lf 16443547813) (lf 3522875)) (node (node (lf 1053937981860438154) (lf 1130511268005314572) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13490495625) (lf 7969876222341210996748) (lf 13490495625) (lf 13490495625)) (lf 16175194343) (lf 3441021)))) (node (node (node (node (lf 1161938600137375748) (lf 131951596797976) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 103915460010125) (lf 1130512367651176462) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980237) (lf 9076861011850404134926) (lf 13758980237) (lf 13758980237)) (lf 16175194349)) (node (node (lf 900803497552822404) (lf 112163608428616) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325255864341) (lf 1044925283906158628) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 1153029269094957112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7852597305)) (node (node (lf 3691175955) (lf 100067638165556) (lf 3691175955) (lf 3691175955)) (node (lf 1564861) (lf 140754334187576) (lf 1564861) (lf 1564861)) (lf 1040479) (lf 3260681)) (node (node (lf 778255) (lf 698134917183275016) (lf 778255) (lf 778255)) (node (lf 1153027620096901296) (lf 140754334629998) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16577781959) (lf 3391829))) (node (node (node (lf 2483200005) (lf 1425454) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122169870) (lf 792718756500865044) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040681615) (lf 7969885233938512265236) (lf 16040681615) (lf 16040681615)) (lf 7986913395)) (node (node (lf 9887797121270128132100) (lf 8264843990133075312664) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002839869819446395028) (lf 891803996086911014) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 8707755023276515573828) (lf 123709622509721) (lf 123709622509721)) (lf 14020088513050675347516)) (node (node (lf 1253401) (lf 139650862661696) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 140754334285892) (lf 4362575925) (lf 4362575925)) (lf 876645) (lf 3227941)) (node (node (lf 99517413499013) (lf 1130511267736879112) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 7969822176946659196936) (lf 15503794375) (lf 15503794375)) (lf 1941613) (lf 3195235))) (node (node (node (lf 1543577607) (lf 112161729380396) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622125) (lf 1130538756333289492) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309215443) (lf 9002983967960930648086) (lf 16309215443) (lf 16309215443)) (lf 138554908754148)) (node (node (lf 11745222791) (lf 112160655638556) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 1130504673351368752) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 8560262136579375169606) (lf 1810643) (lf 1810643)) (lf 141304358887647)) (node (node (lf 48932092846089) (lf 7527082324569524437036) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091053) (lf 1130531064315183192) (lf 16980091053) (lf 16980091053)) (lf 7315693605) (lf 3244337)) (node (node (lf 127005875298439) (lf 140754333794312) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745161) (lf 9076842994153359736840) (lf 57730333745161) (lf 57730333745161)) (lf 9298240007368016167084) (lf 3482023))) (node (node (node (lf 13355901063) (lf 131953475846196) (lf 13355901063) (lf 13355901063)) (node (lf 131954281685166) (lf 1071941933532561430) (lf 131954281685166) (lf 131954281685166)) (node (lf 65426780905495) (lf 9076861025044543668262) (lf 65426780905495) (lf 65426780905495)) (lf 140204310323415)) (node (node (lf 83417800140907063963435012) (lf 9371864809538799108124) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655833) (lf 1130538758212337712) (lf 3825655833) (lf 3825655833)) (node (lf 761933) (lf 9076897081329353392216) (lf 761933) (lf 761933)) (lf 1157564759124345024)) (node (node (lf 1286299) (lf 8265006136212335362102) (lf 1286299) (lf 1286299)) (node (lf 12819292335) (lf 140753058881640) (lf 12819292335) (lf 12819292335)) (lf 7449944167) (lf 3473729)) (node (node (lf 59926672416805) (lf 1130522263121756172) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638143177) (lf 8560262104693537964044) (lf 15638143177) (lf 15638143177)) (lf 16175194287) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 94568469331996) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 1130531059349127182) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906480325) (lf 7231871355800711905300) (lf 15906480325) (lf 15906480325)) (lf 17248952559)) (node (node (lf 2885804043) (lf 131955086458956) (lf 2885804043) (lf 2885804043)) (node (lf 134702322573477) (lf 1071946881670430756) (lf 134702322573477) (lf 134702322573477)) (node (lf 729175) (lf 1153030368606601272) (lf 729175) (lf 729175)) (lf 1693418338862825528)) (node (node (lf 100615582834835) (lf 139650057355316) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 1130522266879852612) (lf 2056381) (lf 2056381)) (lf 1827031) (lf 3195149)) (node (node (lf 237593) (lf 698139315229851656) (lf 237593) (lf 237593)) (node (lf 125907571875973) (lf 140753998405750) (lf 125907571875973) (lf 125907571875973)) (lf 7584161865) (lf 3359067))) (node (node (node (lf 10000343173) (lf 1638472) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221927) (lf 882790749048438804) (lf 131403519221927) (lf 131403519221927)) (node (lf 1843405) (lf 9076770943156391444500) (lf 1843405) (lf 1843405)) (lf 16443662515)) (node (node (lf 112710479093893) (lf 112160387203096) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772796967) (lf 1044926383417786406) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159866687640) (lf 9002983993249698086980) (lf 123159866687640) (lf 123159866687640)) (lf 141304224719037)) (node (node (lf 3825410071) (lf 131954818023496) (lf 3825410071) (lf 3825410071)) (node (lf 4094074909) (lf 1130531063107223622) (lf 4094074909) (lf 4094074909)) (lf 1925349) (lf 3227943)) (node (node (lf 125356406571173) (lf 1130522262853320712) (lf 125356406571173) (lf 125356406571173)) (node (lf 14430036103) (lf 8560172030501967134728) (lf 14430036103) (lf 14430036103)) (lf 68726792233005) (lf 3211625))) (node (node (node (lf 4764852231) (lf 139649520484396) (lf 4764852231) (lf 4764852231)) (node (lf 1369129474381430828) (lf 792718756635082774) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7852466245) (lf 1153049058022850582) (lf 7852466245) (lf 7852466245)) (lf 138554908639412)) (node (node (lf 10134659219) (lf 6641602571436743295004) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 1130512369932877872) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 8707908146763358076998) (lf 1827027) (lf 1827027)) (lf 9408965512754617893054)) (node (node (lf 101715094462601) (lf 7527172396562072010796) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592303) (lf 1130534362850115672) (lf 4362592303) (lf 4362592303)) (lf 15906709733) (lf 3408183)) (node (node (lf 126456052375686) (lf 1130485979237498892) (lf 126456052375686) (lf 126456052375686)) (node (lf 110514274869385) (lf 1153051256106614792) (lf 110514274869385) (lf 110514274869385)) (lf 9298240007367613317292) (lf 3424633))) (node (node (node (lf 40133852209159) (lf 109963377180726) (lf 40133852209159) (lf 40133852209159)) (node (lf 3557187603) (lf 140747891458070) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415315) (lf 7969885249331675054128) (lf 135804250415315) (lf 135804250415315)) (lf 1144050111280365750)) (node (node (lf 86321931657349) (lf 112161729380396) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719541) (lf 1130511270958104632) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369885) (lf 9076861061328427384936) (lf 8389369885) (lf 8389369885)) (lf 3162371)) (node (node (lf 1946329101) (lf 9298059838636526469184) (lf 1946329101) (lf 1946329101)) (node (lf 1581121) (lf 1099008061853302892) (lf 1581121) (lf 1581121)) (lf 7449927751) (lf 3293509)) (node (node (lf 90673421238059478307651596) (lf 1130533258238197772) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262138234951729288) (lf 9076861010750892507148) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9372026984762366017710) (lf 3506559)))) (node (node (node (node (lf 1089541) (lf 105563585773596) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 1098963530759962638) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 7305739396888977145876) (lf 130305886822541) (lf 130305886822541)) (lf 16175177961)) (node (node (lf 11476787339) (lf 138553498501216) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025317) (lf 1130538757407031332) (lf 134702591025317) (lf 134702591025317)) (node (lf 794713) (lf 9003056044246666379320) (lf 794713) (lf 794713)) (lf 1024123)) (node (node (lf 118209782161559) (lf 131953610063926) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056383) (lf 1130533261996294212) (lf 2056383) (lf 2056383)) (lf 1585320401457348696) (lf 3522835)) (node (node (lf 794649) (lf 738675560167014408) (lf 794649) (lf 794649)) (node (lf 125357748953220) (lf 6789068426640514777096) (lf 125357748953220) (lf 125357748953220)) (lf 1080992019110461640) (lf 3318163))) (node (node (node (lf 11074117765) (lf 1966192) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 1130522263658627092) (lf 131403384938639) (lf 131403384938639)) (node (lf 1974497) (lf 9076861015148939018260) (lf 1974497) (lf 1974497)) (lf 9224480056519836713138)) (node (node (lf 918820095354028164) (lf 7379517368183718068248) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424633159703) (lf 1071947981182058534) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 8781695121958818873412) (lf 778333) (lf 778333)) (lf 2089087)) (node (node (lf 1677893641) (lf 138552156323916) (lf 1677893641) (lf 1677893641)) (node (lf 12953559221) (lf 1130534361642156102) (lf 12953559221) (lf 12953559221)) (lf 1990891) (lf 3375405)) (node (node (lf 1324087980348203014) (lf 1130533257969762312) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 57729259987013) (lf 8560181037701221892104) (lf 57729259987013) (lf 57729259987013)) (lf 139104127639725) (lf 3244397))) (node (node (node (lf 9597689991) (lf 112161863598126) (lf 9597689991) (lf 9597689991)) (node (lf 1369155863667154988) (lf 1130511268676403222) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12544308438262711205956) (lf 9003074047650059616292) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 8523800631)) (node (node (lf 7748434236364146507923) (lf 7084369465202851627036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1130531061630828592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 1153051260267364422) (lf 2056403) (lf 2056403)) (lf 141304358904033)) (node (node (lf 119307280490633) (lf 8855337970971087274030) (lf 119307280490633) (lf 119307280490633)) (node (lf 516151) (lf 1062977065811017832) (lf 516151) (lf 516151)) (lf 16443613413) (lf 3359035)) (node (node (lf 11745468587) (lf 792718755963994124) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 8707538819708075819020) (lf 128107668906183) (lf 128107668906183)) (lf 13503521126143666995246) (lf 3219847))) (node (node (node (lf 9740205143286557491204) (lf 138550679928886) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308953267) (lf 1130500274499485732) (lf 16308953267) (lf 16308953267)) (node (lf 119311441649815) (lf 9076770958549554233392) (lf 119311441649815) (lf 119311441649815)) (lf 9372058511608756486326)) (node (node (lf 6641530511650192507012) (lf 98967723868206) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105565532897460) (lf 1044936279022436408) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353229) (lf 1153056760107286632) (lf 16980353229) (lf 16980353229)) (lf 3318163)) (node (node (lf 103914386137229) (lf 9371954901322555981888) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744825) (lf 1130538762238869612) (lf 141300197744825) (lf 141300197744825)) (lf 6912794663) (lf 3227975)) (node (node (lf 130304007577771) (lf 140747891376140) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 7969876223440722624526) (lf 59928551710789) (lf 59928551710789)) (lf 62129856913457) (lf 94568200896536))))) (node (node (node (node (node (lf 90117) (lf 112160387203096) (lf 90117) (lf 90117)) (node (lf 130304007577765) (lf 792718756098211854) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124504285601153036) (lf 8707836058382994440206) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1657386792527921200)) (node (node (lf 83572078723204) (lf 131954281152576) (lf 83572078723204) (lf 83572078723204)) (node (lf 33538930286629) (lf 1130512369127571492) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 7969876246530466807864) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986815033)) (node (node (lf 810733705035423876) (lf 131953073193006) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 516139) (lf 1098979474550980664) (lf 516139) (lf 516139)) (node (lf 794719) (lf 1153056760912593012) (lf 794719) (lf 794719)) (lf 3178761)) (node (node (lf 990895282651873420) (lf 9371954913417183887446) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151800) (lf 1108016360619688046) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577847527) (lf 3457357))) (node (node (node (lf 1409392645) (lf 138548935098396) (lf 1409392645) (lf 1409392645)) (node (lf 34637770711055) (lf 738675560972320788) (lf 34637770711055) (lf 34637770711055)) (node (lf 1958087) (lf 8560172037099036901396) (lf 1958087) (lf 1958087)) (lf 16175145137)) (node (node (lf 42334217805837) (lf 6346382606463792283672) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 1130504672680280102) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288921) (lf 9076897063737167347768) (lf 6510288921) (lf 6510288921)) (lf 2056427)) (node (node (lf 7896026202252887867526) (lf 123158187999296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056363) (lf 1107993270875504708) (lf 2056363) (lf 2056363)) (lf 17248821465) (lf 3359007)) (node (node (lf 1315106069726666756) (lf 1130500272620437512) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12027736550504451858438) (lf 8707538817509052563464) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040960235) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 100067101294636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959783715618958) (lf 1071941933398343700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131956429390024) (lf 7969885235038023893014) (lf 131956429390024) (lf 131956429390024)) (lf 8389566517)) (node (node (lf 1171471) (lf 95667980976156) (lf 1171471) (lf 1171471)) (node (lf 135802505339063) (lf 140748629696550) (lf 135802505339063) (lf 135802505339063)) (node (lf 680011) (lf 9076861041537218084932) (lf 680011) (lf 680011)) (lf 14093884496544365527102)) (node (node (lf 3825410057) (lf 139654889193596) (lf 3825410057) (lf 3825410057)) (node (lf 12685058205) (lf 140750777180230) (lf 12685058205) (lf 12685058205)) (lf 7047258181) (lf 3457327)) (node (node (lf 100617059360903) (lf 1107970729612066824) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745221) (lf 9076770936559321677832) (lf 57730333745221) (lf 57730333745221)) (lf 132507057627309) (lf 3375473))) (node (node (node (lf 11208351879) (lf 105565196386356) (lf 11208351879) (lf 11208351879)) (node (lf 1080969475564880044) (lf 1130531059885998102) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 9076770953051996094502) (lf 1761367) (lf 1761367)) (lf 140204310421719)) (node (node (lf 1946361877) (lf 9298023790048298139676) (lf 1946361877) (lf 1946361877)) (node (lf 35737953558581) (lf 1098975076504469552) (lf 35737953558581) (lf 35737953558581)) (node (lf 794717) (lf 9003074076237361938520) (lf 794717) (lf 794717)) (lf 141304224555201)) (node (node (lf 972878684850667668) (lf 9298167918430513791028) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575607) (lf 1130537662458789992) (lf 12953575607) (lf 12953575607)) (lf 15369543845) (lf 3350935)) (node (node (lf 1417261) (lf 891797947766325260) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 8560172032700990390284) (lf 128107668906181) (lf 128107668906181)) (lf 132507192058031) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 138548666662936) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 972862741193359374) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 7969669061156398088212) (lf 112713566560397) (lf 112713566560397)) (lf 141303419363561)) (node (node (lf 109961364447366) (lf 117661166649416) (lf 109961364447366) (lf 109961364447366)) (node (lf 64324987297813) (lf 1130531060825522212) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 7969885253729721565240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7852466233)) (node (node (lf 5838659603) (lf 109963242962996) (lf 5838659603) (lf 5838659603)) (node (lf 1548467) (lf 891820488761327684) (lf 1548467) (lf 1548467)) (lf 15101321431) (lf 3293449)) (node (node (lf 4228046863) (lf 1130480481410842632) (lf 4228046863) (lf 4228046863)) (node (lf 1613893) (lf 1130538762775740532) (lf 1613893) (lf 1613893)) (lf 16577781927) (lf 3424597))) (node (node (node (lf 4630683653) (lf 1474612) (lf 4630683653) (lf 4630683653)) (node (lf 97318524510375) (lf 1130500273425743892) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040648847) (lf 8560181044298291658772) (lf 16040648847) (lf 16040648847)) (lf 7986896979)) (node (node (lf 95118293049483) (lf 9371648634557661675544) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857884217955877012) (lf 1130512369261789222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441666201) (lf 1153030369411907652) (lf 119311441666201) (lf 119311441666201)) (lf 14020088513050675216444)) (node (node (lf 1677910037) (lf 112163608428616) (lf 1677910037) (lf 1677910037)) (node (lf 4362575917) (lf 972886381565771846) (lf 4362575917) (lf 4362575917)) (lf 876647) (lf 3309861)) (node (node (lf 125906229502117) (lf 891797947497889800) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512007) (lf 8707691939896383438856) (lf 13490512007) (lf 13490512007)) (lf 68727060930637) (lf 3309923))) (node (node (node (lf 2617319431) (lf 123156845821996) (lf 2617319431) (lf 2617319431)) (node (lf 62125695688749) (lf 140754333892628) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 9076770944255903072278) (lf 14430134419) (lf 14430134419)) (lf 1135041812513980596)) (node (node (lf 95667109314694) (lf 123155772080156) (lf 95667109314694) (lf 95667109314694)) (node (lf 100617327796375) (lf 882802294390292528) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 8707836089169320017990) (lf 1810635) (lf 1810635)) (lf 9445881521099734106334)) (node (node (lf 84122774184073) (lf 7527136367765052981292) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091037) (lf 1062968269717995608) (lf 16980091037) (lf 16980091037)) (lf 7852564549) (lf 3309873)) (node (node (lf 100067236438150) (lf 698136016963354636) (lf 100067236438150) (lf 100067236438150)) (node (lf 13490512069) (lf 1153049057083326472) (lf 13490512069) (lf 13490512069)) (lf 8855504637150434525356) (lf 3506545))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (node (lf 131954281685164) (lf 1130534358420930582) (lf 131954281685164) (lf 131954281685164)) (node (lf 103367511432038939215151174) (lf 7305793455477668479024) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204310192311)) (node (node (lf 86321931657363) (lf 95669054717996) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543157) (lf 140749300785200) (lf 4362543157) (lf 4362543157)) (node (lf 1024093) (lf 1153055659521900632) (lf 1024093) (lf 1024093)) (lf 1157564759124213952)) (node (node (lf 1269907) (lf 9371810780636921724982) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 140754334580840) (lf 17114325175) (lf 17114325175)) (lf 7986815079) (lf 3547567)) (node (node (lf 59926672416781) (lf 1044920335097200652) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564270217) (lf 8707836057283482812428) (lf 14564270217) (lf 14564270217)) (lf 17114718443) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 95667980976156) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486540) (lf 1062934733740933134) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758931085) (lf 7969741118750436147220) (lf 13758931085) (lf 13758931085)) (lf 141303419363505)) (node (node (lf 9597722763) (lf 138552156323916) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 1098968479434702884) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288983) (lf 8560262128882793775160) (lf 6510288983) (lf 6510288983)) (lf 1693418338862694456)) (node (node (lf 118207768879251) (lf 109963377180726) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 1044942876092203076) (lf 1564851) (lf 1564851)) (lf 17114587351) (lf 3244301)) (node (node (lf 532509) (lf 1130484879457419272) (lf 532509) (lf 532509)) (node (lf 125358017413317) (lf 140754334695542) (lf 125358017413317) (lf 125358017413317)) (lf 13282160193960349040712) (lf 3391835))) (node (node (node (lf 11074084997) (lf 1671244) (lf 11074084997) (lf 11074084997)) (node (lf 96218744414351) (lf 891797948303196180) (lf 96218744414351) (lf 96218744414351)) (node (lf 1974477) (lf 9003056024455457079316) (lf 1974477) (lf 1974477)) (lf 16577880275)) (node (node (lf 112711552835717) (lf 7084324427007554584600) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 1130531060959739942) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311374549144) (lf 9076770969544670511172) (lf 119311374549144) (lf 119311374549144)) (lf 9445872513900345000124)) (node (node (lf 5972893719) (lf 138551887888456) (lf 5972893719) (lf 5972893719)) (node (lf 8389107765) (lf 1062958374113345606) (lf 8389107765) (lf 8389107765)) (lf 1990885) (lf 3260711)) (node (node (lf 125355869642884) (lf 1044920334828765192) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035945575462789254) (lf 8707745983091911983112) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 110016382146554406048989228) (lf 3309929))) (node (node (node (lf 2617434119) (lf 98967723868206) (lf 2617434119) (lf 2617434119)) (node (lf 11216124835161333678124) (lf 1130500273559961622) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5973254165) (lf 9076861016248450646038) (lf 5973254165) (lf 5973254165)) (lf 2023543)) (node (node (lf 12013707411) (lf 7084324429206577840156) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 972874286937866288) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 9003056051943247773766) (lf 2056415) (lf 2056415)) (lf 141304359002353)) (node (node (lf 119307280507017) (lf 8265060173910305767468) (lf 119307280507017) (lf 119307280507017)) (node (lf 532543) (lf 1130537661385048152) (lf 532543) (lf 532543)) (lf 16443580645) (lf 3424567)) (node (node (lf 1035927981531652230) (lf 738675560435449868) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564270279) (lf 8559928838321111941132) (lf 14564270279) (lf 14564270279)) (lf 1957999) (lf 3449251))) (node (node (node (lf 1188963496369373188) (lf 112162400469046) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12282405043) (lf 140754333909014) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 8560181059691454447664) (lf 119311441748119) (lf 119311441748119)) (lf 1144050111280234678)) (node (node (lf 99516339658901) (lf 117659287601196) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107974297) (lf 891813891691561016) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305037) (lf 1153051262549065832) (lf 15101305037) (lf 15101305037)) (lf 3187075)) (node (node (lf 4093878285) (lf 8265060184905422045248) (lf 4093878285) (lf 4093878285)) (node (lf 4362543153) (lf 1130537662727225452) (lf 4362543153) (lf 4362543153)) (lf 7449927719) (lf 3342661)) (node (node (lf 90673421238057828838834188) (lf 1071941932861472780) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679563) (lf 1153051256375050252) (lf 1679563) (lf 1679563)) (lf 1974385) (lf 3539327)))) (node (node (node (node (lf 872488965) (lf 109961632350236) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 1107970730014720014) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 7969822183543728963604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17248952557)) (node (node (lf 7453250302387237781643) (lf 139653010145376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 140748495478820) (lf 134702591025301) (lf 134702591025301)) (node (lf 729161) (lf 9076843020541638803512) (lf 729161) (lf 729161)) (lf 1040507)) (node (node (lf 118209782145159) (lf 138550679928886) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 1071964473856475204) (lf 1466539) (lf 1466539)) (lf 15101321433) (lf 3293461)) (node (node (lf 794689) (lf 1130493675550572552) (lf 794689) (lf 794689)) (node (lf 125358017388676) (lf 7969660047360073564168) (lf 125358017388676) (lf 125358017388676)) (lf 128108541542600) (lf 3375457))) (node (node (node (lf 13221601413) (lf 2064508) (lf 13221601413) (lf 13221601413)) (node (lf 7010555477762724118670) (lf 1044920335634071572) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101173961) (lf 1153055654958497812) (lf 15101173961) (lf 15101173961)) (lf 2007157)) (node (node (lf 918828891447050372) (lf 7896071238244798824472) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 1130534359494672422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 9003056050843736145988) (lf 761939) (lf 761939)) (lf 69826975227999)) (node (node (lf 3825410069) (lf 139652339056726) (lf 3825410069) (lf 3825410069)) (node (lf 12953559213) (lf 1098987171132375110) (lf 12953559213) (lf 12953559213)) (lf 133056612319460) (lf 3391789)) (node (node (lf 1324114369164197927) (lf 1071941932593037320) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 40136939708425) (lf 8707754990291166740488) (lf 40136939708425) (lf 40136939708425)) (lf 139104396091621) (lf 3162479))) (node (node (node (lf 10134560903) (lf 123156980039726) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783085) (lf 891797948437413910) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544200349672228290580) (lf 9076861023945032040484) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 7986667575)) (node (node (lf 1220629) (lf 7527136358968959959068) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1062946279485440048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728667) (lf 8707908156658962727000) (lf 1728667) (lf 1728667)) (lf 141304358904001)) (node (node (lf 119309428007061) (lf 7527091336166825705524) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523341879) (lf 1130533264412213352) (lf 8523341879) (lf 8523341879)) (lf 15906676933) (lf 3391803)) (node (node (lf 11611234443) (lf 1130500272888872972) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 8560027917512914272268) (lf 128106595147913) (lf 128106595147913)) (lf 13503584177088541573166) (lf 3375485))) (node (node (node (lf 1188989885655097350) (lf 139650191573046) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1089971177462849682) (lf 828752501791981604) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804250415255) (lf 1153040263674527792) (lf 135804250415255) (lf 135804250415255)) (lf 7986913385)) (node (node (lf 702645114753925252) (lf 100067235512366) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717040857240) (lf 1130531062167699512) (lf 101717040857240) (lf 101717040857240)) (node (lf 14832738461) (lf 9076870070726705397868) (lf 14832738461) (lf 14832738461)) (lf 3326211)) (node (node (lf 121506572181645) (lf 9298239982621621616704) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197744817) (lf 140753327317100) (lf 141300197744817) (lf 141300197744817)) (lf 16040927463) (lf 3293511)) (node (node (lf 95119232770189) (lf 140754333827084) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 8560172033800502018062) (lf 42336231399437) (lf 42336231399437)) (lf 62129722695729) (lf 95667712540696))))) (node (node (node (node (node (lf 90119) (lf 117657945423896) (lf 90119) (lf 90119)) (node (lf 103915728511117) (lf 882790748645785614) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124504285601103884) (lf 1153040261392826382) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 132507192107241)) (node (node (lf 900803497552822404) (lf 138551351017536) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339638464533) (lf 972867689868099620) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 8560172056890246201400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986683961)) (node (node (lf 1237015) (lf 138550143057966) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 1130537659237564472) (lf 417835) (lf 417835)) (lf 8523604055) (lf 3211529)) (node (node (lf 8117414155484147122316) (lf 9372081019704308629600) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151792) (lf 1130538762373087342) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16040911047) (lf 3490125))) (node (node (node (lf 2483134469) (lf 139648446742556) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 1130493676355878932) (lf 61026049777679) (lf 61026049777679)) (node (lf 1630351) (lf 9076680871163843870740) (lf 1630351) (lf 1630351)) (lf 17248952497)) (node (node (lf 9887652997285959254020) (lf 6715317487938654404632) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9002857885867424759972) (lf 882796796832153638) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973286937) (lf 7969885260326791331908) (lf 5973286937) (lf 5973286937)) (lf 2072701)) (node (node (lf 963870386017198214) (lf 131954281152576) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 2056347) (lf 1130538759554515012) (lf 2056347) (lf 2056347)) (lf 1153045214564942040) (lf 3178789)) (node (node (lf 1315106070263537668) (lf 1130504670667014152) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1468229559387742214) (lf 1153003977105915912) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 15906726059) (lf 3514795))) (node (node (node (lf 1105927) (lf 105564659515436) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 1130534358286712852) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 8560181045397803286550) (lf 1728595) (lf 1728595)) (lf 139104664576181)) (node (node (lf 1215997189164187654) (lf 100066027552796) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101717107859607) (lf 140754334040102) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844770111562) (lf 1153051260133146692) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 141304358953199)) (node (node (lf 5972893705) (lf 6641611587432091074604) (lf 5972893705) (lf 5972893705)) (node (lf 16980091061) (lf 140754334302278) (lf 16980091061) (lf 16980091061)) (lf 7047258149) (lf 3178801)) (node (node (lf 127005875364007) (lf 1130538755527983112) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 1153040260990173192) (lf 48933166948361) (lf 48933166948361)) (lf 139104127590573) (lf 3441009))) (node (node (node (lf 13355835527) (lf 109963242962996) (lf 13355835527) (lf 13355835527)) (node (lf 131953275027628) (lf 1062934734277804054) (lf 131953275027628) (lf 131953275027628)) (node (lf 65426915254343) (lf 1153040263003439142) (lf 65426915254343) (lf 65426915254343)) (lf 140204310421687)) (node (node (lf 3556974613) (lf 9371810766343270563868) (lf 3556974613) (lf 3556974613)) (node (lf 3825655861) (lf 1130537658700693552) (lf 3825655861) (lf 3825655861)) (node (lf 6510321741) (lf 9076861052532334362712) (lf 6510321741) (lf 6510321741)) (lf 141303419248833)) (node (node (lf 972878684850667656) (lf 7379562420672666271798) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575599) (lf 1108013062084804712) (lf 12953575599) (lf 12953575599)) (lf 9003074085041038983332) (lf 3408193)) (node (node (lf 24741897609229) (lf 1130512367516958732) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 7969885229540465754124) (lf 119310502109321) (lf 119310502109321)) (lf 17114734831) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 139648178307096) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 1130522263255973902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 8707538824106122330132) (lf 130305886871693) (lf 130305886871693)) (lf 16175194345)) (node (node (lf 109961364447364) (lf 131954818023496) (lf 109961364447364) (lf 109961364447364)) (node (lf 93091568025198314593337364) (lf 1062939682415673380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 8560181064089500958776) (lf 1777753) (lf 1777753)) (lf 7047159865)) (node (node (lf 5838921751) (lf 123157382692916) (lf 5838921751) (lf 5838921751)) (node (lf 1548459) (lf 1130512371275055172) (lf 1548459) (lf 1548459)) (lf 1843423) (lf 3326217)) (node (node (lf 6375530511) (lf 698136016694919176) (lf 6375530511) (lf 6375530511)) (node (lf 5167980613) (lf 140753864188020) (lf 5167980613) (lf 5167980613)) (lf 15503777959) (lf 3424599))) (node (node (node (lf 4630814725) (lf 1490998) (lf 4630814725) (lf 4630814725)) (node (lf 105015240155303) (lf 828747553519894548) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978770662473870) (lf 1153030366190682132) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16577896691)) (node (node (lf 112710479093899) (lf 105563317338136) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424645268) (lf 972868789379727398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622395033) (lf 8560262135479863541828) (lf 123709622395033) (lf 123709622395033)) (lf 14020088513050138345532)) (node (node (lf 13745439023113) (lf 117661166649416) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389140541) (lf 1130522267014070342) (lf 8389140541) (lf 8389140541)) (lf 1594336947366314084) (lf 3162407)) (node (node (lf 125906229436549) (lf 1130512367248523272) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 7305793433487435923464) (lf 118210990497927) (lf 118210990497927)) (lf 68727060930605) (lf 3342691))) (node (node (node (lf 4764803079) (lf 131952938975276) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446959) (lf 738675561106538518) (lf 62126769446959) (lf 62126769446959)) (node (lf 133055269986450) (lf 1153040261929697302) (lf 133055269986450) (lf 133055269986450)) (lf 138554908754100)) (node (node (lf 1543675923) (lf 131951865233436) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 1130511270421233712) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 9002983994349209714758) (lf 2056413) (lf 2056413)) (lf 9445881521099733975230)) (node (node (lf 101715094462613) (lf 8265006130714777223212) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 1130533263338471512) (lf 1564735) (lf 1564735)) (lf 7852564517) (lf 3391797)) (node (node (lf 126456052433063) (lf 698139315498287116) (lf 126456052433063) (lf 126456052433063)) (node (lf 119310502125765) (lf 9003074032256896827400) (lf 119310502125765) (lf 119310502125765)) (lf 9298240007368015970476) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 139650057355316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 1130537656955863062) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 7969876242132420296752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135805189939383)) (node (node (lf 99516071190675) (lf 98967589650476) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 140754334122032) (lf 3825639449) (lf 3825639449)) (node (lf 8389369933) (lf 1153056759033544792) (lf 8389369933) (lf 8389369933)) (lf 1157564758318907584)) (node (node (lf 1269899) (lf 9371954895824997842998) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 1071986464089030764) (lf 17114325167) (lf 17114325167)) (lf 7047274567) (lf 3195205)) (node (node (lf 59926403915789) (lf 1130531059214909452) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012041) (lf 9076770938758344933388) (lf 15638012041) (lf 15638012041)) (lf 16040911023) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 98966515908636) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 1071941932995690510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906480269) (lf 8560036929110215540756) (lf 15906480269) (lf 15906480269)) (lf 16175194289)) (node (node (lf 11476770955) (lf 139651667968076) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 1130537657895387172) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401673) (lf 9002983986652628320312) (lf 5973401673) (lf 5973401673)) (lf 1693418338057388088)) (node (node (lf 100615582834823) (lf 117659958689846) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564843) (lf 1130531062973005892) (lf 1564843) (lf 1564843)) (lf 2089183) (lf 3162383)) (node (node (lf 794653) (lf 698140414741495816) (lf 794653) (lf 794653)) (node (lf 112163609419908) (lf 8707502788712033533960) (lf 112163609419908) (lf 112163609419908)) (lf 1080992019110461640) (lf 3490139))) (node (node (node (lf 13221568645) (lf 1753174) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971431) (lf 1130512368053829652) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843401) (lf 9076843000750429503508) (lf 1843401) (lf 1843401)) (lf 16577880243)) (node (node (lf 112711552966797) (lf 8264916047727113371672) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508519) (lf 1062940781927301158) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008925627905540248) (lf 1153040265016705092) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 9445872513899808129212)) (node (node (lf 31337759301641) (lf 139651399532616) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107757) (lf 1130533262130511942) (lf 8389107757) (lf 8389107757)) (lf 1925351) (lf 3309863)) (node (node (lf 125356406513796) (lf 1130531058946473992) (lf 125356406513796) (lf 125356406513796)) (node (lf 1646665) (lf 1153029265873731592) (lf 1646665) (lf 1646665)) (lf 139104396091627) (lf 3342697))) (node (node (node (lf 4764917767) (lf 100067235512366) (lf 4764917767) (lf 4764917767)) (node (lf 1369155862660497452) (lf 1130504671606538262) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 7852466197) (lf 8560172045895129923620) (lf 7852466197) (lf 7852466197)) (lf 8523800691)) (node (node (lf 14161191059) (lf 7527046286976412385308) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1130522265537675312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 1153049061244076102) (lf 1826971) (lf 1826971)) (lf 141304359002337)) (node (node (lf 119309428007063) (lf 8855446056262632734764) (lf 119309428007063) (lf 119309428007063)) (node (lf 8523358271) (lf 1130538760896692312) (lf 8523358271) (lf 8523358271)) (lf 15638241477) (lf 3522871)) (node (node (lf 1400875) (lf 1130493675819008012) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 8707502790911056789516) (lf 15638012103) (lf 15638012103)) (lf 69826572574823) (lf 3539321))) (node (node (node (lf 9740205143286557491204) (lf 123157516910646) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148170899) (lf 747687708499165220) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 8560262124484747264048) (lf 122610110881991) (lf 122610110881991)) (lf 1112522164304265398)) (node (node (lf 99516071190661) (lf 123156845821996) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719513) (lf 1130512370469748792) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980386013) (lf 9076897090125446414440) (lf 16980386013) (lf 16980386013)) (lf 3195139)) (node (node (lf 33537050976269) (lf 9298077853035035983936) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568176) (lf 1108015261108060268) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7986798663) (lf 3162439)) (node (node (lf 97318390292645) (lf 1098963530625744908) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663115) (lf 7305739393590442262542) (lf 1663115) (lf 1663115)) (lf 62129856946281) (lf 85772107743256)))) (node (node (node (node (lf 1409359877) (lf 112160655638556) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060967) (lf 140747891392526) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663175) (lf 8560117993903508357140) (lf 1663175) (lf 1663175)) (lf 16175177905)) (node (node (lf 1155085) (lf 138554572243056) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 140754334023716) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973286937) (lf 1153049060304551992) (lf 5973286937) (lf 5973286937)) (lf 2072827)) (node (node (lf 819738705199775878) (lf 139650191573046) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1466523) (lf 1130534361507938372) (lf 1466523) (lf 1466523)) (lf 17248821471) (lf 3162391)) (node (node (lf 6509797401) (lf 747682759421771784) (lf 6509797401) (lf 6509797401)) (node (lf 1630279) (lf 8707529810309797806088) (lf 1630279) (lf 1630279)) (lf 131957033582792) (lf 3408225))) (node (node (node (lf 11074183301) (lf 2080894) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 1130531059751780372) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174915785) (lf 7305739397988488773654) (lf 16174915785) (lf 16174915785)) (lf 1024117)) (node (node (lf 918828892453707914) (lf 8265006119719660945432) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101717107957927) (lf 1098969578946330662) (lf 101717107957927) (lf 101717107957927)) (node (lf 761931) (lf 9076843027138708570180) (lf 761931) (lf 761931)) (lf 14093884496544902529118)) (node (node (lf 5972893717) (lf 138553498501216) (lf 5972893717) (lf 5972893717)) (node (lf 12953559197) (lf 1130537660177088582) (lf 12953559197) (lf 12953559197)) (lf 1876069) (lf 3440941)) (node (node (lf 1324114368627269638) (lf 1130534357481406472) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57730333745223) (lf 1153030365385375752) (lf 57730333745223) (lf 57730333745223)) (lf 132507057823917) (lf 3211631))) (node (node (node (lf 11208302727) (lf 131953073193006) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849709) (lf 1130512368188047382) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308438262711205908) (lf 7969876236634862157862) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 69826975260759)) (node (node (lf 15944596496403) (lf 7896071240443822080028) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651826838) (lf 1130533260654116912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 9003056061838852423768) (lf 2056395) (lf 2056395)) (lf 141304358772929)) (node (node (lf 119309428007049) (lf 7896026217641687826484) (lf 119309428007049) (lf 119309428007049)) (node (lf 516143) (lf 1071984265065775208) (lf 516143) (lf 516143)) (lf 15906676901) (lf 3473723)) (node (node (lf 15772000427) (lf 828747552983023628) (lf 15772000427) (lf 15772000427)) (node (lf 14564270277) (lf 7969822179145682452492) (lf 14564270277) (lf 14564270277)) (lf 13503584177088541540398) (lf 3391869))) (node (node (node (lf 1188989885655097348) (lf 109964048269376) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1482805) (lf 1130504672546062372) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 9003074054247129382960) (lf 118211661586583) (lf 118211661586583)) (lf 7986913369)) (node (node (lf 810733705035423890) (lf 109962840309806) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 105565532881048) (lf 1062950677531951160) (lf 105565532881048) (lf 105565532881048)) (node (lf 16980353181) (lf 9076897092324469669996) (lf 16980353181) (lf 16980353181)) (lf 3449251)) (node (node (lf 846763051944411276) (lf 9372081002112122585152) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557171377) (lf 140754334613612) (lf 106115557171377) (lf 106115557171377)) (lf 16577798375) (lf 3342663)) (node (node (lf 130303739125901) (lf 698140415144149006) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 7969885230639977381902) (lf 59928551661581) (lf 59928551661581)) (lf 1657386792662171752) (lf 98966247473176))))) (node (node (node (node (node (lf 155659) (lf 123155503644696) (lf 155659) (lf 155659)) (node (lf 130304007577741) (lf 891797947900542990) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980293) (lf 8707908115977032499214) (lf 13758980293) (lf 13758980293)) (lf 141303419363565)) (node (node (lf 109960357789828) (lf 139650862661696) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864357) (lf 1130522264732368932) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076770979996205891734) (lf 9076680890955053170744) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7852597337)) (node (node (lf 5838675991) (lf 139649654702126) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751533025017898) (lf 1130538758749208632) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 778327) (lf 3227913)) (node (node (lf 188431) (lf 129752774959212) (lf 188431) (lf 188431)) (node (lf 1153027620231119024) (lf 140753461534830) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16040911015) (lf 3375445))) (node (node (node (lf 4630618117) (lf 1409068) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169894) (lf 1130494775867523092) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1958031) (lf 1153029266679037972) (lf 1958031) (lf 1958031)) (lf 1990771)) (node (node (lf 9887797112474035109892) (lf 7084252369413516525592) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9002857885867424759956) (lf 1130511269750145062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 8560181070686570725444) (lf 123709622509769) (lf 123709622509769)) (lf 14020088513050675347548)) (node (node (lf 963870385950048390) (lf 138551351017536) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150015983770) (lf 140750642962500) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 843877) (lf 3195173)) (node (node (lf 10773348927599370608644) (lf 882790748243132424) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 14430052551) (lf 8560081958509419560968) (lf 14430052551) (lf 14430052551)) (lf 9224444023324234301610) (lf 3162467))) (node (node (node (lf 1006706695) (lf 109962706092076) (lf 1006706695) (lf 1006706695)) (node (lf 1450033) (lf 1130537656821645332) (lf 1450033) (lf 1450033)) (node (lf 712787) (lf 1153030366324899862) (lf 712787) (lf 712787)) (lf 139104664461493)) (node (node (lf 11745222795) (lf 109961632350236) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 828759098861748272) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 1153055658179723332) (lf 1827037) (lf 1827037)) (lf 141304358953151)) (node (node (lf 5973155865) (lf 9371729710346070769708) (lf 5973155865) (lf 5973155865)) (node (lf 12684992669) (lf 1044953871208480856) (lf 12684992669) (lf 12684992669)) (lf 7315693637) (lf 3211569)) (node (node (lf 127005338427527) (lf 140747891343368) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259970569) (lf 8707908112678497615880) (lf 57729259970569) (lf 57729259970569)) (lf 9298240007368016167116) (lf 3457393))) (node (node (node (lf 11208417415) (lf 112162266251316) (lf 11208417415) (lf 11208417415)) (node (lf 1080969475564880044) (lf 1130533258909286422) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106488855) (lf 9076843010646034153510) (lf 48934106488855) (lf 48934106488855)) (lf 135805995245751)) (node (node (lf 3557007381) (lf 8855355975473992138780) (lf 3557007381) (lf 3557007381)) (node (lf 4362543159) (lf 1107982275759226928) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 9076870059731589120088) (lf 8389402717) (lf 8389402717)) (lf 1157564759124345056)) (node (node (lf 972878684850651272) (lf 7527136373262611120182) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114341567) (lf 1130538761970434152) (lf 17114341567) (lf 17114341567)) (lf 1892455) (lf 3440961)) (node (node (lf 26941055082509) (lf 972862741059141644) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 8560181039900245147660) (lf 128106595131529) (lf 128106595131529)) (lf 140203907735727) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 1277980) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 1044920335231418382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832738501) (lf 1153003977911222292) (lf 14832738501) (lf 14832738501)) (lf 132507192074417)) (node (node (lf 1006739467) (lf 123158993305676) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 1130533259848810532) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288983) (lf 9002902921859335503928) (lf 6510288983) (lf 6510288983)) (lf 1693418338862825560)) (node (node (lf 84023517546404981246148614) (lf 131953475846196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548443) (lf 972885282054144068) (lf 1548443) (lf 1548443)) (lf 17114603743) (lf 3178765)) (node (node (lf 1288081174635397134) (lf 1130481580922486792) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 11953940561512800755716) (lf 140754334679156) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1908841) (lf 3490135))) (node (node (node (lf 9463472261) (lf 1572928) (lf 9463472261) (lf 9463472261)) (node (lf 97318524477583) (lf 1130504671472320532) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679561) (lf 8707836061681529323540) (lf 1679561) (lf 1679561)) (lf 16443662547)) (node (node (lf 95118293049477) (lf 109961363914776) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 1130522264866586662) (lf 1499191) (lf 1499191)) (node (lf 123159866687688) (lf 8707836088069808390212) (lf 123159866687688) (lf 123159866687688)) (lf 141304224719085)) (node (node (lf 1677910025) (lf 123158724870216) (lf 1677910025) (lf 1677910025)) (node (lf 4094074925) (lf 1044943975603830854) (lf 4094074925) (lf 4094074925)) (lf 1892581) (lf 3211559)) (node (node (lf 98967590576260) (lf 972862740790706184) (lf 98967590576260) (lf 98967590576260)) (node (lf 15503909063) (lf 7969876220142187741192) (lf 15503909063) (lf 15503909063)) (lf 62129722466349) (lf 3178857))) (node (node (node (lf 2617368583) (lf 138550008840236) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446957) (lf 747682760361295894) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973368901) (lf 8707908120375079010326) (lf 5973368901) (lf 5973368901)) (lf 134706416615604)) (node (node (lf 10109185075051545919507) (lf 139648446742556) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 105015642742935) (lf 891809493645049904) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 1153040265150922822) (lf 1810587) (lf 1810587)) (lf 9445881521099197104318)) (node (node (lf 119307280507029) (lf 9298023798844391161900) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592311) (lf 1071975468972752984) (lf 4362592311) (lf 4362592311)) (lf 6778560549) (lf 3424565)) (node (node (lf 126455515504774) (lf 698140415009931276) (lf 126455515504774) (lf 126455515504774)) (node (lf 128106595147973) (lf 9076861008551869251592) (lf 128106595147973) (lf 128106595147973)) (lf 9298226494919463764140) (lf 3408249))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 1130538756467507222) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 8560172052492199690288) (lf 119311441748167) (lf 119311441748167)) (lf 1144050111280365782)) (node (node (lf 99516339626131) (lf 109962706092076) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511056563710617616408) (lf 882806692436803640) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6241755165) (lf 9003074085033454960744) (lf 6241755165) (lf 6241755165)) (lf 1157563658807279808)) (node (node (lf 1286173) (lf 9372080996614564446262) (lf 1286173) (lf 1286173)) (node (lf 1144019871287656622) (lf 1130534364192292972) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 7047274535) (lf 3227973)) (node (node (lf 90671650296583557193433100) (lf 1062934733606715404) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107668906121) (lf 8781695091172493295628) (lf 128107668906121) (lf 128107668906121)) (lf 17114718383) (lf 3473791)))) (node (node (node (node (lf 80273610948740) (lf 100066027552796) (lf 80273610948740) (lf 80273610948740)) (node (lf 8707709976289488437388) (lf 1130534357884059662) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 7231952420594004721684) (lf 121509793800333) (lf 121509793800333)) (lf 141303419347177)) (node (node (lf 13624254603) (lf 131956428636256) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 1107975678689460260) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 9076770962947600744504) (lf 6510288969) (lf 6510288969)) (lf 1693417238545760312)) (node (node (lf 118207768879239) (lf 123157516910646) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564827) (lf 1062957274601717828) (lf 1564827) (lf 1564827)) (lf 1843297) (lf 3244303)) (node (node (lf 532505) (lf 1130485978969063432) (lf 532505) (lf 532505)) (node (lf 1026932878649892996) (lf 5534689829625983565832) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 131957033582820) (lf 3539291))) (node (node (node (lf 10000375941) (lf 1835104) (lf 10000375941) (lf 10000375941)) (node (lf 131404458746023) (lf 972862741596012564) (lf 131404458746023) (lf 131404458746023)) (node (lf 1974473) (lf 1153049057888632852) (lf 1974473) (lf 1974473)) (lf 16309182643)) (node (node (lf 774704907278172292) (lf 7379508360984463310872) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424767508503) (lf 1130533259983028262) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159866572952) (lf 8707908145663846449220) (lf 123159866572952) (lf 123159866572952)) (lf 9335178535360133824700)) (node (node (lf 48929945346057) (lf 123158993305676) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107741) (lf 1071965573368102982) (lf 8389107741) (lf 8389107741)) (lf 1990887) (lf 3326247)) (node (node (lf 1368103) (lf 1062934733338279944) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 7969885227341442498568) (lf 48933166964805) (lf 48933166964805)) (lf 132507057873069) (lf 3195245))) (node (node (node (lf 4765048839) (lf 105564793733166) (lf 4765048839) (lf 4765048839)) (node (lf 1369155863667154990) (lf 882790749182656534) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 7852302357) (lf 8707836070477622345764) (lf 7852302357) (lf 7852302357)) (lf 8523800663)) (node (node (lf 14161207443) (lf 8264916049926136627228) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1044931880975925296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 9076861042636729712710) (lf 1728715) (lf 1728715)) (lf 141304359002305)) (node (node (lf 101715094446217) (lf 7896026214343152943150) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309039) (lf 140754334449752) (lf 4228309039) (lf 4228309039)) (lf 15638241445) (lf 3277113)) (node (node (lf 3154485291) (lf 747682759690207244) (lf 3154485291) (lf 3154485291)) (node (lf 13490512009) (lf 8559955859918876213260) (lf 13490512009) (lf 13490512009)) (lf 69826572574767) (lf 3187075))) (node (node (node (lf 1188989884648439812) (lf 131953610063926) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282388627) (lf 792723704772952100) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 8707836077074692112432) (lf 135804250415303) (lf 135804250415303)) (lf 1144050110474928310)) (node (node (lf 99516339626117) (lf 139649520484396) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703129) (lf 1130522266074546232) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101304989) (lf 1153055660595642472) (lf 15101304989) (lf 15101304989)) (lf 3219847)) (node (node (lf 10478164998020038557708) (lf 9298167925027583557696) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 106115691389105) (lf 1108015258960576620) (lf 106115691389105) (lf 106115691389105)) (lf 7986798631) (lf 3211591)) (node (node (lf 97318390292621) (lf 1107970729880502284) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 7305793436785970806798) (lf 1679437) (lf 1679437)) (lf 62129856946225) (lf 1245208)))) (node (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060943) (lf 140754333843470) (lf 61026184060943) (lf 61026184060943)) (node (lf 1958091) (lf 8707691946493453205524) (lf 1958091) (lf 1958091)) (lf 17248952553)) (node (node (lf 42333143932939) (lf 139654083887216) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702859460773) (lf 792724804284579878) (lf 134702859460773) (lf 134702859460773)) (node (lf 729113) (lf 9003074058645175894072) (lf 729113) (lf 729113)) (lf 2089211)) (node (node (lf 963853893275631750) (lf 112163071557696) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2056371) (lf 1098986071620747332) (lf 2056371) (lf 2056371)) (lf 15101305049) (lf 3277079)) (node (node (lf 1351717) (lf 1130494775062216712) (lf 1351717) (lf 1351717)) (node (lf 1468220762355195910) (lf 1153002877594271752) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 131957033566408) (lf 3440993))) (node (node (node (lf 13221666949) (lf 95669054717996) (lf 13221666949) (lf 13221666949)) (node (lf 8781442908838841073806) (lf 1062934734143586324) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16175079629) (lf 7305793441184017317910) (lf 16175079629) (lf 16175079629)) (lf 8389566517)) (node (node (lf 7527046286980775231620) (lf 9298023787849274884120) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669491) (lf 1130537658029604902) (lf 135802102669491) (lf 135802102669491)) (node (lf 778323) (lf 1153049061109858372) (lf 778323) (lf 778323)) (lf 14093884496544902529086)) (node (node (lf 31337759285257) (lf 138554572243056) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 1107994370387132486) (lf 16980123837) (lf 16980123837)) (lf 7315726437) (lf 3457325)) (node (node (lf 1324114369164140550) (lf 1098963530357309448) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 48933166964745) (lf 8560262102494514708488) (lf 48933166964745) (lf 48933166964745)) (lf 139104396091597) (lf 3285391))) (node (node (node (lf 13355786375) (lf 139649654702126) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607919) (lf 1130522263792844822) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308436063285182484) (lf 8560172046994641551398) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 69826975260727)) (node (node (lf 29139004465171) (lf 8265006121918684200988) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 1071953478740197424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 9076843038133824847960) (lf 1663131) (lf 1663131)) (lf 141304224686305)) (node (node (lf 828746454143238280) (lf 9298023803242437673012) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341871) (lf 1130534363923857512) (lf 8523341871) (lf 8523341871)) (lf 16443547845) (lf 3506491)) (node (node (lf 11745452171) (lf 882790748511567884) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 7305793435686459179020) (lf 15638012101) (lf 15638012101)) (lf 16175194347) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 112163071557696) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339638579237) (lf 882795697320525860) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 9076861030542101807152) (lf 135804116066455) (lf 135804116066455)) (lf 7986913337)) (node (node (lf 810731505810817156) (lf 117659421818926) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 499763) (lf 1130533261190987832) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 1153055660864077932) (lf 6510338135) (lf 6510338135)) (lf 3482023)) (node (node (lf 990878240020267148) (lf 9298239987019668127816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197695665) (lf 1099009161364930670) (lf 141300197695665) (lf 141300197695665)) (lf 15638257863) (lf 3391821)) (node (node (lf 103915728511141) (lf 738675560569667598) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249052438445024641036) (lf 8560181040999756775438) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1657386792662171696) (lf 100065759117336))))))
set_option maxRecDepth 524288 in
private def p25237 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38d2721c47b05920482708ce1100f139062d085b29c7f03340874d418afe0f646a04e3d8aaa00ec71dc3cf073135ae1178d6a9c730ae46c78e1b1c07380c3bd4e378aa200ec1e78e3588320e5a719c14300f135b62be83d91ad938c62b883a09c5f01341d04e0d809a3832168c631064d0b3616682d1064d38b61b882ee9c57051400047a98fb21ea42964e298afe0f3c6d94e278536193a6e5c5510b2d01f62bb8dca80f7168c2e5400180f6000403e4e25858e0742711c6170b2d38862bc8dae891312242e34e1f8c5a1abc3244db38aaa166a3b6cdb30ed9385e01f8e169c3b15d46d74e1b8af206fa70cc5810df1385e1f183989b7704d41598dbb00f5385610d81bc9c271dec70181bc9c231c34707c7630efa328a706c57508ca0e8a705c2311ad538260ae808a840b002c68641f7840a07dc1934e07853603fa702c6730cea160c25e4e038f321cd2700c5390be137be6c987ae82f305e46f74dff843a06f26cfc5c9091314e432443d187a2367a243c48709a212226fec62d0abe14ea6d0c55f1b4137ee09780789b1f15d423483a28e171e6438542dd82a6363a16dc2db06260b726fcc02f1bc137de2a9859a8f9b1cc438bc7cd0e2d37d629b8d4188f20eca3dfc00f00160472399c1bd1b7201e238fc10f0e661efc38f42ad87de022a154c2ad06160aa2328c06b1a8104961ef85550b29048609280130241193601c81ae81f3034407c45d18ca214cc32645cd8ba214c42e64df38fc61cfe3e4873e9be3168c2f84def812602da6f6c62d0587157c32542bf85860afc1934deb86d20b526f4c52f0a6217c23dac7630f691bce37987ae9bcf00940f681a29bcb034407f4de38126032a6f0c0930175377e34f869d0dd519de316864e8ce719cc29b86768fe7162c0e9440586ca10123b0c7f3060e1dac3b04ddd85761fb43a9c7d30ea5376e2c186c50ce137662af839a9baf19c433782d3090537561648482830705a40c14dd3812602e26e8c16d02d202e20edc1db002d373e3fa8195100d37361d08dab00f536be0268dae9b970ad40df4dc986ca0e02674c04d003e36ba3bac7030de71bcc3ba83a0994715e41d04c9799461a243438c969947328c3468ce89b8f015c1d14dc584e60c9a6e1c67f0cfa324a6e0c30f064208326dfc5870a7536f609782b900e636ee0df8db98fde1c0a239c0d708e611326dbc6410c7a21aa6dac0770e4f1c9c6d9c7d90e091d263e687489b63164c0de87ef0f5d1d163eb87449b5f0e846d6c0771b571dd43eb87028fcf1f9c3f487869b5306544074da783b208ea6d2cb05050a291a6d1c7e10f171f4c3c54da187ca367e01a83989b3b14ec350863309c1366e1f185949b3315ec2cb435186a20dd23e8c7e10d261bf637e87d09b2f139c3534d958e4a364e3eb87749b230ad44894d8f80b602126c6c171101d1a9e34c86a69b17201408687fe9b1315ec2ca462f8d4218bc2704d87850a151401481a48133076404c80ca8183034407d40bd817a00340604d85866a16c435646b58d3e0d9c28786dd0d9a160c19f84f50d6a36062d18102897b143c6c0440583b2096c1204401880212f42024d8389c6125c28c4d818d3e1b746bfc3670d9d35f627c86b482071a7435986b50c5a156429d40fd81fa003c0814389806615841c3c299036902361c48309070d022e046800b011535ee02d808a8def00fc1ca46f580121bdc37a4409812e102405d4d799a121e6a692c25b1a4935de1b686d09aeb15541c94d738aae166238dc54503451be616281d081d31cac07486f90e3535c616c8273020135be31183d50b3935b623b83b29ad716040e74c67813208cc0654c6384f20c9a630cc6318c21a146334c638d1a1a0c6314d6984e60b5a6b3c03f01fd359606881228da31a7c36847578f7e1d5a6b1c041002d35861cd842f07311eee3eb87ba9abf1074210c42108fa13826aeca17142a13826adcd570f6135662b18041072d1dc63cc87709aaf1f643934d558c5a19d26a9c47907a60eca116c0d3064d026e0b6809a845708b411583269aa3109421182409a9f162c0e84d4d81a20472390c4f70e41352e2128ace9a7b05a469e4d498b1a074a389c7cd0e2534ee0b48d3a8f731f343dc4d478c5a19226a2c69d0d69350e3ec876c9a8316340e8473b8fbe1cea69fc7dd0f391e3e3d2878e8f1b1bf43c64d3582d234d269ec4fb1a770cf40c14d398676346205ac4fb016934d627e8d349a6f1db43ec87b09a6b0d2c0c14d338c7e0ccc3554d318f8617fa697c1d90479167e29786708b3b1674297859e8f8f160c33847c38fce1fa43e146ff8dfe1f1a696cd090fb534ae3f587dd0661349619d838086630cc46924d2985ee3412693c31b048934660ec8212911b34644464d0f8d32343a692c69909e218fc3554d179a2e0dd2691c7650e9b1f7c3a64d218922111c22e4d1f888e11b268ec5ad03e1346e13981d906820c9a68cc24f108d1aa634c82eb0c7e0dd43548d178fba1d9268ac34301e60602689c18302fe0d0c07f4d1184de0aea687c4f10d5534362af83988fdf1f5c39647a78de61e9c2964743822a0592114c2290fde1f243a14d0b86da0d9437447418fd21d023eec7df0fb91c8e3f487229a131fa43f34d0786160b5a682c339070102d60b480b50e430d1c0c147018e021c820c0c1690301169e2d3832109c1) (q (ReplayFast.packedGroup 6 0x184c62d82bb19c9184e2b78ce5009e00a42a28ef31b0e1c6c65081e31de21ebc3f781bd043208941328cfb0c263402778c5930be63bc41354ef38ade1c946ab87ef0f6206f42c982190be61a341348ca11de30dfc6804eef87d603a46048eed9dda022a011c3b50116008c0748c091ddb054c37dc18718a5008e1da8ce5004633c41de83c319ae330c02f8035010d008e6728ea318723b9c31183b501d230240278ea3187200d42aa8ee50f2a166402f805b17e2159c66b8c53011e008c06684670df61df41d246218c423402775c05d0105394e0ac8e529d4700c47518c531dd3016c0a580829d4703a43ebc18718110f961db8ece81d3016475180e9198600d41f2808681d33a8c3eb8019006600c40178c5b18722fc42a783eb0116382409481531942314c1428171019a03a40d24ee788a6330a3ebc059010e0ed43eb4ee5806a0f9c0434ea399ca01647518ee399863b8601a83e1010d3a8e7518edf88a630e276ec37f03c609aa751c0590062021c04183b502ae1f5c6508cc307ce1a3467847d780b21f5c67887d987da021a3ebc7d71d4633940ae81531942314c3ec8c6905b60fac74f47d99d4633941f587d89db70f5c0434ed98d1a339276bc68919f93b5611780ca9da703cc1a184fb03013b4620983949d9f109466b4ea380b2114c61c80830d1a055c65047518d1a32821abc02d1d46069215dc3890d0e33f2140c7050e06355c3f781a5034606f40df832f0502075c1ab86f10ea20aea1bcc6ef0dce0de43684ecd8af2015c10e8e389d9708e42c381d29d9308e445e4e8980aa3a2275fc2f50701169619381fd83fa169475f477980a238c410f87789d8f09cc1514ec58b16073a761c21f0bb13b0629a85c69d7f02540f04ebd8af6154475dc6050b2d3ae627d888a9d6f154c6cc4eb58c1e3662759c37f04d53ac62ad839a900b014c74c44a38946124c4024eaf806a15541cb47cd84361f32756c5e9039d222e19e818090e321c4086888a9d5700bc0434ea98c161652753c05d010d398e2be8e629d3f0acc48946218c42167274bc55507313a0e5408a8309c139de02d811e9cdf013c7414e6d8ade06f272ec5430b2539062c283b2811305440444e039c06394271cce131945381e2ad839682ff13dc0bf47cd818a1f340de4dd780a2370e65185790436384a45ec587039d22a645e8193115136f62c683b29b37162c6eb4d85809236f2399c04b0e65344e0b48d129a6715bc74f4d1d8a7e39da3f4c5711d2d169e35185a68fbf0cd468e47d980c6021a3ebc05901051f4e0ad8e068f93011c74147ad8af639b23d5c5f71c811e960258e148f47015c71c479980ae39723cbc67b1b851e4e34c8d848d6b1ad425e47918aaa366a35fc69b0d7d1b0634d86c08d7b1a6c35e476b8d3234ca355c6990d551ab634c86ac8d871a6c36140cf8ed6033a3aac76b0ea91e163d287a28ec71e943c246fb8ec61bea386c7630e191dee3cc877a8f071f243c1474f8fa61d3a38cc7df0e311bc63ef86f08eff1f7c3bf475b8fd21d6a388c7d90e2100263eb80088a5b1eb4296475d8f5614b2262c79709891d6e3c884c48e331e4c26243078eba0c1a378c75b060d033e38c80ce80131bc400446fb8df600226cfc6af0ab2367a718c0511c6137d60348df4855b05741564e0d877e38326f3c5491bcd328e02b8ca29afb1a746be4d2586ca34926bfc69f1afd1be603386f89aa701a46a94d738b0235ca633c06318cd1c860b4872081b305ac06c46398d4218e2365c69f0d951b3634f86cc8d9f1a7c367417d82d205f20bfc16902fd06160b481848d671a7435946b78d3a1ada687c3371a1d353e0338d4e9aef14546bb4e198b1239ba6bdc0671c3135ae0318d6a9a9301ac6a4479588260e5a10bc1511af50846108830d042d1d7e26283070ebe1e52752c08f018938d62ad8e349a370da468d475f8f4a1d7a751c27d01fd389602e8e248e6f1d8c39b42fd86fe0bf2750c171014d3a562c18e949d3f08742fc8db08de715b43794d4f85a6353a6f7cdef0b253a760e881cf057a08aa74dc79d0f131f7c3c44d558b160b1c6aa46b18d62174274cc56f1c8d3a5e71882251c253a56362866e8fe7019c16987f29c3f156470f4e938ada0e82748c00300ed3a3e00e8e8d828201e2745c0c7002d3a2623383a29d0f05542594e85858a1942741c56f1c293a062a185690bf2164a73fc62d1c4f157c7134e258b16389273ec13900f139ee2d186af0b8d1ed638687b50b2539e63da870c9aef17bc6bb4e778bf6164a72cc1571cb139d66dc80729ce71cdc29687630f5935060348d409ce304bc0394e6f80d211fc1d94007800e0312736c60f0b311ede3ec87b69cd7031438ac7d70e2939060f5854707fa3902734c13900e51c7e026812d019a1c7a721c72d04a9386e0aa8e428e3f0ae4234871f1c351f062ec87370ec61f0270bc5551c2d399e01d839884af0dcc12b47598fd21d641834e6586ce1b6c1c24e638c5a19ba730c7791c6138460a18e109cbf1c343b1877d073d39761598e1a9cb7056472cc0310109383e02b8e0f1c35395e3e680c49cab052c0444e538062020a707ce0f0e6d394602b8e1a9c9f0e843bcc0c50e2e1de2726c5531c9715f42cb4745837a095c396c7450e5939262c08db387ce36ca38ec7d70e39391e15981be9c8b135c2404e358076) (ReplayFast.packedGroup 6 0x1c0c38587950f761ecc63f85f90b2614a47614e7d8c423b3a3cac023179e011c01c800319e233ec38187ef0f2a31a4735c2251cd938f63108cd700462f3c00f802118b6330c2b18d1a9bff07ec1934d1b8796399a310c023179e013467d800319e215a43108019007600e401b8cc318b630e42a18def00462f3c0268d1b0e1639f268dc00319e233ec68085f918fe17cc2a1872b00561c6c76e8ca08f2b000c6788b7916ea08040d98efd0ac23b5c650462199f6008c5e7804d000633c42b4862107411c3e1ee8d0c8c43008c5e7804d0efa1c3403b8023179e007c0108c5b0bb7330c2b18413073503a62aa83df1ccd000e00180e918fe33ec0118bcf16f22dd42ed8cd7009a18841da8f01077e0eec5f88ce519861e5438287031aae1fbc2ea8c690b02018c3878c5b1de215346fb8cfc8f2b385c61c8023179e2fc400d8e688c4333ec2ed8cd701d231fc3108ecd18d118863108cc319f6176c66b857100462f3c0018b7916ea018c3878ce918b51c3e0208d1a8de300fc686462199f6176c66b857100462f3c2eec0211b5d176e21280028bab15cc6ff400381d231fc67d8023179e30240018ca10bb61fbc2ea8c691af61bea2edc0031942176c0118bcf01d231fc0238cfb0e061c3c03b80730c422fc404785dd18723c4c0968cd718a615c46bd87cd18d117763108bf1076a008c5e786f119860eec1e285dd19ad1bc62ed8555007e14ac1cb8c5b07ee079c0544621876a3c0466b8f13187200dc7718f0119ae008c5e783c50bbb33946a08f068bb7008c5e78019003e007462d8c390a57155c048c2970369000e0118bcf01d231fc67d8f2b17e2024400c8003003e008400e8c5b198630e42ab8e1719ca0524295870300020ed43ca452b80462f3c10f80471cd502467958bf100462f3c0748c7f19f6087c0238f270e0a1c0c6ab87ef1b261eec2ea8c690b02176c66b83d5012214ac2f98d7318b6095c1418cfc8bb73c0471845d58ae61e92141c2870c41095e2a98594812303a463f8cfb16ee087c0118bcf1e56011c79387050e061c1c3a48715018a024412b85f307aa1fbc6ab8bf10a120d842ea86c11c2a1fac6348d7318b638f4661854f034a0a0c13f86f08a57176c29585dc9e57008c5e780e918fe33ec10f80470036023c7888f2780462f3c03b8073029204d409f8ce518a630e46a08e1719ae0eec6614f1f8a9e0e3a785c57300363c7a310c54d034903a63108f0b07aa335c67d857100462f3c0748bf11e33006c6d74eff84e60b626b5cf1919ad03a60118bcf01d2006400f8eff18b503a679586231e5a33ec0118bcf01d231a42b98d6b0e0601e41da8f0119ae15fc21285991812155c1128c5b1e4e06f26b5ccfb0ae63cb43f78d93037a0894604842519ae3c041d040e99e56188c7968cfb00462f3c6b58c091e5e01e43818d931c6203a2797c3b50b393cb60118bcf0096011c6348d6b18113cae3118023179e3c6c794c14519c93c9e0118bcf003e39d2780c023179e3c041dd803b19853c962aa83e30b353c8e2bf83cf1bed3c862aa8cc29e3f089478ec0771b7206f278dc3e90b393c662128c089e2f15fc78ac3d90b353c4e0118bcf025a05046298d4119c93c4673587029e1f115c67e4f0d8b02166a785c3b51e13188c2ce4f07825e314a782c58d039d3c0e0fa83269e03008c5e783b507763b8a77fc2010fb13bf61048201036619342978531051e3a741158011039a0784160832684130a541044eef87d6022a011ceef004537be6f783a09df70e3c69b85929dcb013c7724ef1804a079c0d1402b80560a140d24e4780a6391a772c08f0f993b7e2b081b49c9309cc1b482d881b3044c06c408980b602223ecc55703650f966ab87b10b2508467428ca08047339477e8ce504223bec66b87d91de233c462d80230a9e15346618cfd07ce3432011cef119e2008c7728eff1986034476f40239de233c462d802318fe09f4780814b02a230e415480290aa6069439287ef1a02114c66183e71c920f946348cfb00ae15e46ff4f0180b6020a77fcee51986114c61c814b01fd3b9602d8ee49de33bf477847d98422339401987d919e23bc63468ef119411f66019821100b61f6277dcce51df63bf601a80311dbe330a77dc21107ae016c0434209841206ba108c2111d513b8e66185550f293aa63eb8c52842308445f8802f18a6339402c8087076a3aa4634805307ae335c233857907461df439b8de3043206f2754c05904222fc401780871dfa01647648cfb04222fc40178087076a024c6298ce500462de45ba805508ce15c41d187770ef6350c3d98ea919e20f9c68d85811986316c0e7854f005a0e3c11983f70176374c1a3820e9d5333ec02c802318fe17e472e8ee287cb15ec754421199ca1bec6048efb00b202740118c7f010e00d40198cc318b608440f383e5108d3bee77d8efd87ae335a77dcce518a60e7423384871069346e2c0855703a2073c0da8d1b03653be62b181b49ddb1fec40082490ff13a8e19d83811adf0c5410940e99ade335a011c0e91812008c67283eb1dd9008e0118c6900ba3b846618ea31dbd3bde7738ce49deb158c0d94edb805e3b6a15dc0350729008e15d8cf107da008a779c2010365008e01188309de3016c0a8808285773bbc67282bb0ea1184e5f88c3902fa363215dc0e918123a8c61c80231dde))) (q (q (ReplayFast.packedGroup 6 0xc2c38b7916ea35ac07c812900021c243ab8cfb039e074411b8235055e061c62986f905963284193837305de09f43208d010d6233f214ec29d0056316a67dcd6b00462f3c60480f9025200043818d93008e01ac7498cd6853b158c2b08f0f198503e60118bcf0006161c07c8c391d521be4650813f0fed03e66b58023179e05e463f8c090006161c0238b7916ea3aa403380d1039e074411b823505960c9c07c8c5b003e151467d80770e0a355c1ab81a5198609f46b340f9807a0a740d7834701f135ae0118bcf078214c62988cd699f7008c5e78037007e2fc466182ed078e1cac38582908faf00ec1ca460b879a0e622f4c01d1b5d14c6211800285db1514778428f8ac601041cd41e19812000c0f08cf10c163402104c1e7104d0786001858703c23ab40118bcf008e01ac0338cd718a60f042b681351b9907860118bcf0be6000c2c3804716f22dd465081e1039a19440e88237046a335c009800b0582316c1048327051e09ec29981b483c332842f980030bd2078214ac74904a908260118bcf008e0b0462d8209052a2fc2160c56d07820bb20f0c2bd0582000c2c38023179e011c0e78011001601ac66b83c10ada078462d82ed803e15143da41e196f22dd40f0829517e208246ff42958ada008c5e783c11e3107860d781b3052a14c40f08326859f36640014179800608c42c38c0902f233c4705860f00d6073466b87d7059e1c146ab8d990006183c0118bcf0a7a14c42ab85530be2316c67e851506d6007c0d181a5050e1b340f182ec8faf008c5e783b507763c842cc4179800630240118bcf02f20b3c23ac3c1081f108c66b42cf80462f3c023829117e20b3c62d801f00ed0b3e00182310b0e008c5e78b7916ea080401c81cf03663bf403385631942314c6618135053f008403c417980462f3c604804702f1098e29c85310c9d05e60118bcf0e06364c00182310b0e073c0358cd707823a4a001c023179e33ec0018cf102f22fc4207847518a6098c62d82fd18fe37ec1678c690fae3024148829f0e0632846c98e851da91f5e6b587d71d6535ae0118bcf008e01346b54dfb88ea314c2078023179e1ecc3858ec300462f3c0bc8bf1081e1ecc3858e7c85fb15142b485f907ca3bc2167c023179e33ec025840f02f22fc40018cf104c6316c2a2801b0ad2164c2f98d011d661c143818d570fde1c6c0d281e305f90a7e0018cf108ea314c207817917e233ec0118bcf05221c0c6c98e3119ae1a342c68d5319c90a4600d804700ed098e23a8c5319f6000c6788b7916ea3b4438487571c7a17cc2fc8c7f1bf6330c76f8c6900ce0b3c01e8c3908ae33f42b082630362193c0ff85370c6208ac0e74263807a30e40118bcf16f22dd413e81a905320a7c1488ca1045604fc0e58263055e38b2167ce5719fa158472b8cfd000633c467d8e3d0bf231fc76f8c6908ea314c0338b7916ea06d414f82910456072c0d982cf1e053b7e67d8ed1081e05e45f88023179e012c78587d71811395e0018cf11bf6330c72b8ce508ea314c22b8689187232840ad8edd81a20a5c07f4dfb9cae33942b18dfa9daf0f741cc4e3d9cae3394768870b0f6638f276ace3119ad3b4623a8c53081e008c5e78eb31d87012c0268c6900023b0c66b4ecf88f20f346de4ec38b1a008c5e78d531e513ace2078023179e05e45f88e7d803601da738c041070d395e7388e57198539c62298451187233f4735c03d05423b7a72bc00319e2158c020868d0d0e32841c38cfc9c7b103c67d800319e215a42c98e5d0a7a330c6fdc3dd0a511f5e3818d93081e33ec0018cf10ad210943ddc3a119ad11d60118bcf0092103c67d800319e215a423a8cd70eea103c0118bcf02f22fc4024801b1bf51ed63da807688eb10943eb440f800633c423a8c530f76316c2a2840e8f77008c5e783b5000633c41e38cc30e1f158c294c041073111d60bc8bf1000633c40118bcf0782335c1e48ce519f6354c2c6842518d230240258225011e395c735440f82f22fc40118bcf003601247388023179e000c67883c719860f2467283c119ae0ed40bc8bf100362de45ba87050e06355c3f781a508ea14a42078621883a08ca207c40f07261bdc2af8c39051633f223ac00319e233ec035806508e914a60118bcf000633c41e08cd7076a33ec6de842508eb31a47358c08846711d423784e082f3000c6788023179e05e41da83c71986084601d8ed082f3008c5e7862119ae0844024804b18a631a4742862119ae008c5e78211009631a42c68047181201246298045000633c42948c5b0a8a38f467d856916f22dd4650870f18fe17e432881cf0b260da416582330f620c9c6ab871b1b0e078c61c803702f11c3e0118bcf0422011c6048093009631a40228ed4842308440018cf10a52316c2a28e3d0c42335c67d856900462f3c03c87050e16350c6ab87b30e3606942c981e30be617e463f8d011d66328414282830d1a30e467e8ce5006e1c3c1e985231986110c3cac3f7071d0bf667d800319e215a473681bf04320b94176c26706fe3282108c00319e214a462d85451c7a33ec2b4812904221e54382870b1aae1ecc0d2859304fa17e41768c7f1a020bf465042118c42335c0118bcf0092012c6298c69028608423cace3d004601dc5e745299c7a008c5e78e7d1812011c03b8e7d181233ec0018cf10ad2) (ReplayFast.packedGroup 6 0x12a42924cc380c6005a650c5d717e131fe25483b1022e121a634c50d0a49316e2e08d4498a71f943c2851898731ac431e87eb0fba365a610c4eb0ed5302614d85d097e334c43614a6d9b6e27040978a6c979f18bc3274b798fd61f743b54b7786ce1b741c247bb89d618f4355478f8c7a343a3abcd2d0d551d4634987098dfa1fb237dc36507091be627b888a8d93198436046b186b6196436046319a5a1b02309c6fd0fc1183e3c787f08bd300fc70345db82e230822cdc36305e23412298c03d035d14ae27b8d3a8a5313dc0c1447586c60bd41c1445580960efc2bc80791b560e8a20bc54f1de1103e01981b28817011c039402b827e00ac1bdc72700010d5e01b80fe82f700dc080816902f61382177c57903790b2e6da8ef0846b034c13d4007803e36d417640038006109c00342218af233a20bac60d0b3103e60318ec8804714e4327400780462f3c0ba8c09008e001c661802100ee1c0c6c980f918d2000c21182ca82eb000c0118bcf000e330c1dd840e800f001c07c8c6900462f3c604804716ee05d45f8823519ca385c67882ef18b6007c1108077076a088e20986f68443151400f856f008e1c143818d570fde1c6c0d287c91cda06fc137832f0442088c3ac873903e10bbe0ba8bf108260a3a11ac17517e208d40748cf0846b008c5e783c9046a008c7158bce846b0d5c678823505de1d421abc17501d22fc211ac70b0f661c0c3f7817517e2001c01f80f918d2008c5e78c09008e000c5ba856f079239b42c982190d1a1a1c2f98ca119fa34042af8e27073614dc29c8417081617c4364862e82eb001c01f817519e208d46868cfd06ae1a1c672435782ea33c4003803f046a343467e854100462f3c604808f0036011c0018399072a158c1fb8c5b06ae1c1423a807686af008c5e7801b0e22355c0538283034a05bc650829d84fa08de0ad80fc846b03e46348023179e05d4678856f076a006c1e5845482eb008c5e7801b000e03e46348e1719ca05d466b8579077e36ba0bac0070aaa00fc71d4007987208d40ba8023179e001c650813f01f231a400e8c09008e01cc381829d17e2023c1ab8c5b06f6330c00480cd18a6000c294823719e114a60118bcf003a15bc1e3853108ab36bc66b437b8ac601040d943578e0a355c0118bcf003a000c1428d87034a33c42a7857b024a330a14ec7051aae008c5e7801d053a316c1428d87034a33c42a780e919850a7601c85db0e0a355c183853d05390c1e01c81b285630dec193417582ea30e40118bcf000e328409f801d1812011c0f1833b0a5631fc03987051aae0c1c62d82010c2505d60ba85271872008c5e78007194204fc07c8c69003a08d42958c7f05620d5c3994307850a0682158cc39046a05d429e8003076a0ac46c48cf085630ed429e85430a8a330c2948c5a82eb30e40118bcf000e328409f801d1812011c03980f918d21154678856f0a5631fc61c823500462f3c0038ca1003a302402380030ba62ddc38287030e161c446ab87ef0f66361c7368e99037e316c10c82210446314c158826703c608045f8808f014a05d418386ff0a62335c1e085ff0b2514c600185851aa63b6222ac52b18fe30e411a8023179e001c650801d181214c438187ef04d2086422a453180462f3c0238f2688ab03e46348023179e3024023800308aa06f2295cc3900462f3c0038ca1027e03e4634801d1812011c00180730e061fbc70a84558af2103a11ac0030c2a183463f823519e10d5e10c8268800f30e40038cf101f231a42b78023179e35ac2f4853085df14f42a2854118b639c467e423581f231a40118bcf003a302402380031cde1cd4385807300ee04b40a083c118a6339466b85851aa5001e0118bcf003a03e46348c09008e000c2bd80071e26335c2bc823518fe385439a870b00ee0eec66182cf8c1a049211ac023179e001c0a08ce50006183c78d400780462f3c00e8c09008e01cc38187ef01f231a40118bcf000e316c00e8c09008e08d463f8e1503c215e467e8cd70aa63c8c78b8ef6846b000c3078f2f0006183c3818d9301f231a411a82cb9946335a11ac23519ca0f642ce4235859e155477340078006155c0038eb518fd001e2ab80030af6008c5e7801d01f231a46048047000e3c4c66b85790f4a166c39a83b50e1601da003cc0901f231a410d8023179e155c00e804700e61c1438187ef0e2a38542bc8cd71e2e33940038023179e007460480470dea023c5f88039036a0a6422a8cfc83c3153414580730e4e06920bcc03d0a5503e607c8cf102f232846bd8ea882f3302437d8023179e050c03380f919e2008c5e7817918fe18c462d801f1812011c79387051aae0a0c67e8553059607840018587046a09f41428c3901a216541778bf11de2153c1ef8cc285df0bbc01b8cc30a9e0d5a318c0f919e2078411b8002859703e467881e10596330c2aa82ce859704a407c8cf103c2008c5e78c09008e000c010863119fa152c1658ca1046e316c03987051aae06941458c3902b6114467242cb80462f3c01080031e4e1c146ab8283059518c607c8cf103c23adc00143738c6209ea177c037002e0e6c0568100846b008c5e7801f008e01cc3828d57050633f42a987031b260694293854f198616540118bcf008e08d2165cc5b046f155c6cc4235879e0ed43dd40f980462f3c604817918fe)) (q (ReplayFast.packedGroup 6 0x1ede46a8f390e961e9c3d589af084626ac4a583fd1e6a269c2a48de71aae1ec43db89b30bf615b41de859292971e9c3a58f39061e0c8410987ab11aa252c21189ab135e07ac00c89511e6a379c39487131e66109c4c64f33811e02a24a8c4df099e0e2c1db841b12a1252e79c874b0f4e1eac26f84cf1e660e2c1fe841b12953cce1da8f35134e15241ef83cb136626ac2fd856d07cb0f946f3494b9e721d2c3d3830f0642084c3d581eb109123563d3830f0642084c79c874b0f5607ac26f84cf1e660e2c1fe841b02d223541878317032a064c4a9894b0a460e12799c30f0642084c79c874b0f4e3ccc3d581eb02d2269c01f8f4f13213cce3d581eb02d200d40188f331e9e28c2799c4cf09be00d420d8f548f5700644c48035006600c44ef8f3713a63ccc4f587ab0af60fb430682568f5727343d589de9e67151c2fd871b1aae1ec421189e3077215b42c947a78e961e9c799842313c53cce3d3874b1e7200643da89eb0af63ccc1dd83bf13be279c30687909e6700643da89eb009a01dc3828d571e96274c2a48f329e9705ac0b68d63007a277c4e6845308ae279c7ac89f49e673cdc0d189d28f6b01342fd853f078215b43da4af3858a2bca798c3fd078e0e3a3dbc57b059d1e9e0f5830f0642084c41346278c4e1e9a3d5c45713e91d2e7988f390e960c3c19082130432006479985f70f56262401a803313be3cdc4e9854704aa068c3a3cd570e8d1eae2fb81eb04aa1d1c3db8d570f56379c79acf35008200d44cc4f35934e00cc53f4f3389be133c4f989bb03d63d2a3a5c321062e3cc411e824104323ce400c874b1e6e3d442a481a30e521d2412a85f30bf617dc5ae89f30b02109459b804d05960efc1dd8b4f0f222c6a3a5c321062e3cc411e82411e720c3c10984df02d6133c0b68d63083600f40b6816b1ac6086400c8f531eae17dc79a8f3303d609543a3874b0f6e1c2c3d58073146204a4096813f14ae2bbc7adc2c50f7d3cce4ef83bb1e653cd62fb816d02d6358c03b87070e9209540f589df139a151c229845713ce27d479a89eb0b023d661f48df69eaf27cc58d8f5583d623c27a9c16d02d6358c0268f331ea6109459b4f538bee07ac12a87470f6e1eac2128b0a9ea3006426f84d5099e136c79b89d3152217dc12a87470e961edc38587ab14fe00fc5118a7b00e601342128e8294f705ac094813f025a29ec52682c502393cc6798830f0642084c79b88269cf339e403b4f4f82e220427a6c21f04a93d2e01a841b11e22c6a7a2c1691e893cc679c830f0642084c26f816b02d2133c0b68d63007a106c7988b1b13e6290c1fe81eb1e8b05c446a4f3182da05ac6b18f3900660c3c19082130b4217dc7a589df1312151c7a289d7039e159c2c08f3113d523c61fe88f09e9707ac4134f49843a23aa7a3c47705b13d1610e857300961f063e081bc9e6f3d1479b89ee9e8b079c0f58a8c9e873d0c10f821b15713d0e26f84d5099e136c5008f41843a357279fc16d01953cf62b68dae9e770f9438d4f3982d605b400b4f3783d2274a79ac16d02d615a400b8f3182da05ac6b189df003200cc01e8989139a0f1c2c984570f6627d438585611e6a04fc79889dc9e6b01e4205804d13963cce21289e29e630a640d84f2f9a6a00dc7804f2d83be0902795c5bb0b6a14ea323c6450c8e14ea794c5370a5e193a793c195103101ee304807a9e430d2c359447188e213823a7c4fd0e9d3c0627e8f0086070bac1814f0386560924790431589fa3c0a121c511076210b211fc243062a08fa75ac3431d691e4e2728c530f253c860eb81f09a63141c1b0844709d219046984f1388721ba2787c6d90bce3c3a75fc66b1d7d33a608b81648e131b0438482eb19d111b632b846c9e1f0db43674f0789ee3452781c0f31e030d2c0c04efd869634d420a8d7c9def0d9c36e8ed09d5313d47544ee786ca0992771c1631dbf00c40434ed9867e1b8c23a4ed5867e3512768c33905ee0e0a764ce191b7a0b5a627c5d711f9301e6278187180d37ae6f587e09d87175c3614ebf82320b62361c3610a121b0a75bc3670dae0e0a1fac77f0f12100c2618e2681370fd404d4eb581e605f2759c55d03653ab637186b31a8a008e2ac80230b953aa63718d449d3308cc2164e018a6e3802749c4ed0d5918ce06a8633089939f61258ca09ce318d411a4e658d261c243604e3d813a38f272bc4030982146271ec0db02f938ee27184990a3138c61b2825f0709389e24c845c8e9f0d2c6a2473d89da1e4a181c6410656389c3b2837506060c040f8828d0e9e1cf2713c73b0e9a389a716c4910c7a1a4a236c447092211b2713c1f1060a0a326f5c78b08b916f60e18dea8b6f16f42db853a9a0b14146824e1586c63afa358c5010d61382e1308e649c0f111c698c4910cae11743f386c08f1f13d41a4850f0daa0dac6a286cd0d9e16e469846318a0e0d8432b86310f1d316e1a48c5a9bff175c36143998ab60e62680c26f0c8634026fdc5090d61184e27586930c261aaa6e6c4f70e42060401b80ab01d6005a6d5c26f1a030ccc6804c5b89ea316a6ccc4f7030135ae32c86c10e121a42698c5830205316e36f8c5a9a0b195c3604d01851a1d3c3f086aa99fb34fc6cb4cfb86ce0cec36b838519e334d427e82071a891bee19d825b0df533a6320869299cb036c0c04cd78a16) (ReplayFast.packedGroup 6 0xa840804677804211441c783f7046e19dc2118b7e8cef15643138b831cf62e42313c5590c5a387c5c38ac30ad7168c6df4237967e2d0c70f8b3a835305ac0b480fa824b0e6456540438086049456b80710d022b9c343870c8087049456b8f39046e27640388043076a06a44d083c715960a762088392835305a40188d8d1451047e0b58479023d010e56985a7024a2b5c79c81a9046e006456980711342189c03b871f00862b1a0d4c5430a8a2b2c0208a7680871c146ab81a915ce15ac5658043007a28a422b8ae30c5a0a643274043803205a453b8043053a06922b5c019008200fc53b8a29034a09f4145867715c506a638587b30ad6164c2f9867b15c62bac3578321061e367c2e881a904191c7e38f868315cd1c7e344870d95c6387c575462782d601340258049159e2a7c5288479024e0b4c1628ae70d062b1a11bcf3900322b4c09280710a7a14bc2ad855d0ab22b2c571862700862b5c4d083c714ee05a4386872b034a0a0c13e8237158d1c363858077009a01245678d5314a1189e5718acb0062115c51445a787d620c222ac55b07ba0fbe2088396824b049479c43e3809a0f6e0a48078879b0abc728412580e215444ec8321061e00640928acb079a26841ed8ad3078a18641f183ef0a6a16042bf857d0b962a7c5678ae7041a012c706803d0efa28a43868e8c87df18646e543e38c3215441f183e5885e16621f1c321062e15ec2c0857f15be2a7c11e8acf00963cfc501808f044a39820d6c551035a165a1edc37b00e10f360928071079a2b4c1f786190b390f36565803108a628a21bdc6191e350b3e2a8861907d21652092c0710aa2010401a803f024a0f8c1678a291342159c2c0857f0afa2a7c5678ae700961c7c528837b08c60f340aa87bf055e394439a877b07490f365738a9f145229dc1878317063a2b1c15182d7050a0e4615a890886f705ac18b831d023e049c0aa82d6824b00fc5148035134200645698141024a16042bf857d153e2b3c573846508a9049630c8124859f16640d6c61715d506862aa83e31e1901c6187832104263ce40388adb13b2068456581ad008200fc514803500320b3c56b8a771bce1cac38589a107ba0e441bd8acf009a0f0403b437b9aa60dea1c8cad714ee379c39287ef03da268426a83170ace0e441e08acf084616342c48a9f15ce1b4402581bf0cb223da1c8ca7703da23ba167c04114ee2b6c4ec8de70e561c2c39287ef007e28a401a89a100320e441678acf0b0215f40268a9f15ce394438f807d055e294456381550f7d0b3e2aa8a7715b6379c395870b0e4a15245148391159e0b3c56d84df09aa133c26d85a715be14ec2d085710c4d0e466a0837b8e9629420d6c03f145200d44d0804114ee00645698141035a0efc56784251406011c6f381b18e4e01ca0d6c035134200fc5148ad30282010453b837b1bcd068603889d915b63ce418783210426151c1fe81a103da29dc01e8a29035a114c56941ad807a28a40d681b10ac2115c57141ad806626840d68391078e0eec56b8f17159d0e4601e8a290066268400c838f0ede1dcc389870d072201d40028ea0872300f45148033027226820d0c4cf09be0e2c20d807113b22b6c1878321042623c2038cf39061e0c8410983e503422c5c03889b7006600c479b8a3f07220f341f5860c879b2ccc0188033108e28fc546830f063a0edc1dc8b4b16b20ab457e82a3050a23b21c8c42307ca3ce403889b700662a3418783210426068458b89ef082e1ca438980191e6e2db41c8842514260e34799439185fa2d641ed883080e30f94187832104263ce40d08b1713de00640388a8d007a0e445ac8791079a0f1c79e479187ca0c3c19082131e72068458b801913de01c4546803d07222d641e38a3f14260a4422987030e162d2c3f787b31cde2ad47408b6d0f22108c6d78b328f2315ac2b68b75166611dc1e98dbc872328fc58b839107760f145998b4b0afe108c2128d5316da284c532808f043e011c788874a87232c5c0388a8d0aae28fc1c887031b261e445998ca3156a16042cb861f16f51e462ab857f1e2a28fc58b860d88a62d2a1c8c60d0e9601dc5a58a65009a35045994071882e1cac3858071166601341dd807680e30e4420b872b0e161c9438a807105220f3e2128a1280e301c4211842516da284c047821f01890e4620b872b0e16000420583bb079d06864f78019008200d401f8f37151a26dc51f8391034218345a5874b14ca1e445ac871b0e4a1fbc3d3800100e60f040258b331d9e2ad23d3c16b025204fc3df811f15fa0abc23c82c51666394455a479180321d2c5328d4116660134734474b809204b4039460d8282000420583bf079f284c1e6c425166506864f787051aae068c0d082ed0a7a153413e8b5916e20f3c5a583cd1e462cca1e7c30f07263ca42e887910c3e35f21e6c3bf11dd0e4601a89b700822a3401f8a3f00320e441e687050e06355c6c981a303420bb42a6827d16b22dc41e783e316662d2c706864f0c5a2dd21e6c3b5000201dc0a0804d16960f3459943e59e720c3c190821309be133c3a587a70f5623543db8035083618347aa8f35161e0fb41eb8b1307ca2c2a306c4cf006a00c426f841b0f5607ac30683fd1e8a28dc4a884231465183601a8f35161e108c58583e5162618342ce43e58a9217ec2b683bd07c9)))) (q (q (ReplayFast.packedGroup 6 0x22da066c0771b72175204fc04b1cea175203dc043019a1fcc04f832100f60c5c2128241141e03e45ae409f819a1fcc4d9804313d6006c03d8071064205ac187816d165e07842ad8d630822005c106803f013e03745a383bf0f6e2d9470f8b6883c32d7459785711366006c58983bb1b5d03761ee8392813f28ec54481e7009a006c1878169063a2d84155854d05160784778894911a20374392809f00111fce3f9807b09be135446a857f085923563f9807b00e218642a8885d082d22f64eb8ab915521de4500485d87aa16623f9c32100e218642a8807b062e3cfc08e823c8f7f006c01089de8e3f25340ca88d2882f137c26a842c873f0e7c20b88450496220a20bc249049a21321cfc83f10ba093c42b411d8b02165a03dc0710c120e7c03d811c87cb0f941df83bb161d0f9658583c516550bf600f801b13a501ee2a8807b0af60f9208ec071073e0bf4066804313d626cc589801b023a2a2420b854f0e561c2c31382cb0522013438f462787761efa08ec6090aba04742ae862700f51c7e597842b141d189e2178830873f01c4066804306420c3c10686270e3e27ac0f186090aba04741cf816d02d6358c21187c987e220c23dfc423165d1ede0268dad1c190e7e2118b2f00360e7c70e8b64873f108c5978609073e0dc45b486c50a461bb21cfc04d003601dc1cf870704321d24128439f8036013403b87031b261c142138a0f073e328c0478ab10dea1fcc0858a608f4f0c8418b85f1084e08ea38fc57b00e218241878321041a15742cb4627819a01c41878321041a26cc2bd855d1d7504760b6816b1ac60ed4211811d1b1226ca08ec3b5023a0eec6c48b2e823b0ed46c48b12819b01c4190816b061e05b4066811d05da358c10682fc85db108c14e83c707821e9a14ec9ab0772269a08ec0cd076a010c038811d053a0f1c1e082ed046e277a176c2c105da08dc58d42ed884a08dc2fc8a7f140a079c17687471e990b0611b8b0a853b047406683b5008601c44c489bb133217e40f382ed0e521d247a6898d084a26ac1dc89a7046f156c14e411d819a010c190816b062e05b46b1811d1376269c1dc89ab084a263412080f883a7028c41f411d82da05ac6b1804306420c5c1e383c116362c2c2128241140a03e610f8828819b010c11b862701f20b0400d87b7019a3cf408e40cd8f6e189c021823701f20b040b6816b1ac61efc00b803d06420c5c2128d510e3e1c0c38587ef0e3a1ecc45e83d303a6285402387c9157216346de8d5308c603320e9c5f91d02256410f8a04819b28545218a690f9203340968ab9021e0abc0e948bd969e3a04587471f8036000414880770252282c024811f13f9047600d816d02d6358c59b8b0b1d021ecc385800100ee04a402580490e3e2aa452d8a33023a04fc57947b78c4e010c11b80f905821edc2138423140e023c02382910e061fbc38a87c9018a2aa410c88bc8f6f189c11b80f912960b060b6816b1ac6279c4ef87b7058227ca3dbc16d02d6358c4ef80430ad23a043db87af13c6364c71742c18042235207cc0430c4e03e42fc82c113a627cc00f88d588463cf44f1479193be0bf62ad87908583010c313823700360bf446a804281f3010c313823700e2254400d82c101f223563db88d515090b062b6804d058201dc542870b0f66164c72e853d14fe27e61ee829c92a3279c4e985450f6e278c2b6804d1bdd23c608f8a5685fb3cf407cc4df09aa133c26d8e83000e0bf40258047166e2aa407c8a0691ab001c17e8047169e10ac50547bf8c4e1efc03886090be6010c26f84d5099e136c46a88f112963a0c17e8b369297006c79e48f193a6278c160c04d058123560388609008605ac0b68d6311aa277c4f989e311df0084740804d1cf123560b6816b1ac617cc4778b1b166e15b446a48ef803605b40b58d630be615a446a8daf1615235600d8e5d0f661c2c00080770252013438f813914651efe03886090be6010c313823702d605b43db89e7169e15a417e8a851ac6005c587803d1cba28dc3d9870b027200023dbc3d31061189e3138795886e20c2313c0430c4e1e523d5c0571a651e564dd85f910711de604787788c4f01c44e38627134e26240138423135615b43d589c30ada181c2d18543084e263433d8051137e0e842ac86af0eee171c6a187948f57181c2d185830d8a109c2f8898d0432023c0288e4e8c4f26240218071064205ac187816d1ac608344cc82fd1376168c3138607138d189e2ad84110b9508de0218071064205ac187816d046e189c4c489a70ab6358c106899905fa26ec2d18687137e271c35786070b911e9e2118b0a8f23104403d4627808601c40b5816d0d1a1a1c34087911ac61e9c31389f516062a4c00382fd0096011c5bf8abd14320b1c76547a793ee2a5c00382fd009a011c5c18b3f0856286a313c16d02d6358c70f89f91536001c17e804b0c4d1e4658f8b271c3e2c8a11bc0710d0e1a0411b89bf138e387c4e14677809601da11bc04300e238ac34086870e0a1c2c6a187b31d0212443d382370ada15bc33b86071722189c5c646778a8619da11bc70b0f663a043d387031b2639743b985f30f2208da3d3cb83170e387c5bf47918b0a168c38587b31d021c0c3f787051a86150c33b87c9009606f410c842b0be228743628a1a8ee701341d1471f82d605a401e80fa8e1b) (q (ReplayFast.packedGroup 6 0xf4c5a580e1162e153c01683b5130e0c9426f816b09aa136c3828d431aae0e3c0d2871b09d2113c13e832f02f627bc0f283fb01421bd413884251426062c06781890989062e0c5818d0ebd068605383d3169603842298b1680eb011c1e7407181c22c5c05381a1007a28fc0388b3307a61832038c1a1006626dc0708b17014e01340388b4b07d22d642b6807502830e1c3814075814e068401989b7009a00641da807680e3068401989b7009a00f451f8019014e0ed40a080750342002c01c8071014e00cc1ce80e1091a0fc43118557136e1c0c6c98e0d1c962dd20d0c0a703422d641f48b4b0502133c2ab830f036a0a6457e868516ea15f431685970c92187c6a24281814e06845ac80e1162e0fa45a5845116e1068605381a1136e0fac5a58281014e06844db83eb16960e2408441a181c22c5c053816b02d2166459983d31696114c51f8451034116662b6804d01c22c5c01080a7076a166438180768b3301340708b17070f364c50e40e181c223e44f740e1814e0f844db83dd1696166451f814101c22a342b1804102da05ac6b1801b07962ccc02683df16b215b41da80790e061fbc6c987731d121a1c2318a6516e2019c55a8e51055e0e1c0b381208b3303845468041014e0f745a583df16b205ac0b4868703431c345b840e1814e0f844db801b01c228fc01f80a707c226dc00d83df16b20f745a581a105031a1c5b841a181c228fc05383df16b20f745a5816b02d2040414d81098d1a2bf2070c0a707c226dc1ef8b590a8a0f2c599804d0ada0f745a583b5130e3a3c38186870d1a1a046c98b7115fa2dd43b98e8908c60a046aa8ab4814f029c00580e1162e20c40848a1300ca016459989b707823a5c5ac410982122ad441880e1162e029c0058321061e0c5c18e80c3030e299402d8069136e2ccc1e083bf16b22d2c0748e17040a28fc5b881a1151a0854155828b142a2b6c11d821b1e6e25120d0c0e906420c3c77a8a150425042641880e1162e029c035805d166626dc1e083bf16b206845a540e1906203844db83c7077600841e28b5916662d2c4a88a8d0a9e2854053800b13be2ad4546806914ca0194509804506420c3c56d820f043616644f7808f1de204243924599814e002c50d45778aee3612070c0a700b2016c0708a12845f1eb421640e1830e2992053c30f02d20c742cc8b59144627bc0538b171e7220c41e383c3136e2d2c01880331c1228fc5468afd054603760b882851029029e0b6816b002e288c4f7816d02d6358c5468025006a00fc4db8a3f01ba0fdc0708b33084a284c0478047027205c403980a70e261c1a070c59916b2288c4f7802500e205a42b683c1009a08bc509808f0522206c38280e10de908be0b680cb043208bc1d08e131569037601f8a3f006a26dc1908a23061e05b40b58d63042a2a344f7859916b205a418e884707922d2c06e855f16e20aac14588151082028c4334a2d8abe0372511c59916b223e458b8f39005e26dc50cc3c7106123e601d84131ba1166650c85991d5626da2ccca1901d22c5c0108599156a23e459983bb1c4123e655a832102d60c3c18b831d02da1094211857f14262db41228225002e00e401b8df7151a28fc5b882ab051623e22ccca1901d22c5c19083170b02073c5118d5113be188c01b8599147e154c22b8b70944728640748b1714162cca50ec3bb0741286e0b4816d016d28667848070942b188c78d4a0b877620c24efc16b02da01ac00b49c38a9e00b46da81a292a3155c78b41b9807e0402084c7ef0372042400448cb9246064c465425582d209540b48950933b13c419b86ac932b2b5c1e08ace9313054c02f8a050772281a4abc3c707922c3a3e6c06b1e0909560c9819b103d09460c9882e80f7010c4d0807b131a018c187832104a2084c4db898903d6109c4ce89a106420c5c4dd823d1e910946128804300f62634032806300c215444ce89a106420c5c75e89bb047a087412a857d0c32165a3a4c21d1c861752128c04300f62634031899d13422624128821d084e26ea128c98d134209444d94255932a26744d584d5062e0c7426d89c305be122c23482b912ad0946031899d008a01944d58579037a1cc43a48255136e002c0b487cd04a225660c9880e80f7010c03d89ab00d2256212ac1eb0bf6095203dc04300f6019c4acc18713291f360f187cc80f701ec4ce47cd83ce3acc4cc407b808626842bc8989011e01143e6404380e201ec0a9804292a33c9c440494d9dda064440843ef878620c2104c3ef04120ee41e18b2a87df2c2c58983bd161d08264a68b2e809f013c3e641538ab600d41f083ee808701ec0b48f39006600c402189d31b1a288a021c07b1e720c3c1908033041a209c018804302a6079c4e64153861e0c8403d8f3900660834104804302d225444ef8959010220c41dc83c313c6279c21281531396061c4e7495993be022c1f5845313cd25460f38f4e929b0edc5a34209929a27ac03d8043064205ac187816d002e00cc10682091511253603d807109be0c8426a83170aa218641f685990af616042bf823d1e7e10b24a5c9eb03ce2a2246ac8d513bd252601881629113137c26a84cf09b6278c0f38e82908f222440d80a3108d23560f38a7e88570c8418b816d019610ac11e48b78aa218146c447f382e220720f0ca37029228b207cc13f050a) (ReplayFast.packedGroup 6 0x1dc4e1870503c6350c1c783f701790316038816902da2cbc0f08a89041600e406241e183422c4c00480371476153c026802100e201dc01587050e062be46ab8d9308ae114c0d28b61168e09f42ac864f0c5a2d946c78a6102aa3d6a0d0c0710197156c01d8238817f001c03880bf0342008400f82c10195068605f8423000e02fc0d081e113be00ec01b803915962c6c2fc828083c3001c05f81a103c201c41608aa50856012c14880768583156c68d429195963d0c14841e183c201c20d0c00700e206840f0c00b01c1068605f84230342150c1c580bf000e0c8418b823d03c22a7c56f8009006e28a42298ad307a6109422788fc83c310ac7a181e1008e01dc148c7030e161fbc3d98e6d07f5078650081e1009634ca0d0c0bf13be001c01b80390a8606842118321062e0a4412087cc85230e7406181e11d02352a0f0c4df09aa133c26d84251ab9068600587b10f66355c38580770002012409481a114423d6c08f81e08343068453d428194fe28c42a28b1b0ad2164c3d887b31aae1c2c6c380010e962bbc0948f5b14ad068607281a48197050453f40bf800e068406580190042007c038816902da105405f820b1d6229fa065c0cb001108e620c839a819701c406584150501032e01c800b09be135426784db03c6032c6ab871b1e7a3a0a065c0cb0e0a01da065c16d009a012c0238aa9140e08e4065428182d202f2054c16902da02a20d0c00700e20684567804d01c200642b6807102d200e453b8415017a078c14841a180e205a40d0804d0ada0a0420a80e1017a006401c81e315220a4638d8d9507410a062b6807102d217e447784151ba202f400c803b0072078c53f85451e7506860388169166e105407088f9017a006401c8b0b03c62a047408d5b0e35033610580c5882a02fa054c0190042007c5658a770832082c05f408f803236ba004c0e100e1001e038804300160114140800700c6018404782c10152002454f89d71552293c00d856d00ee1c0c3858d930f663a241fd845515590026021800700c6023c0388281058202a403080450ade03143df801b003a27644f189cf001227cc4e687ab1b7615044ee8e7f13e903162b78043008a01dc38187ef1cda031410e8daf159d03162b78daf166d02a6021804515ae27ac5588b5d00360332047c427000d00264f589cf13ae27dc1e087a2800f0a04021804500e2001c0048b2f159e281c4f1808f0036068414887050e061c443f787151cde2aa40628219043e02a459b41cd839a042c08141cd89aa0c5c18e84db0c721abc36640a980e2157402185a31b7e161c005831d09b606d40d981cd03c618240548e0107ee19942e386470c7106861da83c7070e2c2a004c043008a00241e0856d082e019c78c856d0782272c3ba81a0882f0f040218045079e006c4ec89cb1b86275a1e7c56d078236ba165c3f700db150c1c7400980860114005807115ae27ac507801b082e01dc38187ef001229840338ab10af21e92004c07115ae283c4f580430016105c3bc8b5d0b46011400d80770e06364c003855d050201bc18784cf020a363c0368b650b0e36fc00482190216040c30485a30be2171c21786650cc621c2085c5a30d8a181c2f8400980e2002c20b8045003601dc38187151d49001e1408043008a01c4190831705fa0b0403b87050e06355c6c9860d079e08ec1208067000e2b5c54489eb141e2984165808f0dea149c08583a2800f010c02282fd00ee1c0c6c98dc10ada0e8c00389ff13a62934047810b0011001e021804500ee1c0c6c9856d07461c140038a0313b22944047810b0de9001e2b68071000e17743c8460d965e2b3c444871b15010b06021800b082e0ed459783c70581105e1e083bf07762d1c22a8b12879f0a0420b828105fa0f3c4ca8acf1e7a2b5a1e7c0710c1220a46e08827049620e2140c04300d60a0418b8065064208ec022800b00e2108c38383cf156229d454f89d70c1a2a92383c3cb07310f3e0218045079e2b7c5ae8a9113e62c6c306c3c7000d0f3e17e8dc10086011426287350e1601dc1e7822511d6166446a83c71295166656b83c7159513162b985d5037a113e1128a0287f72ac455c8e8115490f3e50783c714090686000829103410a061408ad713b2010c0328a0300d62a7c0228071079e0f56785842315bd0f3e1da83c715960e1e2088d588503010c032806b0502108c7a14281862e010c032832100d608ec4144271917a2a7a0a0c039028108862a88e2283cb0dfc37441a9807e06a20d0c12f139d063621282448317156c1c941898232058a0a0c55d041606ca084c57d1b65038620a8dd0819f0ef441840a78aa23c5a050c1691b9d01d61db883080e3029c03889b707da2d641f58b4b01c22c5c0b5816908a628fc01880fb02ae0422038c075166601340708b1700e22a3401680a7076a01dc05380a116960fa45ac8075166615b402680e102822c5a050c075166601340708b1700e22a3401680a7076a135426d848d01422994241813700f2029c037807501c212341f88b33162e0ed418784cf0e06364c2288e0d1d122dc45ba85710aa618b47318b6d0c921b146a240a1814e01d40708b33162e01c4546802d076a08843db8ab51a9e2dd203ac0e1162e01c4546802d014e0ed41e98b4b00ea02840a28078814301d40d08a3f00e22a3405383d516b2))) (q (q (ReplayFast.packedGroup 6 0x10660c084190305074601c87d880c7018c0e84419806e02ea20bc183030200dc6f043fb8a6614bc33a42ab87ba0aaa1f2c73f1e050f8e01c8ef287bf16ac74943dd863608521edc5df0bc214ea1ecc35f1cf90f561ad8d6a81cb0ee407243ab80960f6a1d0c3bf07c50e661df87b6870f138c71343738a0230e21a8c35f1bfd06b627f81ac80cb15340324321809a287218ec36b1d7d0c3e1a48cf084431424110421f86b6087a17ec05f1db5095628b825485df00b478f410b8b06042a176c05705dd047e034811e85830cfc75b42a1807e182a14ec0551b1d0a5619686a88527325c33d86830d023252069c29301a5037e2af80de85230cfc754428189fa3c82138c3e71d5d095e0358dbc8473060c79780ba84430d84360421f8a0a1b22104c3471b9907864f489e709c107361268350835b123c68f4125847a09040498cc2821f0cb43dd40e5804215b424f80790e06364c248877281a7034c1b940e1809639b206fc03f073503360b5816d034102fe2ac8488814f1abc03dc5230dcd019614581a48057156c4fc401d84fa1742004c543078634ca003c01d000e00244d7807b00e2038447c8037134e114c4c84009819a01c400480e100850026004801d09aa136c02f805d00fe016402d8483062e0c8411d88290fee20d408380a714a1002600e8009008600ac02f807100ca20c2053ca4f043627f2032c153041100ae004804300e222dc02f806480130334004401d8056007402f80cd017d00ae003807b00e2268400e8169014e26cc20a80e1017a006401c81e3084610944cc871b1376263439485f9043e0a5200ec00700e2007401580df00f638d414e883081bf0334015801d00e2054c070804301ca016c06f818714b5039602c89891061037e02d88310772061c52b402b8056001c03889b3019a0384021805900b6283c0c38a60803b0fac00e40cd801600bc02140c580ae037a059c0570fd1007600e800700f60ed41ee89a700e210540b480e1017a00dc01c81e313222664054872b08ae1dc44df8559138e1abc059401d87d617cc1da802b000e01c40b4807b135626cc2b688f9082a00744d380bd007239740f189990f62355c054402b87d200aa059c02d1e3e0fdc244402b80561672054c02d0a9e068a032c4df09aa0164216402b8c3201c200ec16902da02dc2e180b8800f01c4059801d0056001c03280c507c90196038837b000d007603880070aa2186400e857f10b9007603880070166033400e80650012010c02280770e061fbc0548063155217542138b36815300740388007016600240668043008a01dc38187ef0c32154475e8b37098a0474554401d8166001c0b581690152006c00e80e50f7e0bf44e68e1702f2279c4ee810105421a2c4fa40e580e2001c05980a9003e00842a880e5047229fa072c14100e1033600f802102d205b406287bf019a29fa054c0b300e2038403880071d7a013403b87030fde019403880070aa202a407285811b5e15c42cb8617170d02a60218063015103961ce82711e860bba054ce21021d019603880b300ca2b3c05480070aa218640628acb01ca0fa45698021159e1edc7258ae681cb01c40598065159e02a441840c587be0e62054c3b507760492032c0b300e201940548ad3078a1c1c56540a9800e029c0384065818a019450180b313be2a7c025800700e202a456983d9116e2b7c78580e113b102a60628065140602cc4ef8a9f009602a41ea89d8815303140348a51026e02cc4ef8065153e012c003857f00e202a471b807915961c0c3f78451098a2b8c56f86050756095a062c0b3017f002402140b3800e01c400580430076031456580b307760f1456780a715a502ce06280b300562b3a059c00b008603140388007009a039454f80bf0af602cc10c80de817f2a7c56f80bf0fd2280a072c581035903160158071000e03140728581061e0c5c418843504aa08841c2412d832a229a072c5810016010c01d82cf07c90316062802b00e2001c072800b008600ec5528aa907760064087cab90ae236ba062c02b0016010c01d800700e206dc02580c507ca039405f8f43021e1c0c3f785d5037a15e459b410f803201da072c6190016010c2d1857b0f4e17bc05940c5836e00ac03880c5000d037e2bc8e38818b002c26f84d5059e15ec21680bf86420c5c11e8f3e8167154418784cf0b46181429d85f1039a171c05985c88057001c2bf802b00e1023e04787fd01c62052047c0e701ca1fd2015c5510c322172003c06f00e20c840b48317000e00ac1da8e350b32023c1e083c712ae2c2c004800b003200dc01c82ed146229fc58d8425048215145028047043e204c05f8073013e1c143818aa51aae1c742c68dbd1a9206946a98463055e037c0878a56817f04a409688f0811f00ac0038071076a38d42cc8b1301c20f145a383bb165e00841da8321062e002c01b862714762d742128a0f0482011c0478073013e1c0c558871d0b1a36f46a48d5308c60abc71f8a60811f04a4096811f14c100ae05f802b1562031459781e10af2023a0f0c009000d068601c8016818b001c01580bf15622b5c02581a11626008403b87030fde17542118b5c805702fc00381a1162603144ef8037007228ec544854f0056078457c804914c23d6c0aa8453168d078605f800703422c4c06289df00722a242a7802102d2) (ReplayFast.packedGroup 6 0x2bdc1de8af491971a245c548a99396232a096c12d1152065c0c888de94cb2c243418b9294c329945308af695232a441dc83bd16212a4659683c316192a365b3867f151311545b14a858d1a2cb2540c6830d022bda53fc6a30d42158c29d4a758d460c8c18c869f14ea2a8c578856f1d02397458085f30b0a35442f84a758d461374350832509a6133453a89530a76161453f8683164929fe7408a7b8d062e1253bcb6f1d022c6253ac55d0ac229d42b78689157d29d668e868916e529a62b6856f155529963468681160d29863418b5494b7054c5a64a57955e2b547378a0c94632cc458a83bb13691d1e2a185411641096619f8a308467068c3a382588203147c11940fb81f63b440804a5194a222742d8889094a316bc2d68892949f0cf40be4a4d8ade36c2521c9ab106d1cb602d80311ca9094e02b821d0baa1cb412941d18402074251fc5791b8d0e966c983a4946f00b40d348b5916a3b7a519c54d08591fd600987f494631b8c3594a2989ee06123e8c33f0dc60e122f0c7d10bc1116624c863d09da1a6422384ff1c761e6c3ce87890fba116435383f90eb51e8637f87a094470cfc37085c294430b8c1ba4a1d86c234123b0c69b03ae1d841a843499842190c6f5418f86c2063a103c349040d029e30d80a681cb013407243a1803e0e82032c02900c9286e27a8eac93ef141470349c380d23b22384c3550e1126ee23c8a048ebf0a9437882a28deb0cd435546638e7a234a06cc0ed01b1026630880990dea145c3af40999376145c04c82f713ed026604c8517086e36a468a80f31386198a509c73d1089283e1b78326940f27e441849a18a22120a37ac40f0dea059c0798da889a313444d04a0580d20eca318c80f107618c441e4a038b1a14ea4fac7e903051bd637a89f485570aac1ca49f991722ebc4fc8bbe940314bc1d949ff9c8a10b200ac015001e02ea4fec0d501f51bd617b840e8d8313f435b43078672372204cc43313ea0c1c130861b081e0d0417b8d251d46026437a80610d811286250893493eb145c4dd86eb13ea200245cc8b9195a0eec66449f987722eda45cc3c1078e32922e7c55d0b9d0dce1e388b881b3112c06c43078866103c4dd862513f20ce437082f71a52166c189830706e527e628b89f78dd627d618a89ca93e7046433242a99ab20e4c37b855f055127be27e8d35012608e24f4c5530aae0a924f3c5010f250676407819d0fed03de07b839493c7196c62549df90a2217c12488868557010415546958dfa1a524eec19910190dce4ee8195104620744088373102d27760ca8824881f06643fb40f7868603dc01d817c86e716c41b943dd80660f7213ac55d081d036613a80d891b7066c0ca88da93b3037c152412d8336066409644b782ba12da4ebc05f0066021a4e9c0330a99273e2af864885570d0401d803f055527361d985370899272e0cd8f268ee31dc441749c382ce057c23c84ae937f14dc297864893771b6c4d549b7892624824d5c19b105d20060cc819b1001268626b842c93330a9c31684888ee3266441444898ee212224ccc249104d22d6009800b0201207e0c888b4900f207c0c88806932b34b43564115822a070c16d464d8c9a14c40be42bd864e0af411d410389fa040a4c8c591106126362b0864a92c718f43208962931302bc078817c930f14542118d7e84f718d413d498184ca0e121adc10d06b5255e08b805902c925567738382851b0ca414642958b5a0a520ddce730375254e2c48d9c874f14441d347bf9e023cbc07f442b8f7e16ac21547bf8f7e25524a8c349064d252e2af864e928b15742e346938cb6124434946378c6e112c13d48f984f20b5a478c015001e02e2182c6e70df5089e182826d044d23be29785f091ab09dc16c41bf8ade06fa45ec7eb1a09177e1b585de916f15fc29d48a7888e116a13fc62d1e5219c2113c2d7036e089a0f7c30504fe07ba1adc35b0cc2377410f48898aae06d2438cd2d1a0921762788b791bf5211e0208ef88107003c0098082818300f4060481b807200dc1514815868a0a6c1c147fd8a8a06921d3c42d074e110a3fac00b01f51fa6008800b01751f660178ea68fab0d0c18347a78f4e00cc151430781e60c1c75a47bf8b6226023dbc4150b9919d629c85350ce91d563aa87d48f5b162c33a479189be1e423d3c2a30ee206ca3d1c55d0b911e4611f8f2d0386005a14dc29b05011de6316859f0c911dd622584e0860f1dc418382a28ee30a8c2b082a68ebf10dc25b474b8efe1e241ff84c308b11c7619a87ba8a4f0d9c293471586ce1b6c76842298bae0d7c11483508c071644301470d8b1219c2383c58b0ce1149e36d852685370a6c78046f59bc6002c6e9420789fa34d410386b68d9304542de45878b0e17c2360c0f302bd1aa62f78d770b16018a332c27305a9198e26384cb0859026604c8de3042518e601780848c4f15f4338461387da1672306c35f1a09182e1b383828c0f0174762460584ea034415145e1865a1aaa2efc66b0da10f761a083dd0545177617981888a4f179429345c38b7e35f22ccc117075a121a200c38d0801077635181dd064d153602c80868a4f145436744df81923a2a26ac63d093e184a0cfc19f0545133e6f1800b1bc1131603381ce8913192415344558ac21922227c31b061a0a92215c5ad12a5018e11e80630481)) (q (ReplayFast.packedGroup 6 0x150c379865d8be606ac2c9462b88ae2c0c51e413f900e04fc5408b488c532c2c5a9413f900e295452c813f0c222daa09fca55100e296456f8b3b05ba26d40d58b5f16d6186c5ad854715e61aec2d0852316762bec2ba869d086e18a43b9813f0eee244c32f87a88c5315d432e875d0ef60c8209fc933125e139c28c879d0f1216842a385750ee624b43bb81190f5218a4457862b027e117259dcafb0ca60e742698319063e1364531848b05b22cde23482b712292bce34f883c94ab2b7c52c85f30aea06ac72e87af1b260a743418a5505ba0c844d24adf900e263c58a46298b4218a43d44a5994b20ed2552c67b00f62a92563c2d71b212966563807b100e0e745a483f115020e261c48a5895972acc3298319063e2bec16b82b5123108c6351869f0462161a16ec03307d60b72563c80716d6194c53f829914c92aa65c78b2908ae292a048c03d01212a9614c8b529527194c5638a6482b30fac0ac808a94ff2dac33d8b8e80f71a7434f807a94b319ec5a94807876a0fa42ab8a591596201c5888b5308ae28e40bc867f15ed201e52c867d14b2155c565868516422c140bc880694b30ed41f4855703562b2c5498a590d461a8453f4a93873a1a84269869f09b22c942be8d9b15b62a9a53fc57d0a7529665aa84511715222633e8002900f114c5234731948239ac5b9452d926a313c49843b5835620c20e8c21d11f906ae1da852d03561cc40e88d59152622244038a9a91ff1a8c34e86190b8d22260d583b503a2356429687311526211e4038b4483a30ed43878731035614b41888319152607444238889070a201e291880691131a7434f8b450c3e1ba2423c731035614b45498847087e3c6a423c1ab0e62201c54d41758af605d220dc9ad16722b4459a804b15cd074626e84cd0c3a074420d48078d3a1a7c30f86e68e631cc40d5852d15491cc60d5852d076a1c3c216caa9135a0ee44d4422f833a201a0d5c52d076a00cc47f81ab1112211c1178b311522022c02e805b14ba2aac18c831f02ba29fc57a422f8a5a06ac4238033111223fc02c805b00ba08bc1dc8730845f0ed418c831f162a2a9c52c8a911c1229fc57841ab876a022c47f805909a614b435184dd0d4206ac1178b310aae10b429d422f91fe016c2968a5d00ba2aac18c831f14fe2bd40ae822e94ff0b8415982d5105906ae47f831900b6017418f81ab077a0ee456f82e105aa2cdc5798311063e297c53f8a58966f0c4418f8aaf154e29fe0ac8a7e95e70acc4164adf86220c7c117815d02b22bc453fcda1054d08be29683b50e1e2a420d5c8ff00b2016c0d5873111fe016429683b509ba134c2ab822e835723fc02c84d300b614b426e81ab0e6210b62bd842c83570c6419188ff00b2017411d86a30d4214ec2ab81ab15b234a43b848ff80660ed4043452d876a14b44eb88fe8a5b2b7c556852d14fe2c521bcc4d30d3a0de45b54adf8a5a0ed41e4870f15bd0de6291862506f12b7e350869f1622263c5798b24931f1a0c33d8af105322c82483c67b170116ce2d085f50b6523fe2968a7f1351152e33d89c08a5b1a84351852d0a76161426984cd09ba0c944a98a030a960f1c1da832306321a7c4eb899f138a26f41d78425048a263c11288ff0cae241a296c54b07860f1c1da81c18ac215742a1842515be0114034806b00be265c4cf89b1137227044c7856f084626f42d0822503822bf44e241c18c520ae4296873703812b7e29783b30ac2275c4d889c108ee19ec4e2454b955a0ed42a589d713692ab62ab88b68a970f141c583b516922ab42a58ade9667087447d4adf884a1cc65088717830e298a2a5cafd16ce0a645b186290a9601a46a984791d0a39042b3842515662d7c508804b044a2b7c15781c10e5e1cc43d487170b422d6c0a08ea513d92b7e0aa8120955b01bc1da832306320c7c57d8a8d15be01a46a9847916ce39042c689c3084a2d7c559824514220ad411288fa951b2bec35083190d3a0c7c59582d5151a1a8434f858915592cae3288f4704ad2c9e3088b44853f012409a829e959f2b3c582868715ed280e35186a11405082e351869d0f46171c10583f71316009c0364b238d0a2d2258fc52316370e046ef4b179cbe01e2585c6a10d3a1152583c6a10d3e162c3374b03807a3b7257ec6a10d3e2bca57cc67b157d1c36350869f0e192bce2c484770cdd2bbe590868716212bae59e8ae38d0e2cb214cc6a10d3a0a624c6c0611ac90a6614c898c809f012c5718b31084610945af8a110ae6175439a804f0e163a42571cecd1bae2b8c5af4ae78bee1d22571c42714212b7e1da8e1914612b6e350869f0cde19c423182af15712a961da8aa495af195c5c94ab99c0628fa45bc6a30d4222da30ec61d1571048e068814f02452b4e35184dd064a134c2668b2512a62c32567c68d0d122d4a565c6a10d3a1922563c69d0d3e01ec5404ac3803614fc7984abd87fa0e3a55cc6a30d3a080c3d14ab5884626f253fc3b50e1d0a7e1e3829e91971a8c350869f14fe14ec2b08ab5119619e423b86a109a61a7c26c867109092ad6350869f16ce2c545b1867908ee2ac62288b48955b11dc33c4aa987820f1c5864aa58e1e28c254fcb49078226c254dcb290776272254bc3810dd12a4e54989b1165a0eec5884a93952626a41df8b0c95270edc1e289ac8c4f1a8434f862691bf) (ReplayFast.packedGroup 6 0x15f43428b4080db155c35186a10a75009e34e869f004318940f24001804e108c00c8aad162a0004010829900da2bf41bc406d96c62ac458a40218042151c55681ab15f601b455980a516920eac228870516c6350c2b08e6b0122114c1f18bd6814b2ab40d583190d3e0c7c1e98a8d126a11e470c892d13862d9c330891280db2ab42c68a030ac22d8c2288b4907a6354c5464027955a00640d58323063204fc56c804f156500660418019004e2c342118b1c804f00640368083014a009c4d68af505f62a12052c0a5004f009c55a40a58532020c4d68b3d05f62b8a036c019010601b459c80a501062ce4037858f0356029c1f88b271261029e59c8b2700f62d12052c0210002020c0d586a30d3e17cc2fd8b4515a20b745558a69014a2bd43418b410b0617c410c8733029201ec59640a581060a6403d8aea80db00640d5806d0532108c5c0869d0d0e2d441e9829c80ef012c526406d803201dc21183d30b1e06ac18c831f160201b46a98b2b05aa29ac48982b7119501de00c842316a21a34580406d8b1229ea01ec0330ba613742698a32804f06ac0704019835600042fa879510710006041803d161a000459a40058cf62cf2000c14113ca009c0d78b310c3a2b440008b3903563a043d88d4300da0fdc053861b1689000600089ad04ea078c0a089e5004e06bc59881ab0d3a1a7c30480a707ee01b43b787131e6628244e9843b0dce2d12000c14113ca009c0d78b310c3a2b442ae81ab0d4200047408b390c12029c2b583f7155601b43b68676800305044f2802703561ec43d98d430e221c2c00c800100ee078c09480050092029452e816f01c6030451a41af8c3a2b440a089e50aba06ac351869d11fe18641fb87a303c6184c4d681af155610bc6b941af809619dc38287030e221fbc79985d51412109c59c403d83561a8c3508aad007a2c545ad81410aba18744f68a030a762b640138ab30ace16145af821d035e039607289b4835f012c78e403d884600f430e81af0c3a0c845be41af969a1a1c5858b7281cb0f5c4eb40e187ae20c201ec38f01c200f456e820b1a6e006201ec1ab0d461a7401e8b6f0f46039421e8830807b06ac74087b10f66350c3858019007a06cc0d7852f0ac22dcc22b845114822d3414b83d31aa62bfc0e0829f14cd00f60d58311099a00cc01e8039071226e4520818507a6000407188c6803306ac75980e500320b2a1c7c083163215744c78ad281c306ac35184dd064a134c26680e1041629dc740855d1406254c53a8b850532241a105c1ab0d46137419284d3099a2b8456e85690aba39744a985f315d22a4c5768681154903860d587b11a86038456e814113b6009c03683f7014e186c57640e18f5e1fbc0708b6f0aba280c55d8e6f084a285a070c7b11a86150c0d585f901c224c41e983d707121574053820b07ee00841c74389969a114c343873081c31ebc3f780e104270c8c18c813f9aa21f32070c32306220c6411e813f0c36084c55b82fd043a03844dc413f83562b1410e80e111fa0f5c4e440e58d461a742e740a78d461a744a24091804e2af2041cb0b027e02442468aef012204fc07280a708a2114c4e08083148d029e053813e81671a1c059413f8122201c58a8b0b08a22d8a053c0a7012202ce3468b04814f1a1c048c091014e02cc09f868915ed04fe05980a7012204fc048852306220c6434e869f0dce377c3128380827f1a2458440b3827e201c5b38b49162a02440d586a10d3e02cc297866f08c611ec53183890b4e26d21c4c05515f606ac0108135162d0b7630a8230816704fc4038b6701222d2458a80a70d461a841da80b30b1614ea059cafb03560c6418f8ab3016626d41f582dd029f298c16a8e9e8167015c0108adb0b062d7c0598a11029e1c0c719414f8fde364c3cc8e51147e298c1578463029e2632053c8070d421a740538a888643189403d40a78d3e0c842a1853f0e8e2c4458c80a716510c860d583890f5e364c3148b0b16420c842d389c0864315b419043898c5215b4350869d08aa06ac2984091827e201c0d58389053202445b18b8b0ada1d1c1e687af0a63164c2f9807b171d0f361638abf00ae15b434f87ef1b260e8c23183cd0ce502461c4813f100e02445b38b2505f627140108b9300f6189430d8ae90f6a000a17dc1ab0b4d02461c48807035614c4163809115660bec32e8a3c85f7115c58a4091858e18ac55385750c560b1c553809102b60bec2ae8eef0c4a2adc4cf8aa100421ed2163c6a10d3e162c16386708c570a643a381ab0c561894308865f0f562b6c58e852f08ae0244522465f83562b3422b8a2b0cbb02442978ada8c570a6417d8aa88aeb115c5134531871201ec17d8389053201ec55443b58d762c5217dc1ab01220a5c0ad852f05f60b1c56d8ac4871304fc1ce86a109a61a7c26c8b1116aa0a645a9845714720244297866f1baa19c214ec63d1265020e019829702ae020c07f413f900e0e7409f83b5053a2d241c483f0853b0ed409f880705320fac14e854b13690a7652c813f076a2b7c2208575100e06ac010865f01220a5c0ad85310a7a1574315865d0f621ebc6a18d93053a2c0c5338ac313a208043da8a528c57056c329839d09a61364315848b096118ae14c8b6302b618aa32fca59027e2b7c14c88070cbe2d8c35dc4571479197e02685750356))))) (q (q (q (ReplayFast.packedGroup 6 0x122a033c02d1aae190c0d2405381ba2d5c0298029168a03745ab83bd00821a7c1638ac515b614bc0338673055e0b240368ab880cf00a45a28141171203745ab83bd00022a742b6804109a613642318483147e085c033801f139105060148b4501ba2d5c35084d30d3e13640a08ac51b3603740298b568283014c1de871081bb050406e89c8828300a45a28137878220c2033c001153a1a8c34e87770ef6355c3d9871b0282078c2f985f50b922df2030c9350cb2244a022cac505be0ae448a40298d461a84033802916d615fc398402980c22d5c0338001153a151409b8a4b00521ca43dc80451726108c5c481c9082606fc4fd41c98b1e28b453f41bf80022a742a283f708222df40f685b2826f000454e854500ce01845ab82a10ab61bdc5be83f7026e27ec0f68de70e521ee42d98423171104de11180668237157c501402980022a7401486a10d3a0694032827d05862e3a033c8311652019c5b583c7139201845ab80dd9c120102033c001153a2ca4016806116ae15fc6a08a7300ce272421282cf142a287c5be8aed04ea1cac385812f0815019e2bf8b2900c22d5c02f8e5b1bee292c22b8b8e80c301145c9868116d615fc35186a10a76154c33e8b8e80a71a045c94045906201145b58afd16ae162402986a30d42017c0304053808a2dac57e8b570b121a8c350805300c327241e287311651014e020804516d62bf45ab85891c5237dc72c83791651011670c8a7300822bf45ab804513923894562856f00a620c41e18b290846054c2128b8916fa287c2d085f5044a1f02022ce1914e6010457e8b5700022a7400f8049026e0f2403c87030fde0b1c3868ac5055e06fa020c041161201143138b930cfe19245c7404596121a7434f8b6b0d1229943bc8b8e808301840338b4504ae01145b5804114ca11dc5ab404580c2019c5a28a030b1a011418c831f0aa615545c78b2908a22d5c6b689bb05b1019e03086a30d4203745b5858100ce14ea06ecb0900022a7406e89c9003e0f042a2811b14e603943828d570e8e069208dc06105a62992030c2af1612000454e80dd1392007c18c869f063e2b1416b82d51c322d14728872f0e6a355c385828307422e3c5ab874708f60694731854516d501165848001153a03744e4801f06321a7c18f8045055e01840e48ac505aa046c0348b451ca21cbc6ab8283171e398c3a387fd16d507260228001153a03744e4801f0d461a8403581c9168a14ec03383cf16d5019e5848001153a0374188831f0aa615544f48b8f15360a1c485406186320c7c16b806705b1011658484d309b201140358067168a29cc0308b9309162cda030c6a10d3e1c1a022c045172601843868b4480c301145c98ac5161203744e486a30d3e15e4102873505da391c10c8a7300c2287c3d2822515da2e242c186150be108165628579008a2e4c5848001153a03744e4801f0d421a7c38583a116ae08145c782830e4a1fbc1768e4714e6018423d8a1f0cf208942c18b88840b1a7434f8778808b2b140228b0900022a7406e89c9003e0ad403e872f1aae0a0c5c7874900d22d141028e0e8e932c240008a9d01ba272400f8ac5008a01f439a870b14e604d40394205840a2a6a324c6a10d3a154c324474780022a7434e827d050e17445c747338d461a841de83b716d62ca42c087318aaa14ea38fc001153a0ef41db8b6b165203a40a989fb1bce2df206ec0dd00b2016c50f818714e503765848001153a0c44266831f1d56021c4fd803114960a8c0c280dc8e2714bc33747118b062b6a2b5c319063e194c56341938e221c7c0c988d68abb032c4a586b6819b15742b54043819a010a316c62d11f11c460ca819b11a51bce0ca819911451b2e1798e488d77195c38446ad8f161e0233bc63d09d627da32fc38906a1197628786ca8b9f0d8c2e7462b85e235a2314c50106a118761b2825b1a5d18661c486b08c270bc416046098dae35fa2e7c2f11dfd170e35885bf9af238ea2d3c9550119164e1af87608aeb314c060438186ca097c1c04567867a38521ecc5af07b114c629888308a6b0c8c29a4563891e14622b0c2f51a49150e5da85431779155e4ca86c28a870ee45e5453f86762dda29ac001041d14c62168a3086f311441bc429984b60a62246c32d07bd11562df874e887b0bc41c144278c82348211cc4fd06961d3c2e185c104710fb637085c11da90f8e1a58184876b0ce41da43d78cae34ac11043cd8666345c61043b584e60bc415343ab84e60bc41b182d4871f12b441843899af214621bcc453187503ee1b380fa85f7096c69c42dd993e33bc3468ce2859710d441842b78a16120a14fc2f7060d0a661b28da6852f13dc292427583d202a212cc1871885082e19d8e0a83cb22e41df83c9078a329a0e0c3b7077a2ec20d9c3c3177106be28684e083570bcc4f941798bf21d220bac3ed1e11052629785350b95039602480e4828315142c940e5803e04d403c40e1867a38c2060c3350b5a139c35640b383d62b9a053c4110ab20e4a052c5a311de171a048c4f504b1020e2c48dfc80db119c539404196121a345b54001800201042b18d60807b1a240598b5280332d343468afe8003020c00c8001007a0394598403d8aae2ab44d683ed02ea00f459c40018032020c0008b0d166201b40bc8299146a115c59e406d81062bd44238b2d00da) (q (ReplayFast.packedGroup 6 0x12945a4807b0a4617cc6ef83710e89009e55984230c222cc403d8b49077e013a002c029004e0014022883100de091c000832306220f041e3805700f6148c2f986110c36377c107837100c22aac09f841a80c32bf403380611581019e2b78067084a01b2033c04b0e89015e1e083c9048e00041918319150e2abc596804b084608f45a885f9043a05e448181e90c362d32022c0570052009c002842300ce01144184067848e0c8c18c823d00020c444cf89bd0bf20874481861b041e019c47540458052108c00280270d42134c34e84d900be03a4059804502a2057424283b3037a14bc06e82f70c9503760148027000a03a406e40b38be601ec0594045848e0c8c18c8423047a0112074c029004e091c188870d037a385404540dd81ba017c12383230632108c11e800109a613640dd80b3008a054424283b301d214bc39783d11aae0bf40448aef1de20f0c543404580be091c00083230622133434e869f0c7208340c1810903921ba430d804512990726372882103222022084c323048e0c44000820d0d3a1a7c37381090c3601120ddc05f048e00041918311099a01ec291815d0c36377c31c820f008a34ec084c6f3103e235a074c05f076610942978a5707a20f0c57740b38bf217ec5a88b6f0786054c58e408989ba134c26684d903c20f0c4f040578052009c123883103a20014000808901660ef40748109138a2b0454c8b55170a05740e4805702f1042601480891062009c002824703a202cc1de80e900821a7c0848673037611ec54f8a9100b6054401a80848377134c26c848300f6148c2f9861b1bbe0dc425b81ba821300a40448831004e001412381d101660ef407480410622042403d85230be6186c6ef83711c2a022c0ddc99f137a019c1294109848e0c8c18c823d077a2a7c55781091e922d42074c6a109a61a7c26c861100f62d543e38dd51d2902ce35084d30d3e13645a080b30c221f1c74a807b1ba902ce09f8aab048e0c8c18c823d1e922ce2044c029004e091c41881d1000a29a4000832306321a7c059808901d22a0c2a2813f03d6184430d823d16722cd42d0821d128e196432a81ba83d701ec3408b2c827f0004541869d03d2079c59a89e50c361eda074c653004e00a426984d9077a03a4084807b0a46057409f410980022a1c0f4810881d300a4013824701d20746188853500aa186c03d8a908393134c26c81e9021201ec291813f8c3612d4022848b00b618e2084ca5b152103a61dc83bd0052009c00280890b2219ec084807b0a4618446ef837104a62e040748b1c8213137418884d3099a13645488b530abe1bc4733818114723d3c0f0408995560ee4030caa701d22be2002c027005202241238213058e134c26c8061058a20c4245842d000a01544e289ad132e0ef423489b111e601ec30d806680c30b1c3288061106200161e0842d168203a400240618ca20b1c4e28061016710b4074854a80c31a7c03040278052009c0848aa1027e268c044c0b302a23d6c04440b38392022c0ae80b31061072602e8ee0827f0c8c18c8831078204fc56841098392268c0848ad502ab0f244184109821207244d1801f062213342918ddf026e2b4457e8ae903a205540ad8e1514a6060415c8da9122d074657484b508f215dc52941c9906206f40e481d1096e2b520e8c69d077a0f0c340868715a22b345748ae50e1a0bc46f641c98a462b541de83c315a22b340dfc05f1dc106f634e869f1e26377a013c027005105062128a0c816702cc548410980021a7434f802114f103a6350869d139d037600085450a822a52059c4d309b23894242825680db137426984cd09b2086c7a040678002266c0f489b8808b00040338045151d019e0f481e713e1015600083230622083471a853480a717ec2a3802d03d23cea00ec01d034901160f589d4808300a430f859c805301540298b6b00522d14269869f09b20104022806716ae0efc4e4827102121674250843f090212544c1406780a62dac0148b4500aa0114792858101662b12022c001153a0c8c188869f16520edc5ab8a1506f62bb41078b7d03d223da020c05500a62dac0148b450082134c26c80450afa189c03382c9037a120a022c05500a62dac0148b450082134c26c804500da120456281410167015c792857b171228541bd80e915da2df405989fa818b0e943924045808200a45a2805316d601540628b9301ba01145ab8319063e196448a82df0b0206f67928141855a2a6a022ca7317260c6418f87330089037602a805316d600a45a280411af62b1432c8e510e5e355c06e8b57077e1c7c4e440dd9d0e0102062c05316d600a45a2804108c6019c5c9846508d22d5c7438a7280cf1a8434f857d0cdd015634f805508c6019c5628b0715ae24d2033c05316d603145c4857b00aa118c0148b4500022a7435186a10d3a1a7c49989351bee14ec5c7853d0aaa2ca4033872f1ca20abc3308679172503160298b6b00522d1406e8141018903762e981b706460c64576823d03a101560298b6b00522d14020892d01ba2e242b880550efa1cdc0368ac500ae06f42ea8aed0283086434f86230a5901b626984d900d9015651f83a3158a01546bd8a7281bb24b40298b6b00522d140208001153a1a8c35084d30d3a13642bd89331bee14ec5c7853d0aaa2ca40338777147e2b14036cd7b058e) (ReplayFast.packedGroup 6 0x7045d640558022002c05c4053821a0b9432d83591a21013e13985bc809b09cc17982a680970ffc261845a809319044fb40479842011669f8e3a80830084366403d83b208ec68c80cd041900ee0ec80ab018e026a016c50f0dba0d9c36640298a1e13d436680210d9d009e040807f002d00862c18d811a89006e023801b00e5002601d80cb0736157c35b40058052002419080290012148c002831106322c6a00ec871021d006627583488013007400286a3001200645308acf010600f200fcec505b2072a00cc019001200740028029000200845438af7162200f450180270e0a298470c8a5f01ca007c4d8402780022a1c01685450d3a350c6ab82ef015206940248559169a07a42d785b1004e2b52010c009003a0014010803d8d42134c34f84d91b362982013c62512fd008600e8005000200843468a7c8043002400c801d000a00a40108a030d1a2bc4312802d004e14f434e897f04622c042b486871cba3bec58287b10ab2355c57f85b10151009e2f98231160217d43438aff0ab22c12010c21300110066002801d0012006431d8ace8033006457b88df160a0f0c501855f15e100663468018803f095c328808b023225247534019803e00640008a8716a60084548858d1406108c2ac8b51169a15a42fa85a1004e1ef46ab8de70fb20222013c05d0bb208640e740218d461a842af853b0b16298200fc3c907820f1c5a98b2d02362c4200cc9b113820ef41e189ad023626a2004c01d000a00041918311063e0134004801f0042006401e899b136227041e189a90abe1bc40538e670546264c4dc898b042a009a01ec0010646137418884d3099a0c7c26c83c9078e2a1c5a98b110abe1bc40538e67054628e45a6821503c2009e14281ed11d9008657b83c91349007e4cf83c9155d0066000831f062218ec15283190032266c4d88287077a01044d68e1905aa265c15989088033000418f83110c760a941e483c1150e2cb400f8049050601143928e190fde201452f4009804200740028001009a1a7c34e802906220c6418f8a61159e00640048a9680331bc41518dec801317cc00080090d1a2b545438aaf162215bc029861b00310026530800115ee29f456489a515462bc42a280770ade012c004805304322c040858018804300a431280290d3a1a7c373801d000a013449880210d3a24cc3518431125616ac00c85c70bd2156401e8026804300140008311063e0a8c48580570041013600e800500020c4434e831f009a013c39682a30ba1013e027805515ee2abc52f88050e5e355c6c38a390de220c4548818702810156346805500020c7c18882a300af1a742e840558de20fbc578404f800229f43468a86809b0014567801c80932bdc1438b52808b0c7c18c82d715ee2abc1c88b54808327144d28319063e01144cf401d80820072013c69d160a0a7457b8af1078a2692010c001004229f454a8289144900866d28287051628ba00ec005005200740138b15004220c2013c00115f60c4418f80490ebe009a024c00115160a1c1428b630de228f2010c02116620c4418c83b7163e2d22022c2d70721009e56c80011516015447681e903ce0112010c319063e0084109804905ad008657d865100922acc5b382b515b20c8c18c81b7004218445af823d1665008657d807b164500760008a8b000a2bec01486a306461a8418c869f063e00844da801f003a2acc025802700ae01245b382d7056a01f448e872f1aae0a0c5b1804d0a7616145af86251596175c0c688fa809b1a7448d80011516007c29e855903462d6c2d686251231012635083190d3e0c7c70c858905aa19c2013c029000a008400e8ab315f60c6418f856b16ce009c70c814e804f001457d8029004200745598001151626d4025801f1c222cc200ec831136a007402b8027162a0f14027402794062bec531813500920004545801f0abe2d8c0d88282803b2bec00e8e1904ae11e45918b66803b000454589b5003e2bec34e8b31009a015c013812900f21c146ab828316c6018458a854f0039018600086a106221a7418f86f10abe0a8c325402780ae26d4013853080af2cc44da83bf009f0c845a4402780020c4418f804f004e1bc41528d66804f00045458afb06220c7c1518026809f00045458afb06221814068802781f228f2010c08b005200140008311063e1894010805f00f6013c01382a301ea021a027c05f00022a2c57d82851dbe28f2013cb4906221334771814b147a060401340218c4a01ec0008a8b15f60c44266831f169200840a582a3147a06041428027804e114c58a4027947a00045458323062200d40a9839516b6104c4f6821502e207b4468402196922cc40008a8b15f60c442698319063e1364531848302c620c42338031076e3a9c58a82d515661bc415982a516c60a1c4ae40058052010400280211662009c4da804f00b2022c0ae8b4910620edc7708b14809f284401389b5009e054438b404f804e022c4da402180521a7434f8021000a01040148027136a1094508842316be084c55982fd15b215cc77289ec804f1a7434f802700422b62013c0011516007c1238027058e2d9c1098b31009e2d2403d85230be6186c6ef8b5b06e207a42a48232809f0004545801f073101164f68e3516b5009e559804b048e0004545801f06460c64013823d16be08742b9809f11fa))) (q (q (ReplayFast.packedGroup 6 0x145c0cc819d008e02840c5823909fa1d3c1408d35012e16ec2da869d0a220c7431784e1068a0f6c1d784d086f70664023880b13ba14043fc873d0fca1e146c1879486f314041c486bc815313f4054435b91421cf442841d383a6204a145c2f70515089e089822683770d8c0dd435984b60c1a037c51100dd040e1a581028693011c4244345868a191c35943218ba60c82191c66311c50c862d7824b0bfd0c7e2808618810b202c40687f913ce200a03cc085005e01e218ec511179d010e0ec80428633196442a431385263372185c36308790c06112859485df111400c42d385de121a14cc51108520b4a09fc2f505b5010e0e1813f00860c9a01ec25b0532070c01e413f84f2071409f42ff823201b217ec5330b3d0bbe224867080db14442ef866b00d90bb64b0865912b50b5e24384491bb509ee19382d704f61212158c4db05610b8e01a8dd885bf14bc76042d989b60b5a116c16b04590b5e26c8637064d0ac6224863703ba14ea0fac001067607d415842d385a6137a063c3930abe031a16ac51708850b4e0b5877481371a7c0ec809a830b0d1c00b806701e20612168c347030104d62dc826302690b3e320863d12bd0b3633686670a750b2631e845c836f06dc2a14079806201e2153c2a702690b1e26889a0858b046436542c3822e0b0a13bc5c50c9d027e13b809e8567174c1d340cb89561662023c0471b51018e12d85610195011e20780470a2e018c159825b0df6158416482c684c3126413042b380c60a741a380b50336140c441887f0932098471d88850f3a3c0469a83150f12036c075809d0156218c00b864105660b142898886859315841468d2506ca0a740ec81691e0234d404f80eb029a056c73880ab002e0ec424342c781961b9a159c1170932138c1c38461088a0e341598830858b138c28b86b90a021bb471d874f0f3a16a41fa4063853a0d1c023825d13560d9437d828d0ac2018a161c113002d011e023840e84c3139431e85ab1b2e1f843f187e50f161e0c3c28519098212fc2018e3d070d08760cc880881b306644014047935602d41a38517015e011c68a831501e60bdc06c8eb50992131c05580170572045c0af805f091626641898d2904c2110a023c9ab015e02d428180471e0234d406d80eb0156005c08b82c310b2214c3208e3b0f3a1e2410e42c3935602bc0238f0101d634d40558017022e036c67d8503016a138c161889510da38ec24c86410f3a1e241c38461088a0e3441884ab075a2682161c9ab008e09c428182c3057a21a2161c9ab015e011c78080eb1a6a02ac00b811701b609c428180b50c8238ec3cd879d1a121e247618891043b0ec410e40479076011c28180b50586219c43485ab1b6e33f471d42c398421f943c285031c75011e4d582610ace082c2818046855f1ac432c82e50ea1011e15788a1008e21b2157c2c3055e170c43c42c38b86218215ec5bf0c510ae625582b8843b1264272838708c211141c6821d13410ae600b802719d10ace25583ad09050abe2808145092e1e52156c2610dcd03fe009800b01fd0aae24d86410d2d02ce39d80b2854f17142dc853a8547245432c893a8197076406542a1859a18d43d6429f80b6049a14ec34713110a566f987de836b02c469e406383b2184430d8063041e14bc0da428d84b60a7a065c5ef019618720ffc1f503fe0c9a145c0f302c502be07880af149d0a263508c62850f1f5c37b817e850726642e742758df213dc0b4869f0a1e12f4016841f0c66138209fc5b7027d09c627e83ec84df1eec69686b084a71b9407042418abe0e4a10cc515043108f669180828467104c10b4227822e089a118c07f044f34d4058c0ad0162005a112c5530aa204d2111c3b1134108762558830814f13f405342198d9a1b442f286ee814f145405340418a2a010210bc34b09fa002403c803f01be0e6c2ad8134842b3a6c28c42138a1a07ba106c5910d1d08161ff86ad08b507be27a86e30a4907b636a8efc83d7001427041e98dee1f5c51441e189ea07820f3c49b1061078636f852483a30e541c9800b1401021602f8084839f09cc179831c83931c6445e41c18b5626720dec6dd0a4906960d2878d0fda2872014c36b005106ee19c8dc48343117c25d8460827f07641858277041e068409f41b7836e32fc1dd8cd4836f0f1c1e08caa83631704369874e834b12ec25c865708d5068e30087c30d85063e27a86b6831b00d41f38e9683170d2c4f7404186ce0cfc27c804082f3319415c8c4c82a70c4c693414f85a21aca032c72700c9051e2d78002828b139c6298c2082831d5c50e413f84ba346209ac34b0d8104ce17a867282370da43c8410f877e0702085c0311dd104261b1862a81f3153c51b40e98a12063a072c369057903761808226819b0cfc50d40cb86da1aa2063c18b055502e6127829481670bfc0f740a98a26029e19f836700831b5c020860880531b54014409f8d3a254204dc36d064d0226137835a81070b8c137828c80fb143c787407b89d618f424885e080f313f41f1407780ee04f40a28147173101de03b8ba902762e6a03bc1430272306a039c07300ee04bc09c8c0a80ef01cc5cd812b174101ce09e814502662e5a037cd5f13fd01b62118486807b0da40ec824102d20d1c193827704f200f4033c0ab015e005a030ca51109221342d5884e80af) (ReplayFast.packedGroup 6 0x1140e3819b110901160e381990a0604b440587f9066a01143dd412d9b523b4c09687150672140c0c981ad09321e4c41941ad909209844264193838e20ea096c1ad07ea071c0cd8199025a22cc45f88c1060a0cd40f28398825b071c0d6812d033622144228887066a09bc1e4886e825b06b40cd819511ca145c0c981c711c60cd413e812d03ca0212096c5170326066c0ca81c711c604b410b87eb0fba0c8c06088db0866238210bcdfb143a088446c82c511b906b60e381ad042d06ce1828563106906b60cc827d0a2e06b403c81b3101627743fc837b0ffd06ce1b282f103660e820d6c27d0a2e06b4042846301e60bdc136819f0516057c1f584ae84db0bdc1e04217833a071c0ca827d0a2e06b404288251046204419a81e58c7a05020d6c2f706720e040d985a6821b04340d641c78642103a0d9c6eb0dce0ce41c0419f9d6a3b4c00a87e9024d043e41e86b11059015e4fc805703ca043c0d9417d8bc6071a06cc2d3090501e6042831d033a01e40cc80d910020d744ee880b0cee036c75c82e680f3066406c8079032a22ac090ca1d0fe21e1427f8e3a80f3066406c880108c60484370881506c619cc03c4121893203640904179821a278a090c21d13ba175c32b84e306f103660cc880106720d9c06c86db07060bc40ce8815024103664008195033205e419c819d043a202c13080d9016a34f413687f88243118c09085170946362c3ff880b0cb612c4625863d07f6351c624417986ce118c28b86d70c262054258849902420ebc626407988c6048419c851714461b8427e8217096212643598ed5189a33b465a864508d23cac66783a90afe01e46a48ce1178a05e41b9409986720c2a042c83502fa0c7414a830306720fdc04282f70e2a06540238345057a02641a283f7010a0bdc19c80f31d6a0274141833907ee021417b8715032a011c15e869b06ba139441d819f09320c7c42142bd86ba209442880f31d6a075c04e82bc868b0fdc0428321862a36a2181c19506ba0fdc04282f70672011c19083451a2a0c540798eb5099602742678303113e2274426869b033d0c0e023835d032a0c0c1a2c82110220f944124321808e140c1fb808505ee0b0419088110142208a190c3f7010a0bdc160804706ba0ce468a80f31d6a132c04e84cf060622744268699033f075c0cf430384c2011c1fb80610a2e213c24c8345074e1f2c190419f833e1cf215ec8a106b61a640cfc3350b62067a14ac17d063a103c14a82bd0606065446443038e2a0bdc19c831501e622544498349066a09bc439828384e6046414142bd832a288c7698715008e209404cc81110460cd404c826f102d026619c8363023211d40d585cf0c0e026214ac1950a060fb414a830311ce0af44744303862a0c0a1f6c19505ee0b041f683039122224c40e8349060607ca1f6c2f7058206542818ed3008e20844088823085e0fb441842959da636a2136c09d03e7075c12582950181067e3ed87e30eb21cfc136819f03e505f60cd817d12410e660cc88ba82fb066c1fa85171152102c48f804706860c14079817d062a027442283ff0731102e1828315124d0fd64008ed313950c7618e885287db125c205431d863a0fd41f6440b89ce15d21fac3f51da62164205804708b220d2205c49910b2140c3c9883e8807124c41a43ff89321f942d8834487db0c741f6890487eb065440943ed832a0c5446142db85e6046433682db0b1a121a00fc01f07550f9612583e487cf196c43d42e790161164401421f85ce087a1f2c5010bae16bc5f84389871217fa10fc65b00f506b6330821f0c1e06b21f1c2890899044602987550d25003e08888d48017003c005812687b72eac09c8c1e872f00fc1cb43d981a6169208ec2f104e627a42cb811d0afa042206ec69b1a121d043ac80dd0d7d0b1632982c487a3195c3a8860c879f16ec32743c985e60f021e1ce4d1bfa32121e0c2730fa90c0e04e8eb4839b093c18140f585d60732076c0ed01ea005a1dec4fd1a2a1d3c011828087770d8433b43b38c7e0ccc0a043af821a2292122c52b01220a442ac86e309ea0cfc34e84190292172c04a80970a72168c12242c9888e0b2200ec35500390eb62d8873d07ca1f8a14bcd050fce0a5a1d2c38d1061083650e8657092a1fb437e820c8597180c16541c989d207221c2c4e900910c366848a1c83bf0c340ef841883931a6c22381c8852f12444534245848a14ac0b4850d09c20a5c00a84cf1d321132122c16906ca0e141c187e9082e3a74122409f83b20da404f405793f2079402b43a3974e31bc1e28c7484eb1b74016850f097a1a7c0b484f704ea0a5c20f847081bb194c06e43a1867210f2195c2f11d8d0c160cc8085116108be2d7897a845b0cac19488408153145c18240858336066428b8085045a22b4054822e845b140c0cc80470ff2202c050c4990f250216400808503321394050833f008e06744ee84fd0832077c24c822d063e1ffa042c199008e12640424399942622121c8c3691b89071e0e3823e80870004021435985e20d62050c19911622004050819d01520cf40cc880b0a4e098410e43898f4214621c3c5d118f90dee19a826e81430664458831d13ba14040cc80a1008e1fe41ec821c868b13943c287631cad08b6780869d067a05a41b181bb045a1efa18ec1990ff50286400837b0dc2)) (q (ReplayFast.packedGroup 6 0x1be406d8d311125039613e86e30151030601e8041127a3c0406d803d10b60304447409f8dbe1152026c04d08620112026c041009a039401e809e81cb10e401e8f0101b634c44b9404d808209f4022804d12ea1ae421a8971050e0e3437485d1059e331a026cf0101b60132069c235141d0306274812c809b34c443f4045807a2202020c045018201044a180b5144610c402682650acd010605a833d00820d9c511813e818300f402280c1086225da060c045018200f42188978818300f40f6892281533c040758f2f050213f463487d3019a029e187808c80c700f441b404785021d3c2ac84fd02d2143c79482630c9e040c317841f0cb9011601e804500c6011c0548527014d02a619e81690d3a34d47808f2f0dc202ec1408475012a034c193836708720282023c03d00c6027c69a8f2f002a02ec04a8097007a011c21c8978808f10e40234063807a018c1058271014f10e44c24063807a018c04fc43912ed018e01e8c5b036225e2022c04500c6010413e809f019a028601e889a813f1b5c1de4063808a099c1cf827d00c617344ba894f03ca0b3c1c340639a6a3cbc00a80bb012a025c44380470daa0ef2023c34b09fa1a7423181690a2a011c270836b07c5013601e811112d9012e01e893c808f00f40888968808b00f4022804119f6226c0888ed910f5011601e8881110e22143c7811110dd010601e88a104ea226201ec19b032a103c025804d007a0114412804106761a9402388350a2e043440b8e15055a11d201ec04d0096027c3528041008e20d4249833b00c60e04170803d051a02d427f84e7008a14643ce879f0fba1bf4610845905da38b204fc041016a012c023883509fe139c02284930a321e6c68480a1063a11643068894809b012c40c8041008e20d40228887021a21bc0208047106a111c24780b510fe0d1c27f84e70d32028428c88630f361e740798eb50eb61f74026809d0c761d2c1fc86a6810b077c072404b80960214207405780ae1f22042c041008e048441a404b810a0114450882513ba3c0406d8045062a1264025886c810b01144128835018206644ee407982d203cc1798ec700020e42021c25d03b20da41448215038a010c2db820e80c7010402280a8807b096c2b3403b807613f434e809f030a032401e8928808b1a7c0318219014e01141a0807906da076412a804702520c9a03cc0a700f2018c28b808511520c5402280b5033621fc22c88848433029c031819b0a2e22a40228801062a02d41a08883110a098443f40a7814e018c0cd886283e721e424688728367137c0cecd770bde054a050c4ff0141066605a8040814f029c03189ca814f029c1a584fd0302036c031880109320104023804b10690516127884281830c140238040814f018c05380c104fa0ccc0cd8047106a13fc27389b7059e314c355412986da179c10a81451aed03060cd80631109029e020880100c7018c094840e80c7029c3fb80630081029e06080a71b5103060cc80c11b52149c41d8839016a0cec130883281830104293819d0ff6010440584e70a061fe410e80c103e61f9404e87851a7a06ca0cec0410339054e0a28152842f144416385ed01b1085612e8d2e840b0dbc1ec41ff8cae196c4b541f18b3a32b20e5c4910d75047619c811c831713ac164417b89d634020a2cb070289056e282846c829f00040ff40f5865203d204fc16b013d01e613e8078810b09f4042414586360a82087c6a1029d03860138743002d024e02b88308083209c0208437107203840a28041008a26ac0498da90a06043c25585170b5a126432185d1067a2d4c6758ce30dce173428984fb1a7a060420680db01d60bbc0bd4145808201144d580931b52140c070810f0956174419e8869093236dc13085ad10ce338c20a8d3c821f0cf441a84030142138c434871d04c21f84433878b09f6339416440e19076024e4d58045067e024c3708a231b5234d4070847503161fa40e5849910561a740b48d350dc208e404a833f05023c0423a80d3064e0d9c31d80e1065e05140eb810f06ee056c63d8c6504363012087c69d02d234d43708239012a0cfc1408f0101a60c9c1b3874f0b520274046824703e21ce4684810e828b217c1578854827f1b5c4c04093907201144d580411b5220ac05384990a0634d478080eb1e5e138c28b813f106a190441e82af105a159c17a8247057202b4049809710660acc10b413f9e02036c27184270f0e0c3441e404b89c613fc10240419062126402280410096140c0a2883a8097140c271886b1b6e1bd43f287851b0501064d58da9008a3c0469a80db013a012c0208a231065010678080db1a6a0274025849909c6010409f84990082140c27185190f361e7c68486fd1072190478080db1a6a027402584e30b220aac34782e10ca620cc78080eb1a6a02c410c883d042a20a210cc115021d04fe43488670a0614643cd8d091e0203ac69a80b110da086410a8221063e20d418e865310c2089c0e1813e8083010416a4219943a21b210bc5af07110856280865e840b085421341118c820b9408841e58b6208ba025c4e5071a125c025879d0a32130425f820480971dfc3c4804a835b08f40d641cd8b5e07320e3c65306d608620d6c34f1441064e34a87c4825b0d7c02440a1891e0512022c4e3025a01140cd850307ea21fc0508844825b) (ReplayFast.packedGroup 6 0x5600a80bb012a09ea004c01d106a018c2548209022e002427b80b50a16149437280af086a088c22283b1072a1be406d81ef1b6e16742e888310042164449f8019121d00866698cbb076e337200cc49b0031004e075811302c100265218209053a004c00484df00120764521801d106a142c27b84a90a4a082408b829d068e008c0148005004201f412e861102fa010c11f806b01b1008600e8835022e004c0b486e91a16008413d40298026004428584a90a4a110406582b90dd219ac17c402380120764521801d106a12a41048117008e316c21a8c7f07620b1c10b866d0cce174c1b481c3054e08ec123883106020d1c34e81d902d20afc3298135005200ec01182eb121e068c488403b8b222504487850909361c22014c831005200ec0d1892480531644492402399260f0c1db8c8c8013290c21c80088043045c03640099486007441a850b09ee12a429280090dd20d1c2e8818101b6082408b80b50e4210d463f822305fe07a432986c70cd21b1426b82d90562090c0fe81fb12ae1594170858f0042008c6db86910f9e1d343ee808303e621da010c863110a05ec4374009803a20d45218209022e0d1c27b81810e4212a40b4869d008e04d463f822308920024069827f03fa063a004c01d106a12a4104811709ee0d1c05a8c5b0e42002411184d7076231fc21a82cd044a37a41218059012500760108f07005200741a18ed3062a0bdc14683c907020d9476886e701e6293c3ea846302d2067c0af8df9033900a60108f070052012c02083c900f5010601480211e0e0d0c00e81d900f201ec0254029862a0082011c721013a21ac4338869091a16ac3f18783086a100443240219056008400e80a100461be406d8275005201040228a1d0fda1d4c029891a808b04444b7402384a61b8c14880910df63bf401140298df203ac07880db04ea14ac76c82f50082250c50e87ed0dfa1fac3c483610cae190424889f703421a3c0d284e9077224cc05689388043011405080210052007403e8088805300a4022c0210a0e072c00e80a100fa20f2021c169068e1c840558042805300a405880210142007403e892880530074050802106d2249c27b81690696316c04f86df03be043c14083cf0e9d0086014809b004207fc2318673014201140888f0101d6036c4b58919143a0d8432084910fd61fb4024820d034a1e2437e84e912ca0e740d0868f12ce12b41c5858f04620fc2044c88710de0b9404440218052026c0108929016313ac1d94021804200a604d8507039620f2010c09b017200a44bd8d350c82124401040298172026c05086410922030469a802181423c040758f2f069600741b484f708c609ac06480b100521b2408a80e10636008409240298a0e00a2070c3690d92045418d82791d2a0492064c0a11e0203ac1a5869d003a0da427b846302d2077c20c8289012e11340d740c18dd225f42e88ceb041a0e3a056c0ad095a038205cc09b014213dc00e8209068e060406d80b50c82124405c897d1a6225d205cc1c306d2076405c80c9047502e6283846302d20da41a381d90512081c794866f022a00a617080291251026e04d882f0182209c1a980b91071030605080471075026e050801d08c605a41a38209053a026c00981b2814300f448680a1022220b2050c01d1486028401e86a5067a159c12f85610c9a0bd44b185d101ea13ec060888a81eb00f4352842b0b9a327c62c8285008102860258a431e0203ac17a833d08ea00742318169014206d4364811504f23a5406481528143290c17a82c11e02036c0508361007a0e1449b40a9807a23d2014c65706c2399200ec02900c63c1c42980631e0e00a400e86f904ea036c054886d06ba19da054c01d00c63c1c014886b0dc610e421880a8803b03d408180631e0e00a4431801d10d9040e07a80631e0e00a4435886310da141c1ae8a1d0fda1e340ad81031082075c1248187087208a443441039e02036c05a8c5b10ce21a40e484e9049a0a5c1fc8ca081eb018c78380470052218c07a843110cd03d60318f07005221ac19680f5108213b41d6873d013a1f840bf878b01b636dc69040f580c63c1c014886b09ee0d1c05a818110ce36dc06d84ed0d5603962488da3031501ee01e8881007a087c43a40458dd217441678d028053039427b8029008a01ec1a9850703960bac1b88041079a036c16889de81cb01ec01483330c7e039203dc07b0872011403d84f700520d4c175837100820f3406d82d1073d01ee0148045007a1a941b882eb022201ec0e388748167195c1f34045808a10e405940458166011401e827d00521a944b183330a4e039601e889b09d60502059c063005202cc42b86f904ea036c1dd885e8167018c01480b30df2030606d80408167018c01484eb110613dc3b580410fc6036c39f817f030202741a3839f108a075c3ef4041888e124400c402980c610e441d8041005202cc13e80470182217a023c6d5008d00a602080630052030628381ca80533c041a585290d3a0dc413e816900520304140874f008e0812060c6d5018100a61a580290183227c78080db01ea1d943c4842709d210c444a4041809a0102059c03d1201013621c806280830304218804d0182010401e89011a7a027405a803d0a0a225c4258351065e092c24886410fd6164c05983d08183010402680c101ca)))) (q (q (ReplayFast.packedGroup 6 0x603180990b36040c002801708c6019c000804d10721b74371824704e60d8c178833904fa078c1ac8991003e009c04a832703ba053c0fc844f007618ec012866502121cb423d8092804b075441c8c670b0e00cc62a8cb9194e2f8c5fd8549004a069c2b88044806700cc5f78bdb17ce2f4c2b880f9008b0144062403387fa207444a889310b2343c0b985d701421f6a013c7cd01e9007e03180670b360264000827305e20ce4763820303ea037c038401784e60bc419c801f00aa005a00fc097076a0bc419c806300ce166c04c80010dc601341398363003e01dc25687f7137e12244cc80bf0c5a173c02284c505f600f200fc2f106723b1c13980330f4e07d40b580271cee3bac1d540178b36018c04c8097002e0bc419c8ec700ce000402688390dc609cc00f80a7040607d44c8803b01bf28ec58989eb07fa1fca053c0a700c5025e04c827305e20ce40238055012d029e2e680610075025e00f80630206148c0498edf0e5a01741d54095965e2c4c03a8a0b168e05644d940559ab21d7a01dc5230169007e12b80f4802f013408e40018dba0134139836305e20ce402a80bd11e2206c000801703b60d646e88089054a025c0dd811d003e077406f84cd09a60014085803b0f9a042423f807d12a5019e0318f070fee127c08884391072029c37c80ef0a5613dc19c8041106a10d407b8991000a025409680670762022c2ce8a070a4632fc0928bca825b018c27b8435082e17343f480611a9a1674603409582d20ce42cd836304e606ec0fb80950831029e21c82450dc60a6c053411180c609d441e40b5825a02d408880cf195104b66578cdb00f2332a095c621096504a629081ea824b282c66a4123824604940678137178104965dd81551995048e5e38cdb01523342090cbd119b2282c662411b822a2f045d983ef178d045608a8caf02aa32da08aca19015a336a089c11317762f0403a8bb28227044c65780a91951044e0568a0b1995044605a8cb6821f01645b2410d81a206e2083c7f50245020e041813902562e8a041c0831819040e026859c81eb0eac70c8108816b0fbc03a8cd0816302d4058807907de31c2079cbcb07de2ed2078c0f117f22ff403c8c0081e303c45fb83ef17fd03c603a80cf17f503ae5e28bcb019e2ef2073c0e717c201e45f240e7819e0fbc5ef40e5937e006200ec01d1069038600a80b681af038c06b40dd89ee007466b883481af03943dd40d3867611d2065c063086a02ae069815d02a2018c05d80ab0196012417b81570df20bd41708db701ae250c4678911123a13c40738daa81af264428483d5118a242448d83310c7e1f8437e81e70d2d034e0ae815100c602ec05580cb0092013417b81570df20bd44878919119a24fc42e8940819712f4025842309920ada064c991107102ae0ae80630176013417b82130ba220d42ce80ab107236dc4c88cdc804f05b40b580268183308c0b88be2817702bc05b40b98bb62f8205bc251101d02d66378c7300ea31d2058cc6d019e31aa057c01500c502b61e288308157125441840a9877e20c203cc3b91061007e178801e80db01e4036403d8b5200f2050c35f01b9027e24e8830813b065c0c8881880ef059c03b87f680e7035406b803982c201ca000c0010072080405b816d012a06ea04dc09d19ee026c681409d813a19ec3438cec813b33e433e8ce081371a04675407380e61fda00fc27306c6007a044c339065502162548160810704bc5ce407d8a661c4a03dc4f307e606ba03cc139025e303a036cb9f02562e92035c6b31a8a043c13b405981660a8a029c1970fed012e28781bc8093142c25481ee8083041c50e860f02b500f60308291008202a42d7803c808f10d4031404587b6050c09d8b9c808706dc418403d807a225a020c03d111d00ee29183f080530154755401589ee345400a402388621bda010c3091add00565218439148610c400a8a43003a20d4254803b00120a1c2ce85cd0ba236dc0308cef19820fbc67140198032008200aca4308620052010c313052632643428cf4803318ec3cb829319be1a2c64d40158012290c00a8d350fd23cbc21a8086802b007441a81691486142c27b869d001234d4797840909c2112425481e106960054112864f031e10540a484350601005601d801d106a290c28584a903c20d2c00a818f001234d427b8415029216a400c82e102d21a74797840909c211242ae809d1e0203ac06d8047004208b40148355008219c401183750ed21bfc418860300922462020c01d106a10540a484a90082168c021402190fa218c44185910936190466e40158076290c1318f29003a20d4254850b09ee1494357863b1e0200640a682e1069634d40b4869d00123cbc20484e10892157407580db03c2011c02086710862027400a8021069a08b4014802306ea01143b386fd1062164424d8696804722340118049893619645e18cdf078e32ca022c919035a21a2020c01d106a12a41358041008709ac08d8771106220e42c883a2808313dc0b485f108620a64042403b886a290a014c851112a227c0e6886c80432114441887f0042051a011c14510ed0086443865910dd0066521834b1a6a13dc00e883502d2142c34e80091e5e102427084490aba12a40b2801908fa024a00ccd351e5e3c0407582b9012e12ac27e869d02d20594210823307e1) (q (ReplayFast.packedGroup 6 0x112c2594083808e1672038c1a900e101160228c9080a31fdc01280510262310403c8c508103047c0404037806e020c5a380ad1625020e0aa8a19161d00de4d989af07de269a00dc01b010600dc09180b319e604dc66c4071814e03e437b803f0826101c76b81eb0a6601c406a80f7089900de01b801b022602cc09040838036020c04380df0b3a048a043c01b0106048c6ba8112810702cc5e84071807e035468989fc8037006c081838b0236020c0388081174610940c38b94810701c40408a19084a301a00dc0970036020c5ad8b190aaa22da041c01b00e21074041824103a204046ba8cdb007222246774083809a006c2ce8cb6806f155404b83928037006c5d98037179a01ee04b82408073025c70c86f7007100de01b8687178100de05c8479006e1bdc0418088806f02e423789b900e201ea00dc087006e006c05cc09703a1019607a841d03d5006e00d8479012e1bdc0414037810e006c0aa80970dee00dc617401b82aa02e43878c5704222fac21280970046300c1208c2f0036019467140b9812e02263fb80f703a1021e2c7811501663312040c0a701f237d420e847303d501fe0598cf880ef01dc0448ce1143232d2003c061000d00c630d80b3046e1674018406f8ba236dc16e405b80b6324c03a8c8480b70e7403c80ce806b0b5c4d04031907220cc0f38991074a32b2017c04d019100460178035019603dc07f805b12ae017c03f89a1002a132406180310022052407840318b1e03c412c83ef030e30fa017c035019603dc0378081005e00c40b180b9010e305c60d810307de3072043c111018a021c23f80c119061a0464340c188a62f740b880c0818b03140818c84818b040c2298c92817303dc065806f0062058c01781110102005401a80c50ca211fc08180ef0172039c0a38c61118a0ad42298cde828f05c42298be881cf114c06081710d062fb2060c3a5012e232205cc11101821a3462e80b901ce32ca060c111197a03040738c5e81df051c0a783ef184a03bc608414f986203bc6094147986a3054077c2b51059039e15a88c4818b02040818031005e0444040803501ee0314073868d1b1a30a2062cca71992114c61540879902322c2298c1880df011c043403581ee06fc1c580cb01de322c0378035018a0b8c3438c8e806b06fc0658035001a15341618bf5030e30f2077c18d037e00d40778147001a15341618bff0293061c622414780fe3b82077c68d031a03dc0df803519920f846868689199900462ce84870afa03fc07780d8801b003400840cf9906033c64041458d161a24656404f8c2e013a072c47f0031002e005839480c71624072401f803e018a004c00900c50216042806281bb0374031404b8096018a03dc07b00c5012602480628287335c03140238046018a0a0c28700c504fe13a8062827b07bc031402d805a018a09cc53f00c504d637c80628123024403141018202018a096c7d100c504a676c8062824b3bdc031411d8522018a08cc52900c503360668062822305fc031410b9c0a018a083c6b500c5041625e806281ff142c03140f98a36018a07bc4a900c503d6286806281e712b403140ef8db2018a074c6e500c5038e371806281c31b7403140df887e018a062c43b00c5030e29280628167148c03140b18a42018a053c51f00c5028e28e8062814313dc031409d89ea018a04cc4f300c5025e2188062806f04f409c8bc0804f018c26c84cd09a60c9426e8097006e009c04c8004802f016400b409980c6148c25683eb0fee03f44e481391495009e03180370a461a8434f8005095a129c1f587f7004e0264702809d00b2271204ec8350d3e02cc09c812f1492041c537403780c600dc78384cd03021fdc03185230d3a00141f583e9139204bc0a18a731612302453f8e1b172500de031852301ba13340c18181006e1a7407f8de51ca6174453687f6812f149421a8128812b3664031405d86c6341c70a404f85be372a010c047002b018c25484310232005417981cf1e0e0b6c2ee82a902ca10e40188edf005215342ce83b100ba013c16383ab035609a46f880210ee202c200ac063095210c408c809502ca062445a8edf09ee0054004833d13e9025603182f501c1024e6588ccd00f23372044c155015a32fa03bc0f3178901be646818d1901003e41c88330b56003c0b7806300de209c05e85cd01462fcc36e883c80df20e441981c10fc61bfc2d5800f107a018c29f8247059501563fb804d00aa003c19b883d0676018c016801f0ca60b8426a4055907220cc0e087e50e020cdc27788270146038c0bb400f801e013441c400f906613bc19b85ab0aae175c2e98833066e0f7c3ed8d090e4616ac2f98221001e195c41a400f83221fdc110865300c605bc419843509520014007831900aa041407480c3080a209c05e85cd014601c45f9852100dd015603181910fee12a40b78833090e10942028827017a17340518bd9030e2f52007c36305ea0464007818902ca00c46b8405199221fdc022c143027604c45de8c2d0e5a311a01dc3a5106500ce416882b107a203c42e883a804f02743fb4025993a322403c8c908023004404340099e0e002200fc6dd0c15005e01e85cd00050006000828f04e60bc419c89d901110006031843500c60264371859b009a09cc19c8005020600042e68061014e01c407a822b0f99) (ReplayFast.packedGroup 5 0x14ec317841d0085004e004801505ee004c41a401580120072005c365009a002c07186fb1da2025c06640118ce6043a005c0970015003600180f30205002e026800301e6002c2e6806100360574059808d02ea00bc679400b800602cc37d4003801a000c004800b0196013407a8097027a0044082802d024a007c2f5817507f60cec2e4803d00dd004607a813d001220d400e8630801b002441a801d0252003404b8001002500360948009106a0134070804b024a034c04c85d11b6e173401e800c80070024005801d0196013404680e3106a005c0018e150676209c41c80971066173405e803d0922004463b824b03a5000e00b804d001620e400480cb011a20d407080e3003a19cc02c8097106600542488c790032339c0528ea3000623c42d5829f02f221e200cc5f90bee337c0278002802f002c06583070012023441a80e101c60074009401581c219cc00b40139076203c41e83d7105500460308bea8017004c008800b05ea166c2b38167021a0592005c0970026002c0b080470ded002e00980970012011c00540138022003c0048057002a038405180b1008e107401b8257002607ac0b280731c3201a402e8126802b011c008808d001e015c4c38013809a003c17a80c9001204cc02c8cbd179202b466f4011808e03d409e8009001e004412b801301860dfc0b3816501a238640348a05024e14dc29781090c960062009c00901ea04f4007842301620414009816500c62812009c00f01ea04f400482f70266174404d40118012025c0078057002202c412083930046059c17a83fb0135004604b800f00ae03d4004804b01860dfc0b383970de201f400c400f809a020a006c49119c500260268083001e00441ce809701ee00340508135067a037400484170296011c00a8035058d00360108047001e032c07b8013002200bc04b802900b60124019800d004e00ec0a2400d824a03dc007800d0026032c008839d009a025c02480ff137e02fc06c80b505861cb41ee803c804f0e740134033873a17446db8027997601d40494013812e0f8415d400f8066025c01382f501ee003c0098135028200fc0a683cb090d003e02680970092203c007883a806700cc042802700920bd404b82f705c220cc27480db105620ec680882c8067009c17a80f700ae0bdc024814d08fe04d40168032804f031401380990182050a013c0f702ce059408b80c501da05b40138047055202e403b40c581ee05940b38049012e174402386f701ca015a060c09701ee059c0b2811701da05b4013804701730aa402b80b11abd00fe01f839b05fa038409f80fa802f038c074802d002d009e1888026810f))) (q (q (ReplayFast.packedGroup 4 0x16ac41d4005800e022c00880a7009a0024002800f0b3a004c02187f7025e271c095401380220024038806d0fed00460818077002633840088bc5026e00e466740138206004c00a80eb02aa02a466a4015807201da009c10300ee004603d809a801f025c023800f18a200546268011188e01e409b80128023029c0048a7114e601940088621010e017c4e64015801e31441f781550027310415d8ba480232e940238155143231346208011012e01b4044401180120f4c0388a191881003640b805510f1002e05980090086382401280450276002c39680508017309c03c8c368013000c05d40078006037405b4003801a001c026800301c2049400f85d11b6e0cec04b85cd00c233fa001c00300120044003800b0006013405982650119004605980d28013000c00480f3005d002600180f3009a167400480030ce6016403f400d800603cc006802f0012041c09480590ce6038c67c40078016000c0798009009a0bdc17a859d000e0dfc1bb837d04ca004c04e8107023a07e403580c90021004e17b8003009a001c1bf80f3019217446db859d19ed001e026800305ea002405380f9002604cc33a810b07f6041408381390a6e107c04b80071b39004e00180f90166029c02680f30b3a02ac17b802d0026024408e812d04c63ca42ac802b062e) (ReplayFast.packedGroup 3 0x1c00a8003012e33e4009865900020032008c04d002a000c3fb88390022027c2ce899119c1004602680970062005400187f7106620e404f83a5002200f44c881f1002a025c0a08d75018e004a008c09710660e9400a80030fee027c00d82bb195d001e41e801500061fdc09f8107000e06444114007802a001c016866b106a04fc00187f70022203a003c0f5009a00540708d7f0ba600b4329813f020e025c00187f7106620e400682e9008e264404f8007009a005c41c4015905e00540294017832617f200ac371015e2562009c003011e000c6db85d101fa30ca008c33701ad00260048080801f02541ab8118800f)) (q (ReplayFast.packedGroup 1 0xc3fb8103001500060008835002a000c3fb8041000d000600880b3002200540018097000a11ec0008135067a019c068800e8003013441c89910b3a) (ReplayFast.packedGroup 0 0x4701ea005400080e3027a0014004811d0056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25237 : (runProg 6 (evenMask 217) (s25237,get4 s25237 0) p25237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h64 h72 h79 h80 h84 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3985 u8 8) u20 20) u72 72) u84 84)
  have u81 := (R (R (R (R Z3986 u8 8) u20 20) u72 72) u84 84)
  have u33 := (R (R (R (R Z3987 u8 8) u20 20) u72 72) u84 84)
  have u97 := (R (R (R (R Z3988 u8 8) u20 20) u72 72) u84 84)
  have u42 := (R (R (R (R (R Z4792 u8 8) u20 20) u72 72) u84 84) u106 106)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s25237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4740 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1133,Z6118,Z1133,Z1133⟩,⟨(R Z1947 u40 40),Z7152,(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨Z182,(R (R Z4854 u8 8) u72 72),Z182,Z182⟩,⟨Z1315,Z6366,Z1315,Z1315⟩,⟨Z2236,Z7688,Z2236,Z2236⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z510 u106 106),(R (R Z5335 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1473 29),Z6520,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),(R Z7848 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3337⟩,⟨⟨(R Z720 u80 80),Z5807,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1653 u80 80),Z6692,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2605 113),Z3674⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4764 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1160,Z6170,Z1160,Z1160⟩,⟨(R u104 (R u103 Z2008 103) 104),Z7250,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z2884⟩,⟨⟨Z257,(R (R Z4903 u8 8) u72 72),Z257,Z257⟩,⟨Z1353,Z6404,Z1353,Z1353⟩,⟨(R u60 Z2259 60),Z7725,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z561 u79 79),(R (R Z5367 u20 20) u84 84),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1496 93),Z6560,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u104 Z2475 104),Z3456⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z5982,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6772,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u49 Z2682 49),Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4800 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1198,Z6216,Z1198,Z1198⟩,⟨(R u104 Z2073 104),(R Z7361 u64 64),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u60 (R u42 Z2962 42) 60)⟩,⟨⟨(R Z299 u72 72),Z5011,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1391,Z6444,Z1391,Z1391⟩,⟨(R u45 Z2303 45),Z7760,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z580,(R (R Z5414 u20 20) u84 84),Z580,Z580⟩,⟨(R u93 Z1531 93),Z6596,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2524 49),Z3536⟩,⟨⟨(R Z962 u17 17),Z6020,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1828,Z6864,Z1828,Z1828⟩,Z2775,Z3825⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4826 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1242,Z6270,Z1242,Z1242⟩,⟨(R u42 Z2162 42),Z7612,(R u42 Z2162 42),(R u42 Z2162 42)⟩,Z3018⟩,⟨⟨(R u42 Z466 42),Z5144,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1413,Z6480,Z1413,Z1413⟩,⟨(R u109 Z2328 109),(R Z7822 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3305⟩,⟨⟨(R Z613 u80 80),Z5624,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6662,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R u113 Z2557 113),Z3596⟩,⟨⟨(R Z1091 u81 81),Z6064,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u104 Z1857 104),Z6994,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u103 Z2819 103),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4747 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1138,Z6136,Z1138,Z1138⟩,⟨(R u104 Z1954 104),Z7165,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u104 Z2869 104)⟩,⟨⟨(R Z191 u84 84),(R (R Z4859 u8 8) u72 72),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1323,Z6378,Z1323,Z1323⟩,⟨Z2240,(R Z7696 u64 64),Z2240,Z2240⟩,(R u60 Z3067 60)⟩,⟨⟨(R u15 Z524 15),(R (R Z5340 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1484 93),(R Z6532 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 (R u15 Z2398 15) 45),Z3355⟩,⟨⟨(R u16 (R u15 Z733 15) 16),Z5954,(R u16 (R u15 Z733 15) 16),(R u16 (R u15 Z733 15) 16)⟩,⟨(R Z1658 u80 80),(R Z6700 u64 64),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2615 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4785 u8 8) u20 20) u72 72) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1172,Z6186,Z1172,Z1172⟩,⟨(R u103 Z2019 103),Z7258,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z270 u8 8),Z4916,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1357,Z6414,Z1357,Z1357⟩,⟨Z2275,Z7736,Z2275,Z2275⟩,(R Z3180 u64 64)⟩,⟨⟨Z565,(R (R Z5372 u20 20) u84 84),Z565,Z565⟩,⟨(R u29 Z1501 29),(R Z6568 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2491 49),Z3491⟩,⟨⟨Z926,Z5992,Z926,Z926⟩,⟨(R u103 Z1797 103),Z6832,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2734,Z3767⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4804 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1203,Z6228,Z1203,Z1203⟩,⟨(R u109 Z2121 109),Z7380,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨(R u103 Z345 103),(R (R Z5079 u20 20) u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1396,Z6452,Z1396,Z1396⟩,⟨(R u109 Z2314 109),Z7776,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3245⟩,⟨⟨Z585,Z5434,Z585,Z585⟩,⟨(R u93 Z1535 93),Z6632,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2529 49),Z3547⟩,⟨⟨Z982,(R Z6028 u64 64),Z982,Z982⟩,⟨Z1838,Z6872,Z1838,Z1838⟩,Z2782,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4834 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z6278,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2209,Z7625,Z2209,Z2209⟩,Z3042⟩,⟨⟨Z480,Z5164,Z480,Z480⟩,⟨(R u60 Z1423 60),Z6488,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z7830,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5658,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),(R Z6670 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2576 49),Z3617⟩,⟨⟨Z1108,Z6076,Z1108,Z1108⟩,⟨(R u104 Z1861 104),Z7016,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u103 Z2823 103),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4753 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1144,Z6148,Z1144,Z1144⟩,⟨(R u104 Z1962 104),Z7217,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u104 Z2874 104)⟩,⟨⟨(R u1 Z206 1),(R (R Z4872 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1342,Z6386,Z1342,Z1342⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z7704 u64 64),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z541,(R (R Z5351 u20 20) u84 84),Z541,Z541⟩,⟨(R u93 Z1488 93),Z6544,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3373⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z5962,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨Z1754,(R Z6710 u64 64),Z1754,Z1754⟩,(R u60 Z2645 60),Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4789 u8 8) u20 20) u72 72) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1181,Z6194,Z1181,Z1181⟩,⟨(R u104 (R u103 Z2058 103) 104),Z7276,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z291,(R (R Z4943 u20 20) u84 84),Z291,Z291⟩,⟨Z1362,Z6426,Z1362,Z1362⟩,⟨(R (R Z2291 u106 106) u124 124),Z7751,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3197⟩,⟨⟨(R u16 Z571 16),(R (R Z5378 u20 20) u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1506 29),Z6580,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2507 113),Z3501⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6004,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u103 Z1809 103),Z6842,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2754,Z3794⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4812 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z6246,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u42 Z2150 42),(R Z7387 u64 64),(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u65 Z434 65),Z5089,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,Z6460,Z1404,Z1404⟩,⟨(R u109 Z2318 109),Z7782,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3263⟩,⟨⟨Z599,Z5464,Z599,Z599⟩,⟨(R u29 Z1555 29),Z6640,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2549 113),Z3574⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6040,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1848,(R Z6877 u64 64),Z1848,Z1848⟩,Z2786,Z3860⟩⟩,⟨⟨⟨Z150,(R (R Z4839 u8 8) u72 72),Z150,Z150⟩,⟨(R u29 Z1260 29),(R Z6290 u64 64),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2218,Z7653,Z2218,Z2218⟩,(R Z3047 u124 124)⟩,⟨⟨Z496,(R (R Z5318 u20 20) u84 84),Z496,Z496⟩,⟨Z1440,Z6496,Z1440,Z1440⟩,⟨(R u45 Z2339 45),Z7835,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3317⟩,⟨⟨(R u16 Z682 16),Z5715,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1606,Z6678,Z1606,Z1606⟩,(R u49 Z2587 49),Z3639⟩,⟨⟨Z1119,Z6084,Z1119,Z1119⟩,⟨Z1868,Z7029,Z1868,Z1868⟩,Z2835,Z3885⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4757 u8 8) u72 72),Z35,Z35⟩,⟨Z1148,Z6158,Z1148,Z1148⟩,⟨Z1969,Z7239,Z1969,Z1969⟩,(R u104 Z2878 104)⟩,⟨⟨(R u65 Z232 65),(R (R Z4896 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1348,Z6396,Z1348,Z1348⟩,⟨(R u60 (R u42 Z2254 42) 60),Z7720,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z548,(R (R Z5359 u20 20) u84 84),Z548,Z548⟩,⟨(R u93 Z1492 93),Z6552,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2456 u40 40) u64 64),Z3410⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z5974,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6753,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R Z2677 u84 84),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z4795 u8 8) u20 20) u72 72) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,Z6208,Z1193,Z1193⟩,⟨(R u104 (R u103 Z2064 103) 104),Z7285,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z2942⟩,⟨⟨(R Z295 u72 72),Z4992,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1380,Z6434,Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z7755,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3211⟩,⟨⟨(R u16 Z576 16),(R (R Z5388 u20 20) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1527 93),Z6588,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2515 113),Z3527⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6012,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1821,Z6850,Z1821,Z1821⟩,Z2769,Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4817 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z6256,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u42 Z2157 42),Z7558,(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R u60 Z3006 60)⟩,⟨⟨Z455,Z5127,Z455,Z455⟩,⟨Z1409,Z6472,Z1409,Z1409⟩,⟨(R u109 Z2323 109),(R Z7790 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3298⟩,⟨⟨Z606,Z5547,Z606,Z606⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6654,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R u113 Z2553 113),Z3589⟩,⟨⟨(R u93 Z1070 93),Z6054,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,Z6927,Z1852,Z1852⟩,(R Z2810 u39 39),Z3868⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4847 u8 8) u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1293 93),Z6356,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2224,Z7671,Z2224,Z2224⟩,Z3051⟩,⟨⟨Z506,(R (R Z5327 u20 20) u84 84),Z506,Z506⟩,⟨(R (R Z1461 u84 84) u124 124),Z6510,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2363 109),(R Z7842 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3326⟩,⟨⟨Z714,Z5746,Z714,Z714⟩,⟨Z1639,Z6684,Z1639,Z1639⟩,(R u49 Z2591 49),Z3645⟩,⟨⟨Z1125,(R Z6098 u64 64),Z1125,Z1125⟩,⟨Z1930,Z7130,Z1930,Z1930⟩,Z2847,(R (R Z4736 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4742 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1134,Z6122,Z1134,Z1134⟩,⟨(R Z1948 u40 40),Z7153,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4855 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1318,Z6368,Z1318,Z1318⟩,⟨Z2237,Z7690,Z2237,Z2237⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z511 u106 106),(R (R Z5336 u20 20) u84 84),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1474 29),Z6522,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z7852 u64 64),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3351⟩,⟨⟨(R Z721 u80 80),Z5856,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1655 u80 80),Z6694,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2612 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4766 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1165,Z6178,Z1165,Z1165⟩,⟨(R u104 (R u103 Z2009 103) 104),Z7251,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R u104 Z2885 104)⟩,⟨⟨Z267,Z4906,Z267,Z267⟩,⟨Z1354,Z6408,Z1354,Z1354⟩,⟨(R u60 Z2261 60),Z7730,(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z562,(R (R Z5368 u20 20) u84 84),Z562,Z562⟩,⟨(R u93 Z1497 93),Z6562,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u104 Z2478 104),Z3460⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5984,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1789 u33 33),Z6774,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2708 113),Z3762⟩⟩,⟨⟨⟨Z87,(R (R Z4801 u8 8) u72 72),Z87,Z87⟩,⟨Z1199,Z6218,Z1199,Z1199⟩,⟨(R u104 (R Z2082 u72 72) 104),Z7363,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,(R u42 Z2965 42)⟩,⟨⟨Z300,(R (R Z5074 u20 20) u84 84),Z300,Z300⟩,⟨Z1393,(R Z6446 u64 64),Z1393,Z1393⟩,⟨(R u45 Z2306 45),Z7761,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u16 Z582 16),(R (R Z5417 u20 20) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1532 93),(R Z6598 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2525 49),Z3540⟩,⟨⟨Z979,Z6022,Z979,Z979⟩,⟨Z1832,Z6867,Z1832,Z1832⟩,Z2776,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4827 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1249 u84 84),Z6272,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2189,Z7616,Z2189,Z2189⟩,Z3037⟩,⟨⟨(R u42 Z472 42),Z5146,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1414,Z6482,Z1414,Z1414⟩,⟨(R u45 (R u42 Z2330 42) 45),Z7824,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,Z3306⟩,⟨⟨(R Z614 u80 80),Z5645,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1580 93),Z6664,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2558 113),Z3613⟩,⟨⟨Z1095,Z6066,Z1095,Z1095⟩,⟨Z1858,Z6995,Z1858,Z1858⟩,Z2820,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4749 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z6142,Z1140,Z1140⟩,⟨Z1957,Z7181,Z1957,Z1957⟩,Z2871⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4862 u8 8) u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1327,Z6380,Z1327,Z1327⟩,⟨Z2241,Z7698,Z2241,Z2241⟩,(R u60 Z3068 60)⟩,⟨⟨(R u15 Z525 15),(R (R Z5342 u20 20) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1485 93),Z6534,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2409 109),Z3357⟩,⟨⟨(R u15 Z741 15),Z5956,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,Z6704,Z1712,Z1712⟩,(R u113 Z2616 113),Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4786 u8 8) u20 20) u72 72) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1175,Z6188,Z1175,Z1175⟩,⟨(R u103 Z2022 103),Z7259,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u49 Z2907 49)⟩,⟨⟨Z281,Z4920,Z281,Z281⟩,⟨Z1358,Z6416,Z1358,Z1358⟩,⟨Z2277,(R Z7740 u64 64),Z2277,Z2277⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z566 16),(R (R Z5373 u20 20) u84 84),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1502 29),Z6574,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2495 49),Z3495⟩,⟨⟨Z927,Z5994,Z927,Z927⟩,⟨(R u103 Z1798 103),Z6834,(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2748,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4808 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1205,(R Z6232 u64 64),Z1205,Z1205⟩,⟨(R u109 Z2122 109),Z7381,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z5083 u20 20) u84 84),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1400,Z6454,Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z7777,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3258⟩,⟨⟨Z593,Z5455,Z593,Z593⟩,⟨(R u93 Z1536 93),Z6634,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2530 49),Z3550⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6030,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u104 Z1845 104),(R Z6873 u64 64),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2783,Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4836 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6280,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2210,Z7643,Z2210,Z2210⟩,Z3044⟩,⟨⟨Z486,(R (R Z5313 u20 20) u84 84),Z486,Z486⟩,⟨(R u60 Z1426 60),(R Z6490 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z7831 u64 64),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5662,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1592 93),(R Z6672 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2577 49),Z3620⟩,⟨⟨Z1111,Z6078,Z1111,Z1111⟩,⟨(R u104 Z1862 104),Z7017,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u103 Z2827 103),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4754 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1145,Z6150,Z1145,Z1145⟩,⟨(R u104 Z1963 104),Z7220,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2875⟩,⟨⟨(R u65 Z221 65),(R (R Z4874 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,Z6390,Z1343,Z1343⟩,⟨(R u60 Z2248 60),Z7712,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z542,(R (R Z5353 u20 20) u84 84),Z542,Z542⟩,⟨(R u93 Z1489 93),Z6546,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2420 109),Z3375⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z5964,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z6712 u64 64),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R Z2651 u20 20),Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4790 u8 8) u20 20) u72 72) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1186,Z6198,Z1186,Z1186⟩,⟨(R u104 (R u103 Z2059 103) 104),Z7280,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z292,Z4955,Z292,Z292⟩,⟨Z1368,Z6428,Z1368,Z1368⟩,⟨(R (R Z2292 u106 106) u124 124),Z7752,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3207⟩,⟨⟨(R u16 Z572 16),(R (R Z5380 u20 20) u84 84),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1507 29),Z6582,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2508 113),Z3503⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6006,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),Z6843,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2757,Z3799⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4813 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1223 u20 20),Z6248,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u42 Z2151 42),Z7390,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z2999⟩,⟨⟨(R u65 Z440 65),Z5091,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z6466,Z1406,Z1406⟩,⟨(R u109 Z2320 109),Z7784,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3292⟩,⟨⟨Z600,Z5476,Z600,Z600⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6644,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u113 Z2550 113),Z3575⟩,⟨⟨(R Z988 u81 81),Z6046,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u104 Z1849 104),Z6895,(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2787,Z3861⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4840 u8 8) u72 72),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1281 93),(R Z6292 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2219,Z7654,Z2219,Z2219⟩,(R Z3048 u124 124)⟩,⟨⟨Z497,(R (R Z5321 u20 20) u84 84),Z497,Z497⟩,⟨Z1442,Z6498,Z1442,Z1442⟩,⟨(R u109 Z2357 109),(R Z7836 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3318⟩,⟨⟨(R u16 Z685 16),Z5720,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u16 Z1623 16),Z6680,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u49 Z2588 49),Z3641⟩,⟨⟨Z1120,Z6086,Z1120,Z1120⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7030 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2840,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4758 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1154,Z6162,Z1154,Z1154⟩,⟨Z1975,Z7241,Z1975,Z1975⟩,(R u104 Z2880 104)⟩,⟨⟨Z244,(R (R Z4897 u8 8) u72 72),Z244,Z244⟩,⟨Z1349,(R Z6398 u64 64),Z1349,Z1349⟩,⟨(R u60 (R u42 Z2256 42) 60),Z7721,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z558,(R (R Z5361 u20 20) u84 84),Z558,Z558⟩,⟨(R u93 Z1493 93),Z6554,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u104 Z2466 104),Z3418⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z5976,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R (R Z1763 u97 97) u106 106),Z6757,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R (R Z2678 u84 84) u124 124),Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4797 u8 8) u20 20) u72 72) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,Z6210,Z1195,Z1195⟩,⟨(R u104 Z2067 104),(R Z7291 u64 64),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z2946⟩,⟨⟨(R Z296 u72 72),Z5006,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1383,Z6436,Z1383,Z1383⟩,⟨(R u45 Z2298 45),Z7756,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3228⟩,⟨⟨(R u16 Z577 16),(R (R Z5407 u20 20) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1528 93),Z6590,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3528⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6014,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1822,Z6851,Z1822,Z1822⟩,Z2771,Z3818⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4821 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1229,Z6258,Z1229,Z1229⟩,⟨(R u42 Z2158 42),Z7559,(R u42 Z2158 42),(R u42 Z2158 42)⟩,(R u60 Z3009 60)⟩,⟨⟨Z459,Z5139,Z459,Z459⟩,⟨Z1410,Z6474,Z1410,Z1410⟩,⟨(R u109 Z2324 109),Z7818,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3299⟩,⟨⟨Z607,Z5589,Z607,Z607⟩,⟨(R u29 Z1566 29),Z6656,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2554 113),Z3591⟩,⟨⟨(R u93 Z1076 93),Z6056,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z6953,Z1854,Z1854⟩,(R Z2811 u39 39),Z3873⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4848 u8 8) u72 72),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1304 u81 81),Z6358,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2225,(R Z7672 u64 64),Z2225,Z2225⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z507 u106 106),(R (R Z5328 u20 20) u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6512,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2364 109),Z7844,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3327⟩,⟨⟨Z715,Z5748,Z715,Z715⟩,⟨Z1641,(R Z6686 u64 64),Z1641,Z1641⟩,(R u113 Z2602 113),Z3649⟩,⟨⟨Z1127,(R Z6100 u64 64),Z1127,Z1127⟩,⟨Z1931,Z7131,Z1931,Z1931⟩,Z2853,(R (R Z4737 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4745 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1135,Z6130,Z1135,Z1135⟩,⟨(R Z1950 u40 40),(R Z7157 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2867⟩,⟨⟨(R Z189 u72 72),(R (R Z4857 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1321,Z6374,Z1321,Z1321⟩,⟨Z2238,Z7691,Z2238,Z2238⟩,(R u60 Z3062 60)⟩,⟨⟨Z512,(R (R Z5338 u20 20) u84 84),Z512,Z512⟩,⟨(R u29 Z1477 29),Z6524,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2394 45),Z3352⟩,⟨⟨Z722,Z5868,Z722,Z722⟩,⟨(R Z1656 u80 80),Z6696,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2613 113),Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4767 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,Z6180,Z1167,Z1167⟩,⟨(R u104 (R u103 Z2010 103) 104),Z7255,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u104 Z2886 104)⟩,⟨⟨(R Z268 u8 8),Z4909,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1355,Z6410,Z1355,Z1355⟩,⟨(R u60 Z2262 60),Z7734,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3158⟩,⟨⟨(R Z563 u79 79),(R (R Z5369 u20 20) u84 84),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1498 93),Z6564,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R Z2484 u80 80),Z3488⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5988,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6778 u64 64),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u113 Z2714 113),Z3763⟩⟩,⟨⟨⟨Z88,(R (R Z4802 u8 8) u72 72),Z88,Z88⟩,⟨Z1200,Z6220,Z1200,Z1200⟩,⟨Z2083,Z7364,Z2083,Z2083⟩,Z2979⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5076 u20 20) u84 84),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1394,(R Z6448 u64 64),Z1394,Z1394⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7762 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3242⟩,⟨⟨(R u16 Z583 16),Z5418,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1533 93),(R Z6600 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2526 49),Z3545⟩,⟨⟨Z980,Z6024,Z980,Z980⟩,⟨Z1833,(R Z6868 u64 64),Z1833,Z1833⟩,Z2778,Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4828 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6274,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2197,(R Z7617 u64 64),Z2197,Z2197⟩,Z3038⟩,⟨⟨(R u42 Z475 42),Z5147,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u60 Z1417 60),Z6484,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2331 45),Z7825,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3310⟩,⟨⟨(R Z616 u80 80),Z5653,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1581 93),Z6666,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2574,Z3615⟩,⟨⟨Z1101,Z6068,Z1101,Z1101⟩,⟨Z1859,Z7002,Z1859,Z1859⟩,(R u103 Z2821 103),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4750 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1142,Z6144,Z1142,Z1142⟩,⟨Z1960,Z7183,Z1960,Z1960⟩,(R u104 Z2872 104)⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4864 u8 8) u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1330,Z6382,Z1330,Z1330⟩,⟨Z2242,Z7699,Z2242,Z2242⟩,(R u60 Z3072 60)⟩,⟨⟨(R u15 Z531 15),(R (R Z5347 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1486 93),Z6536,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3359⟩,⟨⟨(R u15 Z742 15),Z5958,(R u15 Z742 15),(R u15 Z742 15)⟩,⟨(R u42 Z1723 42),(R Z6706 u64 64),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u113 Z2617 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4787 u8 8) u20 20) u72 72) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1179,Z6190,Z1179,Z1179⟩,⟨(R u103 Z2029 103),(R Z7264 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z282,(R (R Z4941 u20 20) u84 84),Z282,Z282⟩,⟨Z1359,Z6422,Z1359,Z1359⟩,⟨Z2286,Z7748,Z2286,Z2286⟩,(R Z3182 u64 64)⟩,⟨⟨Z567,(R (R Z5376 u20 20) u84 84),Z567,Z567⟩,⟨(R u29 Z1504 29),Z6576,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3498⟩,⟨⟨Z929,Z5996,Z929,Z929⟩,⟨Z1800,Z6839,Z1800,Z1800⟩,Z2749,Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4809 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1210,Z6238,Z1210,Z1210⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7382 u64 64),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z5084 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,Z6456,Z1401,Z1401⟩,⟨(R u109 Z2316 109),Z7779,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3260⟩,⟨⟨Z594,Z5459,Z594,Z594⟩,⟨Z1553,Z6636,Z1553,Z1553⟩,(R u49 Z2531 49),Z3564⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6034,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1846,Z6875,Z1846,Z1846⟩,Z2784,Z3854⟩⟩,⟨⟨⟨Z139,(R (R Z4837 u8 8) u72 72),Z139,Z139⟩,⟨Z1254,Z6284,Z1254,Z1254⟩,⟨Z2212,Z7645,Z2212,Z2212⟩,Z3045⟩,⟨⟨Z488,(R (R Z5314 u20 20) u84 84),Z488,Z488⟩,⟨(R u60 Z1429 60),(R Z6492 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2337 45),(R Z7832 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5701,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),Z6674,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2578 49),Z3633⟩,⟨⟨Z1114,Z6080,Z1114,Z1114⟩,⟨(R u104 Z1863 104),Z7020,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u103 Z2832 103),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4755 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,Z6154,Z1146,Z1146⟩,⟨(R u104 Z1966 104),Z7221,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u104 Z2876 104)⟩,⟨⟨(R u65 Z226 65),(R (R Z4875 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1344,Z6392,Z1344,Z1344⟩,⟨(R u60 Z2250 60),Z7715,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z546,(R (R Z5357 u20 20) u84 84),Z546,Z546⟩,⟨(R u93 Z1490 93),Z6548,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3382⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z5966,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R (R Z1760 u97 97) u106 106),Z6743,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R Z2675 u124 124),Z3739⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4793 u8 8) u20 20) u72 72) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1187,Z6200,Z1187,Z1187⟩,⟨(R u104 (R u103 Z2061 103) 104),Z7281,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z293,Z4961,Z293,Z293⟩,⟨Z1369,Z6430,Z1369,Z1369⟩,⟨(R Z2293 u124 124),(R Z7753 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3208⟩,⟨⟨Z573,(R (R Z5381 u20 20) u84 84),Z573,Z573⟩,⟨(R u29 Z1509 29),Z6584,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2511 113),Z3505⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6008,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1818,(R Z6847 u64 64),Z1818,Z1818⟩,Z2762,Z3800⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4814 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6252,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u42 Z2152 42),Z7525,(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R u60 Z3000 60)⟩,⟨⟨(R u65 Z441 65),Z5093,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z6468,Z1407,Z1407⟩,⟨(R u109 Z2321 109),(R Z7786 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3293⟩,⟨⟨Z601,Z5499,Z601,Z601⟩,⟨(R u29 Z1557 29),Z6648,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2551 113),Z3579⟩,⟨⟨Z1042,Z6048,Z1042,Z1042⟩,⟨(R u104 Z1850 104),Z6896,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2792,Z3864⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4844 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1286 93),Z6350,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2220,Z7667,Z2220,Z2220⟩,(R Z3049 u124 124)⟩,⟨⟨Z499,(R (R Z5322 u20 20) u84 84),Z499,Z499⟩,⟨Z1445,Z6500,Z1445,Z1445⟩,⟨(R u109 Z2358 109),Z7840,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3319⟩,⟨⟨Z688,Z5723,Z688,Z688⟩,⟨(R Z1628 u64 64),Z6682,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u49 Z2589 49),Z3642⟩,⟨⟨Z1122,Z6090,Z1122,Z1122⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7119,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2841,(R (R Z4733 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4759 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1155,(R Z6166 u64 64),Z1155,Z1155⟩,⟨(R u104 (R u103 Z2004 103) 104),Z7242,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R u104 Z2882 104)⟩,⟨⟨Z247,(R (R Z4899 u8 8) u72 72),Z247,Z247⟩,⟨Z1350,(R Z6400 u64 64),Z1350,Z1350⟩,⟨(R u42 Z2257 42),(R Z7722 u64 64),(R u42 Z2257 42),(R u42 Z2257 42)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z559 u79 79),(R (R Z5362 u20 20) u84 84),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1494 93),Z6556,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u104 Z2469 104),Z3422⟩,⟨⟨(R u16 Z790 16),Z5978,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1765,Z6759,Z1765,Z1765⟩,(R (R Z2679 u84 84) u124 124),Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4798 u8 8) u20 20) u72 72) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1196,Z6212,Z1196,Z1196⟩,⟨(R u104 Z2068 104),Z7344,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u60 (R u42 Z2958 42) 60)⟩,⟨⟨(R Z297 u72 72),Z5007,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1388,Z6438,Z1388,Z1388⟩,⟨(R u45 Z2299 45),Z7757,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u16 Z578 16),(R (R Z5410 u20 20) u84 84),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1529 93),Z6592,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2522,Z3530⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6016,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1826,(R Z6855 u64 64),Z1826,Z1826⟩,Z2773,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4822 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1231,Z6260,Z1231,Z1231⟩,⟨(R u42 Z2159 42),Z7590,(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z3011⟩,⟨⟨Z460,Z5142,Z460,Z460⟩,⟨Z1411,Z6476,Z1411,Z1411⟩,⟨(R u109 Z2325 109),Z7820,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3300⟩,⟨⟨Z611,Z5592,Z611,Z611⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6658,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u113 Z2555 113),Z3594⟩,⟨⟨(R u93 Z1077 93),Z6058,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1855 104),Z6985,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R Z2812 u39 39),Z3874⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4849 u8 8) u72 72),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1307,Z6360,Z1307,Z1307⟩,⟨Z2230,Z7679,Z2230,Z2230⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z508 u106 106),(R (R Z5330 u20 20) u84 84),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6514,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2365 109),Z7846,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3333⟩,⟨⟨(R Z718 u80 80),Z5752,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1643,(R Z6688 u64 64),Z1643,Z1643⟩,(R u113 Z2603 113),Z3651⟩,⟨⟨Z1131,Z6106,Z1131,Z1131⟩,⟨Z1943,Z7138,Z1943,Z1943⟩,(R (R Z2861 u40 40) u64 64),(R (R Z4738 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4746 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1137,Z6134,Z1137,Z1137⟩,⟨(R u104 Z1951 104),Z7158,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2868⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4858 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1322,Z6376,Z1322,Z1322⟩,⟨Z2239,Z7695,Z2239,Z2239⟩,(R u60 Z3066 60)⟩,⟨⟨(R u15 Z519 15),(R (R Z5339 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6528,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u45 (R u15 Z2395 15) 45),Z3353⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z5935,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R Z1657 u80 80),(R Z6698 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2614 113),Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4784 u8 8) u20 20) u72 72) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1170,Z6184,Z1170,Z1170⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z7256 u64 64),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z2893⟩,⟨⟨(R Z269 u8 8),Z4910,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1356,Z6412,Z1356,Z1356⟩,⟨Z2273,Z7735,Z2273,Z2273⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z564 u79 79),(R (R Z5371 u20 20) u84 84),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1499 93),(R Z6566 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2490 49),Z3489⟩,⟨⟨(R Z908 u17 17),Z5990,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u103 Z1796 103),Z6823,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2731,Z3765⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4803 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1201,Z6224,Z1201,Z1201⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z7369 u64 64),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,Z2990⟩,⟨⟨(R u103 Z342 103),(R (R Z5078 u20 20) u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1395,Z6450,Z1395,Z1395⟩,⟨(R u109 Z2313 109),(R Z7767 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3244⟩,⟨⟨(R u16 Z584 16),Z5430,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1534 93),Z6630,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2528 49),Z3546⟩,⟨⟨Z981,(R Z6026 u64 64),Z981,Z981⟩,⟨Z1834,Z6869,Z1834,Z1834⟩,Z2781,Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4829 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1251 u72 72),Z6276,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2198,Z7621,Z2198,Z2198⟩,Z3041⟩,⟨⟨(R u42 Z478 42),Z5161,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u60 Z1420 60),Z6486,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2332 45),Z7828,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3311 u124 124)⟩,⟨⟨(R Z617 u80 80),Z5654,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1583 93),Z6668,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2575,Z3616⟩,⟨⟨Z1107,Z6074,Z1107,Z1107⟩,⟨Z1860,Z7003,Z1860,Z1860⟩,Z2822,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4752 u8 8) u20 20) u72 72) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1143,Z6146,Z1143,Z1143⟩,⟨(R u104 Z1961 104),(R Z7187 u64 64),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2873⟩,⟨⟨(R u1 Z195 1),(R (R Z4871 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1335,Z6384,Z1335,Z1335⟩,⟨(R u42 Z2243 42),Z7702,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z536,(R (R Z5348 u20 20) u84 84),Z536,Z536⟩,⟨(R u93 Z1487 93),Z6542,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2411 109),Z3372⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z5960,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R Z1735 u33 33),(R Z6708 u64 64),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2628,Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4788 u8 8) u20 20) u72 72) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1180,Z6192,Z1180,Z1180⟩,⟨(R u104 (R u103 Z2057 103) 104),Z7273,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u113 Z2927 113)⟩,⟨⟨Z290,(R (R Z4942 u20 20) u84 84),Z290,Z290⟩,⟨Z1360,Z6424,Z1360,Z1360⟩,⟨(R (R Z2289 u106 106) u124 124),Z7749,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3195⟩,⟨⟨(R u16 Z570 16),(R (R Z5377 u20 20) u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1505 29),Z6578,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2506 113),Z3500⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6002,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u103 Z1808 103),Z6841,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2750,Z3793⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4811 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1216,Z6242,Z1216,Z1216⟩,⟨(R u42 Z2138 42),Z7383,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R Z429 u13 13),(R (R Z5087 u20 20) u84 84),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1403,Z6458,Z1403,Z1403⟩,⟨(R u109 Z2317 109),(R Z7781 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3261⟩,⟨⟨Z595,Z5462,Z595,Z595⟩,⟨(R u29 Z1554 29),Z6638,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2532 49),Z3566⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6038,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1847,Z6876,Z1847,Z1847⟩,Z2785,Z3859⟩⟩,⟨⟨⟨Z141,(R (R Z4838 u8 8) u72 72),Z141,Z141⟩,⟨(R u29 Z1255 29),Z6288,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2217,Z7646,Z2217,Z2217⟩,(R Z3046 u124 124)⟩,⟨⟨Z491,(R (R Z5317 u20 20) u84 84),Z491,Z491⟩,⟨(R Z1434 u20 20),Z6494,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2338 45),Z7834,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3316 u124 124)⟩,⟨⟨Z671,Z5707,Z671,Z671⟩,⟨(R Z1604 u79 79),Z6676,(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u49 Z2579 49),Z3635⟩,⟨⟨Z1116,Z6082,Z1116,Z1116⟩,⟨Z1864,Z7023,Z1864,Z1864⟩,(R u103 Z2833 103),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4756 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1147,Z6156,Z1147,Z1147⟩,⟨Z1968,Z7238,Z1968,Z1968⟩,Z2877⟩,⟨⟨(R u65 Z227 65),(R (R Z4894 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1347,Z6394,Z1347,Z1347⟩,⟨(R u42 Z2253 42),Z7716,(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z547,(R (R Z5358 u20 20) u84 84),Z547,Z547⟩,⟨(R u93 Z1491 93),Z6550,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2435,Z3385⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z5968,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R Z1761 u97 97),Z6748,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R (R Z2676 u84 84) u124 124),Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4794 u8 8) u20 20) u72 72) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1192,Z6206,Z1192,Z1192⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z7282 u64 64),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z294 u72 72),Z4981,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1370,Z6432,Z1370,Z1370⟩,⟨(R (R Z2294 u106 106) u124 124),Z7754,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3209⟩,⟨⟨Z574,(R (R Z5385 u20 20) u84 84),Z574,Z574⟩,⟨(R u29 Z1510 29),Z6586,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2512 113),Z3506⟩,⟨⟨Z936,Z6010,Z936,Z936⟩,⟨Z1820,Z6849,Z1820,Z1820⟩,Z2764,Z3811⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4815 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1226 u8 8) u20 20),Z6254,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u42 Z2156 42),Z7547,(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u60 Z3005 60)⟩,⟨⟨(R u65 Z447 65),Z5097,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,Z6470,Z1408,Z1408⟩,⟨(R u109 Z2322 109),Z7789,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3294⟩,⟨⟨Z605,Z5526,Z605,Z605⟩,⟨(R u29 Z1564 29),(R Z6652 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2552 113),Z3585⟩,⟨⟨(R u29 Z1044 29),Z6050,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1851 104),Z6911,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2796,Z3866⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4845 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1292 93),Z6354,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2223,Z7668,Z2223,Z2223⟩,(R Z3050 u124 124)⟩,⟨⟨Z502,(R (R Z5326 u20 20) u84 84),Z502,Z502⟩,⟨Z1451,Z6508,Z1451,Z1451⟩,⟨(R u109 Z2359 109),(R Z7841 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3320⟩,⟨⟨(R Z696 u13 13),Z5745,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1637,Z6683,Z1637,Z1637⟩,(R u49 Z2590 49),Z3644⟩,⟨⟨Z1124,Z6094,Z1124,Z1124⟩,⟨Z1924,Z7128,Z1924,Z1924⟩,Z2844,(R (R (R (R Z4735 u8 8) u20 20) u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4763 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1158,(R Z6168 u64 64),Z1158,Z1158⟩,⟨(R u104 (R u103 Z2006 103) 104),Z7243,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R u104 Z2883 104)⟩,⟨⟨Z256,(R (R Z4900 u8 8) u72 72),Z256,Z256⟩,⟨Z1351,Z6402,Z1351,Z1351⟩,⟨(R u60 (R u42 Z2258 42) 60),Z7724,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z560 u79 79),(R (R Z5364 u20 20) u84 84),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1495 93),Z6558,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u104 Z2472 104),Z3427⟩,⟨⟨Z883,Z5980,Z883,Z883⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6763 u64 64),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R (R Z2680 u84 84) u124 124),Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4799 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1197,Z6214,Z1197,Z1197⟩,⟨(R u104 Z2070 104),Z7353,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u60 Z2959 60)⟩,⟨⟨Z298,Z5010,Z298,Z298⟩,⟨Z1390,Z6440,Z1390,Z1390⟩,⟨(R u45 Z2302 45),(R Z7758 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3233 u64 64)⟩,⟨⟨Z579,(R (R Z5413 u20 20) u84 84),Z579,Z579⟩,⟨(R u93 Z1530 93),Z6594,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2523 49),Z3531⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6018,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1827,Z6863,Z1827,Z1827⟩,Z2774,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4825 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1236,Z6268,Z1236,Z1236⟩,⟨(R u42 Z2160 42),Z7591,(R u42 Z2160 42),(R u42 Z2160 42)⟩,Z3012⟩,⟨⟨Z465,Z5143,Z465,Z465⟩,⟨Z1412,Z6478,Z1412,Z1412⟩,⟨(R u109 Z2326 109),Z7821,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3304⟩,⟨⟨(R Z612 u80 80),Z5606,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1568 29),Z6660,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2556 113),Z3595⟩,⟨⟨(R u93 Z1082 93),Z6062,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1856 104),Z6992,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u103 Z2816 103),Z3875⟩⟩,⟨⟨⟨Z176,(R (R Z4850 u8 8) u72 72),Z176,Z176⟩,⟨Z1309,Z6362,Z1309,Z1309⟩,⟨Z2235,Z7680,Z2235,Z2235⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z509 u106 106),(R (R Z5334 u20 20) u84 84),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1469 29),Z6516,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),(R Z7847 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3335⟩,⟨⟨(R Z719 u80 80),Z5784,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1650,Z6690,Z1650,Z1650⟩,(R u113 Z2604 113),Z3672⟩,⟨⟨Z1132,Z6114,Z1132,Z1132⟩,⟨(R Z1946 u40 40),Z7139,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R (R Z2864 u40 40) u64 64),(R (R Z4739 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25237 ok25237)
