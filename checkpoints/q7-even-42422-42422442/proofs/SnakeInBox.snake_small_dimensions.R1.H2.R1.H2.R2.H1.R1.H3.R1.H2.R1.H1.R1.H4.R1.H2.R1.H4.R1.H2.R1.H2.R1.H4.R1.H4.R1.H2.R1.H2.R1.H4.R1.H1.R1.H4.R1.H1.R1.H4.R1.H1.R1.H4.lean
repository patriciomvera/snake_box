import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s16808 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117660629778496) (lf 155655) (lf 155655)) (lf 1515577) (lf 1925351) (lf 105557613084688)) (node (node (lf 42333143965709) (lf 1153012773199069192) (lf 42333143965709) (lf 42333143965709)) (lf 48933703852101) (lf 17114718443) (lf 1008923970718318659)) (node (node (lf 5973155861) (lf 8707800029585975410702) (lf 5973155861) (lf 5973155861)) (lf 53331750395921) (lf 140204243271902) (lf 6715389547731715719196)) (node (node (lf 101716168335525) (lf 1153055656032239652) (lf 101716168335525) (lf 101716168335525)) (lf 761939) (lf 3195205) (lf 9371729710346070769708))) (node (node (node (lf 2483101701) (lf 123159664394326) (lf 2483101701) (lf 2483101701)) (lf 105565532897460) (lf 15906709733) (lf 10940022812)) (node (node (lf 9961448981879765196806) (lf 1153035862943596552) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 15638077641) (lf 16980549813) (lf 900806791724777488)) (node (node (lf 10551960965571011592206) (lf 7674728321559367811092) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 16443482329) (lf 3383707) (lf 112160655638556)) (node (node (lf 59926403915789) (lf 1153052357631524902) (lf 59926403915789) (lf 59926403915789)) (lf 15101305037) (lf 3318163) (lf 138550008840236))) (node (node (node (lf 1006706695) (lf 6051171642093026263048) (lf 1006706695) (lf 1006706695)) (lf 2072733) (lf 1908967) (lf 963865983540813870)) (node (node (lf 3557007381) (lf 8707529812508821061644) (lf 3557007381) (lf 3557007381)) (lf 1679437) (lf 1144050111280234678) (lf 918829986595848208)) (node (node (lf 1351843) (lf 7674728322658879438870) (lf 1351843) (lf 1351843)) (lf 103367511432038939215151126) (lf 3490077) (lf 7896026205547059920926)) (node (node (lf 3154452497) (lf 8707800059272789360708) (lf 3154452497) (lf 3154452497)) (lf 15101321375) (lf 3162479) (lf 138550143057966))) (node (node (node (lf 1140924423) (lf 7231799291609604079624) (lf 1140924423) (lf 1140924423)) (lf 614467) (lf 128108407095464) (lf 1008911876090257472)) (node (node (lf 100615985488007) (lf 8707836057283482812428) (lf 100615985488007) (lf 100615985488007)) (lf 8707854107422429315212) (lf 1040507) (lf 1008916274136809488)) (node (node (lf 8486322024707295297670) (lf 7674674287159932289060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1777753) (lf 3309863) (lf 7527046293573482151976)) (node (node (lf 31339772698647) (lf 8707908152260916215888) (lf 31339772698647) (lf 31339772698647)) (lf 15101305041) (lf 3391869) (lf 139650057355316)))) (node (node (node (node (lf 1204357) (lf 9372081002112122585152) (lf 1204357) (lf 1204357)) (lf 4362543159) (lf 1990819) (lf 1335312)) (node (node (lf 112711552835723) (lf 8560117987306438590472) (lf 112711552835723) (lf 112711552835723)) (lf 48933166948361) (lf 17114718383) (lf 15033172035)) (node (node (lf 1261056277933637640) (lf 1153040261392826382) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 15101206729) (lf 141304224555201) (lf 9371720694350722990108)) (node (node (lf 128104447402121) (lf 1153029267886997542) (lf 128104447402121) (lf 128104447402121)) (lf 1810635) (lf 3490121) (lf 7084369473998944649260))) (node (node (node (lf 2483200005) (lf 139653010145376) (lf 2483200005) (lf 2483200005)) (lf 516123) (lf 15906676933) (lf 900806791725080606)) (node (node (lf 783713206178758790) (lf 9002983960264349253640) (lf 783713206178758790) (lf 783713206178758790)) (lf 15638012041) (lf 8523800679) (lf 783720896249823248)) (node (node (lf 122056462221454) (lf 8707800032884510294036) (lf 122056462221454) (lf 122056462221454)) (lf 16443449493) (lf 3326217) (lf 123155772080156)) (node (node (lf 3154436111) (lf 8560172056890246201400) (lf 3154436111) (lf 3154436111)) (lf 2072797) (lf 3473761) (lf 98967723868206))) (node (node (node (lf 2617434119) (lf 7969633025762309292040) (lf 2617434119) (lf 2617434119)) (lf 8523358271) (lf 16040911015) (lf 1135002771931029550)) (node (node (lf 12147990677) (lf 7674584201973245181964) (lf 12147990677) (lf 12147990677)) (lf 59928551661581) (lf 7986913369) (lf 864790088797028368)) (node (node (lf 88255274414894044026257412) (lf 8560226081394077073430) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 119311441748119) (lf 3440927) (lf 109961766567966)) (node (node (lf 4362412049) (lf 8560262135479863541828) (lf 4362412049) (lf 4362412049)) (lf 1826975) (lf 3342703) (lf 7527136372163099492404))) (node (node (node (lf 79791760605864921497911300) (lf 1153003977105915912) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97926681079912863791333380) (lf 68726792478765) (lf 1135012667535679552)) (node (node (lf 963857191810515078) (lf 9076473702282449567758) (lf 963857191810515078) (lf 963857191810515078)) (lf 1958097) (lf 1711436586065690716) (lf 1144026463994478608)) (node (node (lf 57727112241189) (lf 1153029267752779812) (lf 57727112241189) (lf 57727112241189)) (lf 5973401673) (lf 3391797) (lf 98967321215016)) (node (node (lf 93696104730989123407855638) (lf 1153051260938453072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 17248821457) (lf 3506557) (lf 109963377180726)))) (node (node (node (node (lf 1335431) (lf 9298122893429356281928) (lf 1335431) (lf 1335431)) (lf 4362543157) (lf 7047258181) (lf 139646432993296)) (node (node (lf 918820095354028164) (lf 8560172030501967134728) (lf 918820095354028164) (lf 918820095354028164)) (lf 57729796874249) (lf 16577880275) (lf 17046683715)) (node (node (lf 1286173) (lf 1153056754067488782) (lf 1286173) (lf 1286173)) (lf 1761491) (lf 141304291655872) (lf 98966515908636)) (node (node (lf 1044936279962468516) (lf 8781587019075087368230) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1810525) (lf 3408215) (lf 105564659515436))) (node (node (node (lf 11074084997) (lf 6789032397843495747592) (lf 11074084997) (lf 11074084997)) (lf 1581229) (lf 7449944167) (lf 1144001175226966046)) (node (node (lf 5435957263) (lf 9003074032256896827400) (lf 5435957263) (lf 5435957263)) (lf 128107132035209) (lf 69826975031351) (lf 900814488306286608)) (node (node (lf 15101075613) (lf 8707908119275567382548) (lf 15101075613) (lf 15101075613)) (lf 990910679371776148) (lf 3277079) (lf 6641584558137745408030)) (node (node (lf 61026049777679) (lf 1153035866164822072) (lf 61026049777679) (lf 61026049777679)) (lf 8523620447) (lf 3195235) (lf 7896107279136445759534))) (node (node (node (lf 1122439) (lf 5534689829625983565832) (lf 1122439) (lf 1122439)) (lf 8523341871) (lf 1908841) (lf 1008905279020490804)) (node (node (lf 2080563219) (lf 7969822179145682452492) (lf 2080563219) (lf 2080563219)) (lf 130305886871749) (lf 7852597337) (lf 918834384642424848)) (node (node (lf 1368103) (lf 9076770944255903072278) (lf 1368103) (lf 1368103)) (lf 14564384919) (lf 3195173) (lf 9298077834343338311710)) (node (node (lf 31339638464533) (lf 1153049061109858372) (lf 31339638464533) (lf 31339638464533)) (lf 12986944728738600517712) (lf 3375481) (lf 109963242962996))) (node (node (node (lf 109962438189190) (lf 8560027915313891016712) (lf 109962438189190) (lf 109962438189190)) (lf 125907840344261) (lf 1135037413930598604) (lf 1135017065582231619)) (node (node (lf 1543675913) (lf 7674593210272011567118) (lf 1543675913) (lf 1543675913)) (lf 16040681615) (lf 1153060609204256988) (lf 17046683664)) (node (node (lf 57727112241161) (lf 8781587017975575740452) (lf 57727112241161) (lf 57727112241161)) (lf 794713) (lf 3359035) (lf 8265042157312772997160)) (node (node (lf 135802102669479) (lf 1153049062452035672) (lf 135802102669479) (lf 135802102669479)) (lf 827427) (lf 3408255) (lf 138550679928886)))) (node (node (node (node (lf 729663413244969092) (lf 117661435084876) (lf 729663413244969092) (lf 729663413244969092)) (lf 106115288719541) (lf 7315693605) (lf 864780749122306076)) (node (node (lf 918828892453707908) (lf 8560226073697495678984) (lf 918828892453707908) (lf 918828892453707908)) (lf 14027399365) (lf 8389566517) (lf 10469212176)) (node (node (lf 10537312397) (lf 1153003977911222292) (lf 10537312397) (lf 10537312397)) (lf 16443449555) (lf 3416479) (lf 7527172387765978988572)) (node (node (lf 1417261) (lf 1153040263003439142) (lf 1417261) (lf 1417261)) (lf 8389369933) (lf 3359067) (lf 112161729380396))) (node (node (node (lf 13221601413) (lf 8707493781512778776584) (lf 13221601413) (lf 13221601413)) (lf 1482909) (lf 7449927719) (lf 810742501865848876)) (node (node (lf 1543675923) (lf 1152999579327774732) (lf 1543675923) (lf 1543675923)) (lf 15772262603) (lf 140204310192311) (lf 1144008871808172048)) (node (node (lf 15033958558) (lf 1153012774138593302) (lf 15033958558) (lf 15033958558)) (lf 1098999269854576788) (lf 3375389) (lf 6715425577628246376478)) (node (node (lf 15973343374) (lf 1153052358839484472) (lf 15973343374) (lf 15973343374)) (lf 8523603999) (lf 3211625) (lf 112161863598126))) (node (node (node (lf 11208417415) (lf 7674512142180183867400) (lf 11208417415) (lf 11208417415)) (lf 1581241) (lf 128108541542600) (lf 864791188510081078)) (node (node (lf 5838921751) (lf 1153029266142167052) (lf 5838921751) (lf 5838921751)) (lf 130305886822541) (lf 1693418338862694456) (lf 12885426192)) (node (node (lf 88859811120682653817520134) (lf 1153056754604359702) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16577716439) (lf 3162407) (lf 138549069316126)) (node (node (lf 11363716797751741530132) (lf 8707836094666878156880) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1585320401323098192) (lf 3539321) (lf 9298077846437966217268))) (node (node (node (lf 13624254603) (lf 7674593206973476683784) (lf 13624254603) (lf 13624254603)) (lf 1761481) (lf 1135037413527748780) (lf 13690830883)) (node (node (lf 5972877321) (lf 7674728318260832927758) (lf 5972877321) (lf 5972877321)) (lf 1071978771065159822) (lf 141304358953199) (lf 6346436651858344083484)) (node (node (lf 57727112224777) (lf 1153040262869221412) (lf 57727112224777) (lf 57727112224777)) (lf 123709622509769) (lf 3440961) (lf 123156577386536)) (node (node (lf 135252279746726) (lf 8781713156148537688168) (lf 135252279746726) (lf 135252279746726)) (lf 1892581) (lf 85766403489808) (lf 7896125303430559924288))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123158187999296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 35737953558581) (lf 1990887) (lf 109955994902544)) (node (node (lf 42334217707533) (lf 7231952413996934955016) (lf 42334217707533) (lf 42334217707533)) (lf 57729796874309) (lf 16040943791) (lf 14362001475)) (node (node (lf 5973155849) (lf 8781587005880947834894) (lf 5973155849) (lf 5973155849)) (lf 53331750363153) (lf 141304359002337) (lf 7379472334386467536924)) (node (node (lf 128104447402149) (lf 8560118003799113007142) (lf 128104447402149) (lf 128104447402149)) (lf 778315) (lf 3293509) (lf 8264952087519248678956))) (node (node (node (lf 4630585349) (lf 138552827412566) (lf 4630585349) (lf 4630585349)) (lf 105565532897448) (lf 16443580645) (lf 10469531676)) (node (node (lf 10671480971) (lf 8560262102494514708488) (lf 10671480971) (lf 10671480971)) (lf 14027399305) (lf 16443547829) (lf 10603446288)) (node (node (lf 10551960982613777399830) (lf 7969876226739257507860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 14832836757) (lf 3178761) (lf 9298077833243826683932)) (node (node (lf 130303739076749) (lf 1153055656166457382) (lf 130303739076749) (lf 130303739076749)) (lf 16980386013) (lf 3375457) (lf 139649520484396))) (node (node (node (lf 1543577607) (lf 6124958618387998687240) (lf 1543577607) (lf 1543577607)) (lf 4362592311) (lf 15638257831) (lf 11678277678)) (node (node (lf 10182836931262867980292) (lf 1153002877862707212) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 59928820162629) (lf 1112522164304265398) (lf 11677319184)) (node (node (lf 1368227) (lf 8560172038198548529174) (lf 1368227) (lf 1368227)) (lf 12618104422856315822102) (lf 3522845) (lf 100066161770526)) (node (node (lf 4362461201) (lf 8781587035567761784900) (lf 4362461201) (lf 4362461201)) (lf 1827031) (lf 3211631) (lf 139649654702126))) (node (node (node (lf 2751602697) (lf 7674521149379438624776) (lf 2751602697) (lf 2751602697)) (lf 680003) (lf 7449976939) (lf 12886237248)) (node (node (lf 118208171532423) (lf 1153040261258608652) (lf 118208171532423) (lf 118208171532423)) (lf 8707854109071898083468) (lf 2072701) (lf 13422362640)) (node (node (lf 1384489) (lf 8560118002699601379364) (lf 1384489) (lf 1384489)) (lf 53332287348809) (lf 3326247) (lf 94569274638376)) (node (node (lf 65424767508519) (lf 1153049061915164752) (lf 65424767508519) (lf 65424767508519)) (lf 17248821469) (lf 3416479) (lf 7527136373262611120182)))) (node (node (node (node (lf 1335429) (lf 112163608428616) (lf 1335429) (lf 1335429)) (lf 4362543159) (lf 1089999768121016482) (lf 548880)) (node (node (lf 112710479093893) (lf 1153022668803866632) (lf 112710479093893) (lf 112710479093893)) (lf 57729259970569) (lf 1144045712696983726) (lf 1135030259721961539)) (node (node (lf 1261056277933621256) (lf 8707908115977032499214) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 123709085556937) (lf 141304291885280) (lf 7527055294175667142684)) (node (node (lf 101716168319113) (lf 7969930279830390702118) (lf 101716168319113) (lf 101716168319113)) (lf 1827027) (lf 3539273) (lf 100067101294636))) (node (node (node (lf 4630814725) (lf 139654889193596) (lf 4630814725) (lf 4630814725)) (lf 1007679) (lf 15906676901) (lf 963857187447791646)) (node (node (lf 1140973581) (lf 1153040260990173192) (lf 1140973581) (lf 1140973581)) (lf 128107668906181) (lf 8523800663) (lf 810742494416699408)) (node (node (lf 12953313437) (lf 9002947938064399990804) (lf 12953313437) (lf 12953313437)) (lf 16443482309) (lf 3162383) (lf 138548935098396)) (node (node (lf 7449468967) (lf 1153029269094957112) (lf 7449468967) (lf 7449468967)) (lf 1810589) (lf 3490145) (lf 7379562416274619760686))) (node (node (node (lf 9597689991) (lf 8707502788712033533960) (lf 9597689991) (lf 9597689991)) (lf 4228309023) (lf 2023655) (lf 864790095440904244)) (node (node (lf 12147925125) (lf 8707601870102859120652) (lf 12147925125) (lf 12147925125)) (lf 100344237589254090412032012) (lf 7986913337) (lf 900818886352863248)) (node (node (lf 99517413531813) (lf 8707800033984021921814) (lf 99517413531813) (lf 99517413531813)) (lf 14967054551) (lf 3490079) (lf 9298059819944828796958)) (node (node (lf 1369119578441187344) (lf 8707836088069808390212) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 17114587295) (lf 3482023) (lf 105565196386356))) (node (node (node (lf 92368171745412) (lf 6789140484234552836104) (lf 92368171745412) (lf 92368171745412)) (lf 11953940559313576148996) (lf 68726792233005) (lf 1144019866924638272)) (node (node (lf 963870386419851410) (lf 1153003977508569102) (lf 963870386419851410) (lf 963870386419851410)) (lf 1712271) (lf 14020088513050675347548) (lf 14362001424)) (node (node (lf 3825541159) (lf 7969930278730879074340) (lf 3825541159) (lf 3825541159)) (lf 5973401673) (lf 3424565) (lf 7084369471799921393704)) (node (node (lf 93696104703966975552176150) (lf 1153052360450097232) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 9445746397716005191888) (lf 3539325) (lf 112162400469046)))) (node (node (node (node (lf 1204363) (lf 138551887888456) (lf 1204363) (lf 1204363)) (lf 466997) (lf 7047258149) (lf 756694358065217564)) (node (node (lf 918828891447050372) (lf 8707745983091911983112) (lf 918828891447050372) (lf 918828891447050372)) (lf 57730333745161) (lf 2007157) (lf 756690501989793808)) (node (node (lf 1279038238836817932) (lf 6789077440436839301140) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1990867) (lf 141304157438144) (lf 100066027552796)) (node (node (lf 1044928033423917192) (lf 1153035864956862502) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 6510321741) (lf 3424599) (lf 9371810775139363586092))) (node (node (node (lf 13221568645) (lf 7674476113383164837896) (lf 13221568645) (lf 13221568645)) (lf 1581213) (lf 7986815079) (lf 774711505823563816)) (node (node (lf 1140957193) (lf 1153051256106614792) (lf 1140957193) (lf 1140957193)) (lf 128107668906121) (lf 113039213249465437307715638) (lf 918828887084204048)) (node (node (lf 12886196380) (lf 1153049057888632852) (lf 12886196380) (lf 12886196380)) (lf 1098999269854691476) (lf 3375385) (lf 92369580261406)) (node (node (lf 131403384938639) (lf 1153040264211398712) (lf 131403384938639) (lf 131403384938639)) (lf 6510338079) (lf 3309923) (lf 8265042160611307880494))) (node (node (node (lf 10134610055) (lf 6051198663690790535176) (lf 10134610055) (lf 10134610055)) (lf 8523341855) (lf 7047028777) (lf 12080930868)) (node (node (lf 2080563207) (lf 8707691942095406694412) (lf 2080563207) (lf 2080563207)) (lf 112713566560397) (lf 7852597305) (lf 12214255632)) (node (node (lf 88858040197222780681601030) (lf 1153040261929697302) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 135804250415255) (lf 3260709) (lf 117658348077086)) (node (node (lf 64325255864357) (lf 1153051260133146692) (lf 64325255864357) (lf 64325255864357)) (lf 1585320401457348696) (lf 3408249) (lf 9298059832039456702516))) (node (node (node (lf 109962438189188) (lf 8707601867903835865096) (lf 109962438189188) (lf 109962438189188)) (lf 15369609413) (lf 1135037413930598572) (lf 1144024264971190339)) (node (node (lf 3825393685) (lf 7969741115451901263886) (lf 3825393685) (lf 3825393685)) (lf 1958111) (lf 14093884496544902529118) (lf 1144052852273938448)) (node (node (lf 3825541157) (lf 9002947946860493013028) (lf 3825541157) (lf 3825541157)) (lf 729161) (lf 3350935) (lf 109962437656616)) (node (node (lf 135802102669463) (lf 1153051261475323992) (lf 135802102669463) (lf 135802102669463)) (lf 843843) (lf 3441023) (lf 139650191573046)))) (node (node (node (node (lf 1089541) (lf 123158993305676) (lf 1089541) (lf 1089541)) (lf 101717107974313) (lf 7852564549) (lf 864776894858919964)) (node (node (lf 1171471) (lf 8707800026287440527368) (lf 1171471) (lf 1171471)) (lf 14564270277) (lf 7852564533) (lf 1134992876326060048)) (node (node (lf 14832345229) (lf 7674584206371291693076) (lf 14832345229) (lf 14832345229)) (lf 14564352149) (lf 3449251) (lf 109961632350236)) (node (node (lf 3020201997) (lf 8707908129171172032550) (lf 3020201997) (lf 3020201997)) (lf 6241755165) (lf 3391835) (lf 9371864818334892130348))) (node (node (node (lf 13221666949) (lf 1152998479547695112) (lf 13221666949) (lf 13221666949)) (lf 2072757) (lf 7986798631) (lf 11544059948)) (node (node (lf 10134659219) (lf 6051198665889813790732) (lf 10134659219) (lf 10134659219)) (lf 13758980235) (lf 135805189939383) (lf 810743593928343568)) (node (node (lf 15033958556) (lf 7674674279463350894614) (lf 15033958556) (lf 15033958556)) (lf 1761367) (lf 3391773) (lf 7379508364282998194206)) (node (node (lf 130853629116558) (lf 1153055657374416952) (lf 130853629116558) (lf 130853629116558)) (lf 15101321431) (lf 3260777) (lf 9298077843139431333934))) (node (node (node (lf 1237127) (lf 7969660047360073564168) (lf 1237127) (lf 1237127)) (lf 2105537) (lf 128108541542568) (lf 900825483422752832)) (node (node (lf 47832447049751) (lf 7969930265536739541004) (lf 47832447049751) (lf 47832447049751)) (lf 8707854109071898132676) (lf 1693418338057388088) (lf 1135012667535654928)) (node (node (lf 100617059377319) (lf 7674593222366639472676) (lf 100617059377319) (lf 100617059377319)) (lf 14967038103) (lf 3211559) (lf 139648580960286)) (node (node (lf 134702591025301) (lf 8781623070961850581072) (lf 134702591025301) (lf 134702591025301)) (lf 15101321433) (lf 3187075) (lf 117659824472116))) (node (node (node (lf 111060205011083) (lf 7969741112153366380552) (lf 111060205011083) (lf 111060205011083)) (lf 15503909065) (lf 1957999) (lf 13690830915)) (node (node (lf 5973155863) (lf 1153029266276384782) (lf 5973155863) (lf 5973155863)) (lf 1712209) (lf 1153061708850118878) (lf 7527028272577902870556)) (node (node (lf 3825541129) (lf 8707908128071660404772) (lf 3825541129) (lf 3825541129)) (lf 15101272265) (lf 3506497) (lf 138549740404776)) (node (node (lf 135252279746710) (lf 9003074085033454960744) (lf 135252279746710) (lf 135252279746710)) (lf 1925349) (lf 86865915133968) (lf 112163071557696))))) (node (node (node (node (node (lf 1106053) (lf 138551351017536) (lf 1106053) (lf 1106053)) (lf 3825655861) (lf 1990891) (lf 112155286855696)) (node (node (lf 42334217805837) (lf 7674674271766769500168) (lf 42334217805837) (lf 42334217805837)) (lf 44535120437257) (lf 17114718439) (lf 1135024762163740739)) (node (node (lf 1261056275651919880) (lf 1153035863346249742) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 14027432137) (lf 141304359002305) (lf 8264916049926136627228)) (node (node (lf 101716168335497) (lf 1153022670817132582) (lf 101716168335497) (lf 101716168335497)) (lf 104576584825608356753915930) (lf 3342661) (lf 98967589650476))) (node (node (node (lf 1409392645) (lf 139652339056726) (lf 1409392645) (lf 1409392645)) (lf 105565532881064) (lf 15638241477) (lf 1134992876326379548)) (node (node (lf 10671480967) (lf 8707836055084459556872) (lf 10671480967) (lf 10671480967)) (lf 15638143177) (lf 1135041812513980596) (lf 774711497837576208)) (node (node (lf 10551960982613777399822) (lf 1153029266679037972) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 16443449541) (lf 3211529) (lf 117658213859356)) (node (node (lf 129753983254668) (lf 7674728341350577111096) (lf 129753983254668) (lf 129753983254668)) (lf 15101304989) (lf 3408225) (lf 7084360467899201519662))) (node (node (node (lf 2617319431) (lf 6789041405042750504968) (lf 2617319431) (lf 2617319431)) (lf 4362592303) (lf 16577847527) (lf 11677491246)) (node (node (lf 10537312403) (lf 9076473701182937939980) (lf 10537312403) (lf 10537312403)) (lf 44535388872717) (lf 1144050110474928310) (lf 1135002771930857488)) (node (node (lf 88255274378863047984037892) (lf 1153029266813255702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12618104422856248672278) (lf 3359007) (lf 9371765731446508404766)) (node (node (lf 3020234769) (lf 9076734940747651481668) (lf 3020234769) (lf 3020234769)) (lf 17114587351) (lf 3244399) (lf 100067638165556))) (node (node (node (lf 4899086345) (lf 7969669054559328321544) (lf 4899086345) (lf 4899086345)) (lf 1613893) (lf 16040960235) (lf 12885450816)) (node (node (lf 118209782210711) (lf 1153049057351761932) (lf 118209782210711) (lf 118209782210711)) (lf 1712331) (lf 1711436586065756268) (lf 1135017065582231568)) (node (node (lf 2751782949) (lf 1153022670682914852) (lf 2751782949) (lf 2751782949)) (lf 6510288983) (lf 3178801) (lf 95668786282536)) (node (node (lf 65424633159703) (lf 8781713142954398154832) (lf 65424633159703) (lf 65424633159703)) (lf 15101272273) (lf 3441021) (lf 105565330604086)))) (node (node (node (node (lf 1138823) (lf 9298077857433082495048) (lf 1138823) (lf 1138823)) (lf 466999) (lf 1876069) (lf 138549404860432)) (node (node (lf 112711552966797) (lf 7674728314962298044424) (lf 112711552966797) (lf 112711552966797)) (lf 57730333810761) (lf 7986913395) (lf 16912769148)) (node (node (lf 237595) (lf 1153051256509267982) (lf 237595) (lf 237595)) (lf 123159329734856) (lf 141304291885248) (lf 95667980976156)) (node (node (lf 128105521160329) (lf 8560226090190170095654) (lf 128105521160329) (lf 128105521160329)) (lf 1728715) (lf 3457357) (lf 9297978762848117375020))) (node (node (node (lf 9463472261) (lf 5239505895649074839560) (lf 9463472261) (lf 9463472261)) (lf 11585104751532353863706) (lf 16443547845) (lf 10603749406)) (node (node (lf 44531361898509) (lf 8707908112678497615880) (lf 44531361898509) (lf 44531361898509)) (lf 128106595131529) (lf 8523800631) (lf 819749693805658128)) (node (node (lf 15100797085) (lf 1153035863748902932) (lf 15100797085) (lf 15100797085)) (lf 14832672917) (lf 3244303) (lf 139648446742556)) (node (node (lf 7449468943) (lf 7969930289725995352120) (lf 7449468943) (lf 7449468943)) (lf 14832738461) (lf 3514795) (lf 105564793733166))) (node (node (node (lf 10134560903) (lf 8781289765007005958152) (lf 10134560903) (lf 10134560903)) (lf 8523341879) (lf 16577781927) (lf 864790088998453300)) (node (node (lf 810733704834072708) (lf 1153011673955860492) (lf 810733704834072708) (lf 810733704834072708)) (lf 100344827939109294114947084) (lf 7986815065) (lf 12080021520)) (node (node (lf 8412490009117514285188) (lf 9076734915458884042774) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 122610110881943) (lf 3522847) (lf 7896125284738862252062)) (node (node (lf 3691421747) (lf 1153040265016705092) (lf 3691421747) (lf 3691421747)) (lf 1843297) (lf 3252619) (lf 7527172400960118521908))) (node (node (node (lf 109960357789828) (lf 7674584199774221926408) (lf 109960357789828) (lf 109960357789828)) (lf 11953940561512599404548) (lf 139104127590605) (lf 918844280247222339)) (node (node (lf 963870385950048390) (lf 7674584203072756809742) (lf 963870385950048390) (lf 963870385950048390)) (lf 1958091) (lf 141304224719085) (lf 15033171984)) (node (node (lf 2751782921) (lf 8560226089090658467876) (lf 2751782921) (lf 2751782921)) (lf 729175) (lf 3359031) (lf 105564391079976)) (node (node (lf 93696104730989123407757334) (lf 1153055658985029712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 843877) (lf 3359103) (lf 117659958689846)))) (node (node (node (node (lf 1335435) (lf 139651399532616) (lf 1335435) (lf 1335435)) (lf 532537) (lf 7852630117) (lf 774708756574732316)) (node (node (lf 918828892453707914) (lf 1153029265873731592) (lf 918828892453707914) (lf 918828892453707914)) (lf 12101460473106039078920) (lf 8389566579) (lf 864776894657298448)) (node (node (lf 1279072873654468628) (lf 7674521155976508391444) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 1728659) (lf 3293443) (lf 7527136358968959959068)) (node (node (lf 1044936279962468488) (lf 8560262118987189125158) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 8389402717) (lf 3490135) (lf 7527172396562072010796))) (node (node (node (lf 10000375941) (lf 7969624018563054534664) (lf 10000375941) (lf 10000375941)) (lf 2072769) (lf 7047274535) (lf 810740302842593320)) (node (node (lf 5435957261) (lf 1153052355618258952) (lf 5435957261) (lf 5435957261)) (lf 8560262142083443753096) (lf 140204310421719) (lf 11543085072)) (node (node (lf 15033680028) (lf 1153055654958497812) (lf 15033680028) (lf 15033680028)) (lf 1098997070428668052) (lf 3424537) (lf 94568603549726)) (node (node (lf 11745411214) (lf 1153049060304551992) (lf 11745411214) (lf 11745411214)) (lf 8523604055) (lf 3342691) (lf 109962840309806))) (node (node (node (lf 11208351879) (lf 6124985639985762959368) (lf 11208351879) (lf 11208351879)) (lf 1581121) (lf 13282128667113555558440) (lf 12080144436)) (node (node (lf 3691241495) (lf 7969876222341210996748) (lf 3691241495) (lf 3691241495)) (lf 130306960629957) (lf 7852466233) (lf 900825483422728208)) (node (node (lf 88859811120685952419553314) (lf 1153049058022850582) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 16577650899) (lf 3309861) (lf 9371909846634584522782)) (node (node (lf 64325255864341) (lf 1153052359644790852) (lf 64325255864341) (lf 64325255864341)) (lf 1585320401457348688) (lf 3424633) (lf 7896125296833490157620))) (node (node (node (lf 1006739467) (lf 1153011673687425032) (lf 1006739467) (lf 1006739467)) (lf 13758931077) (lf 1067481769849749676) (lf 963882476215304259)) (node (node (lf 5972877333) (lf 1153012773601722382) (lf 5972877333) (lf 5972877333)) (lf 1826959) (lf 14093884496544902398014) (lf 7526983236581629083676)) (node (node (lf 2751766537) (lf 9076734923155465437220) (lf 2751766537) (lf 2751766537)) (lf 15101272279) (lf 3375425) (lf 112161460944936)) (node (node (lf 135801968320663) (lf 1153052360986968152) (lf 135801968320663) (lf 135801968320663)) (lf 942147) (lf 3506559) (lf 9372080996614564446262)))) (node (node (node (node (lf 872488965) (lf 138552156323916) (lf 872488965) (lf 872488965)) (lf 106115288719529) (lf 7852564517) (lf 900805692213452828)) (node (node (lf 25840603766799) (lf 8781587002582412951560) (lf 25840603766799) (lf 25840603766799)) (lf 15638012101) (lf 16980549875) (lf 1144000075715018768)) (node (node (lf 1302559) (lf 7969822183543728963604) (lf 1302559) (lf 1302559)) (lf 16443400389) (lf 3514795) (lf 9371846795140289593372)) (node (node (lf 7315234853) (lf 1153049059096592422) (lf 7315234853) (lf 7315234853)) (lf 8389369885) (lf 3440987) (lf 117659287601196))) (node (node (node (lf 13221798021) (lf 5460875831733246869512) (lf 13221798021) (lf 13221798021)) (lf 1417373) (lf 16040927463) (lf 1135001675037114412)) (node (node (lf 14161207443) (lf 6789068428839538032652) (lf 14161207443) (lf 14161207443)) (lf 1925323) (lf 1144050111280365782) (lf 819750793317302288)) (node (node (lf 303139) (lf 7969822184643240591382) (lf 303139) (lf 303139)) (lf 12618104422856315822162) (lf 3440925) (lf 7527082316872943042590)) (node (node (lf 4362461229) (lf 7969930296323065118788) (lf 4362461229) (lf 4362461229)) (lf 1843423) (lf 3309929) (lf 117659421818926))) (node (node (node (lf 1368199) (lf 1153002877594271752) (lf 1368199) (lf 1368199)) (lf 17248559289) (lf 1049465172316979368) (lf 918839882200670272)) (node (node (lf 84023517546408279781031942) (lf 8707800028486463782924) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8117504253868195217548) (lf 1693417238545760312) (lf 1144019866924613648)) (node (node (lf 8486285992611741450374) (lf 8707610890496253411364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 16577650839) (lf 3227943) (lf 9372080983420424912926)) (node (node (lf 1098979476296204436) (lf 9076770976141740277840) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 123709890961617) (lf 3219847) (lf 123157382692916))) (node (node (node (lf 1155085) (lf 8560036922513145774088) (lf 1155085) (lf 1155085)) (lf 126458200129670) (lf 1648378493627318318) (lf 1135019264605519939)) (node (node (lf 3825377289) (lf 7969930266636251168782) (lf 3825377289) (lf 3825377289)) (lf 53331750395977) (lf 140754603131102) (lf 92369446043676)) (node (node (lf 7046897705) (lf 1153049058962374692) (lf 7046897705) (lf 7046897705)) (lf 123159866687688) (lf 3522881) (lf 95669054717996)) (node (node (lf 1107986675685179542) (lf 1153055660998295662) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1990885) (lf 98966985670672) (lf 9298077853035035983936))))) (node (node (node (node (node (lf 1138821) (lf 139650862661696) (lf 1138821) (lf 1138821)) (lf 3825655861) (lf 1925283) (lf 117653516083216)) (node (node (lf 112710479093899) (lf 7969822176946659196936) (lf 112710479093899) (lf 112710479093899)) (lf 57730333745221) (lf 16040911023) (lf 1144031961552699459)) (node (node (lf 1261056277933637652) (lf 8781623034677966864398) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 15101206733) (lf 141304358772929) (lf 94568469331996)) (node (node (lf 128105521160359) (lf 7674728331454972461094) (lf 128105521160359) (lf 128105521160359)) (lf 1810643) (lf 3457353) (lf 9297969755648862617644))) (node (node (node (lf 2483134469) (lf 138553498501216) (lf 2483134469) (lf 2483134469)) (lf 516147) (lf 15638241445) (lf 1144000075715338268)) (node (node (lf 11745353871) (lf 8781623031379431981064) (lf 11745353871) (lf 11745353871)) (lf 14564270217) (lf 2023543) (lf 918826688060915728)) (node (node (lf 10671546511) (lf 7969930269934786052116) (lf 10671546511) (lf 10671546511)) (lf 14564237461) (lf 3293449) (lf 9371909845535072895004)) (node (node (lf 1433647) (lf 7969876246530466807864) (lf 1433647) (lf 1433647)) (lf 1810637) (lf 3440993) (lf 7527082325669036064814))) (node (node (node (lf 2617368583) (lf 7674485120582419595272) (lf 2617368583) (lf 2617368583)) (lf 4362592287) (lf 1958119) (lf 1135002774548742190)) (node (node (lf 10537312389) (lf 1153003977374351372) (lf 10537312389) (lf 10537312389)) (lf 59928820162573) (lf 7986913385) (lf 1144009971319816208)) (node (node (lf 88255274414891845003001860) (lf 7969930271034297679894) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14564384979) (lf 3408159) (lf 105563719991326)) (node (node (lf 4362444817) (lf 1153035866970128452) (lf 4362444817) (lf 4362444817)) (lf 2089183) (lf 3285391) (lf 7379562419573154644020))) (node (node (node (lf 4899282953) (lf 8559964864919107715080) (lf 4899282953) (lf 4899282953)) (lf 42336097181701) (lf 1941613) (lf 1135012670153392192)) (node (node (lf 819742003734659206) (lf 1153051256375050252) (lf 819742003734659206) (lf 819742003734659206)) (lf 16040730827) (lf 1711436586065756252) (lf 13690830864)) (node (node (lf 22542605918217) (lf 7674728330355460833316) (lf 22542605918217) (lf 22542605918217)) (lf 6510288983) (lf 3211569) (lf 7084360464600666636328)) (node (node (lf 93694038668630720082395158) (lf 9003074071839315427408) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 17248821465) (lf 3473789) (lf 9298023804341949300790)))) (node (node (node (node (lf 1204359) (lf 117661166649416) (lf 1204359) (lf 1204359)) (lf 4362543157) (lf 7852597349) (lf 138546787147792)) (node (node (lf 774704907278172292) (lf 7969876220142187741192) (lf 774704907278172292) (lf 774704907278172292)) (lf 48933703852041) (lf 16577896691) (lf 16912449603)) (node (node (lf 253979) (lf 1153052356020912142) (lf 253979) (lf 253979)) (lf 1728595) (lf 1157564759124213952) (lf 7527082315773431414812)) (node (node (lf 828755251310133384) (lf 8707800042780114944038) (lf 828755251310133384) (lf 828755251310133384)) (lf 122060556353738) (lf 3359063) (lf 7379562415175108132908))) (node (node (node (lf 10000343173) (lf 5460866824533992112136) (lf 10000343173) (lf 10000343173)) (lf 1581237) (lf 15369543845) (lf 1134993975838007326)) (node (node (lf 1140973577) (lf 1153049057083326472) (lf 1140973577) (lf 1140973577)) (lf 119311039013001) (lf 7986667575) (lf 864785690750451728)) (node (node (lf 15101075615) (lf 1153040261795479572) (lf 15101075615) (lf 15101075615)) (lf 1098999269854691524) (lf 3277077) (lf 9372080982320913285148)) (node (node (lf 25841409253391) (lf 8560226100085774745656) (lf 25841409253391) (lf 25841409253391)) (lf 6510338135) (lf 3539297) (lf 9298023799943902789678))) (node (node (node (lf 11208302727) (lf 1152999579059339272) (lf 11208302727) (lf 11208302727)) (lf 4228243487) (lf 1892519) (lf 963869282075697204)) (node (node (lf 1237015) (lf 7674674273965792755724) (lf 1237015) (lf 1237015)) (lf 114912724082885) (lf 7986683961) (lf 1135006070465789968)) (node (node (lf 8412526037914533249156) (lf 1153035863883120662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16577667287) (lf 3178789) (lf 112160789856286)) (node (node (lf 1482805) (lf 8707908145663846449220) (lf 1482805) (lf 1482805)) (lf 12986944728738600517712) (lf 3277175) (lf 7896107282434980642868))) (node (node (node (lf 900812293645844612) (lf 7969732104954111623176) (lf 900812293645844612) (lf 900812293645844612)) (lf 13758963909) (lf 139104127393965) (lf 13422362691)) (node (node (lf 963870386419851398) (lf 1153011674090078222) (lf 963870386419851398) (lf 963870386419851398)) (lf 1663119) (lf 17249050861) (lf 16912449552)) (node (node (lf 7046766631) (lf 8707800041680603316260) (lf 7046766631) (lf 7046766631)) (lf 6510288969) (lf 3424567) (lf 7896107275837910876200)) (node (node (lf 101717107859607) (lf 8707908156658962727000) (lf 101717107859607) (lf 101717107859607)) (lf 827459) (lf 3383707) (lf 123157516910646)))) (node (node (node (node (lf 1335443) (lf 9372081006510169096264) (lf 1335443) (lf 1335443)) (lf 466985) (lf 7315693637) (lf 783712101566103580)) (node (node (lf 7527046286980775231620) (lf 7969930263337716285448) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12101532535098593320968) (lf 7852679221) (lf 900805692213133328)) (node (node (lf 1279072873654468620) (lf 7969669061156398088212) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 14564352197) (lf 3350935) (lf 105563585773596)) (node (node (lf 1044936279962452104) (lf 8781623047872106397734) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 6510321693) (lf 3539287) (lf 109962706092076))) (node (node (node (lf 11074117765) (lf 8559919828922833928200) (lf 11074117765) (lf 11074117765)) (lf 1482925) (lf 7986864231) (lf 1134999476013858856)) (node (node (lf 5435957257) (lf 7674485122781442850828) (lf 5435957257) (lf 5435957257)) (lf 1679563) (lf 140204310323415) (lf 1135001672419213328)) (node (node (lf 123158188507292) (lf 7674584207470803320854) (lf 123158188507292) (lf 123158188507292)) (lf 1098999269451923604) (lf 3522841) (lf 95668115193886)) (node (node (lf 15973343398) (lf 1153051259327840312) (lf 15973343398) (lf 15973343398)) (lf 6376054815) (lf 3178857) (lf 7896125293534955274286))) (node (node (node (lf 1171591) (lf 6789068426640514777096) (lf 1171591) (lf 1171591)) (lf 175926223028280) (lf 128108474212521) (lf 1144013269854871604)) (node (node (lf 5838725143) (lf 8707745985290935238668) (lf 5838725143) (lf 5838725143)) (lf 121509793800333) (lf 7047159865) (lf 918839882200645648)) (node (node (lf 88859811084653856798556166) (lf 1153052356557783062) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14430134423) (lf 3326245) (lf 123155906297886)) (node (node (lf 64324987297813) (lf 8560262142076933308496) (lf 64324987297813) (lf 64324987297813)) (lf 1585320401457315920) (lf 3449251) (lf 112162266251316))) (node (node (node (lf 9597722763) (lf 6789149491433807593480) (lf 9597722763) (lf 9597722763)) (lf 1026932878649892996) (lf 1135037413930401964) (lf 1008918473160097859)) (node (node (lf 3825393673) (lf 7674674275065304383502) (lf 3825393673) (lf 3825393673)) (lf 1958031) (lf 14093884496544365527102) (lf 86871887822876)) (node (node (lf 7046766629) (lf 1153035864822644772) (lf 7046766629) (lf 7046766629)) (lf 14564384969) (lf 3408193) (lf 117659019165736)) (node (node (lf 101167352037526) (lf 1153055659521900632) (lf 101167352037526) (lf 101167352037526)) (lf 106994141370981130044981282) (lf 89620666875920) (lf 109964048269376)))) (node (node (node (node (lf 1409359877) (lf 139651667968076) (lf 1409359877) (lf 1409359877)) (lf 106115288703145) (lf 6778560549) (lf 963856087936163868)) (node (node (lf 9961448974183116652550) (lf 9002947931467330224136) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 13490495625) (lf 16980549861) (lf 783713199668314128)) (node (node (lf 10551816850382935736334) (lf 1153022669609173012) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 14161584277) (lf 3547567) (lf 7896125283639350624284)) (node (node (lf 7315234829) (lf 8781713119864653971494) (lf 7315234829) (lf 7315234829)) (lf 1843421) (lf 3539291) (lf 123156845821996))) (node (node (node (lf 1105927) (lf 5534662808028219293704) (lf 1105927) (lf 1105927)) (lf 2072749) (lf 16577798375) (lf 864786790463569966)) (node (node (lf 1220629) (lf 7674512144379207122956) (lf 1220629) (lf 1220629)) (lf 1663115) (lf 1144050111280365750) (lf 864786790262095888)) (node (node (lf 319523) (lf 1153022669743390742) (lf 319523) (lf 319523)) (lf 12617996333166656897046) (lf 3473693) (lf 98966650126366)) (node (node (lf 3154485265) (lf 8560226106682844512324) (lf 3154485265) (lf 3154485265)) (lf 17114603743) (lf 3342697) (lf 123156980039726))) (node (node (node (lf 1122313) (lf 6789077433839769534472) (lf 1122313) (lf 1122313)) (lf 565315) (lf 128108541313192) (lf 963875879145463872)) (node (node (lf 118208171532435) (lf 1153035863212032012) (lf 118208171532435) (lf 118208171532435)) (lf 8707854109071898132620) (lf 1024123) (lf 918844280247222288)) (node (node (lf 8486322021408760414342) (lf 1153012775078117412) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9076798002144061571222) (lf 3260711) (lf 7379472340983537303592)) (node (node (lf 1499191) (lf 1153040265822011472) (lf 1499191) (lf 1499191)) (lf 15101305049) (lf 3375485) (lf 138550545711156))) (node (node (node (lf 24740957921293) (lf 8707610875103090622472) (lf 24740957921293) (lf 24740957921293)) (lf 1646665) (lf 1648386740300070958) (lf 1144026463994478659)) (node (node (lf 5972860937) (lf 8560226076996030562318) (lf 5972860937) (lf 5972860937)) (lf 44535388905489) (lf 140754603065566) (lf 6641602571436743295004)) (node (node (lf 7046766601) (lf 1153052357497307172) (lf 7046766601) (lf 7046766601)) (lf 778333) (lf 3547567) (lf 9297942734051098345516)) (node (node (lf 135252212498582) (lf 1153056760509939822) (lf 135252212498582) (lf 135252212498582)) (lf 1876131) (lf 100060054863888) (lf 9371864829330008408128))))))
set_option maxRecDepth 524288 in
private def p16808 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2322116c5ef0ae208b201fc3a705c5006e4b6801b00ae23b4028886d00b624dc02e895b007e2a9c152813f088205b405781a91546149c2d08561153e054c21d81df12ea130e1a784c307fa116254fc13f02da2a7a2acc3bd07d512f624784bc803725b400d855910d92aae555806c950f2abc49b4565805e01b22acc44105521564540856512c206345438ab3153b01bc01783348acb1104154827d0ab20d744ba8a81099e25aa2acc2a90ab224dc4b0856506562a72557c06f155700bc079891a953b24dc4b0897501e6132c48d8339865225ca19ac335070e0ce22b2c0fb12d5110e07a84428ab306340384443923600bc035441b805a01aa16cc5650ab10a76016806c803b110c0c482ad1561006e4b6801b053a01844b0801d155624dc540896b01fe246c01a82d9153a25ca16cc415083625bc16c8966955702bc55588ec86b70c9c194835b12cd29860f982228a4b0adc17c406181ee040c49b8a8112d500760318061003a0a7605988c8803b2abc292897514c2256c21d813f155624dc09384c1034e0bbc17a81570ab617742c08a8112d6007407f89671236109401c829d04ee0b5c18f4a8188822a02555c44101f203c44b5891b054a0fc413e82b705ea0d1c191838e94c311045558a6112c2040c4b58a81854a2a02557c0af11d92aae49b80f901ee25ac4b082a515490b662108039053a0b6413b4a9385ae0b4c1c74a8d86aa0e3a292c0af11da0cac4b58a9b01f224dc1ae81f3024e03aa21fc3c3071d105e1ed837c84d7097c135432b887e0a9419543f1806a02bc54688ec81df046401a8090803725b4077801b1556006c0b1840d07db110c22d435b883625ca00dc40d07e20fb420b896b0a4a103400d841712d611041ad8a9a8a4b256c0228a92882f1104152845880370fc41f6896f082a105c4b9896715660c944b5801b008a2abc4ad401b8036149c2d08561155e14944ad4aaf830e2a6a54ec11903b611da077c96d153a03ba0afc14302bd2a765558aaf12d611040818a9c9567110414e8ab1884a1172557c163155b0a9422f4aab82da256a553c0f912d52a4e00d85270b421584292c157035606a44b882f711d90d6e210818708b503be4b68aa712d62a4c4ad8045003614942ee858101de0a7400e896681df110400e80ef12cd007612f8aaa8037110403480f901fe006c011801d126e246c4b3829d084a09dc13e8311065a0b4c1ad838e9557008c1354aa984f212f2549caa712d611045498a9d953a2582549ca93154f1104152827d06a20d3c49b897500862a8c29385a10ac22a9c4ad813f087607940ac4aa788820a9413e8351126e03dc4b08aa5830e117a551c06901e2008c48d8aa1864e259a54fc1a902ad2a7653080f9126d2a6e0818960953325dc1a783e706f91016202837c952f03fc48d448b80b603dc49b4445889a130c2228a6a880b0f9c4bb434d880a122a1a4c34d06920e3a54ac1ab02ad2a4e081896a95230c441af4a8f85ee25c2546c1190ba90076010801d11912a2e2258a8980a209f2543c42308b92a160288447069609f251bc13f146d2a0e2ae85cd0a592a061a8827c94ff002400280e694fb00140744a37886a01240ac42b3831a0acc038447980ba28da077c42508b103ae077800f01d511de05d80cc87f711e41fd847694f70c2c1d082e2863f0c7c1c74a7980ee023a53bc48f085a1292515c0bb01d117861fc83fb091513162148a2a898301dc054444d8982100c2624161889a05822b7c5d70add176e22284f9097d175603b80908b6f11540ab857d0b6d15962ed85648a47176c29142ab8556116228cc5e10a3216941e9451b8bca1364272c51b0ba9051609e81448133137c2724095879613fa003c095000e026253ac3a704de0b72539c3c5097213f2538c10f04960354091449f893e127420544f389c212ac2794a6f88d613a2536c5ab0b5a15ea535c3bf0a0e13fa534c34100e728c42a4407180e600140384a6787aa13dc532c5ed0b45298e2d385358bae14d2530c14303de061c0af432b869e09f218ec31d06560e3a52fc44104f9297609380a9002603a252dc3e70271296605d80ec94af0c441c74a55874e0e3a2e0c5db0b81294e1ab838e94a310bc01e82768b0716842c145518bba15422abc48f0985145e28b8556945b28b41354a4f8102020c3834a4d888e113c0db4a4987420adc18382dc8a8b29242a24a4b88f606e2290c5450a42168c1ea4a498bde168a523c0c7018a0062522c0a70371290e1d3833094830f1c24484fe947f050c2278160947b0e8418582dc947704b43a7452f8b8e14ba51cc3a105b928de227815e8b1f17bc2c74a358a761692519ca090b4916562d685949463146c2c94a2f8b0616842aa4a2d8b0217742dc4a2b88ca11ca514c56b0bae1792230c43f08b1117e22f83f908c1289e28e85e8944b17b42ef4a2385760e3a507c4df141d288626f839d143f12642734a118486284250eca1504ad286e2bb853b8bc614ea2b4c5e30ad1286605f84930665285e086839d022928565048576942714842c78340942307340f44a0f873a139a506c54f0afb176c2ac451f8a3e15f2505c311066528262f185e0940f15d4502c5ef0a89280e2fa854b8b5a152a2f6c5ef0bd915062f685ef0ae9147628e8540940304341cb811487b3043c1d9824702450f5e1ec837f07ad) (ReplayFast.packedGroup 6 0x52609e8148828f04f40a34117821a045a089c10d022509b612f826c82a7080c5084123821e048a090c10f024104fe09f815282af04fc0ab4155827e0552221c4e109e910ce26f8a1e8823137c273440f89be13a2202c4e109ed0fde2bf854c87e315fc2a143858afe14da1adc5ad0b550cee2d6858880071684001432d8b961632171c5cb0b0d0a9e2eb856a81bb178c06e414d8bde0532134c5ef0ad907ce2e385ce83e316d41fb415d8b660fda0a7c59f070905362cc838481bb166c1c240038a2a000a027c14302b9010e0a0814e808305040a6401d878e007200fc44b0b85006e00f8041003625ac15381f08037010400d84d7099a13444b0897512e60d7422581f30aad010600f89370082013c021896101e6246c2b2804312c224dc07d896b054e007a021c01f008625ac0208185054e01c2021c01f008206140278443126d010649b895b0092010406e896b01ea246c19688ed05c6006c21a801f04fe0a7c4b3841104d21334268897112ea25cc4bb804306750cb6024801f005e014400d843500da09fc14f896708220cb219dc48f09f22aa2196c269151d0b8e00d816f003e01240288435027e0b8a021c01b0896010a06ec01f0092014400d82a7065225d40f2816f146e158c2af85730b8e1724298832d12ee2a8c05c80dd023a097452d432d8036007c1948975054e014421a833b04fa111c4b881ab095611fa020c93712b60124020827f12c20cb400f4041808225ac49b80fb12c101be019829f00dd0ce6009808e8083007c00d8041065225d42198339098e25dc4b983f112e20d6c4ad826982de09a21f8c2a700a2111c542827d068e0bb4190838e86b70ca4153805102860614227827d02ba0d2c00e83e704ba0894250850e867324dc4b0801f054e0cb60288aaa86530a9c1a78a8a8083010400d431f8ae6158a179c2b705bd012e025806c84d304fc0d585b683e30d4420241db865a0c7a0b0c13f0362055a0acc13f02b10106207897308220c944b3401f90da007c020801b01f224dc1ae804280d304640664041803621b400f804101f224dc02d80ff123629640f98043899a25d2020c86d1536007a011c13f1529007e4b5886d0036007c145896700460d4455a402392d6007c13f8404803f25ac43680411236007c1a88ab0803f21b44b580230082246c07e896103e2007c00d817f01e224dc202816103b625d4021806883e301141ad814312b5076e02d80af11da049c52e80eb03de0bdc0db4043808614a20b0c25914c1010e2b985bf0085028619e83850b26175c2ce404192d6008c19c896100820d3c4ba801b098e25cc4bb81db04ba0892020c96b06722584436801b008224dc02d80bb01da07cc0504043803605fc17940418036010c0b0895b0082112c050c32903e225d2020c01b02fe11740208069015e23b402b80a1091609a414d89668083006c21a817f0a52149c2b985a10b7e1584050804086b70114021895b126e07bc23c433992d6006c26983388143015c00d827d05360bdc4b38971082210c422a4041953e23b2011c01b08a2065c0c9886d02fe0d6c49b805903de113c1a88a3f04fa03ac0d380a704fe0a6c08e88ed12ce01040578023014201a4291852a86b7006c2288197032621b40bf804301e2246c02e844f091609fc14d8967082205841a7897508661154134c0230036104412f817f0b7216f42ee85a10b02149c1348069058202cc1f888c882c30174227848b04fe05844ba801b065207c6263897282c3050c00d817f03e211340b0848912e210c41ad448b803605fc13e834f12ea10cc193835b0516259a1adc01b064e0d6c4b3845504be008c516445d80462a82179c01b0536259c208827f0866115200ec4890a01006e00e801b10da25b40c68ab68037122c0b6896d0882006c13f82f3126e016c13e8a8107860d5c4b5828912ce109422e42f385e6122c0f2897509862a9a1acc3591519130e17981df12da110400d827f09850bce00d896d14ce10944b3828912d60bcc49b832b80b62a02179c01b12da299c2128967051225ac12f842112de108c4b9840d0916011409f832b00ae23b40d481530ab617742d880f112360c8c54b8975087612341fb846312e20bcc176831b86360e3a54bc96d14ce10944b3801b051225ac13f8a988657006c4b68a67084a259c144896b04be10844b7842312e610342458045027e110413f827d06560f0c1a38975087612340ac855b0bba03c42d8891b07ee0c8c231838f05da25c222ec45d152d2a1e17a838e94cf006c13f896d088211622e1c05b06ba09f2245c48b12b515c623e83f70b8617742d8448b92da007400d827f154900764b0801d00a2122c4b581010ae200bc48d448b92da00740288a81155d117601d8277065a173200ec96110da122c00e896110da25b400d845d12e6132c4ba832b12d60a244b3818f1565117600d827f12da110400e8423031e1172030c3b114cd007600d827f12da110402e8061003a062422e8423153a25b400d827f12c22a04543406190da25b402e806112c12ae608e811104aa04ca2e6c2b7071d17162e685c4956f006c13f845f12d90b6616c81ca956b0c9c48d8ab181e224da2b8c01b04fe01b2296c5630ae61722171c1a902ae15742e6852d0ae2027c03a82e2955f258400d827f155624da551c565123515c605582e3853a)) (q (ReplayFast.packedGroup 6 0x14f220ec8270e521c1420e83f10bd6288455e47058e0a11245648782959b0fc42f584329597109c0d24ac9873a14745104ac7873a1602561c31115852b1612182569587129c1af40db8496036a560c3f909492afe29d8114957b11243ee4abb80fa00fa28ec5e90a3a16022bfc39d0afd2ade0bb817511112a6654c8574956b09e41864093801a00140494ab18772094c09146a784a61a9a065c2750196290a557c257140e29ba555c38106812aa61e580a712b60adc244801d154f0be4182801e954b11ec04d81ba86ef0ddc1888aa384de290a224c2390891120e241848708151de61888377074e09bc197415f880211ca02cc0a712b6057c02c81b4889308bc09d41b98ef207143cf415f837206d4224815e94af0e9c52b4aa1879614041ae82ba953f155c19e4a9d8a6a041a076c05b01d92a6e2c685f50a961e5254cc5ed0961014e02980e694f300e453c4a97942a283a54ac21702112a3e50d825690db0edc4364a25944a200a546c0cf12b5280e25380cf1405260e0bd817f02da260a516ca2d0a912a1e032837302112a0e03e8a8285ab0e7416a4a8581ea217227cc0a309f129a6534888084a309442c64a838a3a13d2540c0e503f507a606a81e894df0ee45384a6990ea05a4457420b8486082a522c4b90a01055e0248156940712c4501812285c30e1c1c682e0814b122452240a3814a028a533c46701312976127812494b70e7408a8a27141d172613785c894570e9c5154a59848e085434b87948147028c00c4a3f83861efa51bc0d9020d28be1d3826f12ce0cba516c53502110b6e1d382da89f70f1c27d4a2b84de0b6a514c3cb0a0128960e48778943f0c4c1974a11848628724bbc247024925d61828a748417082c12b4973842a095a06dc0db076e048a4b3c38d05b510761ce85b887870f0c17c406189c201820a3c41d028d179e0e185e682430edc09041b1808a06c22b1c02b0ac513de02384f689630ee44b3424d849a12c24aec3bd12b921ce1de887285bf0e8416f4971809a28aa4adc3c912b5157e01e855e89170174245496f84a628142f683b912ce048c25380cf06bd172e1cd85ca92db0e5c1b8896b87a628d4071496784a6110a4b0c15b03ed12c61da84b092bb0adc18382f8844f0e6c113495b814e04a249bc3b107a5246e2898a4091db0ebc1cb83d29193039427c487387420c1c1f5486d94d2048a3cac3b701ae048a3b0c3d314ca110a381c3cb09f913d61ce811685bf0adc18382de85ab045c1f885eb081d0b461ba83ea832f065c17c42278102045a0cbc0570981052e0a5819683db0b4416a838e83d707b411381ea855306cc1e182a909ea0e9c18885cc8df70e9c15b843e828f075c0a3442b84de0ad20d1c02b083e051204bc199012d010601b842b0346010236fca0d02891a4e349876100fe1bea353c3b902491a961ce840e8d2f281c12b404f80ba013a2b3c3b90a7e280c53841cb8ace072a16cc1ab05b2008a042c6df0d2e021435846938d261a9c04286a487db10841f64585877216122f7c6c30db2179e0de86b482af28340ab402782ee009a2f1c03b08ed175e276832e829305242eb85548bbb1ac438180810f291766019802f0661159e2a885668b7b0ecc2de45d78b0609b22e7c24704ad048606b81208b97021408b456f8ade15e2071c3970b01037e06f80e30031172618883770661171e1d8832d14ca0f4a196c24d0659170e1cb85b9146a0f4a2dfc3970b7228d41ea45bd824a15162a283d28b7301fc08b45b782b606ea2dac87312f605c44ae4589891206ea23fc3930b1211fa2d9c15b036d16c628f814e8b5b0e5421945ab870e0d7a2d0c01f091607e22ccc25307721012103c2070b310d36201834c8b3f0f1c27f432d87620cb22cec39908fd16361da858c8b370924221453f877214fa2ccc1cd0aff15fc20845958a3e17622c9ca090821163625584428b1317a41ad83ce8b0f0d941eb458584a6110c50181248b03030408a457f945207622b0ca2508210c6618c838e896312c4221453f849a0cb6256844285970b2c196853e8aaf16542fa44d38bca139426e42cd8bce0cb4166441382b606d20d9c2a909a5015602a81b2808710bc01e804283df01640f7815e804f104c013434786960d1c1c7443584f2155a0d8c1b108690bd617782f503b5060e0c185608ae70bbc54340238872008a2b6c11914f1013e227804e813f011c04f4027804e066c0a24517809207840ac409f80ea02ac04f443f862210fa135c02b083e09ac0e885850a2e051a21ec43d08b115ae018806c8ac7107c0a28a2f04d515862138043808608dc02042af855e01c22afc42f0081130e2a88146886b10d40b88156836706cc261455782b6029c075431b86460c6a2a6c3d301ba16922a1c11903b914de1c5838d05f111c620084708a630f3409c445b8842116a295c3a70a530adc16d4527879a04d2278c3a309e1148e29d8a008a2b0e7c198450f87420b6a27cc3c9025113de0d4815689eb00cc279c42504ed027e0d4809e89d700cc274c05100d901e603c809089cf0cc41c682dc89af0adc16e44d380a2297a15dc3cb025101ee15d807a899b15d412b44c7888e09f204fc09f1506055a261c449009d122e227827c88ff137c5374479876a13ca155c425055504560868114823f043c08f4125821e049222ec4df09d5) (ReplayFast.packedGroup 6 0x8cc117814104d602d400d819b07fe002c00b8409019a211c252886b125509ae0c6816300160054047840707fe004400b814100da033413f82ad08e6235c46588d304d6230257fc00b0022096456782b100d918ee0e3863a956f04440994ab5823a04ca4b1c30b07d522de0328ab490d718e424c863c908f18e40608614905b12e400e417d8c6601fc309417b95fe20b442380b3116d05ce58486b4812302440b9817d02f621c20b9c09112c605fc435409182e62ada006c00d000a024234bc697024528f61cf826f147a0dec1c6833096870e6c0408b0296830c0c1eb44b7957a25bc2ba44b58da608cc3f2823d038e1e2a205c4b7096a102a476c36711d9150612482150b1a150458b4b3f87662972553c2b7154d286e1df850709f9178e50d8b16865f0ccc2f1832e943328141ec46df849215ba2acc3090ab1146e29d8a09142e2864208448586121062240c4990422146a0acc4850902102a010c02102ce011436f8158967b05b4011446588ca111c2054b1387721012557c5390bbe2c4a50ec39d16062abc50e4b1389ea1a94557c07d08ce0b7a202c253140a17b43538405013611ec4ae456d8066014414f827d0df609da05dc0350ad901a605d806894fb1f7c3c2846b0fad29b61048aae926f0a4458948e180a20a7246ac20f140d1d9e1888375065d0b1e10982150ecd00260048a7c8587238416388db05862352163c2c7059226f2470c9d911c20b144e54523842a0e5c49b8a6d162d086629185a483f308640fc4b2186e22c82532c3b114c90f3e1e7832c961b2c342f44b3b843207ea59cc2530f292cde534816702f2267243ec17502ca05dc43e4b3581022cce1248b31842a2c0a586c35b161923360ce88cc965f25f40b7895e96432c84071491781fa245a503cb01140e173a596c36701ae1512595ca6d04ad2ca612a8aea917b030408348bb821614d42bc825688bb22f445d81d3033a117250aca150b9d125e124849715792c9e28880a89437286c08a4b25843207da591c5cb164328d41eb46f984921be2532c30107a90f3e53283ce88330e8c1df850307d5051620c8144963f06740d14b1d878a0e3a0a4c02b0291289e51385ca9637089c165c08105952c6629d85a516192c5e1248256962b0dc41e9447580fa0b52200c3f9080211d250eca1d0d490b66022816d05b1062e0c58070828b06740a243dd87ba0d1a216c42d14152c26377846b0dcd295612483951611107e15b8a548293107c0a44935926a22ac080885c926b040c07e892e83a307440e98934962702dc3714b1181fe247a572c3b115ca166a1c4c38d07120cba1c5c38b07d50bf658886e305fa1b9a588c3030602202a587c3a7065d27b600d89ed03a626c2586c37107ad2c2e06a824b0a89282e1cf837514152c2649b86f90b4a16bc504851f0822132c12b451b8a361042555c257155615ea583c3970d312c16129858c86cb14145394147875e0d941e940298052051a4cbc0210035168602d85a086a30d4457e4907911e0a0c45148f3932e23cc0d5890696072a3c08b4adf813a2b7a513ca270b392c06123879494bb027452e4709844e1c2257fc0af015602c4419482d816e02d44164afd80b609f257dc00d000a023a570cae115f602dc4244afb95c223f243bc877114605bc43d41dd83ba0cda572cae50be92be61d8859a8f03071c3c04af78492018257ac06502112bce14589bc928f225c4a380f1124d2bc60ce819b11b92bbe44b80b311b5265607b8946930702d441a46b38d661b5a43bc16d02fe26523b0c831016a2212391c83311360b2444646f987621d820b5c98302d605bc0be887682d7260c43e816b1111077652881dc86430e541cb83930e450c6619083188d271a4c04080830df12bb62c985768a8b0ecc2a2812286ab0d542b94aeb879a04ea359c6c1037a1aca3a8c39507261d42574c39508212b9e1ca83930ff92b961ad83d495c302bc0588896932f06b40d4899695bf093c2de4aab86b60f5a45fc36f00ca0c0c14a411f849e043c08f457f849e1e52116caab0865079e24c857e835f0e6c2c0411f940a09a4116811f035e079a3c1c31112dd054e37680a982a61e0c11980a880a70834084400f801e014a054ca4115c1004e41988db01fe22fa007c013001e02a2512c3c705d213fa3c1c13b046a2b7a0dcc0d50f05054e0a98a250462054c0dc441d940a1e520a9c829083a11245728ae70fba1fbc55e84ad0aea17b413484b102a62a343ab4ae784aa104c053813895cb28fc20e4ae381ca256a569c3ab087d2ad61b9810a83d3073410281e89537094c54d43c3956a0f0a0ecc20503b1107620e8ad315c604e2501c15b04a60ee44b08a0303f12b8e119841c95a704ac401456f84222b4a0f5cac50ade07aa570ca3f10052b7e56f872885a70e9c1c782d3066d2b7e413844915921f7251bc36d146d080e1018ac4955f094c55742a3854601b256dcadb016a02dc41d4add920a02bc4504adb91be02cc4504ad9802600240484ad78026024256ac0a708252b4e50e8a2095a3083c5478580959f05040a18190883b107409d42f185e210fa20ec23108392af6124849b8422095a24bc5750bda163220ec13b046a10720f8c497093607c254ec15b153a152c2fa859908f606da54ec6a70136104a3c1c24b04d228140f3811f02a2026c0da4705953a))) (q (q (ReplayFast.packedGroup 6 0x155a1dfc3c106f60efc24283a308320fac27786910cf6092410a8b42822709bc2e48779017e13b455d8112890b1214347459b8492133204cc37b090a0efc04c860f0832184412484cd0aaf09e4303409986f6121404c868f08321a42277c26f09cd02661df8249090a0dec1cf8099042a13345a182790d0a18ac33a83c104de0fac273c4ef0a51133613183b509562a7c2c6448586f60e441df860b07820e7c1f584e304aa070c2868475814a191220ec26f09ce124c517838908ce11d453a427f8492178c066827e880b18242c8833e877f19940978391813218b2050c50d0021026604c837b090a0282165c25f04c2089c1cd82ca814302843484125842a2c5a050c4e104f20494341409980221a3c050809907721a420a0c0c91415026605083bf013104961b68557024902660508391156a026412385b502320fa408784df080a18241cc80cf01ae08542e785750bda0dec1d281410b3510162bb85fe8133133430d866b09be043c2028a090c120e6432e80991536197a04cc26f0496124c08c809908ce29ea202c25308390e4605084cd09be043c1318261072219ac129840501ba10762a3879504f2197a202c61b074a0dec1cc865d0b5617242ef841d0cbd0e46050839106f6047430a84050265185612384df021e098c130814d01ba15d42a385cf0c2e048a202c399074a091c050839106f618542a581230f2a033c30b85cf0aea17b42cd85c9080a1a1a30bc25f01f603dc491829f10b518562bd85ff842a173a1c8c4df06f6043c05f8391077e17fc2a38a090c120e642d582470b6b085434b45ab8cba0c2c1378aa3066a0e342498a6714550efe2668255026216d454d8614872313341bd80f501e203cc1df825d06f603d407880f301ae033c05f85ab072219ac32f83bb14160c44548849312de129c2e884d88723137c1bd810f04c609842e785750bda05341c883990b36097c2e4826f1546187c4478315010e022c02880188b5703cc06b80cf017e137c1bd810f0c2e18241cc86190b9e15d41bd85ed147a166e33f86750b56166a30cca3d0cb9185e07980d7019e17c42bb85cf0cd6197c2d584b0899b137c1bd810f04c609841ce814d01ba14e42ba85df0a8e285c2c08411017e124c26685ff01ae03cc2e78a0b0cbd17fe5588123048e19aa266c4cd156208bc32b44cd81ea03c4079825d077f097c4d3829f110d0496087826304c20edc1b680dd0b220792050c0a1076e09e434140a18a0e028430083bf06f6091c10a8a590d2e181c06780d5152212e42ff40a18a0e049405084cd14ba0484538863f0cbe20b432c44cd89be043c2a385490c1228c41cc865d0df6197c1b681e48143137c087826304c2026c04e863f003a1224253895d04f2197432f839906da0282092c4df021e098c13082470386049404d821514b2095c2ba814d0732185a092c247024a281410a84cc8c2f185c24482790c81185e4ae82790ce911ce2fc8a5d0c2e1224239414f8742258a08bc10f04c609840a783f707e2049405681168c2b09e430f45b58c36141c31345578b6a155c58241e584c6035c19f402183ca0082163c217058d184e51a82268c1b0e64532460984c2098c06e45b587020dfc255833c8ac30304547811289cf0e9c52d8a0f017e17a454184e689f3015c52f44cf849229541ca8257099e13542b08af888cb0e4c532413f8352011c09f400b801611920acc00b02b1102e005840a8907002c241449f801613e2051c00b0145037e00580de82f3002c52341698016127a00cc00b0031059e2da81691336059c456416982f205a443f45fd966e29a44af817112f917de1ba887286bf0c441ba835e8b570eec561459587f209da0e5c145033a072a28ec6fb09151176189841e87b3117407141158aea15dc502853b07b203d408a44ff923a03c4443419f873e067a008c39f002101160228b3c84970e7c3b34069806a01a20f4c4b50e2506961068a368287092c0f4414184de135a047cb2b07a5005e24c89e68017002c118801680d701ac48781a91341005e0a1800b0282005c0d28237047e08f403e808f0a3a199c27f86188a3b023c03e851d03860914310860d073a0844581451d8c42191c27fc39d159a13d200bc143002e190c0e1860889b7020416a401788ce002c11f823d046e199c30c80170c95050e0a181b705ee06d2252c399081d05de1cd8b0282cb05940bb899c88e70efc27f408f811e192a22ec53b0b4a23b2204c2f71451033624980cc880f16ac1f5408f8c421a34564808f046e194a1ffca1108210b461088a1508650ab6519814684ff2a5c12b426b86da12bc26c42598d4e2a942cc41d19156254c078892e833f0eec168419b872a0f4a066c0bf1415002e00580cc831f095c2ca84da82fb2a6458b40cd8cc6023e31d860880d706b40d588f4802b0c5c549401186f61562005c23504b2002c117863d07fe1024252886b045e18e411986150282096c52d89bb130202fc0e8400b84b608cc008800b0282067c466400b801600540474011802208cc11785f70c1a17f400bc39d0a3a1a92008c233045e002c00b8141002a023c00880cd00d6063c0be86130c6a18dc31984f5073a03041f885eb04b211720c7c0110286050412c818e80d7005c00580cd028605040e2884700c6214c0b288548023002c008806b03360964567419b95fe) (ReplayFast.packedGroup 6 0x29c20981c90eed03b6178823d04aa04cc130835d036a0f041d082b712b603b405e838e83e309c429441b585e206d4375823d10321c943a983990102091c59841b584c20d7417886eb025a029405381c9036a206441287250eee056c04082490fda08240bb407380e607c20aec07302b9000e039800286bb0dac178c35d05e2200219cc33901d10e4618b841e870b03d44f8435d84c204c4400433d816a22e2182c3e511550986410835d0dd60cf4130830106062064407808d05bb071c3ce426186ba208c18282dd06d6029c1ca891b04c220921b5c6eb03861ef21aec3051001023604681e4867b0c1409d433b848a2b42182c82305ba04ac178c22f0e4a2b243ed42e386e2170a16ec2dd027101860398253072a0f5403085a30b4a17b450484b10822103c2468437082a11a42b842dd846604d2157c9b311160abc4d842cb813a093c1b885bc852b12b43a0410d86e20432131c519086509865258af6833715d42d185df04ae066c26a8ae884bf141c520422b8436280a114c5470be212c455884a7019e2cea0f9c2ed087d043610a808e81bf102c06f407380e60434088835c821b07cc0864211860a1072086c2350d1e0cf4039839704c6098426f810d0a9a0ebc34182110df619ea108c60b00e60cf41cb8301067507ce1b8833c83cb0adc4ba415984e609d40ac8345093e2a9c514414d89921042087c513015102661e3821080e70264039868881bb0c1451540c788120aea043c0870116006204ac38905b901ce1b880730c46025406380dd021e0e541d884e107ee05341ca83d30b520b8c12f82cb025622fc13c8628829b043c1d88a55072a18041e985a905c6097c45f82790cb5043e1ca83b109c208e4327810f0c5604ac1c8865e821f0e541fb40dd80e61a0c31182410c460374095862f03e6025408780c7076213841318261072605342d183d10602183a06ec095018e0ec406e86690df619f41c9822881bb090431140c7812a188c03980990d02031c10981e4818f08cc1c28099052a092404c82410d16095c2bb8a090132112432880dd0865025604c8689012a0e4c33d86fb018d037e1e280df14520bdc09441f38df619f204ac0730c46025434782350cca1a4410a836b0766182c31681c308e9031e0398682812b1a0c19e8095018e18c409586110cd607cc11c8656812b0cf4063862d0256025427180990a25025604a822b05760eac17843ef89722a02108c51309f907ce1ca83f507e60fbc24c8481042210cc1ff84b30bca17a40f984e506b616ec26e83d703920c0c22a40dd8df603721fbc26304c2043c1d9854c818f0ecc063435d813204ea115c35d0e05037604c8395073219da063c10f04c2098c26f839501ba16940cd40738c460cf403980c7045608e432682410cd20ab61ca82ad086508ae115839504821a3a1a2c345083d08ae1d7822987a616bc28f826304c208ac2a6822912e508ae11589728723083c1b54385813204e21b5c26304c2023c114822b0a99031e06b812b0c5901ce19e862300e6031c316812b0cc9031e19e8263075e0cfc51885a707ae165c1c280c6868b0c5405140c7842a042405b860a80e7098c1d7833f0b2e0fdc0878073024608ac2028395018e186c11a8624818f08cc1208668818b02fc06380c5020e033c24f433d81321a22165c12b0bf50a56095866083cb1944224809983ca026433241178a06290204cc29502621a44097862d1436129c2838235022e026413182cb0d0a0dac06b886d049e290432442cb822e1a0c50d84a70a0e0edc26f810f04c6098406b83450b22165c06e83f7073a11ca14ac1e50cca0a54097836d09560ed4131833d0b2e0fdc59c862c852b1a0c08bc375022e079437d865d052a079404c83730cb50a560f280990cb60a5417f8600852b079430081e50132196c0328294822f04c408b83910c460b2c3054391822e026430582ff0cdd0cee12f82611635045e04c811710e619b419d8604822f133427085090d1e0264337812f02620fa4316860b0c460dcc1dc825300ca0e7408b8390899b141c348440584c61012066ca090a76285c0668a0e83cb026433784ef03ca026424384cd0c1507960f2867a89df13bc316435f87760d7a277c1e50cf60adc1d083bd06e601cc1c783110d0512de5898aae86d71a141b58670852b0e441f4825f05290e4612f8390890f0adc1d083bd12b6029c4ae848714a62bf21dfc3850b1507961df81e5096e182c1f48a41099b070c32244b7813219bc12f860b00ca0dcc17f8391912e13ac4de427f84ee092a0f2c69103ca0efc04c8249072219bc316827f0d060c4411d8655077612da242c39b15a10cee12f806506e60a5645584eb139909fe1b484cc83cb09fc348862d0d1e13841dc821503c909fe04c8295025a0cec04c83730ce609fc30e4391813219bc09684ee852b0264096839106760a5424286728677155c3384295849202641cc8b350c3a085417f82950676095a1c8c6110c1e17e413fc399042a09fc1c84485890a189a2abc60f090a18921dfc0990cde0efc277c6230c16121617f82ca852b097c0328294877f0dd41b0868300e60efa1c8c2490722085430f8b430c0d0efe096862c83cb043c1318261073216c42e74073876e07940398b0086770cec2bd439186da166a04cc30907220264096862281330e4404c83bf06da)) (q (ReplayFast.packedGroup 6 0xf4c2d185ed049a08c4166821903d20b341c983b106ce0f4c1e68707038a168c2f6847904a211ec37e82e10e190b361c983b106ce0b341e942fd852a1c1a170c5f909ba16da10cc39307620d9c30983d283370ec403086eb0602146439285bf0f3905362578744822b094c5964089849e2cb2041c24907622954267819b0aee17b4504814d15f1018608a82410432022417080830a32018417e837114aa207217ec6e9038e1e6a030c06101060dc404486d708e60f5c2d185ed04320bf43f1832d05c21ffa17ec60504330f340308138822b0184575408f872e0ecc123811507a6023c10c8544834f16043e440618112020c03081a705c2207a0d3c06101060ec428c812b034d0b8e37385b90f310186041874f00c2020c044881f0bf60dc41ca8b0b105a1faa0d3c7210dce0b8c3cc406181061d3c29382fd0a32020c3cc8679076202240d38061048220721b2c6f50b021cf2041c3650112020c170c489014e2a820f5c20903d5020e17e808305c20f0c0e386f0878714643d142e181060e4c1d883d50b5e147c30382e1038e2c5c10486d285c3181c1c983b107aa169429d851905c2089c383859109690b8628c860a81070bf40418241079a0b841e1813b06ca022408e847f0b5617fa23fc393076216fc0e286fd0b2211fc0f443c3879a04ec28c83c288ff03942fc43c38e0e2c84117878485c314641c985bb07620f54166c5a50a7616f2041c36507260224170812b078611fc04182cd1012164457187e688ff1b741d884a2878714641c98ae307850b8628c836507260224170847f01060b3457187f10b2220aa23fc5bb07620dc423f42e18a320d940448ae316320b82307ca8d02110b8617087090b750b86307837105c1183e1c9860b8b221ab2303c3650c0b2b8c04445f9843a25822f0c3b1049204321e1c7930b221e221b2c3cd02720f0c1b2851906021cd404182cd046a1d621e1c6a306cb0d941e1851901120e4c1d9830107aa20b42f0436587860f3409c83b30a320e4c58a85a5141217841b285c687870f0c3038604878714642d283c30a4e282412085f88787182c29383c30766090418085190c1b1e8c14a882a878709041e683b30a32142c2f085a30bda166423d8a050d4e026c04483cd153a0f0c13c82e500e20cf2305c5270482169450485190b8d181630283b10eb5045630581150b9e14e407d8a188c17280408a81010b9d18262c085cb0f0d17862d185a5140a14ec53885e08c0f0ecc302c3931629081e24c820689a7134c219460188d620aa2ffc72d02561d6a044c0890f7202243738519037e1e622fdc23510390e0e3d385810e15022604482fd84f20bf2044c383011217ec2ff80830f820b361c982cc8bff17ec04483830bfe1b122fdc0890a321df2044c089070617ec0df85fb0a3218040958393036a1cd2300c37107ae169429d82270e0d17ee2fd86ef0bff2c342ce45fb8a321ad22e3c6ef0b3a1ad223fc3d70b4a14ec23f43cf941214ec11385ad0dfd0b861c983cf05c2171c3c643cf879e1c0223fc5cb08fe1a6a2fcc7590b3a1cd22bdc57b035a06ac47845e183d2172c3c545d9842622f22e4c1bf0e6916f634c85cb0d6916ee34e86b90b570dc4591458b837e1e8a2bdc9910352240a1c1c2350113162c04483830b55086607982188ac3083c2b04115872e04522b8c25d01210e0e16083828ad715ac2bd4563838615c21a6c34d0ac50bc627182f08b6b0a7c27545b1848e1a5a135c20d04d516ae2b586b28b53091412486c687070e0c18085190bdd166e1ca810c8b2f0e54047458b870611cc36c44a38a32165c36b43838a6216ac2da8519070616ec251858b0b621e022c5c6a90d8216a436344a3818e16d42c584a30b3516ee36281c70efd0e0e2da82450b350b3614a859d08d60e0c16645b58b161b622d8c2490b3516ae1208aea8b530ec414a459b86e2085455545978db60a54357459186e20f3e1d883ce8b1714642bd85190ad515ee3d68571837e1e422b5c5e7038e1df22b1c5e1001506460c8856b0329031e07284b9018d008621d80208863046c2b9415793d6253c46f89e31326006c01384310356055a2abc92d129e03c445044ef94c62bd219ecadd016e02c442740ab81560cf4277454d88422b2a1e2c3c51489148e47b80af1109148644c80af11fd1466118808889d30c442ec84e881cf29fc00680e689fb0a242b140e795ae039a277c0ab1209138649a888b162226ca1ffc3ff127d11c61fc847089bb049c09a44cd801a0a720b7c87902de22620ecc1cd01820762264c293050e2232259c38712cd128e12182450d7910262518408891b070c0e487648903070c38640a385da0d1a03dc0a300f5022611e8aea80f701ec044801888eb03cc4d9447386021fea234c20d0ed51156546810680f701ec00c40ab816202ac46f4437925a253c07989b0881703e44d6440984e62c3a151c0510545101639c85b30e610ffe078891e87ef0b741fac23501d90fce53c85288797090409943ab800e237a1b5c21b08990af615e816886bb0dc429142dd8dd60b7411f80ec85bb0b743ce42e1844e28d430642dd838e20020aec46705c105661e5841f062a11740ac40038006057214ac39507aa28cc2ce4271860616fa130c2950ea906d61d98521167d03b641186eb05e20b7437582f106ba08f412a80ed0266) (ReplayFast.packedGroup 6 0x31204cc0990256022204cc0e5049e2c1c04c424f80b60904379409980b61a7419d86dc811b0e541d882fc8113022404687370a321722046c6a30113022404c808d049e2a6c28c877d07661ef415b827909461ed4138870c849f02340dac05b0f8502360468089036a0e5c15b84a30df61c92046c099167e152c2fa808d049e16320dac2cb0131023604c8b3f140a168c044805b036a0e5c396836f102a02342c541b580b62b7c0da8303102a09e41b3882482cb016c393836f04f21c7204cc0890132031637d86ea81332a6c045c6f100b7016c28f84ef01c9021e05284890809016e23f83cd0276090402d839506e216b42f4835b07a6022423f839280b7022437d83410426146c23f83cd05ba02642538089075a0f1c187816502b203142c382fb09ae022c043805b093d0d0623f834105ba235426e434188fe2012062c3af06e202241e685a30b4e163c29a84e50682031426c80cf0926127c19a808b07e9147e23f85308a3711fc57544e787de1b3223fc4e708fe13be554808889cf08cc29344dd855a1d6223fc23508fd133e37d80ec88ff039428c847f09930224156840289472b4c1fb447f8f421f040df86ee87a32b2434c436386ce13bc1d7830306c60f42026c04d01d111563e5820b0f890d161e4834487070d841c14165874e11520abc16502ad044e1d4811287ab0ea4273415d85f60f542d2853b1412057428d447995e2006a1ffc3b307fe0f4a239c3ef0f0911961a685368713119c1e2403f94ea00fc2768388829b12ac0a64455862a0f1a201c6fb07ed05960b28b2e87ff2afc2d243c3838e1d8a07ec0fd07850fd60f2837c87df08e41178aea81970c4406543d7922e21921e3c3c70b99043603b801881cb03943d4822f01ca04343d6413982721f5a1e7c4031581039628c80e4878b0adc06e40e581ca1b3407281bf0f0903f61ff80fd01ee24621e1c869111603cc42e42b9846a1caa0aec4f50d4a01f40ae40e5845e08dc14a40df8572037a02ac8c9078a0fbc25c80e503fe086c02a410d821a1ea411b8255052904360868255047e0a52086c3c303861b3c122839504aa02240868393875e0e4a1e1c2370bcd018637d806087271bec16e436f86de2d02116c49909b217442e9858f141208b21c0c38107070e0c264832c87070a04146828f11210e06483889686cb00ec13b421980b603a2083c0f11251023e06081070432023c2994169857205a21aec4a10ef10d6627c82f886670e7c199434385ca0d6215ec2bd06390cb64df89d705122262190c2ed14a507ce0f983c4860312e41af42e389260502170c0cf06bd0abe1028219855e1602047c3811425022604482390112090404741a78f32071c373408f811e020c09c8061079a0b7417081a70b5e147c48d82e30fb208643dd42e3875e0ab42cd82450f4d0b863e482ad0ff9023e047812b0111023e0448239011d069e1a18146811f14c411a80890272018411980ed011e018409c808901da08cc0a385a3140a0c02047c3950ea22b9c46a87d881130b8411d82e1011204e403082350e420e5c04781470b4a14ec0d3408f872e1fe43ea821515a2038c0608371048a14f43db853508a90226170823b05c204e403080890e3e1bd438788d5046a1c52044c13900c20e5c044808f028e168c2d28a050a761604171408f8ff2023c3a64089872e0b84041813900c2141419081470b4a14ec1b2808914820e0a190c74d076625b43ea42e185c22baa180c74f16021fea171c7c916020d92170c3210725069e2c087d6810704e440f808304820c041718083027208ec0d3839705c21c520d3c1470bc228d40d3430185c604e403087f906ba1c7a171c301065a04ac09c8721072e23b42d2853b05c50cb6180813915361d3a041c13906860cb409c87fb01062072196c3c302560cb21e1c13907261fec1ae8720872701840768139028e169429d872105c708c4171432d82720cb41a1c39510390cb609c8301022a1d3a180c06107ed0bf61b8826285c3125c38741a7834e1c52157c0c10e09093624981d88337070c3774139849a090409c825503360f34157851314820a52157c23d04990a562b585ee849b2ca409c4219848a126a09cc19b027208641808061049a0b741b883af07ae168c2c7829512b6007406784a706850a5610c85190ad6093609c812b046a0e4c10c8519055e0d9c18083af07a216941178a090a760c041c9824d0e560a541e742af80c20fd209cc219079a04e411a806101da08c41c9836706020ebc1e885a50a76089c119830105fa1caa031c0631529086610c86d900c21bac11a8393075e0d9c1e985a51412171a126c6090b0229f43524219846e08f41c980610dd60ebc1b383d30b4a14ec10c86950b021b2210cc23507260ebc1b383d30b4a14ec36680e3055a1a6a0cdc19b049a0abc10c82cd838e1e8a10cc23d04310abe378824d833609541c98061049a0c0416e84ab15c909360cd839300c21bac1b384ab0df1066e0cd8807043208e410c824100c2066c16e82cd08ca168c2f6824d05c211e423d87e503360f34288830100c20b741b382af0b661db2170c2510f4a094415687ae855f058c10b8063044a0aba166c19b0db10866575819b8336018410c83f70de20b3412083af06021832166c23d04331bc428c872d060216ac3d1419b8466066c1c983b106ce)))) (q (q (q (ReplayFast.packedGroup 6 0x24ca0b8c93b081622120a1c21508d105060a087fb045e05043fd85fb02821fec156815102622b243904141855a04e439081411032296451d414182721c841568141103e04b43a781a70f72090410a881d0b9e15d4134882d003a1fac25380d5028605c41718150834f070c02a414182721c841568a3b00aa070c2b387b90fd6072454e87748273069c11f881d019b2b24180405585fa0504351812f0db2085406686f10492095c2ba85ed0b1a1bac37d86e7019a1bc417e81410d460154377812f0db2092411d812d02a2121434c40cd85fa01543778235047e045c14a405586621b640a086a305fa04b434c813906761b4c12286eb00aa033437885770249091617e81410d4604b434c83310db215043788139046e1ad451386e706621b6417e81410d46085409686991552287412286c286770bf40a086a306621b640968699042a04e4121833b143a1b9a19dca27046e1ad2198c141067e1a8a0a0c14106761bac19888d50db10cee19d86d90663050419886ef05fa04c41e843418a0e29ca19dc2fd07760cc43778141048e083c1a086d3093615d4188837512de1bc425c835f019e0cea1a0c14106621bbc10780d5067712640b84331846a04741e5414182a205041984301846e05420a0c2fd02821bc454d86eb077608542e7857506220dd44b741418282124c0a882fd06761a6409886d9042a0c040b884a10ddd05c62e785b102e215da180c2fd019e035406b86d306021baa19dc33b02a105060a8833102a20bf455c869914b20504375433f825e0bf219dcab9066308bc36c432d823a2ada187c6e30f6a070c3fb430385d60aec00f82e91451048e1dc8253145a048a165c2b7060e0ef41a682f8857b0c1c1d083f305bd088657d84c682bf0fe40af41eb874214a20cac19507ae040c0808850832b217c49e80ff1225063e3d18601103d05ce11a817281b3035c06c874282e30dfc2c94165837e0af20a8c2cb02ca1cfc0a880878d9a021c3ef823f038e1e12043c1650e7e0b2c0438151825e1f2a043c3030fb60db412a8215010e1f14110845504860364257857903d6063c29a815108a2042402f8171032a1da2043c1df06061f6c2a087e102ca1b340e181c9010e1ea2181c1650e7e0b2c097812d0f961c440668577024a115406387e0833703342bb416582ca1b34165819b0fc2141c52087a9037e08c43c2405b80b62c9a0a9c05b02a50bf602d86ec85e3016c41342e180b61d5a166c05b10050b2e02d87dc857b016c3cf42b980b61dc2157c05b0f7d0ab602d881a8523016c394427180b61fba131c05b1051093e02d86e083ab016c3d9419b84c609c42a3853b049e016c0ea87110fba089c0cd427180b61f741cf80bf077a2ce45588a6f0fb6033c3e2837506220d7c505833109760af453b42638772075438882630a7214f45028535167229bc52e87db0f8a1ea413c8a9d0fa21da410b88b684c7285c127c2350fbd075602d87dd026205920dac253077203342f885470962048c25382e0833712dc3eb416580b61f2c3ee86cd02ca1f8410a8a590b9e1f6c2bc839f0a6a07cc3e280d5150e09e43e8416582ca1f2c36681c30f52072454e876882cb159c3e2415d86f60cd20a3c41305ee16ca09cc3d10d99023e109808e822b1474528410f85de0d1a082c26f0bae28aa072c381070603941968285139103961488af281c7148c05880b71089031602d8a3e8153066c362408d80b602a2044c05b021d020e1de838e80c309242c6405b87de016c044808d0762020c062851902721e142e182710fa20d8403040c580b61b32044c05b01121f7a046c05b0119020e02d80830e2101861d3839704de057420e405b86e2016c1d880c501c5016e044810501ca2b241cb806100b61fd41578b0b019e256c3ae41058112038c564839700c204141d8896a820b0e5c02d83d9018203b41ff8ae30eb9038e0718395011203941d8826281c7022407140e58106016c34e872f01060ab42d685e906b60592071c0830e55022611a8088818b0e5c4b5408995d6020e06280830a3202240e38472818b02242734083810604ac04483ef0f95020e062805b0106100c1f7808915361cfa062c08907de023602d87e08113016c04186fb01120fdc24b808900b61bc411e82cc811303140468088818b016c04186fb018a04ac04483f7153609043ac40c58116138c02d8083018a0d9c26740c580b6020c06286fb1001031604483b10116018402d8083072a0f4c2d1858f022a1d1c1e4895b083e033c04cc30f067d022e12088048113022404c805b0106022c062839500b6020c1b381470b4a169c50485350822103c233812b0eb6035c1e2881500ca0d8c0ea8104818b1bec178409980b60904415408980b6201a030c09900b6020c37d87bd00c2026407283d90e190186044812b00c208f42b540618112016c09580c50762026407286bf0b52083c03086eb06ce165c12086c4818b06d404cc37101c60224062812b01320ec41e98397072a0ae2071c05b0106022437d80c50256026407285a30b4a17b429d80e304a21c92062c3cd0276016c04180c50df60b741208147072a026407284971009031602d80830132168c2f686fb04a20b7204cc0e50992022404c812b00b6020c07286fb104a016c1ec872c8133026402d882b047e158a04cc09900b6020c072869d07b2) (ReplayFast.packedGroup 6 0xa34001416188a6000a0a5c3a902ed011e023816082730a84181411b884a0d9208ac00908ed040e140800281e704e40b840d189021c5a032c0650005010e0218054817b0e7c00e406981e6066a021c1150532010c0c0842f089e15b402e80d100d202f40ec80e2817b01a4068807d022a0a6414d8043030210bc227856d02e202dc0f3406981a200f408a82990536010c0c0842f089e15b40c1811b017a04e45708101020601a442c411b81a200f408a82990536010c0c0842f089e15b40c180bd15c2040407d8103038201a4077c0b1107d01a608c806904de052c00340bd817a034608a82990536010c0c0842f089e15b40bd82f50027004c059c0d10ec1004e07780b70166004a077c0ef02020752077c859016a20ba05ec03d022a0a6c0218181085e113c2b6805d01de01dc00c85d5023605e405e40f381e60652077c05d007a01dc00c81150536010c0c0842f089e15b416b80ef017b03cc05e819483cf00f408a829900860604217844f0ada0174071883100ee006413781e6817b02f42b941e78baa0c5421841d9824e10d426040ef80ee09bc07741d593062bba0e7c3df021d0736087827c83832164058883c837307240e087ac836b0db410a81088337065427f80f501f2215a0bbc49d143d05d607c817509fa250209cc139020626520a1c947028603d407f88628287249c48a80f910b1039607282b5000503de23284830a6d03ce07980fb01ee216a09dc315066d04e644b80fb10c504be1d1801c824b014417282fd04f9034e12388ba81a302dc05988ce810f085c0a1406780ce000a01dc3170965000e00182350076021c38d80d1158e204a068c22f0fa101d6439801c807708d400e808d0076141c068874900ea205201dc08d0e92034c01d8539140a2904076857f0f69034e00e803b14d60e7c0cf831105ce2c7201dc815011a00ec0688075045e1cea03ac03b0a72281429d801d010e1c6c59c81b500ea1f3a068c817011a00ec29d87d300ea1d2a046c12f003900ee01d853d0a6a034411a808c81a30fc42f5808714421c6a046c01d010e1c6c408836d0bb2035c046403b87e217ac00e80870e3600ec2848a21102500ee00e853d054e034401d85f7003900ee3f481cf010e1c6c0ec8493073e0dd40cf831100760cbc1fe83f906be289425f40d1803a0d041dd83f10bd614e4043871b06ea03443c18a21046a205a068c0870e3604bc51082350e950236097874a80eb159c03a4087810a000e00187f6810b04c400e407584521fa2001c0550006070c3da4003800600960e3805480071e5c09d80030e9208fc1238237102615bc3e84003814a205400180250f2d000e0e38002804b08dc04380250e9201d400e4025810a00944094085803a0924096856f0e35000e012801d0dca000c36f871b01a201d6124849b0aea17b410782550772235425880d30b61000e36580250dca180c03a80850d4208e410a80030e35021601286e5003a031438d819b024901d612a81bc804b09540128075101602343a44075804a0074371874914da070c3f487b5162615d40e48abd0ee608ac0434025803a04b4124871b037201d40428215166605dc01240758e3604e411b8074837b150416e41b9803a08fc24387b5037a1e5a0bec307057a0bcc110895c81a304b435040c5825a0072046c08d003a034409a8575018a05f455e87f682fb05f408e81c30f8e056e11c8132818b056c06287aa82b703440ad817d03721f1c11b878e83730724043822b046e1d7a0bec6b1046e1b2a0adc01d026a15d40ad8abd0da9056e00e80d1026a15d455e878f003a04d429c8227027708f438d41358772094c50285ed1562110c58280d3819e129c1af82dc81a3034c2f88547026a0ee41278a5d03aa14fc12c87e902b6034209ac0d30a8e2ac406785f10772094c58284430b32129c256847b06be1fa43758a5d0f6207142d9876e81a7034c504859d1025034e29d85cb04821c6a068c1c5057101d6124839b15a2021a012c71b073a203411d87cd047e02142b040038492095c2ba85ed0b320ee450289770b6215dc504853b142e1a9450784f5082a1254012817d01a6034403a84a908c6000a095c3870715047e1dd8406810b02142ee40c584aa0c3a047c3b701ae0db4109822c811b159c3f44089885a09da02dc36d12b6033c047401d80b609c404482e101aa04ec0fa8205039a054c09582630a0a0bc426f801d023e06e4157401d83ea054c09d812b04c6141417880c50522073c2ef8433003a0232095c05b04e202242b382e0818b016c138808905c203142b38262818b054c09d81f50182016c1388205039a14140f382f080b7016c119408d8732050202dc241026a016c0468055059a0314053c0a700b709a4095805a82cb084c0a8405b80b60152046c055011a1414119413b8276015404682410a2500760a8851300aa04ac170850b04260bc437d80ed076e035c1b6822d094e0074157823d02c908ce02a808d0a2611240a882f1159208cc1484331879e12f213fc2f10a0e20aa041c3a1056e020a042c1990662021403f8718807700ec13f41618872058201dc24b0076282a198ca4f01090bf61cf843e85c7254c23a892e855b247c07a893e811309a412082690256022402a426980aa023412d813a83eb11240a840a792b6029c00e81f50b1109164aa88af01e2)) (q (ReplayFast.packedGroup 6 0x2e61ba801c815f292400e400188be000422c40a994be001427940a786ee070204fc5090039025e05481c30f81024e0e2805480e7117c000846080a703540e0805280d7117c000843c80430e7c1bd8327062e0c940ee401f8916029a006c2cf03b5000e0068ad901d100062108003003e00840398001003a0f944db84d513e5007e01080730846007422b83e5038227da001c02100e6024c2118457084a109c17582e90006122c125801c8007058c0dd806b013e000c4af89a303a60674180877c8007000c0578439008e025c0aa801f03c62442057c9fd121e132c09f89ff03c2007c4ab40038ab615742a885c5163e000c4bf409f931223ec4ea80030a5a011a04bc439008e145c475409388ae00840398001084e109421089ab136e25940b18b1f0a9e17040498189111607d44d982e509160f7400e4093930a000c17489b8804301cc00082711362109c000827100e6108c4f68425138e10844f4809303d613c400d809f004229f404b854311bd027e11b8164812f00841d5409382a601ce00e83e7003a0fa422b8423084a09c4000801d07f2092c0d98afd01e5008616481a10f31005e1f289b2800310840c680010042025c00b80af00e622ca00bc097004200040c3842105d2005c0d681a9133d005e00082eb030e0ba40dd80930402115c228809f002e087c11a86bb04fa1b1204fc01d12ba1b0204bc0010056000403980970042024c0008187031a109c0b1888110ea2c7c2a7857d008e0ba445a40978126109c22b81f512f2008422b809303ea061c05789990002067416c82e913e90086049800105d6115c04b81f5004201cc484402188ae000404f8097030e0cac1758427081a01cc1f2837d11de23d4475834f033a0084488409f85d61084039890c812f024c00082eb030e0634213842102c6210c420884b163e153c2e082e900062132049c00105d601cc212818d112a015405788fa80e709741f4851300e61442022c3e9003900ae1f2801c8007118c0d5843908f90006022800304e20634212832b0002223449080f112810006022800306c209c4210845707f2024c0008107039100061388427031a1094015801b081a058c0a285550b0600041364093808a000c2138271031a006c21084231136227c42c819d03ae0524000c001003901162138271031a1094015801b030e108422b83fd02c601140e08896808b024c0fa898b13b205142a7857d008a276c17b88fd027e13dc0ef843b13ba176c0664093937a27044468987028a06742a7857d008a270c17b88f909ee10ec4e2801f02e9000e1918425084214a422b8003006b0d2c20b4003884e09c40c684250056006c0c382010842115c0b1810f01260be42bd82bf006a000c4e0888d00ca072a01ac98f11e221e405781ca80070d8405f8451006a000c1df810a806b01940e5890113ca011421c855b013e154446e81a3006a046404b409385da0c6a039c139048204da00bc45705820c3400082eb030e0ba422b81830582063421384250842108c2068163002e0a0c0dd854d0529005e17282e905d60f940dd8201038223cc00b806510f622944538849115201cc43740178d7e04b42518a070d3d000622b82c1031a09c421384250842108c0b1801b002e00042ad85510346066423c809302e5005e16084250842108c12084f1047e001c39181f507ce0b0a000c457031a109400083df07c60332000c457002e02e40b1845704e206340c3800105820634212842308ae0a0c061c17b00a902e61de82f709f215cc1aa810f06ae047c280850c8003109c00d83bd0306108421183f902220e9402a80651136093c44f8879106605142a9852f0002046442c400183ae030c00080b90046218c44e832115f9005e0c68271084a108c22b821f002e153409882c1050700340b9c24b14bd005e1608427084a10842118131000e11e4391806502e61adc00b86aa8503019402a427d83820e6424c84d284e3115c13881d58282075402a42718842109417d852a84d3040c0cd88b307ce2292131c263111626c449b8ab31369099e1348267033606544444269934a22140f389ae84cf220c49b89a884c7222c4d5819b136109664a4819b1285081610289cb02ee273a102c1e703ea27ba0fcc19b0302272a015c01b132e00ac446408985360c9c044827c839327641a8894a81c327c449b89de819b03344e689df033622aa066c0cd138e060444a40cd820607d445040a7964a007c0fc4095874e0252050c9ad016a234202cc0a703920b341028059014229344ad8ae301c209f2050c205019a138c05280a0819b071405381c9047e2012053c0a7038a08fc3bd40a7840a016405381c5025a033437e410f821e13e202cc1c5040a08f402c813284af1d1c0e4873281df03bc4314205891a08120e2c257039207143c8425787861db2110c17907ed04f6110895c80e704f421c804708c6156c18f807309850956028841a84a70eec52b4125806609dc1fc8124849f0b14164889a84672a6c076422d80122bec19c422b8abe143c0208a3880c70db40314229888e2bf2110c4250879085e0b08776841f058439942058eda06e60dc805480070a5c00141f58512000a0f3c28b00050766143800283ab0bfc00141c186e6000a0cdc2850005065614180028307099c0014181851e000a0bcc369000505de149800282e3) (ReplayFast.packedGroup 6 0x52403a400981220784004409180120a940484093829204ac521400985f60044004409192a60044081401d803a0bec127401d85f6004400e8869126e066c4aa8945033e02a200ec01105f600744a28009065225640288071053a0acc0c488c7127e07f449c80b5058a078c368407b8056254a006c953001a01c415185b5005e251448c81d912aa0634080893e801b254c43481f502ee25144aa800d01d101e63d181c7100d01ce0a98145029d01be18a81d6809f123c0aa404380f2053a020c9ad01aa26c201ec0b500a9006e0b180410086006c0278ab3007a015c0ba805d00e601bc0b5407384e6006a037c48304ba06e2005c4290015017609f845c807b058c00d8ab304de058c0018043023e020c02081630036013c0b582b710ee097443e805d00de0604438803d03ba08f418a807b026501be4c6816d02dd017643b817102fe05ba027c05100dd006e08f810702c6135c12a801b0086047c06a80e48037058c00d844108b5010e0b18072808301040b1804f0086113c0f7895b00ba08f4099405d82c6024c020c16300ba024403782530082047c09f810701de15c408c40ef81220adc083829b068e122a048c163020e047c02e825309ae024420d80e48123058c001404382c6010c559816300860fb400d404382c6010402e811f020e0244037841b09ad01060218040818702140618231000d030e0618107046203bc2b980f104b604aa078c0d500220732077c23502bd030e0428231038501ce00180748083006c02080ae80d701cc03584fa814702340754087817207c203cc1370265019e04f813280cb0c4c24781ca80432a2401084008067225449b89d0805b0adc09f835880430144263802d02e9005606a88a08013253c0ca8954800b01c402881b309160642001c0b900420524038802b00122ab400a808d01fe035405e800300660012023c20104b2079c49b89408067011c57e803308e1011e1408201008e22ba019c48b04520adc26b81b7032d000e0a4802b00122ab400a8085011a02e405e846700660e342b9852b00e2075402a806502f61484001804701dd00ce06a802b08ce05240388009002a023405c80ff017a0b6c0ea8319063604ec10c8556804308d400ac14908be00ac004814900e202e400a8267010e122c2d081f6802b052401580710446005405c848b01aa00cc0ff8127004100ce07f8149017a298422581cd0251008619e8054802b052401580710012056c10f400981aa052403880210056023402a8aad0172019400a8275007200240ea8033008e218a00ac02101fe02140338317017a0e3c00a807880cf0524038802b00972b6c02a4033913202d441b40218056097c55680b9029201c45288021044a08dc11c80070502015441d8693091617f2010c14900e200840194047842e035c1074033858e098a014c0510146131a006c00d023500160148005008a22ca002c005008a00a2002c005005207d401589f28053001401480d511660014014819b01aa27a2014c26503be09140fa889a8037041c08f8528800b006c0028029020e047c15b852b0066012c21f84f9027900ce08f825f0a5500a600d8033008e02b40d88a5105d60ba424580a902ce019c01440ad85ca0712023c033008a274a019c005006627040fc80d513a500ce09f8005003600cc0e280a9017a27841c78181062e27ba019ca51000a006c17782ed0066122c05489e102ce06044f78325064e00a64bd890b13f2266c4fd8931008e2834014403385de001400d80b90066012e02589e0806713cc01c80c2800b006c44988ad084a00cc13b80bd000a00e452f8839087e0c442b982e51096226c056805480670adc041831703a60884452401b8036224c01988a502e2226c07888b1036304fc172831c81e300cc26888a480cf04fc17281da80670354459401b926e00cc03382050172122c12f8a51064e02f41928317005624a4078893702ee263c00d89e7039215cc01484471202153c4f2857d0361081649b817713b201144f94033926e1144102802b1381007602880330039097e18b808284a7110408f82b708b62acc16d424f827e02f408c424b93e227340ca89de848b272c0ef89d880bf017c2ab8937048908ae09f8118843f0b1c1128266803b165400e420190c621840ca8866839b015c0e641f1817a13a200bc045002d043e087834283d7041c51141e188820002044c31103ad0076044801c802f005c00e4021804200720efc26900390776115801c827b04f400e4125824a00720ebc5150039074e129801c83a30c1400e41cf839e007209ac135003905f60be801c83970ccc00e414f829e0072095c12b0039071617e801c8107020c00e41c3857a00720ddc341003906b6165801c82bb057400e41ab896e007208bc117003906a612f801c8347121c00e41a186be00720cfc19f00390046008801c833b286c00e41998ab200720c3c4190039060e505801c82eb257400e417385be00720aac4450039054e1dd801c82930dec00e414586f2007209fc3bd003904e6281801c826f0f0400e41318a0e0072096c30b0039047e183801c82330fac00e410f87c20072085c3df0039041e1d0801c81ff0f6c00e404b830227ba016c01d009600b42da8a4881f3007418383a108da07c2079c309003903a60e880e9150a21a2074c0ff01f2246206ac3e70039))) (q (q (ReplayFast.packedGroup 6 0xd140d64015805a0a040e080bd02220054023822b056e078409981d30162020c41a80e5062a008c0ac805715f5005608880b9002a0064099402d85020704088811f02820204015811f0075002e088802d03820a040058141010200e401e804783aa236c2668896807b00e40058141010200b414081c1022200ee02288e3099a22aa01cc00b028202040168015805607541408111002a1334033400b801200b40e0828100721d1c00580198006068c041811f04be00ec18a801905ee08a415d834c8017002401681c1050200e43a3811100ea047c0f080b101ca056413a850d047e0d140054039810e1bec05c81d5015a225a016c011029200b405a826f00be2012016c0090e8e050413c83f7005a201409c8807076a12ac01c8151035e14e42f6825100b61eb201cc02d04762012016c1411592054451382370f21006e11b87a0801f00f401c4009801200b4023800f0e5a09e40e082810036159c0f48a9d00921c3200dc6fd00e2117c00d816100ee075444c4049813a16142538049019e0682024c2810382048c1098151046e03ac383400f808e2ad408e81a9026206740dd82790e1a0704000809d06a6003c4844047956a0fdc54d872d046a067439584a7011e08bc0a8402d810a00b402383f7076e29641b680d70092014c2a48a3107ee01540a08099010501561cc859d08660c043c840538092296454d8807024215fc04d87ad091208f40ba87910b3a0502024ca591536201c06b85df0bca281429a80db024215fc02a87e501361eb43b684890b6d011e37d81410732011c05f80c902a20b4410384330fca177c0558135100d011e37d81410732060c2498049008e177c2f281350a6a201c13c80ab0502014c25a40478df605041cc8433008d012610a8aed0b9d00b6042802d05ba09e404282810382022c10a80d3050207040458215048e00b416e80bf0472054424d85790a6a042406786fb000203540ea80870091011e11c8150806f0744450402d94b2022a010c241047e1c1a004c0370222047400480210265002e083817d02ea131c57d80af00ba002a010c073022201fc0988075017204c4035859f046a047c083811d07ee05f401680d7098a0084023407f823a0444039809f00fe041c37d80ed02fa2a6c23382d51055027e15b8107013e01d40008349005b08b4016407f80e601fc3d181ab046a1e82039c111000e019c040814080cf07040ea806711c6011446d406781aa00ac46f4009806e019c19680ef056e25d4077838900fa002407b82d5015100260778111023a01cc076822d001103be07a81410102044400383fb01ee063c47380ef015103de13c823281eb04c400840bb913201de01588a280cf04bc088811d0292019c0cc4057847e143201bc111023a08c4099402d817601d200cc0af02ea00b4470848b00ee015c00c8037032502ee0b980af062e02ea058c5b5016103a6121820901d1018e09f81ea80ab018c02a40a181420152078c25700a9016602c805481a3034402a401380260152077c4db00a9038e0718054816702cc02a40eb837e0152074cb4300a9038609f8a9281bb2b8402a40d9827e0b4a066c22700a902ee09f81ec80ff01fc02a409d813a0152040c08100a902de05b805480db027c008405180ea047c15b81e501f20f14137805100da13b40a58335017603da065c77904f605a40e940b582920842058c8e1015d01e603c807280db02f4036405f80be01d2055c0bd03e5024e1378092805b047c01640a9813e09fa044c0b9019501ee05c808880f304b4089406d8292041202fc11f07a90036255800c80a311bc06e404981d201140a1403d808a074201cc0d5112d00d63f8846b0f15002606b8008806703ac018402987ee0364014403182920002014c44d01d600c40148054806303ac22680f3038200ac4a84029929a02d405888e901862312011c13f098e008c292402780f20152011c039021900760a4842a801b0db44ee4001805200740068001001201c40b1803103160614017802b05d2014414e80270046238c07a88c2804f0e1449940238066009c2a7857d004627540ec89f4804707044cc8049004500ce4b481d912f100c600e8001006200be01782a280630074004802b05c603ec1564029803a00ac0008071031a00a40e082e28053000401782a3003b000400e80510ac900760008071005206340068009003a0b8c02881b3053a073c055805480530004038800d001201440368565053a00c400e824b021600cc21b8029030a055a019c00d0002014414e8033032a00f446c40338002014414e803d11c9007607a8925020624b2006c5b500030034015800d0002007445081d5114206540198894803b114400e4033806a0e4200ec1e7126e00744e34001806622bc2208033000222ba019c03303c2278a019c1e103360034019801d864e017a006c00d019a007403d80a913c6060445740a982ee05c4450407b819a007407088aa803b067c03a80a8801b00340bc83f702a6043c548400d850222aa004c009129e047c004894f01e600244a7807b001a2554004894f03b205dc4a2812510d10036004894f003a0ac409f800d001200ac4a7401d8012253c0158009129e03cc434895303ea251405680a88013007407780910012251422082a910d20604155895281df0244004894512aa24dc27588688123) (ReplayFast.packedGroup 5 0x4c406a800f014e0372008c00101260782003c0c30015000e00182310015000e00580bd000e087412e800304560bec07980090016023400281c10502117c10780ba800f002c0468001010a001400380b900560354025822d01f9001e005808d00020014003804509c1001e000800500d2002c0428013000e08b418880e100f5003610687428003005c005800104ba01140b28005001602cc06180e28003002c0468011001a006c00a81150001006e042800a801b0054008800d0016023400f8032802b004405c800d850207044558005801a001400a829f02b900560028149017a002c017825b0455003600a800d000a002c00b801b01ea0cc200dc00500da002a00bc22f0015003600280f3001600340ce8015001e005c0028149017a08ac12e81fa802f00140a4800d009a25c414f806e802b09e4002c00d0016021c002800f15160672002c08700e2002c10e8004801f00a4004814d04c10036046800b806a0314006803500160294068400d8016005438b800d00160094010400d802a007400681d505020704005850d0002033c007808705ba005c00d81b4802f00b400ac0c50069003601a80c5001609e438b814901e6002c10a82dd06da007401a872d0046125c00b800d02a20dac00a401d803a052404880510a19007601a80c5006a002c00e403580121d1c004800b0dee009411e8734805b002c38b4027910e0354445402383aa009c0308022804f085400585f30a6a034405b860e802f005c020402384f20b7200ec1a301a1006e29985ed00c21cb200cc12d00390056004805901e1003e00780368017006408881330016006c0a88ac9002a016456a8096802b006c0a880c1002a002c10a823f004605041cd81a7004a178c3be8117004d008e0a48111025a010c0c3802300fa15841248026804709bc0968149007d006e11d8019022204cc00a800b003614340488141073602040d38b330f86051c02c401b8032044409980150016085406382dd06da0524088802500b2086c00d89b3016a08dc02280070141006600c8023028203341f885eb005a08ec3f884a5046e00d2016c00b004603a40a040238032044409980150292002c10a804304de008c56285770af214ec29a84e5005a0fdc188807903a60224031840901be1432016c1a504d602fc249815c804700540888149008602d400c800b0fe204e41ae81bd0fe5006600a8149001604440a88ac9003204b4021826f00461fc409c87f30a82032c1fb40238486080c2b0857700fa15a412680948033002c0a88ac90282033429d8577004a082c3c5823f0fe10056088801500fa02040a080af02e604cc13a81a302b2)) (q (ReplayFast.packedGroup 2 0x26003800b000a09740254007801602340018001010a001400380e7017a0024034825d04550026005808d010a001c00180e701aa00c2003c007001602340018001000a0064004819f001e0674027815509220362004c00905020704005808d0006001412e800d004d001e005808d0006000400280070022) (q (ReplayFast.packedGroup 1 0x2b40024001800a00ac005808d00060004007819d00ca0552002c001000a001c06a800d001203f2006c0070016000c05c80a2800f001c00080050026) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16808 : (runProg 6 (evenMask 217) (s16808,get4 s16808 0) p16808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h56 h60 h64 h72 h76 h80 h94 h99 h103 h106 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s16808 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5739 u56 56) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1413,(R u113 Z2511 113),(R Z4007 u72 72)⟩,⟨⟨Z262,(R Z6817 u64 64),Z262,Z262⟩,Z1829,(R u103 Z2827 103),Z4675⟩,⟨⟨(R u12 Z581 12),Z7147,(R u12 Z581 12),(R u12 Z581 12)⟩,Z2045,(R (R Z3263 u95 95) u125 125),Z5090⟩,⟨⟨Z1017,(R Z7565 u64 64),Z1017,Z1017⟩,(R u45 Z2298 45),Z3633,Z5430⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5853 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1462 u76 76) u124 124),(R u113 Z2549 113),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R Z325 u39 39),(R Z6862 u64 64),(R Z325 u39 39),(R Z325 u39 39)⟩,(R u99 Z1850 99),(R u106 Z2991 106),(R Z4774 u72 72)⟩,⟨⟨(R Z746 u16 16),Z7249,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u106 Z2174 106),Z3341,(R (R Z5161 u56 56) u120 120)⟩,⟨⟨Z1114,(R Z7629 u64 64),Z1114,Z1114⟩,(R u109 Z2357 109),Z3756,(R (R Z5504 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6734,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u94 (R u93 Z1536 93) 94),(R u113 (R u99 Z2604 99) 113),Z4399⟩,⟨⟨(R u12 Z471 12),Z6912,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1924,(R Z3048 u124 124),(R Z4817 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7354,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2212,Z3456,Z5252⟩,⟨⟨(R u24 Z1207 24),Z7743,(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u109 Z2412 109),Z3818,(R (R Z5582 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z6769,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u49 (R u1 Z1678 1) 49),(R (R Z2680 u120 120) u124 124),Z4535⟩,⟨⟨Z555,Z7017,Z555,Z555⟩,Z1975,(R u45 (R u29 Z3121 29) 45),(R Z4863 u72 72)⟩,⟨⟨Z988,Z7514,Z988,Z988⟩,Z2242,Z3505,Z5318⟩,⟨⟨Z1368,Z7803,Z1368,Z1368⟩,(R u80 Z2476 80),Z3874,(R (R Z5649 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5752,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u12 Z1419 12),(R u113 Z2519 113),(R (R (R Z4034 u56 56) u72 72) u120 120)⟩,⟨⟨Z283,Z6833,Z283,Z283⟩,Z1833,(R u103 Z2833 103),(R (R Z4695 u56 56) u120 120)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z7157 u64 64),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,(R u103 Z2061 103),Z3306,Z5101⟩,⟨⟨Z1025,(R Z7596 u64 64),Z1025,Z1025⟩,(R u109 Z2315 109),Z3658,Z5443⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5865 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u29 Z1475 29),(R u113 Z2554 113),Z4215⟩,⟨⟨(R Z347 u72 72),Z6866,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u99 Z1854 99),(R u60 Z3004 60),(R Z4799 u72 72)⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z7267,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,(R u106 Z2178 106),Z3359,(R (R Z5183 u56 56) u120 120)⟩,⟨⟨(R u24 Z1154 24),Z7691,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 (R u106 Z2361 106) 109),Z3761,(R (R Z5517 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6741,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1557 29),(R u113 Z2614 113),Z4415⟩,⟨⟨(R u106 Z504 106),Z6951,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1943,(R u60 Z3055 60),(R Z4827 u72 72)⟩,⟨⟨Z908,Z7371,Z908,Z908⟩,Z2219,Z3463,(R (R Z5273 u56 56) u120 120)⟩,⟨⟨(R u24 Z1218 24),Z7748,(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R u109 (R u103 Z2423 103) 109),Z3825,Z5599⟩⟩,⟨⟨⟨Z164,(R Z6778 u64 64),Z164,Z164⟩,Z1735,Z2743,Z4547⟩,⟨⟨(R Z560 u76 76),Z7066,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u103 (R u99 Z2009 99) 103),(R (R Z3182 u30 30) u64 64),(R Z4875 u72 72)⟩,⟨⟨Z993,(R Z7530 u64 64),Z993,Z993⟩,(R u60 Z2250 60),Z3564,(R (R Z5348 u56 56) u120 120)⟩,⟨⟨Z1383,(R Z7811 u64 64),Z1383,Z1383⟩,(R u80 Z2481 80),Z3878,(R (R Z5668 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5777,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u60 Z1426 60),(R u49 Z2525 49),(R Z4047 u72 72)⟩,⟨⟨(R Z295 u72 72),Z6842,(R Z295 u72 72),(R Z295 u72 72)⟩,Z1837,(R u113 Z2933 113),(R (R Z4719 u56 56) u120 120)⟩,⟨⟨Z671,(R Z7172 u64 64),Z671,Z671⟩,(R u109 (R u106 Z2110 106) 109),(R (R Z3315 u120 120) u124 124),(R (R Z5123 u56 56) u120 120)⟩,⟨⟨(R Z1037 u88 88),Z7608,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2329,Z3718,(R (R Z5460 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6720,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u94 (R u93 Z1528 93) 94),(R u49 Z2576 49),Z4251⟩,⟨⟨(R u24 Z363 24),Z6875,(R u24 Z363 24),(R u24 Z363 24)⟩,Z1863,Z3018,(R Z4803 u72 72)⟩,⟨⟨(R u80 Z819 80),Z7278,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u106 Z2184 106),Z3427,Z5195⟩,⟨⟨Z1167,(R Z7711 u64 64),Z1167,Z1167⟩,(R u45 Z2385 45),Z3767,Z5545⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z6748,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,(R u29 Z1568 29),Z2628,Z4451⟩,⟨⟨(R u12 Z513 12),Z6985,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1956,(R u60 Z3066 60),(R Z4840 u72 72)⟩,⟨⟨Z936,Z7381,Z936,Z936⟩,(R u99 Z2224 99),Z3489,Z5283⟩,⟨⟨Z1321,(R Z7758 u64 64),Z1321,Z1321⟩,(R Z2457 u16 16),Z3858,(R (R Z5613 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z6800,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,Z1750,(R Z2781 u120 120),Z4583⟩,⟨⟨(R u12 Z567 12),Z7099,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u103 Z2019 103),(R Z3205 u125 125),(R (R (R Z4900 u56 56) u72 72) u120 120)⟩,⟨⟨Z999,Z7542,Z999,Z999⟩,(R u60 (R u12 Z2261 12) 60),Z3589,Z5377⟩,⟨⟨Z1395,(R Z7822 u64 64),Z1395,Z1395⟩,(R u49 Z2494 49),Z3882,(R (R Z5703 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z5803 u56 56) u120 120),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,Z1440,(R u49 Z2529 49),Z4146⟩,⟨⟨(R Z299 u72 72),Z6857,(R Z299 u72 72),(R Z299 u72 72)⟩,(R u99 Z1845 99),(R u60 Z2959 60),(R (R (R Z4764 u56 56) u72 72) u120 120)⟩,⟨⟨(R u80 Z708 80),(R Z7187 u64 64),(R u80 Z708 80),(R u80 Z708 80)⟩,(R u106 Z2165 106),Z3331,Z5148⟩,⟨⟨Z1095,(R Z7617 u64 64),Z1095,Z1095⟩,(R u45 Z2337 45),Z3733,(R (R Z5477 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6726,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u94 (R u93 Z1532 93) 94),(R u49 Z2588 49),Z4318⟩,⟨⟨(R u1 Z408 1),(R Z6900 u64 64),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u109 Z1905 109),Z3044,(R Z4812 u72 72)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z7331 u64 64),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,(R u106 Z2188 106),Z3451,Z5235⟩,⟨⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R Z7729 u64 64),(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,(R u45 Z2398 45),Z3794,(R (R Z5555 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6756,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u94 (R u80 Z1644 80) 94),(R (R Z2675 u120 120) u124 124),Z4471⟩,⟨⟨(R u12 Z522 12),(R Z7000 u64 64),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1969,(R (R u60 Z3075 60) u64 64),(R (R (R Z4855 u56 56) u72 72) u120 120)⟩,⟨⟨Z960,(R Z7397 u64 64),Z960,Z960⟩,(R u99 Z2232 99),Z3498,(R (R Z5308 u56 56) u120 120)⟩,⟨⟨(R Z1330 u30 30),Z7798,(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R (R Z2461 u16 16) u64 64),Z3864,Z5623⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6810,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u103 (R u99 Z1796 99) 103),(R Z2786 u120 120),(R (R Z4605 u56 56) u120 120)⟩,⟨⟨(R u12 Z574 12),Z7129,(R u12 Z574 12),(R u12 Z574 12)⟩,(R u103 Z2027 103),Z3242,Z5073⟩,⟨⟨Z1005,(R Z7551 u64 64),Z1005,Z1005⟩,Z2273,Z3616,(R (R Z5408 u56 56) u120 120)⟩,⟨⟨(R (R Z1408 u89 89) u95 95),Z7833,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R u113 Z2506 113),(R Z3979 u72 72),Z5719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5743 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1414,(R u113 Z2512 113),(R Z4009 u72 72)⟩,⟨⟨Z263,Z6829,Z263,Z263⟩,Z1830,(R u103 Z2829 103),(R (R Z4679 u56 56) u120 120)⟩,⟨⟨(R u12 Z585 12),Z7148,(R u12 Z585 12),(R u12 Z585 12)⟩,Z2048,Z3293,Z5092⟩,⟨⟨Z1019,Z7582,Z1019,Z1019⟩,(R u45 Z2303 45),Z3639,Z5438⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5858 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1464 u76 76) u124 124),(R u113 Z2550 113),(R (R Z4175 u56 56) u120 120)⟩,⟨⟨(R u103 Z341 103),Z6863,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u99 Z1851 99),(R u106 Z2992 106),(R (R (R Z4780 u56 56) u72 72) u120 120)⟩,⟨⟨(R Z747 u16 16),Z7250,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u106 Z2175 106),Z3351,Z5163⟩,⟨⟨Z1140,(R Z7631 u64 64),Z1140,Z1140⟩,(R u109 Z2358 109),Z3758,(R (R Z5505 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6735,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u29 Z1554 29),(R u113 Z2605 113),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨(R Z484 u42 42),(R Z6916 u64 64),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1936,(R Z3049 u124 124),(R (R (R Z4822 u56 56) u72 72) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7356,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2214 u35 35),Z3458,(R (R Z5254 u56 56) u120 120)⟩,⟨⟨(R u24 Z1209 24),Z7744,(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u109 (R u103 Z2419 103) 109),Z3820,(R (R Z5583 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z6771,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u49 (R u1 Z1679 1) 49),(R u49 Z2682 49),(R (R Z4538 u56 56) u120 120)⟩,⟨⟨Z556,(R Z7021 u64 64),Z556,Z556⟩,Z1976,Z3158,(R (R (R Z4864 u56 56) u72 72) u120 120)⟩,⟨⟨Z989,Z7516,Z989,Z989⟩,Z2247,Z3506,(R (R Z5323 u56 56) u120 120)⟩,⟨⟨Z1369,(R Z7807 u64 64),Z1369,Z1369⟩,(R u80 Z2477 80),Z3875,Z5654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5757 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u60 Z1420 60),(R u113 (R Z2521 u97 97) 113),(R (R (R Z4035 u56 56) u72 72) u120 120)⟩,⟨⟨Z291,(R Z6838 u64 64),Z291,Z291⟩,Z1834,(R Z2835 u120 120),Z4703⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z7158,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,Z2067,(R (R Z3311 u120 120) u124 124),Z5106⟩,⟨⟨Z1029,Z7605,Z1029,Z1029⟩,(R u109 Z2318 109),Z3660,(R (R Z5450 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5871 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u29 Z1476 29),(R u113 Z2555 113),Z4231⟩,⟨⟨(R u24 Z356 24),(R Z6868 u64 64),(R u24 Z356 24),(R u24 Z356 24)⟩,Z1858,(R u60 Z3005 60),(R Z4800 u72 72)⟩,⟨⟨(R u80 Z806 80),Z7269,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u106 Z2179 106),Z3382,(R (R Z5188 u56 56) u120 120)⟩,⟨⟨(R u24 Z1155 24),(R Z7696 u64 64),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 (R u106 Z2362 106) 109),Z3762,Z5532⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6743,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1565 29),(R u113 (R u99 Z2615 99) 113),Z4426⟩,⟨⟨(R u106 Z505 106),Z6954,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1946,(R u60 Z3056 60),(R Z4828 u72 72)⟩,⟨⟨Z920,Z7372,Z920,Z920⟩,(R u99 Z2220 99),Z3465,Z5275⟩,⟨⟨(R (R u24 Z1224 24) u56 56),Z7749,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,(R u109 Z2424 109),Z3830,(R (R Z5604 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z6795,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,(R Z1736 u42 42),Z2754,Z4551⟩,⟨⟨(R Z561 u76 76),(R Z7067 u64 64),(R Z561 u76 76),(R Z561 u76 76)⟩,(R u103 (R u99 Z2010 99) 103),(R Z3183 u30 30),(R (R (R Z4890 u56 56) u72 72) u120 120)⟩,⟨⟨(R u24 Z994 24),Z7539,(R u24 Z994 24),(R u24 Z994 24)⟩,(R u12 Z2251 12),Z3566,Z5352⟩,⟨⟨Z1384,(R Z7814 u64 64),Z1384,Z1384⟩,Z2482,Z3879,(R (R Z5676 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5784 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u60 (R u12 Z1429 12) 60),(R u49 Z2526 49),Z4126⟩,⟨⟨(R Z296 u72 72),Z6843,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1838,Z2946,(R Z4752 u72 72)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z7177,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u109 (R u106 Z2115 106) 109),(R (R Z3316 u120 120) u124 124),(R (R Z5134 u56 56) u120 120)⟩,⟨⟨(R Z1038 u88 88),(R Z7611 u64 64),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u45 Z2331 45),Z3719,Z5463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6723,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u94 (R u93 Z1529 93) 94),(R u49 Z2577 49),Z4254⟩,⟨⟨(R u24 Z365 24),(R Z6877 u64 64),(R u24 Z365 24),(R u24 Z365 24)⟩,Z1864,Z3025,(R Z4804 u72 72)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z7282 u64 64),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,(R u106 Z2185 106),Z3432,(R (R Z5204 u56 56) u120 120)⟩,⟨⟨Z1193,(R Z7717 u64 64),Z1193,Z1193⟩,(R u45 Z2386 45),Z3773,Z5546⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6750,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u29 Z1569 29),(R u60 Z2648 60),(R (R Z4454 u56 56) u120 120)⟩,⟨⟨(R u12 Z517 12),Z6987,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1957,(R u60 Z3067 60),(R (R (R Z4845 u56 56) u72 72) u120 120)⟩,⟨⟨Z957,(R Z7382 u64 64),Z957,Z957⟩,Z2225,Z3493,(R (R Z5299 u56 56) u120 120)⟩,⟨⟨Z1322,(R Z7762 u64 64),Z1322,Z1322⟩,(R (R Z2458 u16 16) u64 64),Z3859,Z5615⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z6801,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,(R u106 Z1755 106),(R Z2782 u120 120),Z4587⟩,⟨⟨(R u12 Z568 12),Z7100,(R u12 Z568 12),(R u12 Z568 12)⟩,(R u103 (R u99 Z2020 99) 103),(R Z3232 u64 64),(R Z4903 u72 72)⟩,⟨⟨(R u24 Z1000 24),Z7543,(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R u60 (R u12 Z2262 12) 60),Z3613,(R (R Z5378 u56 56) u120 120)⟩,⟨⟨Z1396,(R Z7826 u64 64),Z1396,Z1396⟩,(R u49 Z2497 49),Z3883,(R (R Z5704 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5807 u56 56) u120 120),Z35,Z35⟩,Z1441,(R u49 Z2530 49),Z4147⟩,⟨⟨Z300,Z6858,Z300,Z300⟩,(R u99 Z1846 99),(R u60 Z2961 60),(R Z4766 u72 72)⟩,⟨⟨(R u80 Z712 80),Z7207,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u106 Z2166 106),Z3333,(R (R Z5153 u56 56) u120 120)⟩,⟨⟨(R u24 Z1107 24),Z7618,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u45 Z2338 45),Z3735,Z5480⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6730 u64 64),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u94 (R u93 Z1533 93) 94),(R u49 Z2590 49),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R u65 Z434 65),Z6903,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u109 Z1906 109),Z3045,(R Z4813 u72 72)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z7345,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,Z2189,Z3452,Z5237⟩,⟨⟨(R (R Z1199 u88 88) u95 95),(R Z7731 u64 64),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R u109 Z2409 109),Z3797,Z5557⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z6757,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,(R u94 (R u80 Z1648 80) 94),(R (R Z2676 u120 120) u124 124),Z4515⟩,⟨⟨Z531,Z7009,Z531,Z531⟩,Z1971,(R (R u60 Z3077 60) u64 64),(R Z4857 u72 72)⟩,⟨⟨Z967,Z7493,Z967,Z967⟩,(R u99 Z2233 99),Z3500,(R (R Z5309 u56 56) u120 120)⟩,⟨⟨Z1349,Z7799,Z1349,Z1349⟩,(R u80 Z2468 80),Z3866,(R (R Z5639 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z6811,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,(R u99 Z1799 99),Z2787,(R (R Z4607 u56 56) u120 120)⟩,⟨⟨(R u12 Z575 12),(R Z7136 u64 64),(R u12 Z575 12),(R u12 Z575 12)⟩,Z2030,(R Z3258 u125 125),Z5079⟩,⟨⟨(R u24 Z1006 24),Z7552,(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u106 Z2279 106),Z3618,(R (R Z5413 u56 56) u120 120)⟩,⟨⟨(R (R Z1409 u89 89) u95 95),Z7834,(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,(R u113 Z2507 113),(R Z3983 u72 72),(R (R Z5721 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5748 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u12 Z1416 12),(R u113 Z2515 113),(R Z4015 u72 72)⟩,⟨⟨Z267,Z6831,Z267,Z267⟩,Z1831,(R u103 Z2830 103),Z4687⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z7151 u64 64),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,(R u103 Z2057 103),Z3294,Z5097⟩,⟨⟨Z1023,(R Z7587 u64 64),Z1023,Z1023⟩,(R u45 Z2312 45),Z3641,(R (R Z5439 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5859 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1465 u76 76) u124 124),(R u113 Z2551 113),Z4183⟩,⟨⟨(R u103 Z344 103),Z6864,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u99 Z1852 99),(R Z2994 u124 124),(R Z4784 u72 72)⟩,⟨⟨(R Z748 u16 16),(R Z7256 u64 64),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u106 Z2176 106),Z3352,(R (R Z5179 u56 56) u120 120)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z7689,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R u109 Z2359 109),Z3759,Z5510⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6737,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u29 Z1555 29),(R u113 Z2612 113),(R (R Z4407 u56 56) u120 120)⟩,⟨⟨(R u106 Z492 106),Z6930,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1937,(R Z3050 u124 124),(R Z4824 u72 72)⟩,⟨⟨Z906,(R Z7361 u64 64),Z906,Z906⟩,(R Z2215 u35 35),Z3460,Z5257⟩,⟨⟨(R u24 Z1213 24),Z7746,(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R u109 Z2420 109),Z3821,(R (R Z5594 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z6772,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1712,(R u113 Z2708 113),(R (R Z4539 u56 56) u120 120)⟩,⟨⟨Z557,(R Z7026 u64 64),Z557,Z557⟩,(R u103 (R u99 Z2004 99) 103),(R (R Z3180 u30 30) u64 64),(R Z4866 u72 72)⟩,⟨⟨(R u24 Z990 24),(R Z7521 u64 64),(R u24 Z990 24),(R u24 Z990 24)⟩,(R u60 Z2248 60),Z3545,(R (R Z5336 u56 56) u120 120)⟩,⟨⟨Z1380,Z7808,Z1380,Z1380⟩,(R u80 Z2479 80),Z3876,(R (R Z5659 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5759,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u60 (R u12 Z1423 12) 60),Z2522,(R Z4042 u72 72)⟩,⟨⟨Z293,Z6840,Z293,Z293⟩,Z1835,(R u49 Z2895 49),(R (R Z4714 u56 56) u120 120)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z7166 u64 64),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R (R Z2082 u72 72) u120 120),(R (R Z3312 u120 120) u124 124),(R (R Z5111 u56 56) u120 120)⟩,⟨⟨Z1035,Z7606,Z1035,Z1035⟩,(R u109 Z2322 109),Z3675,Z5452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6713,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R u29 Z1483 29) u30 30),(R u113 Z2556 113),(R (R Z4239 u56 56) u120 120)⟩,⟨⟨Z357,Z6869,Z357,Z357⟩,Z1860,(R u60 Z3006 60),(R Z4801 u72 72)⟩,⟨⟨(R u80 Z807 80),(R Z7271 u64 64),(R u80 Z807 80),(R u80 Z807 80)⟩,(R u106 Z2180 106),Z3385,(R (R Z5189 u56 56) u120 120)⟩,⟨⟨(R u24 Z1158 24),Z7705,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2364 109),Z3763,(R (R Z5538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6744,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 Z1566 29),(R u113 Z2616 113),Z4427⟩,⟨⟨(R Z506 u76 76),(R Z6958 u64 64),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1948,(R u60 Z3060 60),(R (R (R Z4834 u56 56) u72 72) u120 120)⟩,⟨⟨Z932,Z7375,Z932,Z932⟩,Z2222,Z3467,Z5279⟩,⟨⟨(R u29 Z1255 29),(R Z7753 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2435,Z3854,Z5608⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z6798,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R Z1737 u42 42),Z2777,Z4555⟩,⟨⟨(R Z562 u76 76),Z7087,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u103 (R u99 Z2015 99) 103),Z3195,(R (R (R Z4894 u56 56) u72 72) u120 120)⟩,⟨⟨(R u24 Z995 24),Z7540,(R u24 Z995 24),(R u24 Z995 24)⟩,(R u60 (R u12 Z2252 12) 60),Z3572,(R (R Z5369 u56 56) u120 120)⟩,⟨⟨Z1385,(R Z7816 u64 64),Z1385,Z1385⟩,(R u49 Z2490 49),Z3880,(R (R Z5694 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5785 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u60 (R u12 Z1432 12) 60),(R u49 Z2527 49),Z4130⟩,⟨⟨(R Z297 u72 72),(R Z6847 u64 64),(R Z297 u72 72),(R Z297 u72 72)⟩,(R Z1840 u35 35),(R u60 Z2947 60),(R Z4757 u72 72)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z7180,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u109 (R u106 Z2116 106) 109),Z3325,Z5139⟩,⟨⟨(R Z1040 u88 88),Z7612,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u45 Z2332 45),Z3722,Z5464⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6724,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u94 (R u93 Z1530 93) 94),(R u49 Z2579 49),Z4262⟩,⟨⟨(R u24 Z369 24),(R Z6880 u64 64),(R u24 Z369 24),(R u24 Z369 24)⟩,Z1870,Z3037,(R (R (R Z4809 u56 56) u72 72) u120 120)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z7291 u64 64),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,(R u106 Z2186 106),Z3434,(R (R Z5218 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R Z7722 u64 64),(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,(R u45 Z2394 45),Z3774,(R (R Z5547 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6751,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1606,(R Z2651 u56 56),(R (R Z4455 u56 56) u120 120)⟩,⟨⟨(R u12 Z518 12),Z6994,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1967,(R u60 Z3068 60),(R Z4849 u72 72)⟩,⟨⟨Z958,(R Z7387 u64 64),Z958,Z958⟩,(R u99 Z2229 99),Z3495,Z5302⟩,⟨⟨Z1323,(R Z7765 u64 64),Z1323,Z1323⟩,(R (R Z2459 u16 16) u64 64),Z3860,Z5619⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6805 u64 64),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u106 Z1756 106),(R Z2783 u120 120),Z4599⟩,⟨⟨(R u12 Z569 12),(R Z7106 u64 64),(R u12 Z569 12),(R u12 Z569 12)⟩,(R u103 (R u99 Z2021 99) 103),(R Z3234 u64 64),Z5064⟩,⟨⟨(R u24 Z1001 24),Z7544,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u106 Z2269 106),Z3614,(R (R Z5386 u56 56) u120 120)⟩,⟨⟨Z1406,(R Z7829 u64 64),Z1406,Z1406⟩,(R u49 Z2502 49),Z3885,Z5707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5812 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1444,(R u49 Z2531 49),Z4151⟩,⟨⟨Z308,Z6859,Z308,Z308⟩,(R u99 Z1847 99),(R u106 Z2978 106),(R Z4767 u72 72)⟩,⟨⟨Z724,Z7241,Z724,Z724⟩,(R u106 Z2170 106),Z3337,Z5156⟩,⟨⟨(R u24 Z1108 24),(R Z7622 u64 64),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u45 Z2339 45),Z3737,(R (R Z5495 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6731,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u94 (R u93 Z1534 93) 94),(R u113 Z2602 113),Z4362⟩,⟨⟨(R u65 Z447 65),Z6906,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u109 (R u103 Z1911 103) 109),(R Z3046 u124 124),(R Z4814 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7346,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2210 u35 35),Z3454,Z5238⟩,⟨⟨(R u24 Z1203 24),Z7741,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u109 (R u103 Z2410 103) 109),Z3799,(R (R Z5573 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z6763 u64 64),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,(R u80 Z1651 80),(R Z2678 u124 124),Z4519⟩,⟨⟨Z538,Z7011,Z538,Z538⟩,Z1972,(R (R u60 Z3078 60) u64 64),(R Z4858 u72 72)⟩,⟨⟨Z985,Z7496,Z985,Z985⟩,(R u99 Z2235 99),Z3501,Z5312⟩,⟨⟨(R Z1357 u89 89),Z7801,(R Z1357 u89 89),(R Z1357 u89 89)⟩,Z2472,Z3868,(R (R Z5643 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z6812,Z247,Z247⟩,(R u99 (R Z1815 u97 97) 99),(R (R Z2810 u39 39) u56 56),Z4615⟩,⟨⟨(R u12 Z579 12),Z7145,(R u12 Z579 12),(R u12 Z579 12)⟩,Z2041,(R (R Z3260 u95 95) u125 125),(R (R Z5084 u56 56) u120 120)⟩,⟨⟨(R u24 Z1007 24),(R Z7556 u64 64),(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R (R Z2293 u76 76) u124 124),Z3619,(R (R Z5427 u56 56) u120 120)⟩,⟨⟨(R Z1410 u89 89),(R Z7850 u64 64),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u113 Z2508 113),(R Z3998 u72 72),Z5723⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5749 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u60 Z1417 60),(R u113 Z2517 113),(R Z4027 u72 72)⟩,⟨⟨Z282,Z6832,Z282,Z282⟩,Z1832,(R u103 Z2832 103),Z4691⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z7154,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,(R u103 Z2058 103),Z3300,(R (R Z5098 u56 56) u120 120)⟩,⟨⟨Z1024,Z7589,Z1024,Z1024⟩,(R u109 Z2314 109),Z3656,Z5441⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5864 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u29 Z1473 29),(R u113 Z2552 113),Z4187⟩,⟨⟨(R u103 Z346 103),Z6865,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u99 Z1853 99),Z2999,(R Z4790 u72 72)⟩,⟨⟨(R u80 Z755 80),Z7265,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u106 Z2177 106),Z3357,Z5182⟩,⟨⟨Z1148,Z7690,Z1148,Z1148⟩,(R u109 (R u106 Z2360 106) 109),Z3760,Z5512⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6740,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u29 Z1556 29),(R u113 (R u99 Z2613 99) 113),Z4414⟩,⟨⟨(R u106 Z503 106),(R Z6931 u64 64),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1940,(R u60 Z3054 60),(R Z4825 u72 72)⟩,⟨⟨Z907,Z7370,Z907,Z907⟩,(R u99 Z2217 99),Z3462,(R (R Z5264 u56 56) u120 120)⟩,⟨⟨(R u24 Z1215 24),(R Z7747 u64 64),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u109 (R u103 Z2422 103) 109),Z3823,Z5598⟩⟩,⟨⟨⟨(R u12 Z161 12),Z6773,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1725,Z2734,Z4546⟩,⟨⟨(R Z559 u76 76),(R Z7030 u64 64),(R Z559 u76 76),(R Z559 u76 76)⟩,(R u103 Z2006 103),(R (R Z3181 u30 30) u64 64),(R (R (R Z4872 u56 56) u72 72) u120 120)⟩,⟨⟨Z992,Z7523,Z992,Z992⟩,(R u12 Z2249 12),Z3546,Z5341⟩,⟨⟨Z1381,Z7809,Z1381,Z1381⟩,(R u80 Z2480 80),Z3877,Z5661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5775 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u12 Z1425 12),(R u49 Z2524 49),(R Z4043 u72 72)⟩,⟨⟨(R Z294 u72 72),Z6841,(R Z294 u72 72),(R Z294 u72 72)⟩,Z1836,(R u113 Z2921 113),(R (R Z4715 u56 56) u120 120)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z7169 u64 64),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z2083,(R Z3313 u124 124),Z5118⟩,⟨⟨(R Z1036 u88 88),Z7607,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3716,Z5454⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6714,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u94 (R u93 Z1527 93) 94),(R u113 Z2558 113),Z4247⟩,⟨⟨(R u24 Z359 24),(R Z6873 u64 64),(R u24 Z359 24),(R u24 Z359 24)⟩,Z1862,(R u60 Z3009 60),(R Z4802 u72 72)⟩,⟨⟨(R u80 Z813 80),(R Z7277 u64 64),(R u80 Z813 80),(R u80 Z813 80)⟩,(R u106 Z2183 106),Z3417,Z5192⟩,⟨⟨Z1160,Z7706,Z1160,Z1160⟩,(R u45 Z2383 45),Z3764,Z5540⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6747 u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1567 29),(R u113 (R u99 Z2617 99) 113),Z4447⟩,⟨⟨Z512,Z6984,Z512,Z512⟩,Z1951,(R u60 Z3062 60),(R Z4836 u72 72)⟩,⟨⟨Z933,(R Z7376 u64 64),Z933,Z933⟩,(R u99 Z2223 99),Z3488,(R (R Z5281 u56 56) u120 120)⟩,⟨⟨Z1307,Z7754,Z1307,Z1307⟩,(R Z2456 u64 64),Z3855,Z5611⟩⟩,⟨⟨⟨(R Z191 u76 76),Z6799,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u106 Z1749 106),Z2780,(R (R Z4575 u56 56) u120 120)⟩,⟨⟨(R Z563 u76 76),(R Z7094 u64 64),(R Z563 u76 76),(R Z563 u76 76)⟩,(R u103 (R u99 Z2016 99) 103),(R u94 Z3199 94),(R (R (R Z4899 u56 56) u72 72) u120 120)⟩,⟨⟨(R u24 Z996 24),Z7541,(R u24 Z996 24),(R u24 Z996 24)⟩,(R u12 Z2260 12),Z3575,Z5376⟩,⟨⟨Z1394,Z7818,Z1394,Z1394⟩,(R u49 Z2493 49),Z3881,(R (R Z5698 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5788,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u60 (R u12 Z1433 12) 60),(R u49 Z2528 49),Z4135⟩,⟨⟨Z298,Z6856,Z298,Z298⟩,(R Z1843 u35 35),(R u60 Z2950 60),(R Z4758 u72 72)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z7181,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u106 Z2164 106),Z3328,(R (R Z5144 u56 56) u120 120)⟩,⟨⟨(R Z1041 u88 88),Z7614,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u45 Z2333 45),Z3724,(R (R Z5469 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6725,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u94 (R u93 Z1531 93) 94),(R u49 Z2586 49),Z4306⟩,⟨⟨(R u24 Z372 24),Z6893,(R u24 Z372 24),(R u24 Z372 24)⟩,(R u109 (R u103 Z1899 103) 109),Z3042,(R Z4811 u72 72)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z7312,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,(R u106 Z2187 106),Z3439,(R (R Z5231 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R Z7726 u64 64),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,(R u45 Z2395 45),Z3793,Z5553⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z6753,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2670,Z4467⟩,⟨⟨(R u12 Z519 12),Z6996,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1968,(R u60 Z3072 60),(R Z4850 u72 72)⟩,⟨⟨Z959,(R Z7394 u64 64),Z959,Z959⟩,(R u99 Z2230 99),Z3496,(R (R Z5303 u56 56) u120 120)⟩,⟨⟨Z1327,Z7797,Z1327,Z1327⟩,(R (R Z2460 u16 16) u64 64),Z3861,(R (R Z5621 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6807,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1761 u97 97),(R Z2784 u120 120),Z4603⟩,⟨⟨(R u12 Z573 12),Z7120,(R u12 Z573 12),(R u12 Z573 12)⟩,(R u103 (R u99 Z2022 99) 103),(R Z3235 u64 64),(R (R Z5069 u56 56) u120 120)⟩,⟨⟨(R u24 Z1002 24),(R Z7545 u64 64),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u106 Z2270 106),Z3615,(R (R Z5404 u56 56) u120 120)⟩,⟨⟨(R (R Z1407 u89 89) u95 95),(R Z7831 u64 64),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R u49 Z2505 49),(R Z3978 u72 72),(R (R Z5713 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5813 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1450,(R u49 Z2532 49),Z4167⟩,⟨⟨(R Z323 u39 39),Z6860,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u99 Z1848 99),(R u106 Z2989 106),(R Z4770 u72 72)⟩,⟨⟨(R Z745 u16 16),(R Z7247 u64 64),(R Z745 u16 16),(R Z745 u16 16)⟩,(R u106 Z2171 106),Z3339,Z5159⟩,⟨⟨(R u24 Z1111 24),Z7623,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u109 (R u106 Z2356 106) 109),Z3741,(R (R Z5499 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,Z6732,Z88,Z88⟩,(R u94 (R u93 Z1535 93) 94),(R u113 Z2603 113),Z4379⟩,⟨⟨Z459,Z6909,Z459,Z459⟩,(R u109 (R u103 Z1912 103) 109),(R Z3047 u124 124),(R Z4815 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7352 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2211 u35 35),Z3455,(R (R Z5243 u56 56) u120 120)⟩,⟨⟨(R u24 Z1204 24),Z7742,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u109 Z2411 109),Z3800,(R (R Z5577 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z6768,Z141,Z141⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z2679 u120 120) u124 124),Z4531⟩,⟨⟨Z551,(R Z7015 u64 64),Z551,Z551⟩,Z1974,(R u45 (R u29 Z3115 29) 45),(R Z4859 u72 72)⟩,⟨⟨Z986,(R Z7500 u64 64),Z986,Z986⟩,Z2238,Z3503,Z5317⟩,⟨⟨Z1360,(R Z7802 u64 64),Z1360,Z1360⟩,(R u80 Z2474 80),Z3873,(R (R Z5648 u56 56) u120 120)⟩⟩,⟨⟨⟨Z261,Z6813,Z261,Z261⟩,Z1818,(R (R Z2812 u39 39) u56 56),Z4619⟩,⟨⟨(R u12 Z580 12),Z7146,(R u12 Z580 12),(R u12 Z580 12)⟩,Z2043,(R (R Z3261 u95 95) u125 125),Z5089⟩,⟨⟨(R u24 Z1008 24),(R Z7563 u64 64),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u45 Z2297 45),Z3620,Z5429⟩,⟨⟨(R (R Z1412 u89 89) u95 95),(R Z7851 u64 64),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,(R u113 Z2510 113),(R Z4003 u72 72),Z5724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16808 ok16808)
