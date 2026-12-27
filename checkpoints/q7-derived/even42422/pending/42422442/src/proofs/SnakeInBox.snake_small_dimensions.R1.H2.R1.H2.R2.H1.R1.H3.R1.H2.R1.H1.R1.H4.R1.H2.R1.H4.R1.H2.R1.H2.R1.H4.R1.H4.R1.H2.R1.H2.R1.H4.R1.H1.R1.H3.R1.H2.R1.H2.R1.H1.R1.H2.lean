import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s40438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 105565330604086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 101165472202808) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1071946878650204196) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111941) (lf 3162479) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062952877763625100) (lf 7527055295275178770462) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 7674584199774221926408) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 1153056756886061112) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626131) (lf 774711505823563816) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 9371810776238875213870) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309182611) (lf 1153012773467504652) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 1153056760509939822) (lf 1990771) (lf 1990771))) (node (node (lf 86441664369572064459407374) (lf 100066027552796) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717107974313) (lf 1098963530625744908) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826911) (lf 1108004265522020372) (lf 1826911) (lf 1826911)) (lf 1148553160883421374))) (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 13422461000) (lf 57728185999397) (lf 57728185999397)) (node (lf 55531042086981) (lf 14496784454) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986864231) (lf 140751985213476) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 6641602578033813061672) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 972878683709046792) (lf 130306155323533) (lf 130306155323533)) (node (lf 110621361578709332567834670) (lf 1153049061109858372) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 47832447049751) (lf 918841537910636588) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508503) (lf 918834385179476022) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881943) (lf 9076861010750892507148) (lf 122610110881943) (lf 122610110881943)) (lf 8523800663)) (node (node (lf 15033958556) (lf 112160789856286) (lf 15033958556) (lf 15033958556)) (node (lf 1548459) (lf 738675560972320788) (lf 1548459) (lf 1548459)) (node (lf 17114587295) (lf 9076545764274534137878) (lf 17114587295) (lf 17114587295)) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 828755251310133384) (lf 139652339056726) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12027736550504384708614) (lf 130856380489838) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047028777) (lf 8560226090190170095654) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828892453707914) (lf 12080930868) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583834157) (lf 8855337967672552390696) (lf 7583834157) (lf 7583834157)) (node (lf 130856783577290) (lf 140746615734280) (lf 130856783577290) (lf 130856783577290)) (node (lf 140203773452463) (lf 140753863868486) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825393685) (lf 819754099167117364) (lf 3825393685) (lf 3825393685)) (node (lf 100617327796375) (lf 1144046255204073556) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 1153011674090078222) (lf 778333) (lf 778333)) (lf 1144050110474928310)) (node (node (lf 95119098552453) (lf 131952670539816) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559221) (lf 85222218055702) (lf 12953559221) (lf 12953559221)) (node (lf 17248821457) (lf 9076861016248450646038) (lf 17248821457) (lf 17248821457)) (lf 3162383))) (node (node (node (lf 4764852231) (lf 3440993) (lf 4764852231) (lf 4764852231)) (node (lf 3020251173) (lf 7379508363183486566428) (lf 3020251173) (lf 3020251173)) (node (lf 119310502109321) (lf 972855593964519432) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 118759604404280) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 8855337969871575646252) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078755400) (lf 6051171644292049518604) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107241) (lf 1062977069904658536) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10478164980977407000588) (lf 963880284506996808) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 3825655861) (lf 1098963530357309448) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 7674584206371291693076) (lf 1728667) (lf 1728667)) (lf 140753864851644)) (node (node (lf 88859811120682653817520134) (lf 109962840309806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309023) (lf 1071946881670430756) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 8560118002699601379364) (lf 1892515) (lf 1892515)) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 117659958689846) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559295) (lf 1071957876786708536) (lf 17248559295) (lf 17248559295)) (node (lf 15638241445) (lf 972891879727824932) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812293645844612) (lf 3457393) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3154436111) (lf 7527091324072197799966) (lf 3154436111) (lf 3154436111)) (node (lf 1679437) (lf 9002749773083725561864) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 1107993268392083524) (lf 16175177933) (lf 16175177933))) (node (node (lf 98966516703378) (lf 819747494782369827) (lf 98966516703378) (lf 98966516703378)) (node (lf 134702591025301) (lf 7896125293534955274286) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544200348022960848916) (lf 9076626823570268815372) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16443662515)) (node (node (lf 12819095695) (lf 10469670940) (lf 12819095695) (lf 12819095695)) (node (lf 105565532897460) (lf 698140415144149006) (lf 105565532897460) (lf 105565532897460)) (node (lf 8523604055) (lf 1153052356423565332) (lf 8523604055) (lf 8523604055)) (lf 141304358904033))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 139651399532616) (lf 7046766601) (lf 7046766601)) (node (lf 97926681115943859833552900) (lf 134150821412934) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 9076861023945032040484) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797112474035109892) (lf 3539327) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1071952929991475342) (lf 774711500521963560) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117504253868195217548) (lf 7674728314962298044424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194347) (lf 1044949469739221062) (lf 16175194347) (lf 16175194347))) (node (node (lf 118209782145171) (lf 1080971124496269356) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 7896125303430559924288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917878962176150) (lf 972859992413749262) (lf 999917878962176150) (lf 999917878962176150)) (lf 113039213249465437307715638)) (node (node (lf 417827) (lf 131951999451166) (lf 417827) (lf 417827)) (node (lf 1564827) (lf 85222083837972) (lf 1564827) (lf 1564827)) (node (lf 193520556818524) (lf 8560117995003019984918) (lf 193520556818524) (lf 193520556818524)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468488) (lf 7084261378811794538524) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 40136939708425) (lf 1108013062084804712) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 1153049059096592422) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961448981879698046982) (lf 12886237248) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1369155862459154472) (lf 7379481350381815316524) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 130856783577230) (lf 9076734907762302648328) (lf 130856783577230) (lf 130856783577230)) (node (lf 1974385) (lf 1098997070293794896) (lf 1974385) (lf 1974385))) (node (node (lf 153935386165268) (lf 900827140072210486) (lf 153935386165268) (lf 153935386165268)) (node (lf 135802505322663) (lf 698139315229851656) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007711) (lf 118756785831950) (lf 1007711) (lf 1007711)) (lf 7986815033)) (node (node (lf 125905424130181) (lf 100067101294636) (lf 125905424130181) (lf 125905424130181)) (node (lf 12685058221) (lf 1071941933532561430) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 1153056754604359702) (lf 827427) (lf 827427)) (lf 3375385))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 8855301932278463594524) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 666607516339306504) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 972891881070002232) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 878297595318222876) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 8855355984270085161004) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206729) (lf 7231790286609372577804) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074449) (lf 1108015265201700972) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10537312397) (lf 112163272949836) (lf 10537312397) (lf 10537312397)) (node (lf 3825655849) (lf 698139315498287116) (lf 3825655849) (lf 3825655849)) (node (lf 6510321749) (lf 9076545763175022510100) (lf 6510321749) (lf 6510321749)) (lf 2089087)) (node (node (lf 127005338443943) (lf 123156980039726) (lf 127005338443943) (lf 127005338443943)) (node (lf 8523341855) (lf 828753601303609382) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 882795691616272420) (lf 1990851) (lf 1990851)) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 109964048269376) (lf 7046766631) (lf 7046766631)) (node (lf 1153027620231151800) (lf 118760410406980) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 9002947946860493013028) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885804043) (lf 3408249) (lf 2885804043) (lf 2885804043)) (node (lf 7449468943) (lf 8855301933377975222302) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162573) (lf 7674593206973476683784) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676909) (lf 8707800059272789360708) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 878297596391964716) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 7379517383576880857140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 140746884169740) (lf 1761367) (lf 1761367)) (lf 1108019665060905138)) (node (node (lf 15100797085) (lf 139648446742556) (lf 15100797085) (lf 15100797085)) (node (lf 516157) (lf 882790748645785614) (lf 516157) (lf 516157)) (node (lf 1843423) (lf 6789140491931134230550) (lf 1843423) (lf 1843423)) (lf 17248952513))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 131955086458956) (lf 128104447402149) (lf 128104447402149)) (node (lf 918844288368394372) (lf 1044949473161969744) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257831) (lf 8560118003799113007142) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835723) (lf 10940039198) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154485289) (lf 810740297540993064) (lf 3154485289) (lf 3154485289)) (node (lf 8707854109071898083468) (lf 1153029265873731592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 127557845188678) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145159) (lf 864786796906020910) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957927) (lf 8855401031261475225664) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 7231862345302922264590) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140204310323415)) (node (node (lf 1466531) (lf 98967321215016) (lf 1466531) (lf 1466531)) (node (lf 855787295240175770) (lf 1062934734143586324) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101321433) (lf 1153029266813255702) (lf 15101321433) (lf 15101321433)) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 6641584557038233780252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 1108015261108060268) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 882806686732550200) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938911371) (lf 13691805772) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 1071975467697684488) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 1153049061915164752) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 237595) (lf 1008906383028650038) (lf 237595) (lf 237595)) (node (lf 9076653869361651925142) (lf 828747552714588168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 140751985033230) (lf 1827037) (lf 1827037)) (lf 206716105719864)) (node (node (lf 8412526040113757855906) (lf 11543412780) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548461) (lf 882795697320525860) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 7674593222366639472676) (lf 1892581) (lf 1892581)) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3228009) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 7896125283639350624284) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249731208) (lf 8781316786604770230280) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 1044953873154637880) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 89620667334684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 7896026214343152943150) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132506252353741) (lf 6125057699778824273932) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347153) (lf 9076861061328427384936) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14832345229) (lf 1144031966183538774) (lf 14832345229) (lf 14832345229)) (node (lf 3825639465) (lf 828747552983023628) (lf 3825639465) (lf 3825639465)) (node (lf 6241820701) (lf 1153022669609173012) (lf 6241820701) (lf 6241820701)) (lf 14093884496544365527102)) (node (node (lf 100617059360903) (lf 105565196386356) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114341567) (lf 118758397141030) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 8781532974780047196196) (lf 7315726437) (lf 7315726437)) (lf 3309863)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 123158187999296) (lf 3825541157) (lf 3825541157)) (node (lf 1663171) (lf 1098986071620747332) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1062968270321975332) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 1144001175227105310) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082829) (lf 1153012773199069192) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 1044953873959944260) (lf 1957999) (lf 1957999))) (node (node (lf 5838725143) (lf 864785697394393132) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424645268) (lf 900818887158333492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672278) (lf 8781587004781436207116) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16443547829)) (node (node (lf 15033680028) (lf 98966650126366) (lf 15033680028) (lf 15033680028)) (node (lf 417835) (lf 1062934733740933134) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 8560027923010472411158) (lf 17114587351) (lf 17114587351)) (lf 3162371))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 101716168319113) (lf 16107044948) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736550504451858498) (lf 1107999867945271376) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1108016365787996326) (lf 1153029267886997542) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 112711552966797) (lf 11544059948) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583686697) (lf 864783493069537320) (lf 7583686697) (lf 7583686697)) (node (lf 14966988943) (lf 1062924286098456584) (lf 14966988943) (lf 14966988943)) (node (lf 17114718443) (lf 17181638726) (lf 17114718443) (lf 17114718443))) (node (node (lf 963870385950048390) (lf 1008901984982138926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091735) (lf 1080976068271833164) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034163414) (lf 8560027918612425900046) (lf 15034163414) (lf 15034163414)) (lf 1144050111280365782)) (node (node (lf 88255274378863047984037892) (lf 112161460944936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575901) (lf 738675561106538518) (lf 4362575901) (lf 4362575901)) (node (lf 17248821469) (lf 1153035863883120662) (lf 17248821469) (lf 17248821469)) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 7379472334386467536924) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013061) (lf 8707493781512778776584) (lf 119311039013061) (lf 119311039013061)) (node (lf 1049465172316979368) (lf 8707746009480191049784) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671480967) (lf 15033720928) (lf 10671480967) (lf 10671480967)) (node (lf 12282388627) (lf 7527091331768779194412) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791060552) (lf 9076861008551869251592) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7584194665) (lf 1153051260938453072) (lf 7584194665) (lf 7584194665))) (node (node (lf 1269907) (lf 918844280247222307) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 118757658787848) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 7674521155976508391444) (lf 1827027) (lf 1827027)) (lf 17248985309)) (node (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 1044925280483049499) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 7231952429390097743908) (lf 1876131) (lf 1876131)) (lf 3359007))) (node (node (node (lf 4899020807) (lf 3195245) (lf 4899020807) (lf 4899020807)) (node (lf 1062952877763674276) (lf 6346436652957855711262) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 1153003977105915912) (lf 1663051) (lf 1663051)) (node (lf 132507057873101) (lf 1153049060304551992) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3557007381) (lf 878301993499017246) (lf 3557007381) (lf 3557007381)) (node (lf 99517816152213) (lf 7527136368864564609070) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 7674584201973245181964) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587536) (lf 9076870070726705397868) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551816850382935736334) (lf 92369446043676) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362543145) (lf 118757658820620) (lf 4362543145) (lf 4362543145)) (node (lf 15101304989) (lf 140747421040660) (lf 15101304989) (lf 15101304989)) (lf 1153061708850118878)) (node (node (lf 6715398561535624495238) (lf 117659824472116) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819226783) (lf 1098969578946330662) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 936838887815823396) (lf 7315693637) (lf 7315693637)) (lf 3211569))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 109963377180726) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702584) (lf 936849887965347896) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 1098968476817080356) (lf 15906709733) (lf 15906709733))) (node (node (lf 92368171745412) (lf 3244399) (lf 92368171745412) (lf 92368171745412)) (node (lf 1433647) (lf 783713202218582046) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 972867688592605192) (lf 1925323) (lf 1925323)) (node (lf 16175177957) (lf 936856480001867844) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516339626117) (lf 878296496611885096) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859493557) (lf 8855337970971087274030) (lf 134702859493557) (lf 134702859493557)) (node (lf 1089988771729391762) (lf 7231952416195958210572) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7986913395)) (node (node (lf 10671546511) (lf 105563585773596) (lf 10671546511) (lf 10671546511)) (node (lf 106115288719529) (lf 1107970729880502284) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338135) (lf 140751985082388) (lf 6510338135) (lf 6510338135)) (lf 17249067249))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 117661166649416) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926090784102505085681668) (lf 127553751547974) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927751) (lf 8707908128071660404772) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957888523) (lf 3408255) (lf 24740957888523) (lf 24740957888523)) (node (lf 131404458745999) (lf 7084324435803647606824) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629957) (lf 8560117987306438590472) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503521126143666995246) (lf 9076861041537218084932) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 84023517546408279781031942) (lf 963877534184423468) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 1144014369366638646) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 6051198666989325418510) (lf 135804250415255) (lf 135804250415255)) (lf 8523800631)) (node (node (lf 303139) (lf 10603888670) (lf 303139) (lf 303139)) (node (lf 1548443) (lf 747682760227078164) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 1153012774138593302) (lf 1843297) (lf 1843297)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468516) (lf 131956428636256) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1646665) (lf 1062977065811017832) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 8707800042780114944038) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7527046286980775231620) (lf 13087703092) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583834153) (lf 9371846801737359360040) (lf 7583834153) (lf 7583834153)) (node (lf 122059750981774) (lf 972891877848776712) (lf 122059750981774) (lf 122059750981774)) (node (lf 16040911023) (lf 140753998102598) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825393673) (lf 1008905283517022260) (lf 3825393673) (lf 3825393673)) (node (lf 135801968418983) (lf 85221278965768) (lf 135801968418983) (lf 135801968418983)) (node (lf 761939) (lf 1153012773601722382) (lf 761939) (lf 761939)) (lf 9372058511608756486326)) (node (node (lf 125905692598437) (lf 139649252048936) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559213) (lf 118757658902550) (lf 12953559213) (lf 12953559213)) (node (lf 9445746397716005191888) (lf 1153051257046138902) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211535))) (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (node (lf 3020201997) (lf 7527091322972686172188) (lf 3020201997) (lf 3020201997)) (node (lf 128106595131529) (lf 9002650693891923230728) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 1044936275599605816) (lf 7315742795) (lf 7315742795))) (node (node (lf 1543675923) (lf 17046986878) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 918828887621337132) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 5534689831825006821388) (lf 14027432137) (lf 14027432137)) (node (lf 141303419363565) (lf 1071984269159415912) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10478164998020038606868) (lf 1080973874818842696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362543159) (lf 1107970729612066824) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 8560027921910960783380) (lf 1663131) (lf 1663131)) (lf 140753864720572)) (node (node (lf 88859811120685952352403462) (lf 112161863598126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341879) (lf 1098968479434702884) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 8707691955289546227748) (lf 1990891) (lf 1990891)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 123157516910646) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559225) (lf 1107986671322202139) (lf 12953559225) (lf 12953559225)) (node (lf 16443613413) (lf 8560226089090658467876) (lf 16443613413) (lf 16443613413))) (node (node (lf 109962438189190) (lf 3252619) (lf 109962438189190) (lf 109962438189190)) (node (lf 7449468967) (lf 9371765731446508404766) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 1153011673687425032) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 140750642266180) (lf 16175177901) (lf 16175177901))) (node (node (lf 98966046916740) (lf 918841537642201128) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702859460757) (lf 1080959575597416494) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262509879316) (lf 1153022669072302092) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16577880275)) (node (node (lf 105014031999119) (lf 117658213859356) (lf 105014031999119) (lf 105014031999119)) (node (lf 101717040857256) (lf 738675560569667598) (lf 101717040857256) (lf 101717040857256)) (node (lf 6376054815) (lf 1153055654958497812) (lf 6376054815) (lf 6376054815)) (lf 141304358904001))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 13690896460) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 135250333057094) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 1153052357497307172) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797121270128132100) (lf 107214463729699) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071961176664260750) (lf 783718699776720936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707800064226900869260) (lf 972885280778911752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090799) (lf 1062963868517138502) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488007) (lf 1144008874291871788) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 8855355995265201438784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1153003977508569102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310421719)) (node (node (lf 1351843) (lf 139648580960286) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 936833944576983060) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 9076626829067826954262) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962452104) (lf 711654508668895260) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874311) (lf 140753058881640) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388489) (lf 9076861025044543668262) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1215988393071165446) (lf 13087801408) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1369155863667130408) (lf 7527055302971760164908) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 130856783528078) (lf 1153035862943596552) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856946281) (lf 1108004269548552272) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 153935386165256) (lf 100066497560630) (lf 153935386165256) (lf 153935386165256)) (node (lf 135801968320663) (lf 698140414741495816) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 140747018387470) (lf 680011) (lf 680011)) (lf 7852597305)) (node (node (lf 99517413499013) (lf 105564659515436) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058205) (lf 140747891458070) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 6789149506826970382372) (lf 843843) (lf 843843)) (lf 3408153))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 7527172387765978988572) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 7674512142180183867400) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 8560226100085774745656) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 900805692213190684) (lf 12013723795) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 8855401020266358947884) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948553) (lf 9076464693983683182604) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363537) (lf 140753327816812) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12684861589) (lf 1080976073842098252) (lf 12684861589) (lf 12684861589)) (node (lf 466999) (lf 698140415009931276) (lf 466999) (lf 466999)) (node (lf 6510321741) (lf 1153012774004375572) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902529118)) (node (node (lf 100616656707719) (lf 131953073193006) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575607) (lf 882796796832153638) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 7674728330355460833316) (lf 1990819) (lf 1990819)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 112163071557696) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 1044942876092203076) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 9076734923155465437220) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 7896107270340352737310) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 972868788104249352) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 8781587035567761784900) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080563219) (lf 810742501865848876) (lf 2080563219) (lf 2080563219)) (node (lf 9002857885867424759956) (lf 819754093865517108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65427317907527) (lf 972891878117212172) (lf 65427317907527) (lf 65427317907527)) (lf 2007157)) (node (node (lf 15101075615) (lf 92369580261406) (lf 15101075615) (lf 15101075615)) (node (lf 499763) (lf 85221681184782) (lf 499763) (lf 499763)) (node (lf 17114603743) (lf 738672806958759958) (lf 17114603743) (lf 17114603743)) (lf 17248821441))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335497) (lf 139651667968076) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412634141899923931268) (lf 1062963871671484496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 9076626837863919976486) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 13087522846) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362461229) (lf 8264952085320225423400) (lf 4362461229) (lf 4362461229)) (node (lf 16040730827) (lf 936823494653034504) (lf 16040730827) (lf 16040730827)) (node (lf 17114734831) (lf 129756868476998) (lf 17114734831) (lf 17114734831))) (node (node (lf 819742003734659206) (lf 900827139535339566) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957911) (lf 9371909865326282195008) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509769) (lf 738668408912248846) (lf 123709622509769) (lf 123709622509769)) (lf 140204310323383)) (node (node (lf 1351717) (lf 100066832859176) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 1071941933398343700) (lf 1548349) (lf 1548349)) (node (lf 17248821471) (lf 118757322702870) (lf 17248821471) (lf 17248821471)) (lf 3227913))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 7084306414808068325404) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 1099009161364930670) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 7674728341350577111096) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671480971) (lf 1335380) (lf 10671480971) (lf 10671480971)) (node (lf 12282405043) (lf 810742496564248620) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 140751984984072) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211049) (lf 8781713142954398154832) (lf 7584211049) (lf 7584211049))) (node (node (lf 253979) (lf 1080963977066709046) (lf 253979) (lf 253979)) (node (lf 9076626847213796245654) (lf 882790748243132424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 9076861011850404134926) (lf 1810643) (lf 1810643)) (lf 206715971502136)) (node (node (lf 8412490009117514285188) (lf 117659287601196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548445) (lf 90170355925028) (lf 1548445) (lf 1548445)) (node (lf 1925349) (lf 972868789983297572) (lf 1925349) (lf 1925349)) (lf 3440925))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 8855355975473992138780) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874296242312) (lf 1153002877594271752) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129722466349) (lf 1098997068683182136) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1220629) (lf 756694358199435294) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 8855256906177794457646) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353737) (lf 6789140486433576091660) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314385) (lf 1153051262549065832) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 121506572181645) (lf 1144037461594194016) (lf 121506572181645) (lf 121506572181645)) (node (lf 3825639465) (lf 882790748511567884) (lf 3825639465) (lf 3825639465)) (node (lf 6241755165) (lf 972885281584218132) (lf 6241755165) (lf 6241755165)) (lf 115457101795695841518534718)) (node (node (lf 127005875364007) (lf 109963242962996) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 1044926383417786406) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 9002893903664964468772) (lf 7852597349) (lf 7852597349)) (lf 3326247)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 2751766537) (lf 131954281152576) (lf 2751766537) (lf 2751766537)) (node (lf 1728707) (lf 1107993270875504708) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1071975469576732708) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 9371909846634584522782) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 7231952413996934955016) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574827) (lf 1062968272469459012) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5838921751) (lf 900827139401121836) (lf 5838921751) (lf 5838921751)) (node (lf 1499191) (lf 8855337974269622157364) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 1153035863212032012) (lf 135804250415315) (lf 135804250415315)) (lf 134706416615604)) (node (node (lf 123158188507292) (lf 100066161770526) (lf 123158188507292) (lf 123158188507292)) (node (lf 94905178124558540946620442) (lf 1071941932995690510) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14967038111) (lf 9076536757075279380502) (lf 14967038111) (lf 14967038111)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160357) (lf 17046683732) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027664485213765386246) (lf 140751448268880) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908841) (lf 118758396444710) (lf 1908841) (lf 1908841))) (node (node (lf 774704907278172292) (lf 13087637548) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583834159) (lf 7896071247040891846696) (lf 7583834159) (lf 7583834159)) (node (lf 16040730767) (lf 1071931485487415304) (lf 16040730767) (lf 16040730767)) (node (lf 140203773485231) (lf 140753058463814) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870386419851398) (lf 1080959579020197934) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107859607) (lf 1144026463994544204) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564376776) (lf 8781388847497343172622) (lf 14564376776) (lf 14564376776)) (lf 1144050111280365750)) (node (node (lf 88255274414891845003001860) (lf 11274977320) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 747682760361295894) (lf 4094074925) (lf 4094074925)) (node (lf 141302345441489) (lf 1108004265656238102) (lf 141302345441489) (lf 141302345441489)) (lf 3195149))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 7527046286976412385308) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 5460875831733246869512) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110232232) (lf 8781532985775163473976) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11745222791) (lf 15033983072) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 7527136367765052981292) (lf 16308953267) (lf 16308953267)) (node (lf 1513271052884082760) (lf 9003083039456151584776) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7584194641) (lf 1153052360450097232) (lf 7584194641) (lf 7584194641))) (node (node (lf 1269899) (lf 918844288233209928) (lf 1269899) (lf 1269899)) (node (lf 35737953558581) (lf 1044920334828765192) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 972859992816402452) (lf 1827019) (lf 1827019)) (lf 17248919773)) (node (node (lf 30239724216359) (lf 98967723868206) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592287) (lf 1044925283906158628) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 828752496087728164) (lf 1925351) (lf 1925351)) (lf 3408159))) (node (node (node (lf 4899282953) (lf 3244397) (lf 4899282953) (lf 4899282953)) (node (lf 1062944631225090188) (lf 7527046288075924013086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12175328511995280900106) (lf 6125057697579801018376) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057873069) (lf 9076861034940148318264) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5704491029) (lf 900827138461597726) (lf 5704491029) (lf 5704491029)) (node (lf 134702322573477) (lf 864786791604420654) (lf 134702322573477) (lf 134702322573477)) (node (lf 5704933395) (lf 972867688861040652) (lf 5704933395) (lf 5704933395)) (node (lf 1153054011731837136) (lf 1153052362329145452) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10551960965571011592206) (lf 94568469331996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 532537) (lf 1044920335097200652) (lf 532537) (lf 532537)) (node (lf 1810637) (lf 972891878654083092) (lf 1810637) (lf 1810637)) (lf 1153061708850118846)) (node (node (lf 8486322024707362447522) (lf 123157382692916) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17114325167) (lf 1107976778201088038) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 118758262226980) (lf 7315693605) (lf 7315693605)) (lf 3244337))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 112162400469046) (lf 2751782949) (lf 2751782949)) (node (lf 12953575609) (lf 1044936279022436408) (lf 12953575609) (lf 12953575609)) (node (lf 16443580645) (lf 1107975676206039076) (lf 16443580645) (lf 16443580645))) (node (node (lf 109960357789828) (lf 3285391) (lf 109960357789828) (lf 109960357789828)) (node (lf 3154468903) (lf 9371729702649489375262) (lf 3154468903) (lf 3154468903)) (node (lf 1663115) (lf 8560027915313891016712) (lf 1663115) (lf 1663115)) (node (lf 132507057823949) (lf 118760409710660) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 810733704834072708) (lf 783718697226534947) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973625493) (lf 9371846805035894243374) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 7674674273965792755724) (lf 64327135043605) (lf 64327135043605)) (lf 16577896691)) (node (node (lf 12819095703) (lf 109961632350236) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703145) (lf 140747891376140) (lf 106115288703145) (lf 106115288703145)) (node (lf 8523620447) (lf 1153049057888632852) (lf 8523620447) (lf 8523620447)) (lf 17249067233))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541129) (lf 123158724870216) (lf 3825541129) (lf 3825541129)) (node (lf 97926681079912863791333380) (lf 129752774836294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 9076843009546522525732) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780147877691534) (lf 7379472340983537303592) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 1153022668803866632) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584177088541540398) (lf 1153052359644790852) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 100615985488019) (lf 1008900885470511148) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 9371954895824997842998) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 972858892902105102) (lf 135804116164759) (lf 135804116164759)) (lf 7986667575)) (node (node (lf 319523) (lf 117658348077086) (lf 319523) (lf 319523)) (node (lf 1564851) (lf 828747553519894548) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 7674674279463350894614) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 139653010145376) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120453701) (lf 1071984265065775208) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404873) (lf 1153035864956862502) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828892453707908) (lf 12215148598) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369129474180087848) (lf 7896125290236420390952) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 130855844003982) (lf 8560226073697495678984) (lf 130855844003982) (lf 130855844003982)) (node (lf 17114718383) (lf 1044953874765250640) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825377289) (lf 1080962877555081268) (lf 3825377289) (lf 3825377289)) (node (lf 135801968418967) (lf 698134917183275016) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007709) (lf 1153022669206519822) (lf 1007709) (lf 1007709)) (lf 7986913385)) (node (node (lf 99517145063557) (lf 95669054717996) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559197) (lf 1044920335768289302) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 1153052356557783062) (lf 843877) (lf 843877)) (lf 3244303))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (node (lf 7315234853) (lf 819740899725983772) (lf 7315234853) (lf 7315234853)) (node (lf 128107668971721) (lf 6051198663690790535176) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960235) (lf 1071957873766481976) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 17047249022) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 7896125292435443646508) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206733) (lf 6124985642184786214924) (lf 15101206733) (lf 15101206733)) (node (lf 132507192107217) (lf 140753059381352) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10478164998020038606860) (lf 1144024269602144328) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362543159) (lf 140747891343368) (lf 4362543159) (lf 4362543159)) (node (lf 999920077649821850) (lf 1153011674492731412) (lf 999920077649821850) (lf 999920077649821850)) (lf 140753327849660)) (node (node (lf 100617059377319) (lf 11677630510) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228243487) (lf 1107975678689460260) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 9076626836764408348708) (lf 1925315) (lf 1925315)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 131953610063926) (lf 3825541159) (lf 3825541159)) (node (lf 141300197728441) (lf 107762541969476) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 8707800041680603316260) (lf 15906676933) (lf 15906676933))) (node (node (lf 109962438189188) (lf 3309943) (lf 109962438189188) (lf 109962438189188)) (node (lf 4228243471) (lf 7527136360068471586846) (lf 4228243471) (lf 4228243471)) (node (lf 59928820162629) (lf 6789149491433807593480) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 972891881875308612) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 810733704834072708) (lf 107213658685480) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702322458773) (lf 1144009971320127534) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308434414017740820) (lf 972885281047347212) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16577880243)) (node (node (lf 8191210140077751713934) (lf 123155772080156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565532897448) (lf 747682759824424974) (lf 105565532897448) (lf 105565532897448)) (node (lf 8523603999) (lf 1153056754470141972) (lf 8523603999) (lf 8523603999)) (lf 141304358772929))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 101716168335525) (lf 117661435084876) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907571875973) (lf 17181139014) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 7231952430489609371686) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 10940022812) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 7084360464600666636328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898132620) (lf 8560172030501967134728) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735783) (lf 1107999865461932102) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118208171532423) (lf 810743601377476654) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104703966975552176150) (lf 9371864829330008408128) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108004270019068054) (lf 6125057700878335901710) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 140204310421687)) (node (node (lf 1368227) (lf 94569274638376) (lf 1368227) (lf 1368227)) (node (lf 1466523) (lf 118757658886164) (lf 1466523) (lf 1466523)) (node (lf 193520556818512) (lf 1153022669743390742) (lf 193520556818512) (lf 193520556818512)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 8855148809891132719132) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 1071986464089030764) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388457) (lf 1153052357631524902) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1215997189164187654) (lf 13423108168) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1369155863667114024) (lf 783720898799976492) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1712209) (lf 1044953869933412360) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 140751985573968) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 153935386148872) (lf 107214598209590) (lf 153935386148872) (lf 153935386148872)) (node (lf 7010591510958326464662) (lf 738675560167014408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679963) (lf 1153035863346249742) (lf 679963) (lf 679963)) (lf 206716105818168)) (node (node (lf 125906229502117) (lf 109962706092076) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548469) (lf 747687708499165220) (lf 1548469) (lf 1548469)) (node (lf 843811) (lf 7231871364596804927524) (lf 843811) (lf 843811)) (lf 3424537))) (node (node (node (lf 11208302727) (lf 3178857) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 900805693018800156) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874766045380) (lf 972858892499451912) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16040943787) (lf 8707800052675719594040) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 900827138327379996) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 810743596075876398) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16175079633) (lf 1153002877862707212) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347177) (lf 140753462034542) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14832345237) (lf 139648916504660) (lf 14832345237) (lf 14832345237)) (node (lf 4362543157) (lf 738675560435449868) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 7674674278363839266836) (lf 6510321693) (lf 6510321693)) (lf 14093884496544902529086)) (node (node (lf 127005875314855) (lf 139649654702126) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575599) (lf 91269867552806) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 972885282657959972) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 12885590080) (lf 57728185999399) (lf 57728185999399)) (node (lf 581699) (lf 1062957274601717828) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1153035864822644772) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 918821191039942686) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 8560036922513145774088) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906480301) (lf 9076734940747651481668) (lf 15906480301) (lf 15906480301))) (node (node (lf 2080563207) (lf 810742495423397932) (lf 2080563207) (lf 2080563207)) (node (lf 9002839869819446395028) (lf 7527136372163099492404) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 8560226075896518934540) (lf 65426780905495) (lf 65426780905495)) (lf 7852433461)) (node (node (lf 15101075613) (lf 94568603549726) (lf 15101075613) (lf 15101075613)) (node (lf 1007677) (lf 936833944174329870) (lf 1007677) (lf 1007677)) (node (lf 15101321375) (lf 7674584207470803320854) (lf 15101321375) (lf 15101321375)) (lf 141303419248833))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 14362001492) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026930679425286276) (lf 1071971070926241872) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 1153022670817132582) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 11275624488) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583686701) (lf 7379517376979811090472) (lf 7583686701) (lf 7583686701)) (node (lf 14027415695) (lf 118756383178760) (lf 14027415695) (lf 14027415695)) (node (lf 140203907735727) (lf 130856380121158) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963857191810515078) (lf 918841538044854318) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135802102669491) (lf 918844280784126024) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159866687688) (lf 7674584203072756809742) (lf 123159866687688) (lf 123159866687688)) (lf 140204310192311)) (node (node (lf 29140078370853) (lf 105564391079976) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 1107970730417373204) (lf 4362575925) (lf 4362575925)) (node (lf 15101305049) (lf 140747555258390) (lf 15101305049) (lf 15101305049)) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 7527028272577902870556) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 1108016360619688046) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461608) (lf 972885284000137272) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11745222795) (lf 1597524) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 8855247897879028072492) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 1153049057083326472) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211025) (lf 9003074071839315427408) (lf 7584211025) (lf 7584211025))) (node (node (lf 1286299) (lf 1144021519950659638) (lf 1286299) (lf 1286299)) (node (lf 9076653869361651826838) (lf 85221278531592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 1153052356020912142) (lf 1810635) (lf 1810635)) (lf 1040507)) (node (node (lf 8412526037914533249156) (lf 123156845821996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 936838892849070116) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 8560036937906308562980) (lf 1990885) (lf 1990885)) (lf 3490077))) (node (node (node (lf 747680011046158471) (lf 3342697) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 130303739076749) (lf 9371864809538799108124) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874766045320) (lf 7674521149379438624776) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 110016382146554406048989228) (lf 1108004267937939512) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1946329107) (lf 774708756708950046) (lf 1946329107) (lf 1946329107)) (node (lf 101716973740181) (lf 9371765740242601426990) (lf 101716973740181) (lf 101716973740181)) (node (lf 1080987069898653896) (lf 7231862344203410636812) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9445818464107210014928) (lf 1153052362060709992) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8117414155484147122316) (lf 1144046257687216240) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 466997) (lf 85221546967052) (lf 466997) (lf 466997)) (node (lf 15101305037) (lf 1153029266679037972) (lf 15101305037) (lf 15101305037)) (lf 141304358953199)) (node (node (lf 127005338427527) (lf 112162266251316) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819292319) (lf 1062940781927301158) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 9076680879959936892964) (lf 7047258181) (lf 7047258181)) (lf 3195179)))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 139650862661696) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 140750642962500) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1098997067341004836) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 105015105872015) (lf 9372026940224896368670) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323589) (lf 828737102924939272) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574767) (lf 1108004268743245892) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47830836371475) (lf 918828887084204067) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772698647) (lf 7896125296833490157620) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 1062968268711362572) (lf 119311441748119) (lf 119311441748119)) (lf 2023543)) (node (node (lf 123158188507292) (lf 105563719991326) (lf 123158188507292) (lf 123158188507292)) (node (lf 1564861) (lf 1098963530759962638) (lf 1564861) (lf 1564861)) (node (lf 2089183) (lf 1153011674626949142) (lf 2089183) (lf 2089183)) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3162443) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 123159664394326) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027736542807803314182) (lf 127557845606504) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584161865) (lf 1044926379994955814) (lf 7584161865) (lf 7584161865))) (node (node (lf 918820095354028164) (lf 11678277678) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362444841) (lf 7527172394363048755240) (lf 4362444841) (lf 4362444841)) (node (lf 16040681615) (lf 1098953083654291464) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 1108015258624950342) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026205551422750854) (lf 1080971124630487086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 8855401037858544992332) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687688) (lf 9002749776382260445198) (lf 123159866687688) (lf 123159866687688)) (lf 1144050111280234678)) (node (node (lf 88255274414894044026257412) (lf 117659019165736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 828747553654112278) (lf 4094074909) (lf 4094074909)) (node (lf 15101272273) (lf 140751985098774) (lf 15101272273) (lf 15101272273)) (lf 3244301))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 7084333436405832597532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 6051171642093026263048) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992018976014504) (lf 1153029269094957112) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11745353871) (lf 16107044899) (lf 11745353871) (lf 11745353871)) (node (lf 16308920467) (lf 7527172396562072010796) (lf 16308920467) (lf 16308920467)) (node (lf 1513271053890756684) (lf 1153052355618258952) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7584161873) (lf 1153055658985029712) (lf 7584161873) (lf 7584161873))) (node (node (lf 1286173) (lf 109964249694280) (lf 1286173) (lf 1286173)) (node (lf 31339772813353) (lf 1062934733338279944) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826971) (lf 1153003977911222292) (lf 1826971) (lf 1826971)) (lf 16443613373)) (node (node (lf 88858040197222780681601030) (lf 100067235512366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8523358271) (lf 1044925281758674980) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 7674674287159932289060) (lf 1990887) (lf 1990887)) (lf 3440927))) (node (node (node (lf 9740205152082650513412) (lf 3309933) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062952877763674252) (lf 9371720695450234617886) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679563) (lf 6789140484234552836104) (lf 1679563) (lf 1679563)) (node (lf 15906726093) (lf 1153051259327840312) (lf 15906726093) (lf 15906726093))) (node (node (lf 5704687637) (lf 963877533244899358) (lf 5704687637) (lf 5704687637)) (node (lf 134702322573461) (lf 7896071250339426730030) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 8560027917512914272268) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731804368) (lf 9076897092324469669996) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10551960982613777399830) (lf 95667980976156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 466985) (lf 1062934733606715404) (lf 466985) (lf 466985)) (node (lf 14832738461) (lf 1153035863748902932) (lf 14832738461) (lf 14832738461)) (lf 1153061708849987774)) (node (node (lf 8486285992611741450374) (lf 131953475846196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 140748629696550) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 1044925280483328036) (lf 7852564549) (lf 7852564549)) (lf 3309873))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 12214501430) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197744825) (lf 1062950677531951160) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 140748494782500) (lf 15638241477) (lf 15638241477))) (node (node (lf 900812293645844612) (lf 3342703) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3154468879) (lf 7527082316872943042590) (lf 3154468879) (lf 3154468879)) (node (lf 15772246155) (lf 8781388844198808289288) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823917) (lf 1044942872669372484) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 85771907383428) (lf 783718705078321192) (lf 85771907383428) (lf 85771907383428)) (node (lf 134702591025317) (lf 918829987132964910) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879364) (lf 8707691942095406694412) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16443662547)) (node (node (lf 14966579351) (lf 112160655638556) (lf 14966579351) (lf 14966579351)) (node (lf 864792845495992488) (lf 140746884603916) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338079) (lf 9076861015148939018260) (lf 6510338079) (lf 6510338079)) (lf 17249067201))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 7046897705) (lf 131954818023496) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 130852286480454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 1153049058962374692) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887652997285959254020) (lf 3506559) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260774) (lf 7527046293573482151976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132676) (lf 882780298453483528) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735787) (lf 118761215098950) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118208171532435) (lf 1080958479508570156) (lf 118208171532435) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 918839882737614912) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568621101266) (lf 6051207674188580175886) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 69826975031351)) (node (node (lf 352291) (lf 123155906297886) (lf 352291) (lf 352291)) (node (lf 1564843) (lf 882790749048438804) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348688) (lf 972878684648570902) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 139654083887216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 1099005862830047336) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404841) (lf 140751985229862) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 13087719478) (lf 1171471) (lf 1171471)) (node (lf 11216124835161132335144) (lf 6641611587432091074604) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1071978771065159822) (lf 8707800026287440527368) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9372026984762366017710) (lf 1062968273274765392) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 153933104447496) (lf 1144013272338382900) (lf 153933104447496) (lf 153933104447496)) (node (lf 105015642742935) (lf 698136016694919176) (lf 105015642742935) (lf 105015642742935)) (node (lf 778323) (lf 1153029266276384782) (lf 778323) (lf 778323)) (lf 7986913337)) (node (node (lf 125906229469349) (lf 98967589650476) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581245) (lf 1062934734277804054) (lf 1581245) (lf 1581245)) (node (lf 876645) (lf 1153055655092715542) (lf 876645) (lf 876645)) (lf 3277079))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 7527136358968959959068) (lf 7315234829) (lf 7315234829)) (node (lf 119311039013001) (lf 6124985639985762959368) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 140749836959800) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 878294296783290396) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 8265060173910305767468) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948557) (lf 6789068428839538032652) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363561) (lf 1071986468182671468) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 85837127663780156267462668) (lf 112155823800355) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825655849) (lf 698136016963354636) (lf 3825655849) (lf 3825655849)) (node (lf 1810525) (lf 7674593213570546450452) (lf 1810525) (lf 1810525)) (lf 134156258083004)) (node (node (lf 96218610196615) (lf 117659421818926) (lf 96218610196615) (lf 96218610196615)) (node (lf 8523341871) (lf 140748495478820) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 1153022670682914852) (lf 1925283) (lf 1925283)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 139650191573046) (lf 2751782921) (lf 2751782921)) (node (lf 17248559289) (lf 936856485035114564) (lf 17248559289) (lf 17248559289)) (node (lf 15906676901) (lf 8781587017975575740452) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 7449600047) (lf 864777995511398430) (lf 7449600047) (lf 7449600047)) (node (lf 44535388872717) (lf 747672309632122888) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 8560226106682844512324) (lf 15906676941) (lf 15906676941))) (node (node (lf 98966516703364) (lf 783720904101576748) (lf 98966516703364) (lf 98966516703364)) (node (lf 6936804533563976614036) (lf 7084369478396991160372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509764628) (lf 118756651614220) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16309182643)) (node (node (lf 12953313437) (lf 131951865233436) (lf 12953313437) (lf 12953313437)) (node (lf 105565532881064) (lf 828747553117241358) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101321431) (lf 6125057705276382412822) (lf 15101321431) (lf 15101321431)) (lf 17248952545))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 123158993305676) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026932878649893058) (lf 118761215713360) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577798375) (lf 972878685722312742) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 13087506460) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 7527082322370501181480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 9076680864566774104072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 140751447654470) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782210711) (lf 819750800632234030) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407757334) (lf 1080969471202066496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568621101206) (lf 6789140487533087719438) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 135805995245751)) (node (node (lf 1400995) (lf 95668786282536) (lf 1400995) (lf 1400995)) (node (lf 1400987) (lf 1044920335634071572) (lf 1400987) (lf 1400987)) (node (lf 193520556802128) (lf 972885281718435862) (lf 193520556802128) (lf 193520556802128)) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 9371657643955939688476) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 1099008061853302892) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 1153056755678101542) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1215997190170861574) (lf 13423370312) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466419) (lf 7379508371979579588652) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 1062968268442927112) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211053) (lf 8707908152260916215888) (lf 7584211053) (lf 7584211053))) (node (node (lf 1269787) (lf 963877534855512118) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 747682759421771784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 1044953870336065550) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1693418338862825528)) (node (node (lf 6641602578041397330052) (lf 112161729380396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12684992669) (lf 828752501791981604) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 747687702794911780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389))) (node (node (node (lf 10134610055) (lf 3211625) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125901) (lf 918820091528314908) (lf 130303739125901) (lf 130303739125901)) (node (lf 972891882211803272) (lf 8707529810309797806088) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1071986469458493610) (lf 1153035866164822072) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14161436819) (lf 918841536836894748) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 819750795330633774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 1153003977374351372) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 140753998905462) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12684861581) (lf 139651063988308) (lf 12684861581) (lf 12684861581)) (node (lf 4362543157) (lf 747682759690207244) (lf 4362543157) (lf 4362543157)) (node (lf 6241820749) (lf 972878684514353172) (lf 6241820749) (lf 6241820749)) (lf 14093884496544902398014)) (node (node (lf 127004935774343) (lf 100067638165556) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575583) (lf 936839992360697894) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 8560172045895129923620) (lf 1876069) (lf 1876069)) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 117660629778496) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 1071964473856475204) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1044953871812460580) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 1080950779504394270) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323595) (lf 9002758780282980319240) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855504637150434525356) (lf 1153035866970128452) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3691241495) (lf 819749701120606252) (lf 3691241495) (lf 3691241495)) (node (lf 9002857884217955877012) (lf 7527172400960118521908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672326) (lf 8707800028486463782924) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16443662517)) (node (node (lf 12886196380) (lf 95668115193886) (lf 12886196380) (lf 12886196380)) (node (lf 516147) (lf 1044920335231418382) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 972867689532129302) (lf 1827031) (lf 1827031)) (lf 1157564758318907584))) (node (node (node (lf 2483200005) (lf 3260743) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 15033172052) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026932878448541828) (lf 1098992668690514000) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 7674728331454972461094) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 13087604776) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362461225) (lf 7527136365566029725736) (lf 4362461225) (lf 4362461225)) (node (lf 16040845521) (lf 1044909887320539144) (lf 16040845521) (lf 16040845521)) (node (lf 16175194287) (lf 135254426697798) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870386419851410) (lf 95668451049518) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015777091751) (lf 963882476215369804) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687688) (lf 972867688995258382) (lf 123159866687688) (lf 123159866687688)) (lf 135805189939383)) (node (node (lf 88253503491431971867082756) (lf 109962437656616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575917) (lf 140747891441684) (lf 4362575917) (lf 4362575917)) (node (lf 15101305041) (lf 972891878788300822) (lf 15101305041) (lf 15101305041)) (lf 3326217))) (node (node (node (lf 1543577607) (lf 3359067) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 756690504942682140) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 972854494452875272) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855486620552901755048) (lf 8560172056890246201400) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96217938911367) (lf 14362894422) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 9371756731943835041836) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078755400) (lf 9003074032256896827400) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695761) (lf 9076861048134287851600) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302683) (lf 1080969474624847936) (lf 1302683) (lf 1302683)) (node (lf 9076653868811560468630) (lf 936833943771676680) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 7231799298206673846292) (lf 1810587) (lf 1810587)) (lf 17248985325)) (node (node (lf 8412526040113556504708) (lf 131952938975276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 118758262923300) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 1153012775078117412) (lf 1876163) (lf 1876163)) (lf 3522845))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 1144000075715477532) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443753096) (lf 972859992011096072) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175177963) (lf 140751985377336) (lf 16175177963) (lf 16175177963))) (node (node (lf 46731190509587) (lf 783715955963707422) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025331) (lf 7379562416274619760686) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 738667309400621068) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 1153056760107286632) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1302559) (lf 86871887822876) (lf 1302559) (lf 1302559)) (node (lf 4362543145) (lf 936833944040112140) (lf 4362543145) (lf 4362543145)) (node (lf 1843421) (lf 936830091722801172) (lf 1843421) (lf 1843421)) (lf 141304358953183)) (node (node (lf 127005875298439) (lf 12080283700) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114325175) (lf 1071947981182058534) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 1153029267752779812) (lf 7047258149) (lf 7047258149)) (lf 3178801)))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 112163608428616) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 114359611818054) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 1108004266595762212) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 6420241649148895789096) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724033677) (lf 7674674271766769500168) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291503) (lf 140751985475652) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 30238650327047) (lf 918828892922937388) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424767508519) (lf 7527136373262611120182) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653084887) (lf 140751985016844) (lf 135804653084887) (lf 135804653084887)) (lf 8523800679)) (node (node (lf 15033958558) (lf 109961766567966) (lf 15033958558) (lf 15033958558)) (node (lf 1548467) (lf 140747891392526) (lf 1548467) (lf 1548467)) (node (lf 1826975) (lf 972868789043773462) (lf 1826975) (lf 1826975)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 3391821) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160329) (lf 131955757547606) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821732469624815622) (lf 129756868862060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161833) (lf 140748629000230) (lf 7584161833) (lf 7584161833))) (node (node (lf 918828891447050372) (lf 13087653934) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583670313) (lf 7896107275837910876200) (lf 7583670313) (lf 7583670313)) (node (lf 16040845455) (lf 1107960283043250184) (lf 16040845455) (lf 16040845455)) (node (lf 17114718439) (lf 140753326932038) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675913) (lf 1144009973803499566) (lf 1543675913) (lf 1543675913)) (node (lf 135802102669463) (lf 9371909871923351961676) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034163400) (lf 9076536752677232869390) (lf 15034163400) (lf 15034163400)) (lf 1112522164304265398)) (node (node (lf 99517413531813) (lf 123156577386536) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094009373) (lf 882790749182656534) (lf 4094009373) (lf 4094009373)) (node (lf 17248821465) (lf 1153049058022850582) (lf 17248821465) (lf 17248821465)) (lf 3293453))) (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 7527055294175667142684) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 639585918575034376) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 936849882932101176) (lf 1925227) (lf 1925227))) (node (node (lf 783713206178758790) (lf 16107462768) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 900814489111822380) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513271053890756680) (lf 1153056753664835592) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13577312605488510992464) (lf 1153056758496673872) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 33537050976269) (lf 963880277192015907) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825655861) (lf 1071941932593037320) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 738671707447132180) (lf 1728715) (lf 1728715)) (lf 140753864851676)) (node (node (lf 88859811084653856798556166) (lf 105564793733166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228309039) (lf 1062939682415673380) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 972878685588095012) (lf 1892547) (lf 1892547)) (lf 3490079))) (node (node (node (lf 110512261111943) (lf 3342701) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709974640019669132) (lf 7379481342685233922078) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 738665110377365512) (lf 15772262603) (lf 15772262603)) (node (lf 15906726061) (lf 1153052358839484472) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801187861) (lf 1008895937332641822) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447589) (lf 8855301942174068244526) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 8560036924712169029644) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011597586640) (lf 1153056760375722092) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10551960982613777399822) (lf 98966515908636) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288719541) (lf 1071941932861472780) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810589) (lf 1098997066267262996) (lf 1810589) (lf 1810589)) (lf 1153061708313116862)) (node (node (lf 8486322021408760414342) (lf 139650057355316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9371810785588483047582) (lf 882806692436803640) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564517) (lf 1062939679261245476) (lf 7852564517) (lf 7852564517)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p40438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fea21dc631035a105410082831c2a1a843118e0f0eea1cf4288843a8d43105421f85110e7a1da43ba8e0f0cc21b3c35050a38c6206b41a5852304021cf414187691c2a1dd470786610d9e188c350509b80b6428484d807ca143009c0178deb082e181c84fc45f0869427614481dea1371edc40c883b1fe942660b49097808a3ed2815c3f520553c4e00480191e2542562df8538a127002400a8106a0f341e429c50919c12423e70a908d8b7e14fa845c52320f214f27b1cf631c2142267a08832a10f11c429f508582863652841c009002a4206184810aa0ff002400a906aa0fb216c3f8507ba03e209a83cc5bf1c2941de0d281e120b2077c18d8e13050641d63198775201a41ce2f186c68a43148428e8564a0e310f4837cfc710d941b60c283b0a0d705a408350698516077a833c7b720cb206441d843ca0c71dd470a452f882a10ea296c52d0ab214ba830c7050c2217b282fc6111fa5417620b8f12a0b701140b49002a0b30c948205057805a00a467c50558c4e145421f5053830e4092828c85b0f690d56035808886a70d4c1d28354a09f00f43a0504d8c0a19627dcc1a31f7141060d29040a09704e40068084a0931fbc823c88b0f89411600680090265410e0048134a083187c03181e0a07f08fc18cc46b01150c5618c839f062940f62cb8526a077167435987789e8f0fec7a3503988b6181c32950378aa240d61fb877c827700f40418013017d04de09d8015026d40ce0d58047039d40c623e84c2a05f1324260809b01bd40b604980baa0570c5c1c4502987e60d32813c5eb004940960728134a0471744810c5d30d8d21d640c8874a03f2264418843c8373068c019826903714076382900ca037039408550198126037a3a0c093017d1cf639e85dd0e81405e0d690158c6e0802809c3ed1e95404620b8575086d205e454839b104a205a807c32b114a203644a880ca01b18cc3ba873aa017105c2ea8436a013105c30a8436a00f09e414082550179401639d8739069614a2801c093017940060ad815501793ffe0d7825500493ff63ba86c69ff7016c7ec4ff9863e07827fbc0170bd93fd6315843d882a10f27f9c41500ce10fa7f8c05900ce32f27f7c2d307613fb61d183af04ed3fae02681069fd306b431a85ec9fcf208c3d74fe58b22130a7f1c2330c6a01b40fe4fe180d23eda3f1c07d0fc63f7e44d87b08ff7222c3fd4fdd8c86077c411886c8fef22643fb4fdb9f8e21027ecc415087a01f441888990f5d227e44f88a1108d3f5e12982a4909722544254fd58d8a037c2614fd3882e118402184349fa310540d287eb10620784392843e9f9f117c3294fcd8c5a1952449c3b908051e963d288929f97104c2124ce9806600ec6744fc9882a10e27e3c89910613f162ab856309513f0e0d181b89f8301ac0424fbf85ee0ec27dec4130bea11442124fbb8e0e15927dcc2e30bee00dc0dd4fb784a6026406f4fb581ca041a062c5a107fa1dfa060c0c1001603127d9c5990e6a1df27d8c15307c2045c0be4faf8eaa1c843b54fad90ca219c4104fab87e2164c3c6877d0c660f1c2bb87650cca3e7a7d4c5930f1a3e9e1f8877e9f4b146442987dc9f4715ec3b24fa18906167435c877f074e19ba7cfc7630eca1c1430585ec82130424006810e811b06ac0208613060e08e40ea408b811a00240454f9d80d6022a3cfc04d08611e76003879f0f39126604b8499017d3e6e29285649f3316ac3b88f979e1621727cac14d1f2721843e6c8950f993e461fd87809f1f181c2174f8d8c1208c432b4f8b835a0cec11a81fe9f1317dc0dc4f8787ee1dea7c2c099052e037a7c1c6050ca93e060cf8579032d3dfe16d83b09efb0b4c1a74f7983063de406f4f7b809a042a7bcc01b02693dde1e683d103ad3dd607281389ee3105c7b84f73882e06ac02780249ee310dc27184348947183425184369edf094c13b4f6d90da220644c888097372e6c2b24f6b9eca21ba7b4c615009e10ca416c85b10593d9e0c181330036037a7b2c89b0fc53d8e382873e9ec3039c1d847e980960c3408547a38f461fa204fc15b013d3d7e2ba847d09ca12a27a7c1c100491f667a787d89ebb1a6415547ad8fb21eb442e85aa9eb7080431a86370f013d6631b81fe9eaf06b41004f5581d604ca7a9c0e502653d4606e82aa9e9f228442e4f4d81ba3d2e12982aa9e930d642084f478b3a1b143bf4f458aea13bc254487b90561ef644587bc900f222c43d47ab8f56201a7a1c577079a1d927a0c89b10513cfe42e88519142214279ec7d110bd2156433885490a71e944294f3b905a216c3f34f398af612ba79bc3c31e4d3cd640188950fa53cce414889b10dd3cc615d89e09e5f094c1534f2d8c5e194a32ec5d10e75196e32d85d10cb92226319873a8f4f1e9c4444f2b87560aba794c1af03620ec2793c25304f93c961e886950ecd3c8e40e87d1913a1f42790c1bf079209da400c89d10013c7e20c841b0ac9233646788cd00493c7627c850a9e3713e428c4f1985e63c5278bc2d31e2b094c1e483b09e27184421a486b8fc2208e44c87ea8f371eac41145cf8f3621ac2e74f1190363c3e45087d89e1b229c3efc8670fbd3c2e450889e9e130f2413c47d5913e228440d47a98f521f52783c1510ada0ee40b145af88fe129a2d6c5af0a8216b2782c66f075e1592781c4830981) (ReplayFast.packedGroup 6 0x4052640c16b0e963d8a560c83b02d620c630e843c8ffb171c32147c181aa00923dac1a520d114d60b587451c223854184840f071d05be30f8728821f17d430c86d30c85025e7048c811bf2016c0b5844f0c3a105404b8229021e37440b78ddd20f2144421f883910b61fc43da90a488171c1430890b682df043c6e88c811bf2016c0b5844f0c3a105411481431b2a41e429185111c263fe421f410f9bf2320402d816b089e187420a8097045206b40b78ddd20f2144421f883910b61ff40878d9500e60cec0ff838d03f218d420082831c1e1b4c165410f82d637e430e84151902113c02d90790a2210fc41888990f5e05bc6ee81ad012e08a431d813f1ac2423c238804d00fa415c83f8169021e0c2470887451c26080631b90a282df37e4640805b02d6113c30e8415045205bc288843f106222640a181450f5e36546b0909920ae01f20b7cdf902d632042278097045218ec0b784710286365403981451ac201347da9025032214e20b7c16b0e961d247088e131c2a1c1431b87390eea383c3698ac10f1214d204bc16b0c76092c8678d95048a01cc0d68c8104522f546fc84150c3a113c02d908f08e2105c0b78511087e20c444c87af22023584072804d1f6a009403e905702e6025c290416f80b605ac227833b00e606b45ea8139026e006c00680e501d605dc6b091010f6e1ebc0c281831032226469a883b0f8242a4707863504020a0c14c80c90762023c2058cf9071205bc78a80baa20709bc1d8510180b605ac2278229005601f2845d08b1c25433e640813f1ac2015c0b5863b049637e420a861d089e423c23890790a2214cc21f883111321ebc026816b045201f482b8169021e0e140d048758f6e21d432150c190ea1eda7c8c6c51f2142c636c86429f3316147cc50a182ee057484ec401032d21e644d8878899311f42b244c5898a156c2645085819a420e44c87c09107222c4414e0b84ce17e424990ce911b1fac164416b82d638223fbc1a50fed221e01f8088901f1a8c3f98819110d1f160c1813482d705ac221908e88772284407839a82d710ec7058df9210a05ac704806d1ba201a469a828900a618ac0d2823f08d622340f187b586360e342078e148e073f4c6f5416b9c1610ec6fc816b1ba218ac640870300de34d4029820f21621ca60d2820f21391c0e6408d951c1242840b58df91ba2014c107807d0c5610543db87b51032216c41d87f1087e046c85243018b22170a17ac7050e7105ae6408e0900e234d40398d95210a08d43188df900a6005c0048015027e358484182f51c220c6c19e8e130e061ca43b48107021605b40b5837f1c2a16fc3cb86ed0ecd0bd65ea838b071a07ec17a830107da0a0c1d882991c1e42a441a888b0f8a0334083808f02d233e2842d0c1210943fe101808aa1833824235806d1ba237740358d95063a01a469a8a0305120dd44f089f305a640a2842cdf9190238246ee8053001242140398dd1028a35843158213034a428403e90c10f6a384c42d85230fe242947da85390636064409b50fd8c0619943708696a1f7171421e50f98a0a2ac287bc31d214943c601f8084a1cf4124066443b8876320470590e721e243d611f808a886b105c21a50f3807e020a873d0e721e311ac70450e79bba02141b5837b06ea00fc8738a02911b18ac0338415111a1fca877c43d21db03348238834a1d718bc32a50e98abe156c29350e793e6284416983c1061d439681483f307560a92871c6550bda096c35582aaa16b20a444d80672169438601e80828fef077c16587eb8fee1faa86fc62b00ce419286ec03d0109436e318823708c642ea86cc55f0a4d430e20b80492185435e1c28196a1ab148c19f8136a1a70c0417a83b09ff341f47fc50d188fa131a7fcc1a51ff1433e3308674a19b05a405e50cb8e1a1cea864c169032d431e2ef85e10049431620a832520aa429483ed07d1071430e2528432a173165c2b25085a10a3772854c62308791a860b48045017910ee705843b0d4242a485c5065a0ca1fca854c6a1040617bc31886550cb2430c6f585f921523832861c45f1c11430602c831f2162078285fc05b087942ae38483b086930d0c1a483b09f1717147fd46a19bf238242e286a0911b206441d843f0a2214ea21dce0b08763e2c855863121711ca6313841520aa145441c872910b62232855c603040642aa85ec1ad03fd42ee30386589f1737e47068203044a37747c590b9841e374285bc3090e3542d64198ff49f17016c20a81ad0c623e2c0ff81fd1b2a0cf419b8e1320aa20cc44d88291c121054850813f1ac242d46f5909f8c0e427a85acbd5084a12242498cf9008a05a408781071e2e006c0614ff98c523fe2857c6650d2d428e19e81fe8877382c851843aa15b097c34b509f882e427a851cdf9214637748568dd1215e42ce3158ffaa1631fac44c87af00fa42be8508e08a15b180c3188235215742a432a50a380b63824850807d0f6e206441d90a31c1242ac70987471c221d5c70a50aba156050c0a28d951ac2148c7ba50ab86964212854c6ed1c29429e12d83b09fbf3f7c414443b9c1a37e4704843b1c15427e026909ea14b069431581e0a1473fd46e8509b8c623e2a831d0631c1d10ee850843b1c26189c7fd443ba136374402d90a100fa1edc40c88871076428c6ca843b067a050c6ee46a1a142)) (q (ReplayFast.packedGroup 6 0x112c6994def9eb61b747118445218637ba6b1c61d0dba10f47ed84de97bb017c14481df2092033a5eccdeb12bf41f470448eb8b7e14f23d0c289011e18ac7c84513891e3ef2146c44b088a37ba0d4c5351a6e3ea46e9415f80c23ea2070cf891bd500c620a81111a722f645ee8e2519fa358c0308627011e00c421e88351076411c06680cb050e0a340bb813501c21e840d4895f0a2605f43ed87990766057c0ba88ea9f6718342194e238dba1b6c71145cb8ab2157c26141a59a66373c6af8cf7034a0a2402f8031011e03343e190470fde07740ef831b0b9604e4070879c9f5f181c21a4fab844e37f27d4cdeb0c560a247c44f91819a41240ef4f8f9bf6112c70b4f8d9bd618ac144820d1f1320ec89081de9f0b089c1068dd49ef318d40fe4f779bf611146f64e158aa238527b4d0e703c53d9e2d1853c9eb71b746fe4f598b2240c2792c31b026d38562aa84c29c2715b42d44e119e3e423a707c637200905ae039816a9c1701bc825440d808a10320ffc61f03fd2286006900a913b013c804489b80de3d9a44cc06f1ef122560d68f5a8873105c21c488b80e6446a0b7c05502dd219e3678e0a8e5301643944865882e418242dc0672189216620a905490af019c87b484d83463e22422cfab1f5120fe2c48fae904b181c7e7416382a2058a0bcc15302f105fe0a9817e837b068c0de41b7834606da0ddc1a3037505960a8816482cf05440b3416182a20582211c413084510a620984288303054c0c0417d82a605f20bdc15302f5078e0d281e283bb06940ee443f882a10fa0efc1a503bd1db63aa876c8ee71d543b9476f8eaa1dba3b5c7550ed5110620a84408ee31d543b847d7904a1f5a41ec86710c92066433884c8f4320643d047b790321eda41cc85b10711efe42d87be900722544014811913a20423ccc89d0f31205644e883e8a9f22842a7480991422022409c88b1089094644d82508f77226c3dd447b913211ea003c899000d153e42b854e902321642a7447b907a11ea1cdc81507351fd6409839a8f3320441cd42518fea0942003c799000d1e863d080069c1b01848544e0980ce42926fcc1ad1fc506e62fd81b89bd7019c7fa4ce9806e33a26eec2211f711e7e20b879e9ba306ac7bb44a3882e128a6cac4171f1d35863188f8c9a6b01c47c240f182b203c212ec1af04b907f60d681fc83f706b40fd417582aa05d20ebc1ab03ad07560d581d483a306ac0e841d38356074a0fcc1ad03f110c620b8430886f105c21b42df83620b7a281c41b0a05073e0d581ce831b055c0c64433882e10ca217c417085d33e60398f58990316747c84bd580e6426a442c3f71f6520a620b8f688f8f15ec792453580c2019c6964439893e10ca212c3ab074e0d3a0b5c1ad03f204bc06f4123812e1f1c0358535010605ac84884431bf2105430e88850a2210e409180671ba2025c3e3806b0a6a3d6470987451c2220cc44d88290002010c01e8deb19f217d42128493222114d66fc812300ce37443e38097046614d46ee48859bf2048c0308d35012e1f1c0358bd5030622140414bd59bf2048c0338dd100c234d404b87c700d6060c7bc81e5026d22160068134906f0bf41d8428185c20574084427b84f60e8414047f38aaa131a3e3c1231b2a01946fc4703811e0332206c169020a006c05d41ff84223f72091c09702d637e409181ff0886111c7048deb20be38443a2908a83ff3824381816b1bf218743e38e130e8a385470881ff1ba208447e8889910da42c470641ff824641bc6ee809702d61d147088e1500d62f540d6823306760e341c581f903fe101c20682f70c6a44323e3c70320de3774091816b1bf2187404b90650a460cfc6e8873d04223f74831453582d63204704412382d637e404b8bd51b2a14d46b081411bba38240918443088e37ac021905f1c221d147098e150b7e103c29e851f010a067c034818d074a0e7481541239b2a14d46b08e090e0605046ee80e31bf2025c3f98dd120ee419411988371c26221428a87c71c2a16fc207838d0636048c560c177033d14d629a8443212114d66ca85351ba21fcc3818e088fe737e40b582110c3a105456088190fe6429408d843f1072216c4398e0f1c2914d683785351bb941be0b58df90c3a382483c906f223914d604b823320ca14d4709511d8e0605ac3a5911d2222384283cd0791bf1448e1018082a18718348614f1787e63c5a88dc0e52235442e0218082a0ef025c8328e13046601b40b58df90c3a105421f90550a22365419d910aa0cb01b411982009c1f05ac30e82111fba190c70786c920ca41da890c8190fe5447e3ba873ca1630844858511d844e42c283cc16b0c3a105421f851120f132063a48e130c6e148c1a58c80a2370d2c09c5119807e3f0288bc33107611c0e04b816b0bde17d4381511588fa12b2889c06901093fe63198ff89fbb069414586d31fb944467068e1486ab010c2308354a21f1994781506582d61874832510d87620a5c262510b812e04e400680829eb306b41a58f58a21341c43215107a0de190a882c55f0a6144060d6833d0c6e07ea867c59f216f11f42604201835a0802851c85f10932274424508f9f7615940768502a0d3167c0ce4295834a0a540ef505787960682706c7571c19109e209842683c306940f05015879a0ec27fcc7750e713d8e03981ad0696) (q (ReplayFast.packedGroup 6 0x190c6ec85f30e9237cc6938df49c3f183470ec4a5086d38160308e0d052243b232fc6a50062197c0674df785a60c3a696c63703f91a96067806d0062110c0918df71a5a1a9411990e119ee144c247882b1026418a352c0311a5a37dc2fa80cf08861a940914e0184b617b26cbcd970879197e0308123035a110c2368ddf1c2e1d243a5861d0dba387c70e8e21087a18dc4328d23106a197c70d88831b1d376e2ae85630985363e14886a29abf167c0c646a58dba18ec6af8ddb0e921d2c7028e031c0e18dc3828d230e721a947004d338cda025604a825c8d4b1da430c82910d4a3db43214d2d9eb637f267ac513091e42c2067c0310886048c0678d2d1a6618ac69b846b08c234e4698821103c71b744758f88819f00c4221812319ea01840678dd308d6375430e86dd087a20d440981a989be168c29c40cf99ea018401884431bd620ec890862b0512078c18d8835208e3c9406781a9022e363c1c6840f1b39044e089879c9ecf168c0cf4f259e4a033a67accf51b9d21ee2fc808f006a099c055887b1f9533d6091803119ea3d6e2358dfa99eb110c6fe8cf51eb6439c7dc88231ecd43162d1819a9e4b05dc79281e29a8318b430186e10ca934fe30186549a7b1d243a58d3f1a7a348c6a050b1a0de136a83bc60521d541c623e84a6a0830fdc1d8502b8b4606627c8c06b01053dde2bb875e9b9b38541804d3b8c1a10da29ac15d03410cce1998138835300c42218203035211ac6e98d3700be3ea46fd41a98062080c22181a91a7237540af8dfc835300c41018443024614d40d48d2d00c6187c36e8d3310b634fc69b84611a6217d47c481ff10da34ec4118dcd208106a609180310a6a080c221805d1eee373c36e81a89eef00c410184430246187c7dc86dd0fe2208c41c886d1bd63e246fbcdfb08c237a26e6c31b223e350229ac0310406110c0918dcd1a5a34cc30f86dd0a6a34dc2308d3120e23e226e6c1230062080c22190b11bee373c36e80610353187421e8fc710da3e246e68461035137de091805f0c3e080c7bb831b1bed3dde30f844303c22f644118f5b1ecf37ec43684611f1237a26fbc13702ee2f726ccc1690211364e21e86d1220d349e6fb8d238e0a3fe2475c86d10e33f1c6f5428d8cca2192018c12300620a34475806d1b26349c699806510e202240138043007a00fc6988ce11a46123c6cc8d390c6205048268d2f1a7a41942fe85051a7e10a484488589b33019483b487180da34cc10182371a72187436e8d9910de21c47a088131a6e437467085131a62010c29b84310b4612242704d998c863e242f98d311a7a417c69b4d9391d63e446c94cf199e203326cbcfdb09b5364e0918031051a3ddc6c94513806a144a6c9cd991b261874030843d106a204c6cb86dd1ece137a475c8eb205634cc69680311a4e0a340458203047e4312475d02b051a00c4475808a9b2317f421348eb840636440af81a911d6375a6c8c23f1b2140ae8158031051a439287bc1e120fa10fa87ac11b087d43967bb8d26a18b42a4697502b851a00c47bb90b08f871f0c0664fab8bea07fa7bbca2302360464501899f1c47167c1fa818c8ffb0a240ef44dd83be1fbc411888310da1ff4351428d811600c41468d2702463ddc7118fab213e348c11f81411a5d0a3626e828d1f2308dc045428d9eee048c14680430a6e431421844dd89ba022a7b4c62b05123da26f7c04310af181c21947f78d6e131226ecf7711d6375c26e823f1eee23ac6f382031eee23ac0188d9d00ba215c70344dd8116048c87280312056080c02e828921ce077c3f788130ff60a340218085002643d40478f911bde1fdc164840104be02fc2448bdd02ee067c2d184dca1eb3e3c873c61f0c5637f2872cdcf08963752862c5b120613e4667e844b19ed3e3e1448f909f1b090c0454f7782463ddc7c68d369eef3ddc021806d011208dc7c74f8d82463e3487a8f8ea0ab18bc32c4f8d806241546cb805d1bbe37ec6e988578c56215c5ee87f1107204642204d919bb6364c6e7831d0512280c87289e09b1f01846c88f8d1b1d42c66c7805f1b2636641088fa8a1530c745ec50a585aa03c284dc6e70ca5424611b908f80da021a845c62f05e93e167c28de10422372a83dc5c51f9541e623e84a8a0ef00d4289861d20f541be409882aa0c73d6c26d506185ba03c282acddf041a374a825c5a103191206240809ea0932f4c2b2502b9b32112c6c940318062022a805c48f1f9533c63e190471e8220d40d2d0fb1f9500c601882371f82080c035800d02720c6c09a900b007e00f40218123034a2f646788a1f0b3e40c2805cfc10086048c7bb88eb0246381c2228df69f5734cc2228d30806300c40454d5f9f56376a67acdfd0422373a018cfc1007a010c013812304060a340188d391a663384698861d0a263d04437900a8063048c0358fc1008600f4006813502ee04e4146803f1abe167c70a9031040601ac18d828d17b2018450f8cf1069600c430e843d106a3f1c823886d0196023c67a900b8dba3e22678ccf1091e37326afc0271bfa33dc6f48d5f011e123c289882b0f7a02a407d8a20a0133ccc7c450059bb2123c679428d851a37f42288de89feb411c0654fe39036100a7eecf890bea00e44378f41084d3f46787817c9f9f12142634fb980be0a2430f81de9f1317d43214e239a72) (ReplayFast.packedGroup 6 0x98c05547a18f423af2898c08919b2009c016802b1c52361c897c23b0c1244b618281d49ed3022466c8f69005e00ac7518d872257427c7744f699ed234840448cd91df2015420691250f5e3f1c894cebd0f42383288ec2e52239449e30286529ed3022466c8ef9052201542068029011e3da4892c08919b201f40a28ee91b0e427c75e84491d45447e3008fcaa23b17fc0dd511b889210f2805c6012015444624784ab13714436311910b80523fea23fc47f0cdd43fe16983509a7317f42828d38a1f321c43d747a1811233643d0844900923a8a876c1451b0d439e0c18dc0a1370a0c06f508f80923eba842c6071d4533f603e8fe703bd10362068cfd1de2022466c820f044a086c7258e7b1c522f5402583191b81417e232865a9edb20e421e4f69a10a1eba7adc13f1b81382e0398df49a5f022466c8143027e39ec1828d8699fb02241148cd8881b022466c840d043638a23d0c08919b2110c22684491ed910360448cd90f4239ec206820f1c951e86044822519b11036101808919b208a4778860917aa07546e08305063304fc6c3427185fe09c2044cee9081a022418c820308d63bc41088e4b00da4382206d0ff06333af4044803d1dd20c6473d840d0c3a18ac7788e4b08d608fc847440d9dd20c6473d840d207e3bc2206c089007a3ba4873840d00da01a47258d531f72208c43685c71dae119c3d084471d46221e24f84308f433ba4873840d00da392c0348d531f72208c43685c71dae119c3f8883900a610fc2888d2f0a791036044803d010a439c774844308ce118476b8ea30b8e33f487c886c8113022410183191cf608cc725840d1b82018c11f8ef10c3e08e47148d210066098c42687e110461ff46a981df05163be47b2886f21ce3af47ad85c78dba112c32140899dd202246c78ed68113348477485c70f42221c044844308c211ac75e8ea31de21b7430e81a8910f171c690804300823a8c714827b04c6221a3d0c05300da01a475e8e4b0f42354a2e3cd21099a3ba418c8e7b0b8e010c230808900a601b40348ebd1c96354c1028211011e38a47788f690c12196c18d8659071a18b420786fa8b8f34842068dc11d4600d4247808b1dd2110c2358ebd1de2019436e865e881b3484774840d06aa3a8c705844308ce11ac76b85c71de1382e690840d0115221e266848f09562a9a206c3191cf6080c11c823f046638a47788e4b0bee187c88387e11eca208c4378fb91aa6103476b86dd0c86112c75e440d9dd2119c7058ebc86333ba482f846b221a3b5c2068d21063208f44438e2904f637041318fc1139a3af402184451d45221e088840d1a42417c1ac823d046e38a413d8e4b06a6098c18e89c8881b3ba482f846b007a3f046e0840d1d46427c885440da0be00f418c823d1c5200ec3008ee908d64244725909b110e43b43f68f651f8643ec0dd825f1b0e0b84206509ba0be314410c820d1c52426c72543199dd20c6482f510d9dd234bc774905f08d614fa885c1411b0d417e7788eff1dd2417c76b85bb08ce14fa799cfcb1e66190a82fcee90e963bf482f8ea3044e221c36e84511f1221b475e8cfd21f321c47254cfd88a21b740d48d21007a3e244368fc700da33f421e4887910e3bc486dc61d1d79221e30b8ee908d6221c10182190cb218247144887910e442c72548879dd211ac30b835918a201b486d823721363a8c443904d1c52361c18a8efd05c643e2885c62b1d79441e01982631f8543ee01c82e30375382e033806b010a009c020803d1c5234841318fc30fc2208c7e38e090636382c2888440a1db018c18e81e0a1cf3ba42fa85f31d46417c77e4cfd80c2354c67e8083045e38a2872c06d010942d630981d4a1630f24793509b847a01040368df4a12b18240e950639eca21bc3215047905e1e8c0dd50098dba23ac321500580823e42138c271039d3de624f8ed69edb3b5c751860708713d6e25d8ed69e4b18b484d4e25808202126ffc6011f863cec2134df98dba3b5a6fac6310c1237ce85e81fd03aa3c5c0e94df18c2a07526f6ca230232267a6f4c2b313cd363e233808a9a7b18540e94d39a16a109a69bc041010534c6034910a9a5f16ec77f4cfd807617dc321886f1e823d947e58fc30912097c82744b18c3e085c0ef44ab895615542584cf78c56019c14580e099e30a84670c6351ead1a961508f788353402428940cf87ea0d42018c1a9019e00c40918ce11a6e110c23584611a721a946984ce18352033c11b82331a7234bc69e84c48d4b01b48708ce10b8f123c289882b10261b7426d41a9819e06a411b806d21c218c40fe82830062118c23584430246171c0308ded19f6023c247803519e1171e06781a90062118c6f4823700da438467b8123091e110c262887b1a8237fa0d4c0cf00da00c422186a500c2171c119906521c206a47128cfd0c4e023c21e8835208e03341418df9098906a609186a500c200c4221861d087a20d440985c7019e363c36e81a89b1f0184221861d087a20d4823806d0466438467d808f1c0a033470d82831bf1025613786690129349e1f58410910700d4247865f89b6210c4208f411f8e06922e3c65f024600c422180cf00da1a9423085c7212a389a2e3c0610c3a10f441a8fc71026220c43686dd0b8e37cc26d45c79f12190c6938df10b8e363a6f9c203044e43848024d279f12)))) (q (q (ReplayFast.packedGroup 6 0xec40c58339026504f60448cd90c56016420680a9104e208c7e38e09087e0c6c28890e7027934e60448cd90056013c69c8ea29dff34bc778860903aa013c0238d211d461e84316840d0caa1ba48888ed68633022466c86a506310a8e705808919b21a946c38d2f1de218243d0862d015209c40d58c51001a0754179830705fe3d6c011801b01da1c442f6866d07620a8c0c580de9c17022466c86a52286361a6c8c5051b211a966978ef10f4209c405481cf1c96012c89786a501ca18ac0448cd900b2103405481830f8a3d4c288831b21ed34be0448cd91a5e39ec0a28d871b2e1d2c77e4d2f8f4202a40e78e4b0c56022466c8059081a382c6978dc11dfe38240ef831b0506226a77fc7a10152073c86f8e4a84e3022466c80a900de3af46e082711de2113c3528d2f1c170e3c2078efe8d4b1e8405481cf1c96370420690a91cf509c6054806f1b8200243048d2f03a9073e03886a48153022466c81cf1c9609c405482092256012c7144d538bc61c6a054cf79011233646a9805501523a8c017807d0f5e3f1c0e78e0b1c953de60548ea3011233642248ebc815309c40e78e4b011233646a98055009a02a4690912b1dd2427c778913d1c5200b48a5807d0886115c7bc879ea2971ebc411816ea27b073c7258271009a44ac6a98615086a3af4221815ea25709c40e78e4b011233641048213042e38a473d912f1de13e3e77e830d0503075c21b80b9021102a68958ef104e2013489e905d1dfa17cc0e78e4b0112336410b8d53011e00a402a8435086218542448e2901521ec47c740a98112336401487bb1eca02a414081baa27b110c0e78e4b011233646a9912b1de2187c10b91450f5e208c394512ba25609c60448cd91b0e09c48a15131808e074a892c2e3036d09c66c382711de2073c725808919b2085c0158d5300aa3ee43f890511f1f3e3c03e42718112336401581cf1c96354c02a87a10c5a09c471482091d7a18ac3fe87f120a201f422684491dae3a8c876c6e9207142663748ed69c1737ac75e4271847618243d0862d0112336401581cf1c96354c02a820f1d7a18ac39486590fe2110c89e41cf811233641388ef11c1639ec5ea8dc1063209c47788e0b1cf6022466c8d991c52086c0e74d99809644ba0e7c2711de2382c73d82352262073c0448cd91aa601546cc87e720a201f4221865a9b331e840e782711de2382c73d91591dfa17fc8989107037634841708d989c17022466c914b011233641128e0b1c5200b41388ef11aa6015489287b11eca05147748d87213e3a8c84c8601220e3482705c08919b209c47788c510462456c705804b21d9456e044914b19b1456630282351f99455e1d891558e120b7a6fcc073067642f26cbc04b0c260c340ea427184e23af22e9c049086109c60448cd90452354c77482711d46174c01680291c52348444e849f1bf2365a2e9c61d0112336422782291ff509c630e808919b2113c1148f68839f022466c8d5300aa1b240e7820304e2174c75e8ee91b2f022466c805522a638a402786150c3a113c44e8489086a11646cb8ed6a1b717dc88345d384061b240448cd91d461154017807d20a221cc86d8f8884e309c43d041cf9aa61e840e782719de21b9c77f41cf8f4218d40e782710d6e07f2138c08919b201cc8a541cf8112336411486c90f4218d402a8c511cf6073c0fd90bd053e0a6475e80150012454c714827107620bcc16f85d503a9073e73d808919b208a436487a10d6e073a138c08919b201548a98e2904e2174c69051538c3a113c8a941cf86620cdc3d086350112336402a81fd0026002475e844f0c3a073c7149153805a45462fb913a839f31440e785d31a4209c486645d38c3a022466c844f2215073e0e781d305fe174c8a7c25d07614536336825ca10b022466c84430892421432b514b828637028a4c5e30ba61c6a8a3c5f70c321b4c8319106a28b00a402a807ca287051473d513780b21ed277cc05b1d79221e206807c8f43022466c9137110e348477c87a11de21864206910b1d79450630a804f086944fe439913da0a201f289dc87500f944e603e87b11eca441a89bc7a11de2022466c8f8f889e3af2443c7a11de2022466c8f8f0886115c22a8ed71d460124443513389123f2a884c40d011201f466c50e78112336409f90e69f1f3e3c75e50cd84d60ec2082c30502093e3e0448cd900b63be43d08ef10c3210347c780491d4617d488487a11de21b4c77c4f8f8112336477c87a11de218642068f8f1ff613140448cd9005a00bc7148ea30c2a127c21b4f8f8126022466c805b1df21e8477886191f1e00bc0158ea31b0e4334244849f1dae1b446cb4f8f8112336477c87a11de218646fac40d1ff5364e30c8d928f43022466c8ebd0f42110c22691368f433be475e840d0f4233dc72547a19f1e3a8c77c8ebd0c46022466c87a1081a31440388df51c5200b47fd4df5809e37d2894c04d20b910e602484389f1f3be475e8623011233642068f69805e3fea6fac2311be91ed631287b48f433be40448cd91aa6015414887a11f8e420c066808f225234823d0cf691cf644c40448cd900aa103477c87af0f7201f43d08d21011e44cc6c3813f1d7a37043118bd51f1e392a899c7a11a42110c0448cd922663a8c22991379dae3ba489ac5bd0a7d44ce8988607009a44bc2198e290912) (q (ReplayFast.packedGroup 6 0x180410289211f86123c3f08c3310461ff425d8b989edb2fd4612862b082e305401a85d703a6080c7b68c43047a2d7484dc4491ff53db61018bf5184a019c3158417182a111c7b680670c56056c0ab87f11f72077c84d8b98a3db05640ad81ad004a105c2eb91ed16fa3054612803523de2f7c0e98203045e08c45ae8c4308aa47c630e8ffaa3df098c45d51ed8aae158c20b84af23d609942fd892123da2dcc5ba803b23de2dec36c861d088e0874831884ca3df155c2b18417095e099449091ed16e612345bb863507461ba43b3912708ca2de28f6c5fb0bae105c31a83a30aae00cc2498491181e30348f68c130dd230743b38271224e080c11b844316a6016c89c51ed84ca105c36c89290dd630728f5c5d723d6099c45d51eb82b205545b681d3045a08bc5b88b45028a041c5b451e996fe2df42f883a3075e09f40ac83a902b62dbc153828b122209945b68f7316e62dd4033844703fd24460ac815b1222243c01251e784ca2db285fc1ad02b2056c85f820304522d1402080250bae074a85fc15b02b23dcc5b98619035a3f7401285d716ea074c223822f217e2d127eec15b02b23dcc5b9804100962d145b484551fba14145c08613028a2dc411681d0a3cb04640bd41d1860e07428f1c0a502c919e633c86850bd91fde27580dd0fed47861eb83270806477e406881ea3bb19ac2b251db835e06b415251d98ada392a8ebc127025a00928eac5850eaa05442b68810a3a714fc29651d183da09128e7c30d234d473620b8419094d472e34186770bd9472638b87190bd9471e2c28d211f2e16a2599c5830b0a2cca8e2c5dd0ba21c6a8e1c689095d34861f18d20a38311f48de84a6a37f3cf42d451bd8c2244a421a91bb816a05d28dcc17f236f1f642d451b59e163c3c1f4918702fe1a6406384caa20b165c88284caa1a3139c86851b387de0ff43cb51b19d1e33142248ea8a15f1b9485751af888a114c64e51ad83ca0aa28d5c3d30ec546a628d8564a2d315fc8b451a78c26075a8d2c59709950ab636282a9855a0e9c15451a38d12129a8d0c1e506a5467e7dd8502a33b1e248c9c6b523252c461b783651621466e0f29199884a0a9a8cbc76f1c163be61b78ef8a32b1c8478d519387f61dfa8bdc57722f5464631b81faa31f13fc078518d878e1d928c5c07103f1462634e918787d216343b847ab8f561d4a8c2c5991f4d460e1dd81b506e60bc28c0c485013d45fe30781d2a2fb1e4c3b187651aa7182c6a98696a2f71e4c3b250738bba41ca40bc7550e460b4440b876ea2f3079c0f8838aa2ef1d34705876e83031dcc7868180a2eb031c7ae51738b3a3e9a8b8c60f03a145be3cc880b064d45b634e876ca2d7184c30787668a9b0bbc3ff8805087620642a6850a9a431614690516987a61d92176c39904c20bb28b3c60b215d45962a3850a8f571eac44b516383e240a28b0c6870cf617b27bcc5891ef1457e1ee876ea2bb215428c515b89f21c84285889f0edd42662bb83d10b261e141fb87650efa1dfc33f90989f1f0f447c75159837e0c3a8a5c6310ca5450e34e8770a27b183421a512f8f56213a895c1eb069944462c68d38a21315dc3b150fb83b20ca287bc80d0fb93e3e2bb8f8ea1cf18d40fd50df80e20aaa84cc6331f3d42167858770a02b1f5c4274fd98f36225a7c7c78f1dd13de6390876e9eb709dc30781d49dff1d5c13c4efd837e0c4277cc7150e993bc603880249dd31a2c3b24ed7907a169275ec3e90ede3a8e786817e9cf73eec38d4e4b81f2058a714c3ab04f1382e3d288a49beb107c74e4dc18e4e1dba6c3c11b065534e61f18d218e461dba66cc3bb0ade02940b3c0ff02cd215642a88a698a3184c0e848878fa21f2a3d0c1110e3a0d4230ac1e5054910361c1865a863318240e842818c02441a0b9c6090082074a09ec219220d02a6022810d02aa05cc2b240898c2a0a040448cd90152009c016802f1c523a8c3048434815304f43d080a91d7a022466c84bb1dae113418c8886827b1e8405486151d7a022466c84bb1dae113425e84bf06320a0409e840d18a21ec43d78f411eca3f1c6f5843d1c9617140d68071046208d47148e7b220e00b488e8fc30376348477e825f05c6024c6c3804520ba3a8c7e58489018605cc78f856501d2009230ac2810c2a117c7744d2f8c56077a352c71b05a6405230ac08919b23a8c0178281027a193c2218319081a02a43d08c51097612fc25e8ed71d7a01f47fd87b10b8a18ac7a08f651f96392c244848f046208d46908e291cf6024c7e181bb223a43ec12f82e11dfa361c38d80451f7605cc061431981123be466c42818112336477c8ebd011233643528027005e3a8c0158d870052348418c8e290c2a34bc18282809a5f0c6471486151de239ec3a58f8e8d4b022466c8ef1089e18748339108867301c46784319811233647788ebd089e18740168df4854700b43f190da8317187c2fb86dd0c8504f675e813d1c521e8405481cf1c9618ac0c5808919b200b402c840d1fb109c631686e70ca9062e0448cd91d7a113c77887a10c5a022466c844d2132421209ec7a10112336409e84431d7a113c2268ef11dae18b430486e90cad04f675e82710f4202a40e78e4b011233646288d2f1de218243528d870056382c15183191b823bfc179830705fe3bf469c81d3027a364475184171ffe) (ReplayFast.packedGroup 6 0x2e048fc90bf16f608c43188c3588ca4132116cb7f182e099c2498aa7038a07941168ad115b20d84604480f82b605647b9880e926b04cc19d891597520514600480f80b62dd461386cf04ce0b243fc887910ce3032403d01f16da2f8436782c90ff221e443387eb97a21a7e0268ba105cb05640ab8145027e2f3c5dc833b02650b1e47483a3075e09f4407901f126a1b3c16382e5169a1a7c40387eb1799201e40782c705ca1a7c5a683a3075e09f447489350d9e407c013815b02ae26b44038f57122a08d45e78ad50f661fec8f48fdc973f161c8dc4ad5804e158c2ae85570ac22b5403e805b20912b560a28ba1009a2f442248bd2922b009c5a6824b17b60cec5dc8057122a01f422a813f17a22b1e0268ba0922b18642f886cf0ac615742ab856120a221cc321844f2091201e30b863117a62f6c02d85f1089e44ea34fcb4d040647dc11481fd0c622f6a172c2c7101e0b9410191f7043608740fe863116b50b9617283a3075e09f4474880f126a407c36781b90fca1fec8f482cd0ac61574260815b02ae037c200815502ae06742e08b9e85cb0b1c1d183af04fa23a44078935203e155c2ae85630ac23c140138b6d168a17ec10d8fc30fc2208c40382e5226e2dba172c6610d9e2db42fd802704363f0c7b2886f0fc2068c007801107460eb461a8b7b0c6208d47ab8b710d3e2dcc20989150b9e1c042f686050c9a2e0418882e515a924563118b748d3f2dc45b681a3001e00441d183ad009a181c5b4830f0bda0b8c3808915158e173c310869f17061cb456b4c358c32190c2278b7495972da409f8b6a900f0e8c1d7827d02b6055c8f38a9e858f0e8c1d7827d11d2203c49a901f100e2db41638203043a08145bd891116dd0b1e2fd86cf004e05540ab8fc30fca1fec4b58b670522427416348078aae158c4748043095e0e8c1d7827d101e24d4367901f02b6055c61a8acb03721f9440387fb10ce47a406f8b90a3d30a441644acb8086056c0ab8bd109262b2c1488fdd81be2e2a61ac043186a24f45e84c358406010c10e8205139e124c609891117d524d680f85630aae2dfc5f08c351fba2d7c02184af182e124c553821d040a24d27eecc35043626b2626c493154d30d62fd8b7f0ac6155c10181b90fce20b46268043009a2d7c5d98fdd095a30d4860c491139d3f760ac815502ae051409f8c0918822f242de81330706066a626cb7f004e158c0aa8557095e305c2498a5b1f9610a46268b5f007e03ec5d94c4d8892309a407c8e907460ebc13e856302b205542ab815b1ee6010402584af101e305c5bf8b5f1766124c1338a5b189a071407c8ad0989b2a9c1078229126b2fdc62289118c6207f2407c5570ac6056c0ac8f73095e23a402083a3075e09f433086cf122224d45a2880f16de07f430b863116f608a47ee480f841e203a49ac267126a24f624989ce926b099c5a9893517d607f43188c13045226b249ac28b041e2a7a488c6cf009601040ad81591ee6009c10181c51222099c49a8b53174e24f45f587eb8516189402c82c90fd6077a49ec15b02b23dcc116814517fd24d61338155092617e44338acb14b62b4443e828b105a3f2c21480ff17462d241188455175d244610186cf0cc201045a2880f16de08c45bd86191fb9203e145862500b2203c0ef48e987460ebc13e81590752056c4889201035606cc7b991fd004a480c474826723d62dfc5b98b7516de47a415386cf05162dec49e823d0ca22d14224893291d3155c2b184af075e05541d48b7d189a305461290c1054e2fd41458935014a23a2860c623006a080c117823116ba310c224805b00fa1b4c8608f88a4070e8c1d7827d2402056c0ac81ab11760092900c91107460ebc13e81590752056c90082a7035a009480f88baa40325ac8f6c5630aba132a8f3c29101be2d9a80fd01f23ce2df280fc26304ce2f7a7b6cf6d05220a245fb4f6d8ac615742ab8561171a0a2c5cd496b82b6055c06f491187460ebc13e856302b20ea42ab815b23da3db44b582a5203e48047b991fd095e24445b78b6716e62dd402f8fa9088e11245bd823d168924461339205122148061d483a3075e09f48f6896b054a3db42b181590aae056c9018267240224440128417095e481648f849317d60a245c8520396de2d9c5b6828904ca2442900c3a3075e09f47b682671171407e8f6856302b2155c0ad82032402099c48882b923fa47d49018025124e1ba4256901ea407158c2ae89290dd2130a8fec15902b647f2900c203240125ae7b683a3075e09f48f685630aae12ec256896b0406407c900cb6f040a08445b6909516f5407e0ac815b04ce247c8fc84911ee62fbc102812292d712ec0ac815b12d6099c48f91f90922105c7b98bef183e0094091862b00ce17640dc84330fc2110c80f496b897605640ad815716ee1b6c4b58b6d04ca247c8fc8417004a4804493496b897605640ad815703563dcc01291f912d6480635b80dea3ff3f9c03e51fd83a606ac2eb8024a3f70f6c201491f82b2056c48f8921004947e68fc8491091a2dca8fccb770926303a8fbd1f7040a086c5a751f7979a083c5a651f5a3ea08741088bcca3eb2f6c1028bf29edb0e8c1d7827d02b2056c7b6802516fa06ac5ef91f384c622e27b6c3a3075e09f48f68bf516fa158c2ab8417095e305461280350c56019c7b68bdf04c6))) (q (ReplayFast.packedGroup 6 0x1fe603084bb168d06f62fd81b304ce06e40de820323ee0874174863516b641345b0469f90ea2d2233ac2710ac6155c02184af0cea17c60aa81570be119d6021826723f2273a2f8c5bd0331173e0aa8a5b01f62b8a138c0270ac60e8c2ab83ad168a010c020803f095e2dcc80f8b6d04e22dec31685cf0be247e45bc846b209a08fc5b8830f06ea2b422f8c62d08d21ba489345cf96d22db45b983a3075a19d2138c5f90db208744268f6510de2dd4223861d0c8500160028b75000a08b447480270b9e2d9c2f88b7b0c5a1a7c1388449089a2dcc5bb8b790dd22092138c0270be22dec02d807d0f621ebc7a08f65104609c43fc823116de18ac3fe427196da17ec13847f9804e05640ad8f7300962dcc5b485f91f9636448fc8b79186a2e0234fcb7b11d2003c00883a3075e09f41d48203041e086c1128b6f16da201c0fe860910f1173e01385f116f612ec5bb844d0b9e080c10781cf16dd173e02d807d1ff61ec42e2862b1eca2dbc0e7823104e3407c7e18b6c800b08b4474802707460ebc13e800504e2173c34f85f109762e5a2f8c05b0db217c4114844f0c3a44ea34fc05b082a099c013808f0d3e1fe4609804f009a2f6c5d781a3043606e443ac7e10fca001c3de80f5014d1fe622488768d3f1b642f88229089e187443a91448b9f009c1338c230db208a42e787ed0ff20b24141869f009a2ea425d8b931f722fb409f81450c6a3d5c5e0833b18011a7e2b18557095e24f460645cf8be2158c0ac855d0aae15840ad8f411eca06e48248f73181a124c22a8fca84e3173c138869e90f7115c61147eb81f62ea22e7c5630aae12b4002826711d20e8c1d7827d139e016c24891f91862013c36c822922a6048a138c491183d0016138822d11d200142ab83a30ecd001610d85fb220e1f943de862d04ce009c30285cf0156001489c84430d3e1ba4329469f84ce0e8c1d7827d0ac6155c25689ce8c4330842268c2e8b9f086c2fd80270922173c310844308b644e402d8c1e8c4312246ca45cf892617ec31691f90dd2449c10d84432272016c6064271845a099c47483a3075e09f42b181590aae056c2e782710c423dcc02581c5047612bc34f849317fe05145d3469f95a21a7c1ba8ba48d3f055407c8a5a8c43009c1d18557179a01643b3820304ce181434f86210c5a1ba481c865317a2110c2fc8fcb1fbe01f234fc62d092612445e890ed024509c62e7826700ee0e8c1d7827d04e247dc4d64271845a0e8c1d7827d0ac605642ab815b1ee6182425782710d3e07443b3469f84ce2fa45ff820f189909c6133822504e1173e133822d11d20e8c1d7827d0ac605642ab815b0b9e08943f5869f1ee618242578271954e09c42498c1c8d3f073c34f47eb8b9e08b447482310fd6089456a87b30976204c0918bd30db6124422684da8fd7173c474869f9716023c1128267004e2b543d887bb0156124c3f545cf8b9e08c411a8bce8b9f08b4316826711d2003c00883a3075e09f41d481cf03fa1a7c30485cf10f3178c8714877892621ea34fc6210dd2417c5eb462187460ebc13e85630aae12b486081228b9f073c316801102b2056c7b986091fd20b1c5c78bff092621ec2218658858f0eb42b0820110f108b6474800f00220e8c1d7827d0ac615741d48557075a158478282c7054e08b41018621043608a411288070b9e2f84622869f1811201e1d6856116da2dec5b8869f8c1218c4100887e8b9f155c2b188e90aba158478283af07520b1c153822d0406188410d8229044a1a7c2578027001e00441d1827d0b9e201c2498c0c900f099c4e745cf8b9e304c2fc886709261124380c87d105a3f2a2e7c623082a099c3308631100e2f3c5ff86090bf2219c24985ed10ee247438085ce900f18c41d6856117aa0804403860910ff17b443cc1d10e21201e2ae85610a622f445dc8be509261454572469f809e1a7a310c22d04060ebc1d482c7054e155c2ae85630ac23c14474800f00220eb43108807083a203c10e821916b62d443188607040217b4388904d08b61302403c621168a099c1d183af04fa158c2ab84af127a2d4a310c8e9008608b44038621101e087410c8c1317fe40fc6084621875e0ea416388e90082407c2ab8563008612bc01f822d054e0a0c01383a304fa188449e8b6c8c431b3c10183a3075a087410c8621092647e45bd8b6908d218c4826867597020c5c28282e915a518862fc866102aa296c33a887710fa21fc440882d0f461a8c21481bd0c2e188407f90bd174a0cf45da480796be21e410e8219188a302481f8c40845b0ebc163828311d20e8c13e822d100d21e65af804117c1201e01388070d9e21e45a2804300822dcc80f8b6d0bf20b247e18f650ff121e6367826705921fe443c8f6510ce06e4407c80f009e010c5a6480f96a601045e848078ac6155c5bf8b5f04ce010c257893d182d08b61d783a9058e0a9c14188e9004e08b480f88070bf63f0c3f287fb05921b2436c86cf188a2dfc3188c2700b644e42248c41104a305a116c3af07520b1c15388e9074609f42b181590aae056c7b984af0096056c0ac8f730506009c0ab880f045a1b3c7ee90bf04ce0b243fc887910ce2e9c09f8145177e2ffc89bc33b208942fe5b9844916e93f76367815b02b23dcc03e87b10f5e1ecc7a08fc70ff60b241338b7316d217e46c88fcb16f2) (q (ReplayFast.packedGroup 6 0x32e014805b00fa1ebc8418fc70f6212ec5cb8ffb0a5e37ac04780cb0b9a2fcc3ce8f63023a2f1255ec00507460ebc13b8abd0aba18b430786e50cca05541d481570caa08c45da877d0f0a1e1c0cd4bb5875e0ea436384bb05492af631680050cca1b941d183af04ee183c0ad815903560ea432a823b0462070401284bb054a238436388bf0eea0aec20888ca926b029c002893516b529ee1188654926b2d6431685a690ef056c0ac8f7308861f941668b5a8fcb110c3f28449059a308a3f2c44318260b363168652814f00141d781590746056c05382cd0fca21dc7b9827714b521de0b784268fcb029c3f28b5708962d523f2c935014d0b36053815902b621dc1668f730fca115422b8c0e8fcb2d5c2288b52859b21dc053815502ae24d45a28b5f169a1b4c131821d21b61f945ac87fb059a10040cd85bf16c924d622b88ab889e307a43bc0a70886001443b8455089e1eee3dd8c0c90ef029c221800516aa111c5a987bb8c1a21da213cb53088e2d52116c0a5138905be22a844f1819029e53d8229185e08b401480a723e200a40ad81591ee608a40ab8c27181a043c439905100fa016402b891d17da24d45e040a794f62af4617822d0052056c0ac8f73000a183c0d58bb5045205543328c07181a104c2fa84bb1726023c02a91450f621ebc7a087bb1046420c2138fcb02de03342448bed05061a5c31a81fd04be07040df80a7004a04345d480f701fe22ac3ce4c33891242b2603ca7b185e301c116c15b02b23dcc5b9802f045930be53d8c3316da00b4116c22d16e92f5e5b98a5b8c1a296a55eca7b04522af45bb86dd17ad2af653d82290c7605640ad802918663dcc55e84710dba30bc60f8c3b0c3a016c2df807d0f5e3f1c49e85110a7930ce53d8c0719e12ed653d82290d922ed46198029157a47c4678c2290c76158c2ae85570ac24124151914700b2015402b8c2717da2e4c5e081cf19e20cec1254c4f981a2f1c5e84abd805208a431d856302b2155c0ad8f73095211c455e8c1da3e2303255ec029157a307c30e805b18392af60d5815902aa056c24781a912b62af4535861d004a07140258b1701f22ea2626c0a3000d30d609f8bbe98671b241148bd782b2056c5ba8bd70c3a016c7b98b73005e307689f8f88976b1b2453d80050dca17c45da4c07805208b25ebcb6d16ea2f1e02d9152976b08a40ac815b16f2310461080290c32451c02d8bd700fa3dcc8288c1110e63e22568c2b3139929ee5ac85f115a22d7c3698a7b16a62d1467a8b56968717c4573c5630aba13020ffc06703fd2b4e0478e0495a300145b286e314f62d4c5a285630aae2b445ab84a90dba123c5184ad196aa18745688ad316c52b56288813495a71d143ab8b6095a31b8c33286330eea12ec3638b470506023c03090ee9543087486d4a7b968a00141d781590746056c7b98277169a098c10e914716be199453d86e316c929ee306841702b2056c34b849d16ae1b7457089270856009252dc49d215d24f602d843e923b05640aa804b020d23a63328fe890ff30b43ab8c2890fb105c23948798c1a1fe243bc49d085d21d60ac8155020d203e0ac815b0bd2409a403c60d08b21fe624e84328f7316fc207819a8d3f13a40ce467582b2056c863466389d206622d3c6030dde119432944fb8c061b84329447b8fe220e4220440d82b2055c09a41b788be19620a7c1550211001647483a3075e09f42b18557000a2df40db84af182a053c5ae8041203e103423d8c3308ce30fa23dc48f139d1036612803f008210345cc847b1866123c2228adc88f70ebc1d4896b09760a9c4e68bb117be0e8c1d68447187e310c81f8237180e0c3c10c82e31541103620685f1187d10360638dda84e317c4619422d845247c20a7c00507460ebc13e88e9036e3054008800f004e2df41168bdf0096053c6218455045209c47fd8c2484e31874612414f982a08b45ef8271029e112461242718c12158c1d783a90406083c1128bf5180e18c40fe82c70bda19bc0e790e2829f30541168bdf0c122ec40a787b10f5e3d047e38d91189e30946f58bf5046207440a28c06845b086c14087e720a2309402d844900f906de5be8027009e010c026901f17be2d745d8821b045a06dc61f813f178e09c4621884d0fc2208c0ab8145208a301c18d833b184a38245fa4271804e04fc5e3815502ae309402d807d089a05146199045180e0c6c5ea85bd17ea066c7048401081a1fbc36487fb059906de5be821b0f623d947e181b721b617bc2ff82e11886313c61f85630746155c21791c5095a20943798fa2845b010c5ae804f17be086c013822d0f623d9486d8c4308be30fa116c443029f01f402d8c24800b23a41d183af04fa08b4002814f08f6155c021803f0ac612bc138826709f6124c5718bad02aa03ec52d44fb8086304223dc14f000a2d62055c08f0155053e1d183af04fa23a4116800504e2099c2b185570cea053c25690c116ad06f63738b64829f00141d183af04fa23a41168675168609c413380270ac6053c0aa855702ae13340de841d082617e424984af123a296c53d85bd09762b9c5a385870ada169c047885d01561ee43de882b16aa10a43fc800709f6153c331847a837b0e8c1d7827d11d208b4002867504e2099c013880f16a6068c0268459169206f45aa84150ff212ec5a3808f0d3d) (ReplayFast.packedGroup 6 0x2efc42c8c1a905705640ab8ba3027e2eec5f890d5026a2fec28886271279108e02d80f50c0618c421145c98c621952211c65f0d9219520d2c05b02b605647b9802917fe108c1078be9034a210c2e4882b0f7a02ac5c781cf09b630222e4c15b02b23dcc5ff81571f96171449e891d0a222e9409a813f177906967a081a48847056c0ac8f7317fe06ac0aa807d154e295448587b1004a3d0402581cb08462e9407f8aae81eb08c411d8deb17d1028e0658005014e256413180f50f5e3f1c05185c91229136e36a84da922b158c2ae85570ac241245e7805b14d608d45ea8201177221645f240a381ea1ebc7e388230f62098c12f80290196001405389590c06089448a80a3221a17245f086e121fa2c5e7e28a5f14d737ac5e64a5f882e18b40ac815b035a009421586528b93097c2b181590aba155c0ad8f73095203de87e84c081473d04131825f0ac605640aa855702b62f4c7b984a9181a43f42098fcb184e17242fe87b518522fb420682311752295405180f6922b032c053895900b601645f68bd3046247f40258a5e81eb098c12f80cb014e256407a805b00b2015c5f68bd3178208c48fe8bd50096245252fc145175103d613180290196029c4ac807d041e089407a8bed17a621066008bd51b322f0409f8ba881eb0afc15e82b1044a083c13180cb014e2564002815902b6105426d88411f8e10f431180f51ee62f345f08cf5179d03d6131825f014e032c4ac80050ac6155c25490fd182e03d44b3cbe1181236645d940f580520ebc1d18155075204fc07a8a5f14ce29cc37686e108220a9c5ea8bc881eb028c07d80f50846209c4b3800692b3158c0ac81550aae056c0ab8b7b16b630c46118029089a105402d8ebd162e098c5ed81ab1ee612a42388c1314d625644ad80a3004a012c5d780f70f6201f41078225027e2fcc5c68c0481ef3d043ce80f708452c5e5bd8b5b1862308c75e844d0ac605640aa855702b638345ed81ab1ee612a42388a6b15ba256c012804b03962ebc07c8b169c1b016c22680291c193af602d844d005205640ad848f18263dcc5ed8e0d843635867c59138919b114c466852e99eb08d46a04b0b8b862c2a629c14316e1301e2c68ebc95db1bb45b24a7b80fa3f9c3da48cd9e76402a0a7c2631389032e053814f16f6032c00283af0752308c57682a714f63114611862316b600a46098449119a17c42394bad82b205540258104973b089460248cd82b2056c0ab88cd1ff6086c1128bdb180a012c5d7813f171b44dc5e24aed814e053c5ad80cb188a2dec0ad815715da304c2248ad301be2e5a576c00514f7183424e8c3d08b210ba0a7c14f019647b249acb6f17ee2fb45698b8c8cc700a40178b72829f056c1d183af029e09dc00286ef019605541d4815701be0a9c3318d60829f053c34fc15502ae0b9e272819883a3074417389cb056a286a173c2b30576275a0e8c9c503a227aa0a7c0050dde180c0658563075e15741d486970bb6053c32a8235054e25ac26541d18582277a0a7c69f000a0b9c0e8814f0406301c678414f800a1bbc34f815b02b2180c34b85e50bce009401385db05ce074406583af0752053c53d804b054e194c221846512d633d43d887af1e823f1c576893518212bb66148c531c1a2e7249acd911759053e1d183ad0d3e0c4400282e702b6056437786030d2e17942f38025029e014234fc0050dde180c34b85db01960ebc1d181550752055c3ab893515da25ac1538c4b08221a7a707c6231ff533d603e805b184133c610d8225179d312e11a865495db001437786030d2e176c32a893508ca032c1d4855d000a1bbc3ab877f02b6056430186970bca179c01285db0bc61584576873b2116383c294833f0482071438d4b0b8822066a576c9350ac211942ae8527019600141d783a905561d5c3bf815515da08d47b689e713da27144be89e30e4202945c14aed874605541d48157159b10440cb4935800a1bbc30186970bb6194a173c603093a116c21741d181962d140028b5316be1bbc30183af075224d453d8b4f054e0a2c173823b03a236645b08b490a0a2b3458582bf15550b9e30186ef14f62d3c1458b650eae2d440d58b5316c2301c625804b038a2d2428282e715d9312e0ac815b185f22fc0124c0787460eb418c91fd00960c4a53dc63114f524d65af893515ab169c5ac4935969a185c3188b4f23ee2d54145806705020b1e43581de8197001437280cb126a0b1a55ecc210892304252dc02d00522db249ac603215e18b427186528a5f086c14042c7800a032c52d80a716f62d6c6098029058e14bc5ed860110ee24d489c48778892308a297cb5b0dca183c43b852f126b016c611452f8c1e42bc24482c714b6304c03e87b11e823f2c2e28ffb1845103602591ce858f1994101820f043608945f98bdb180a06b431a860f23fa0b1c00885ec8197001437280a7075e0e8c12f82770c1e21dc49a8abd16f630f4014815b02b23dcc6098c2300b6032c30b86750c6a012c5f98baf041e04fc03e8bc50f5e10347e385111279032e611805b0052032c62486270a5e080c1078bf3039e07f45cb8283011e43ba297c62700b605640ab807d0f5e3f1c42c893d15aa2f12065cc2308261b9429780cb0802312c3ba85bb0f2d14be101820f044a2fcc1008c048197016c014807d01961ecc14187fb0589))))) (q (q (q (ReplayFast.packedGroup 6 0x13a4045408d814600140538ae7021a023461882371a81023605180a7035a04340ac815b03c6032c0208025029e089c6018201011a30e43a28c36829f0554473890d01f624745d540cb821a2ddc05381e3014606b40c58c0f0ac6155c25483af0746055413b814f024608740658aa70b9e2a9420f8aa883c7028c05381ad0316043460785f516ee001457386650ac6155c25483af02b20e8c0ad8203046608bc6018277029e048c09e8f6510de078c01285d7183e1a5c223861d0d923e220f1c12318060e8c1d6803f17560c3c17189c6821b028c05381ad031604340f18203046e08bc2898c1317b6308c247803504c618047e184451e763f2a289c5630aba155c2b086dd0fd6204c28981a9105e18743d18aa12091204e6068bd10c3a2a842fb90628fd7112c2288c0c83c7029c0f18ae6821b029c573810d03c7073c6ed410d8146029c0d6818b16e62b9c00283a302aa0ea41d68157040608dc119822f16f62dc45b686dd08a2043401f808116d20c3c1718b1b032e1b8c208410d807617d40ac815516ea18742e3886f1eca06ec6ee82e1021a2da20a7cb7704c6048a07bc6ed0ca9029e1d783a902b6055c6ed80a7054e037a053cddb029e0e8c1d780f704ee029c0ad815701be1f9435b89d703c61b7461147e58ac615742ab856116ea098c8244433972e0a245f942e5979a0a245c5418b82b2056c20b80430049053e2b1855d0986053c1d183af01ee09dc05380a3000a158c2ab818b15ce078c21984a905ca112c2228c1285cb47d40aa82e50b9e1ede50f8985014a27322e7c08109b725e44dc80a513590b960ac815b05c910ce0ac815b00860b9601291f302b6055c5ed86dd01be1adc46f41e3800a0e8c1d780f704ee028c87e8fc50086118c89e418b8ac615745b78b6d040a078c7e2818b16f6118c07a84c08317081422588eb0315078e0ac815b03c62dcc30680430866009422185e719ee1a5c5bf86e31709078e315844519ee2dfc87e81e316f5053e6ed85e507460ebc07b8277000a175c2b18557082e12a434b83a912d61adc15340f78ac6157426180a702b605647b985630aae12a40d580a3008200940a7800501ee2dcc5b784450c56019c0ad804102ae037c141843d1076448489181de81ef056c0ac81ab008200947b985630aba055c07b80df09821adc47086dd182608f46a0414f96ea303407bc48f11a1029e0538c1e819705640ad890112060092053cbef014605640ad8157014e037c14180cb03563dcc0208c0f004a448c315806703be22dc3f8823d107230c42238dea819718ac0338b7701460ebc0ac83a302b609dc0918263040a22e445d81df004a1fb40218f650502303a053cbef16ee028c1d7815907460ea40ad82a5172a0a2445f88bd004a010413b814f0245028e06580a316ae307c02d85cf16ee029c4ac85630aba130426180f70cbe2fbc0e784db0406358409140f78196029c4ac8005088603d2051c005014e032c4ac86030ac60ebc0ac83a30aba056c051848901ee173c26084c30dc243f413b8f730fca136c172848f181a2fac32fc20f21650b965ba8b6f0c560b922e7c15902b6296c7b9866285cb3fec107821b044a2dbc5b68b711b322f5456540f78146122405380cb12b200142b183af02b20e8c2ae815b168a123c5a98f7304ee03da051c005014e032c4ac856302b215740ad80a3168a2d541728b4d1ee62d4c01a844515ce130c5b2875716c217f47e588271f8e37ac5a784db8462073a172c0a30196158c2ae84c107460ebc0d98277000a029c06589590c061b8431690fd1f8a194c22f8b5881eb180c16640a3800a029c06589590c06028c221844d01ea309c166c6e1059903d62b1855d0d321302051c0cb000a029c4ac860302b2056c0518b7500b603d4101820f04362dbc5b68f730b92198c5b986c90cbd03d602d815902b603d45b68f730cc62dcc0d2c07d0f623d047c58fca81eb016c0028603075e0e8c0d9802d04ee01f43d887af0f663d047e38813223e2dcc26d8b7f0dc243f452f8deb16dd028e05380cb12b200142b183af0746155c01480f50366086c4668277014612a460690fd221a305a051c0a301ea0e8c1d781b304ee0b9448f804d0b9e06945d442e5882e00140ac815b05ca00940d681a5043600a45f68c2d00b21d5c89c85ff18510b961d183af036609dc0aa804d0856296456f87eb034b086c014805b1ac103d605180cb014e25640028563075e05641d1855d0aae15840ad80f504ee41240d2820323ee33c40d68bd504022ee42988be50a2a248c57282e5004a2b1c7e241a580b600a4301910d00fa2f843d786e121fa3f1c58b40f5814600a40658005014e25642b181590aae056c7b984a901ea30340d2820304622fb402c842380fa1ec47a08fcb0bfa21fa0d2c15b02b206ac0aa81a5154e295448580250096072c5d480f9155d0696107822510822fb207ac0cb0052029c4ac800500b603d441d87b700fa080c2b1855d1a82130207ac05b0ac6032c2ab815b02b23dcc25480a30052029c4ac800501ea089403e87b11e8206941188914834b158c0658557095226e207ac05b02b605647b9802901ea0694211882b122b37ac21e907b17d520ae6cc805b02b605647b9860317aa17243648883186a2e9a211cd9901ea016c0ad81591ee620bc3db807d041e20ac5ea82010846) (q (ReplayFast.packedGroup 6 0x4fc5d741b784522e7207bc4e30985029e10180a70c5e180c32a80f7074605541d481570dda2b3207bc0a70c5e153c1018603122a240c046800903aa014c43280a30aba0ea42b08d4121d6415407b890d0d921bbc0de84430efe0dfc39e8529036e083c5b78bef17da220c5f5454f840624544818d41011a158c2ae806f0995029e10185630aba19ec31680a710f61302053c67b075218c42ae862d0f02245410186031206023400481d510ca028c0538307212a153c376865b081e1e5c3e3889d0b8211ba2a7c91510ca080c48180a30cf618c42a7467b922a080c481808d0012425430181d5003206ac1d68561123a247c18387110bda19ec32a40a7841e029a48fc3a90aba080c30183a302aa155c0ab86550dde1bb4585491d8406158c2ae8d410b4e1302481c04712052456432820323ee18c448a80f716c9245643291f70406086c3188be701ef180c07b490d875e0ea488090df0401242e3ab8b649207183c13a81d291d71284800486590ca239e01e8009011921964329123119b158c2ae887e911b158c2ae808d10ff01a4261487b8dde417a432c2030116020c233846900da2fc41088c3c84e300fc0834005987e0014138484190d63f0a24fc049093e4002415c3af074605540ad80bd0182011c13c47f9a23e122406047b982aa055c3dc47e38c0200ec3f18fc2800b1fe40028b7d099a0ebc1d1882584f2204e2b181550aae056c06080bb0092129a3fcc00516fa13342b181590aae056c0238813099a158c2ae84c300d22d744128bf5184a1fe40028b7d041e43e4029807d005641fc5d847f990561fe45ae482b9056110c0028b7d008e0e8c1d68c25089611146218c15187e08f4304909f1e26075481f8312905705640ad8f73182a11146124825899a158c2ae882500e2130a412c00516fa056c02384cd0aae158c0ac88139ee6129c8004005814220945cc800510262192002c00510562d7426685630aae0284256844308a620a460a481390562d741078812800b20ac5ae8bdf1082310c22b8223000a2fd402c82a2800b20945cc80a100e20012420c82517320284420886597ea01c4046484197be210460a886510562d74104881290cb13342b18557014212b42218d94902720ac5ae80590052204c03e484190562d7401488cc905720945cc80a100d20012412c0c7099a376a409c7af1f8e37ac61247f9889a30923f5c58d02fd1a7e226887a8b9f41bc7e5454f841e2ff2289cf1108050b1608c8bc28467112c6b141bd82aa06e60ab81968353083c1148bf2831716348888f0d1f61029e1128be8814702341198b4700e22d3c0378b4b0146144c053823b16a20c745a2818b16ba099c1d183af04fa0eb41d4834d1391029e046800904662d1c03880a307460ebc0c5827d058a014c5ae8b4504ce06a45a78b4d03721f8441181bd014e2d145ae82670ac6155c5ab84ad0db612445744513811a00241198b4700e2028c1d183af031609f41628b5d168a099c5aa8b4f00de2d2c0ab8a79212a2d340dc87e11046045c70442c5840642548fb41a9969e0ebc1d48b5f054e0a2c367854f04060b120c5c0a3011a08cc5a38071169e01bc1d783a9031606a45af82a705161b542898b570c5e2b520d4c0a30352080c6a041a98cca028c316818b0d92180c0468233168e01bc5a58071169e2d5400b80190746155c329844310b62d8c7cf877501b61b1a0c5c0a3011a08cc5a38071169e01bc5a58b4500120ea41d6869f0b9e098c0c58b4d04762d441a6831d03522d3c1d783a916be0a9c1458aed15e51a7e3018b4f0ac60ebc2ae83a9040635045af82a70516144c31786550caf1bbc26045cf811a08cc5a38071169e014c1628b5f03532d6405180f5088611940d442c5851622343da41a996ae028c0468233168e01bc5a58071169e2d545a2805310b633dc5b18b5f0c5e1b84412888316a5028e0468233168e2d540388b4f0c5601bc5a58b45002e2d6c10882c505162d7c0518b570dba112c42d81a916c62d4c31985cf0cca21945b085f32011173e0468233168e2d545ad80a316ae112c36e8071169e08445a28563075e0e8c0aa855702ae09f45ae84ad04ce12445538add15d2092423a87b90dfd028e0468233168e01c45a78b45058a0a2c05142c5968e01c45ad8657058a0922289cb4b169e2d542ae83a9075a15845b183570a6214541928af0858b2d1c32b8071169e08440298b550c56077c3f787fb0a262d743f68f6515422d34307800902aa055c162825f21ae075a162cb4700e22d3c108805316aa18ac0ef87ef0ff60b2416286dd08022d5c5b2815502ae173a32bc071169e08440298b550c56077c3f787fb0a262d74004818b05921b4c36e8b5f09762d5a2e7c5c10339153e84a91f7153d144e13386d905911176245854e8317097c0c542e382aa055c0cc423396b2031c2b181550aba055c0cc85bd0985078e30186568317098c8bf8b4c820b05640aa802b14b604145b4410d8c561102053c7b5014712ec5af408d811a028c08680050196029c2b183af074605541d4855702ae065c0cc84f31e8a17042088239070a09dc8be410d811a1a7c04683a3075e028c086804104ee029c0aa83a90aae055c0cb81990b8210441c2917d09da02320a7cc11187a111c610410d810a028a065c60d008611743fc40a7814602340aa81570332) (ReplayFast.packedGroup 6 0xa3600181a517e60164003828d182600bc03b81a9000a0b2403e8bdb0f62183c481827503ae3d041248305060e2ebc6c88c46881706ac0238024834b000c003828d182600bc0d4800502aa056c611805b08162f6c13a8047018612240d2440b80b60a3460982c9008a2ebc300805b005e06a4002815700fa05143d887af180a3d047b28fc71b2206ec62382e10c161c6c3828c4910b22e32164c28d1826180401781a902aa056c03e87e30f62097c7a0913301850a36002810f8c1a012470e40cd91d6001204bcd9117c22f945f186650e0a182c7f44003800e06a40028003012e009c017802d0056043c36e80cd094a313c5d3860f04ea075c8e7830518321d2c5ff40cd82aa056c066410f800a05540ad828d019b030c13a8d3b17a1025e03b81a9000a05540ad810f059202f447580bb0816097c13a882f019a025a205c4890cf60a32164c10f03520b243d8807d0597014c02a42c9835200142b181550aba155c2b0815b1e823d9420582cb1f7a1224061825f04ea0b22205ce1f00090b2e0d48c1c821f00140d480090092011c205810f09120b2c7a0867b181a0a345e886dd178d102e02380090352158c2ae85570ac2097c1658f65059321341649048859701543d8807c80ab056c0ab805b00b201545f68b930542037a087c155018103363d1884c8007001c0d4815902aa055c06681ad00060b2461386190da60b2c087887320a201f40298057178204cc19d8c01028a425c5d442cb835200140ac815b181a105c0248025023a014c8a842c9835247c2151c25f01850a3625084a5181d000e0d681a9000a05640aa815b0002009c001802f005a00ac15186d3023a38141468071004a105c6278ba704ea473c0618c19094217cc6c98c0e823b158c0aa855d0aae15840ad9049023a3032151c15502b6305c08e8be0851b05540ad8b9117160476252810584ea030a066c0cd0c3e001c0d48105184e0474140c0271ff5047600288eb15cd041630f805903520a2c36984dc819b001c03b81a9000a05540ad8bed17ee016c3698bc7179a183c4818275008e09240eb80c3060e12845fc8bef0be6364a003c1a9000a02340038071019a1eec0828b6f17da44345fb4105835202340038071019a00143dd811d00de0a04331802900562dd45b5810516fe2da40ff81430be62dc42058b808503023402981a900fa1ebc41184b10516023402981a90c3e01f43d7882303c20c6c7e383a900de15746138bc91882216c21f814318aa1444604873d0f721dfa08ec08d00a62dec5f98c45005229ea066c007097602340038071023a03346118b7b17e600a432f40cd823a02340298009035203343f8905100fa00a4015887516d103360d48007019a047414080050cca02340378071002e00641d18557054618747fd8029020a18cc14642a38352001c066811d05020014046806f00e22fb45e09059185618cc0d18c2c85030234037807100a60a0c1408c2317da307c16584b085030234029841505022dec5f980290c5633f2140c08d00a601dc0aa8281059612c45b78bbb05461b740148bcd138223744c7807d04921ebc3d98bad0ff62e8c16480e318990b2e0aa81570fde1fec0cb86dd08020b2a140cb7717de00a48ff84b0823b1a7c4558c30820b2dec5b58b6f1706113c42d40cd811a001c0378009019a00a45b58143020a2dc2066c08d000e01c400286e3185a002438188070cbe2fca003c08d00a600640d480050ac61574003860f023a308c5c98b75011e12748a287af1046420c7dc8bed019a0a0c1488c270cca18d47f4828120e61f96332801700320e8c2ab8729851a153e2ae83a9075a158438887570ef9127622b8c1f0886115424e8c0c823b0234029800903520474227861d0e5201cc885861d089e06a45b3906716d6153c6294729889e023402981a90e0600a45b38fa916dd1c0e30e844f03523fea33dc5f51f9504760468053001206a40028b7b172e00a4403807d0f5e208c08e8bc500e62fcc3158728823b00145cb8b7b011a00244038ad3188a199402981a9005201f43d78fc7002e006403b83a30aae044442c8075189218d408e8283051b068c7cf42818dca130a0d1c6650eea1b8c363411d800a00244038053035200a403e87af21061c0a003c08d00a606a400283af0752055c7f68a5b0f7601f43d887af1eca3f1c146841505020a0c15281f1055601cc0f3800717b62dec5cb8bc5034644e4131808f0f3a171453c811d087d001e20a808d00a606a452d807d0f5e420c7e38fed0c3a10fc33d8b8b16da2ee404780c9023a048448480068cf7023402981a9178e187400282a30dba3da45eb8b76851b308c3f2884d17a50a0633d81a914b600143dd91f1011a01dc12281ef00e6014c0d48a5b000a1eec03e87af1f8e1ec47b2801717b62dec5cb8bc5050244e45698859182617fc6228c49051a311a3ddc08d00121eec2278807900e113461847bb8886308c22b84550f76307a403c44f089230f44038c128cf747b46ed80050dca06a44d78fed135a0ad44e0454f80fa4514082449d893a20a20dbcbef05122e520d4c0050406029c2a7867b120602340d48071036d19ee114821b17b506de2a785630aba06dc265454f814e219410180a316b6240c10e8b4c836f029c10181a90c6a06dc6fc822904362f145ed860f1206023400481d5060a))) (q (ReplayFast.packedGroup 6 0x5bc611809717e6130c2b1855d087e130204bc1a502b6055c033815f172e025c06f41a580da01a45f9815f172d05be0b7800502aa056c24e888c82df223422181a90ac6157443f8112823b30345f5815f1721044e0aa815b017a122405d825f02b2044c012816f0bea032408e812282df303c08ec6dd11c1044e0ab81ad1bb6406414180f70bee0324070cc0d01c22faa07bc5630aba155c2b09049179a038603380e0819300ec164407d80a6000c051807d0006028c221845901922d4a066cd9105d2411a064c005094206a40aa88eb0182009c022804704be2d245a68dff0a0a242c5b040a98886014c0018005015203240518b5516b62d3c03380cd093e1b945a98fab16bd033600180c900a6028c002847100920152064c467111a032400240a9800a02a4036808d019300f402a40a98d92110c0298003035200140aa80a316aa2d6c30e807d093e128402a8b530182011c7c4825f169a21bc7b2810480fb0014087847080a700142b1855d00a6119403e86e1098101f6001805308d6117c5a98b5508ca110c0028603035203245a7807d0cca18b4054865504762d3401d88710fc2209c0828c33223d02a6002800308d6117c5a980a3088606a40aa815b121602a413a804701750326001805308d6117c5a980a30886001430181a908b6032448580a996a22d3401d856302b20e8c2ae83ad0ac20c445b0911d0fce20b46c880a9169103263188c4a80a7001430180c92296001407a85630aba03dc0048053019a000c0d4800502aa056c0518b5f169e430c3da8b5300fa1fb42508f650186097c13a8b4d020b00ec3008fc281ef06a40018005011a430c07b803d051a01f207bc0050192180c33a865281c7158c2ae80cd80d2132a064c0050dc2158c2ae865680fb2d545ab8b5f16a62d3c2228cf680ab05540ad80bb0d1a02f2001c005000601f422180f5000a015403e800316862af40d2862080fb00140018055023a041407181a9019a0234029807d0f5e208c064807117da1ed425d8c268193157407185570ac61584002800300aa04740d28c0d019a2dd408281a9011a014c03e87b11eca14bc82487af2106208c20983af07522e4c07b808f184e0aac3da829117da03241188073120a044c5e0411d8ac6157426080e3000a000c140811d08b62f4c31881ad00aa180c0d4866502de303420b82cd0bd905be165816e823b038c1408055000a06a40aa815b17da01640f181b304ea0474061802f0912108a0f1c0e317da01641408055000a06a45e9816f03c630320b7c02d00fa1ec47a0815502b61f8c0b7911e850306a4071808d00a6005c00c80050006180c5ba802900fa1ebc4118ddb00e22fb43da8c270cca1b8431685ed05020a8a07bc0f701e9038e00180e3005200ac26e866316d2427c5bc44dd800a0154071802d005e13740f18bd089bb001402a84b182aa056c24ec27501750416016802f02aa056c0d2866317a21284082445b8462240a21fc15b02ae0a8403880de81c70154071800502aa056c05e86950175105600c8ff6859b18b437086650bd217ac407828111d60a8a071c0050006180c0468019002e10fc07186650dc218b42f680f700e20a045da82a2850319941d185570a9e1dd47cf40f7811a005c301862d003219942f686e1075e0ea407b82a50fca1b1a07bcd410ac615741188fed01ee43f2071c05b035201f43d788230f62023420a80030ac615742ab856105020b340398ffb0b8a17343118b7f17362f2489c808f0f3a038c0a18966887f000c00280f515ce001400180f500b606a403e87af1046180c377828122960b3649a8f6d1a5d0a0604680710cbe0a02151c5630aba0a8c36342c99f963cec7e142a381b6130a0f1c4a52001069622d887882df122415140978506038202ac0050006069402a86310ac60e8c0aa855d0752055c26086ef0332065c27485c103c608d42084055800606943188009011a012400285630aba05bc15084c305922af40028003034a18c42ae8563001202340b782a10c06130c25090af00aa097c67a8047008a012401381a9087e1ec47b28097174e2f448928bfe812f001400181a50c6215742b18009011a05bc15080110c06130c25090af00aa097c34c8047008a012401381a9012e1f8c5e942c988ca13ea04bc1a9000a01f47fd87b10b8a189c7a08f651f862f4404b8ba0834b0694004808d008e012401381a902aa2fac5e68bed00b6112403e87e30f62097c7a087f88503383c5fb41a5801202340248003035200140ec805905022af416482cd034a3db421f87af10461ed40ef862b184d10fe013807c859b1bbc332862d176a1b140b742c9801202340248281157a0014001860300ee06a4164846f05990a0602c81d9004e001400181a905020b24316816f050610fc0708c2b0c5233f2070c62b01c110fe00281a9000607641408077059218b400780110cca002404680470746155c7cf8d410f720902164c02700b201f43d788231f8e1ed46f58c26851b00242b1855d05190a06004808d0092158c2ae8281051b169c31681a509950a06140844908a6307a140cc0d089a303a0d2c3af07520a9c4b5416f801e004430183a30aae199437085ed0e521b1a003c0fd01f625fa001c005000e000c22190c302de000c00380050886430c43b8c12800706a400181a517e6308c146862b0501) (q (ReplayFast.packedGroup 6 0x44aa5c6c71d0d321db25c5c5890f712e268228f90970b094c5b147c587f23c52343c6870f892d8e1fc8b62970702cc13b4b81822e0caa5bfc71d02220d5a5bec3f715d12dc68738b7096f716347d84b7980e644125bbc00903f12dd605c857d22292dce2e5852896e3462c2624b6f9916082c66a4b6d87ae0d8c2014b6b82361c9c07043398b420ff419c4b698e6a1e025b3c6b30f012d8e35b8f5096c31c8c8b64b5f8d160a325aec2930ed92d662bd8b5896b706fc13d4b5988fa12bc437914096af1d9c8e48b5584b6297a5a9c9590a512d463ac8f1f23912d3e78f8f9e969b07141874aaf87f61b04153863710f50ce6557833910f52d2e3ab831496930e9c13f4ae98d662ba2163c6891f45018e03182c6968f167435984c090e721cc4544b4589f62d0e786817c8f4313ec3d0817c962f167c35b8b169637154c2af84ae962f037486846b58362296a08ec25307f61ad408e893d0c6e3cba585c6b501892bde8c391750fd52bce2498e5294d71b145354af1874a0c3a576c257076125ae05c896a95d316743bf4abd81b22af21ccc1bf04850a4e1cc829306511f0606d87c095cf056416a8f1481a3035c0684adf8e6a0d4256ec10323752b56121806d04952b4e03981fc959b0404081802495970f6c1bd851305d10be61e483ab05f209da563c5030ac92af60698024955f3d8c44a807101e90ce619c889500e60632554c11b02912a9e1d583a1075e24d2552c3ab07420c42068c0d100492a7e20c84ca94f70b5c3884a7986220c4c02581d294d70fec7a64a5f890619ba52dc2d5004929661e48f151e52295616b85ec92d715f40ba49678f9a052a43bc73310ed25662af84c0927b0a9c49182aa90270f2c0aa82d31279158e2ab8563102612b249ec3fb0e661cb449acf291c020ec2499c11103b20382491c0712179247e1fd8f4a923b0b5c1d849158baa174439f4807900e0c5a486c3b11e52095c2f6490b88321302441c3c9110524260398894920b3c7c7ff48eb803604e2473c70b0bd923762ce8778919b01a407a48ab84a60f240018f1904ed223604c825c910709e443fc2f3076121ee2d083fd0f0121e636085ec90ef1cb42f6487584ae11fa439c79b080521c632886f890df138c88a4865879e02e413e485b879e02e4793485987ea0ec2416c1210b1605f2407c2590591201e1d5827e8ffb0be413f47fb8d521abc2f640cf85a6033a3fcc4eb0df91f962cb84c68f8b0f240e686b184a609e2355c6ab0d6217b22ffc7551f31025e2258096819b17fc06647bb8ad2142a176c3bb05d910fe308843e8f730f9c8a147b38b063c6a051c5ff01451ec602d911a8f5f162c8f247ad8af6470a3cec3bd1c951ca61e48efc8e07088c5e3469f80de1f12199c0eb0665094602f87fc834f069c12845f1877e17c227dc58d09f512c61f184b0893b164424e432f8b220cba118c5750461068e31981a28cf7019c697466380723642219c59f0865038e30780e281971844065465f809e34f232bc3c722f518862bf91aa82e708f40b9461f88c637ba30ac15507a61d9c347867d0aca13f42f645f38ad6134c2d545f18ae6478a2e6c57308063c8c8f145c78ada0ef42d48f3d23b1169e41490c304ed153e2e084f48a5f0a448c344fb87d21dba26ec1e5205112c62c48dc0893f164c81a449d88fa1394263445b8aea13c42e1443f885e15f48de43218b1a3c3c785817d06421dba219c3f901ba0632213c5850b51108e3c58fa68827160c709440b825e388a197c57509ca170a196cfa502f90ba62c5811902f90b962c387550b563e6442e86991e1e404c063817e859b16a4165cf970edd0b261f98614858b16841fe877c85471acc062428d87560e7c0df827885030a9c15580931de108ee1e48e29062108c623e84e50959078e27685c2836f01c480b41a5809a44f20b7c6951f45057e3d6817e829f139c88a411d87f61ad43bd4113837e092a07bc0f714220aec51340f796063cc457b40f587fa412a071c04704ea075a070c32f072e0cb2065c04d086d03260358f74815305640ad840a81470ba40dd409780ce364a03ecf410cf50156271903080a724cc36289648007000c0298b5911ce06a4002815902b602a404688eb2002129403e81ad004a015411b88b680fb239c0ad81550152023405d825f000a40042528489096201f422181a902ae028c80c828301ee025c07040a38152023447380050962056c1d7815907520a9405182e5117a30ba051c07d0886001447380a9011a400425280a2815301f402981a90aba1584036807f00d201ac29483a9075e0a940ab89af132626f408c80e280fb014c03e808d075201b41d78069054a0324054855d0ac201ac294800502ae10cc0658ded01c72eec1448b888197053c06581b708963082064c55d0ac201ac294815713ce0b144cb40a980fa023400280f501c5028e0ad81550176097c80084890352025c08e407d91ce01f40424055a00200140ad81550176097c24484b100aa014c0d4814f02262f6c60980978c02032203ec8e7000a23ac46640538be2025c001807d00a6001405190c3084e2d4c2fa8b550c3a06a42b1855d16ae171c4368fc70982130c6f5843f169d025e03e80970be22332029c5f100a6000c5ad807d0ac6157443f8097a1ba023203ec0530352158c2ae8443015201f4230846711ce) (ReplayFast.packedGroup 6 0x44463e89046a21b0db4613879ca21706ac0d68242a20712ec6af50fb87de0e2c20850d789d6435a7fbc0ff1fed43e60e080b704f543de01e80bca0ab046c82a50ef85b20d425aec7550e462d72876c3dd21d70dbc20150e38d121d7a86fc81b1e163de2863c723218d2c961eb83dd1649436e08c8148a1ab3c3c78587eb230e031c86a47ad882e10647cc87aca1af194437f50638486418c12450d58d320aba863c3e306c20b440a9858d09f6301c40b88a5018e093440690fb054943064518f78a17f1c1439d50b3901224ce21989331e192da61fb8b68a15f0fac856c3830821425e07f90958e2a0bba0a7c57b0d12053a627c57b0d1211f4627508389f2142283dc783054541be38291c50e751fd640187f485330eac14c506787e607941c190670fbe229c27d91870e3a1a648cc506787060fa42c687eb02fa031c088829b85920eac26e409985360262831c041234d417e0f284252342060c1645059901210ec126843301ba044415281d9064d41561f18727201e12c2828c1f1054941361a082a4923f1b1448f504b9e1e3c2c3d083ab15ed4126304827a924718c44915047877a15c407f8162a0730f5c201493d87da24f257bc3e915ed24f6129893c905b0f84416493d927a1b14797503584a640a61fc8e04a04f1f440b14df1809e37c280fc7d310060baa805c1210b160cac87b817ca0130fb42084ff79e6a0bba7f6c00d002a020a7f3c27d04f2011c85a4b9d843a086c65148cd808e011418748798f062c2a123c8cd048d1aee35d887890273e945ce80be8d8305542bf85a11e3e0f341fc82d3214e3ca438c91c910261b0443d4fdd8b3e3c7c7ee4fdf8cce132a7eec3f916c63c340f48aa69f8b0f342a587669f7b3ed470e4fb9879a00448e48fab8626012c1884fa9807e09026c9c1691b253e960098009017d3e8e3c38f469f33007c00880ba9f1715ec23e886f086a3ce2190c3e306421f3a7bac58d07d205f23f5c3e90fd53dce275864508e13db670e8041061d3da68228fc09ea3168406e86c517913cee12c80af09013c66304860506292dce2cb8b729e1b03747864f138d32031c1544f0d8d6e0aa2782c5e30bb61cfa77ec12b22c53bc631b873e9d7b21cc3b842998eea0a62751c2592301392e0d781ad054d38a687b83269c3f461c1f4858d1d4538761878d9103a530d661a877085330a641a74e138d7a1b0c2f64e0f986e0aa2706c12b024a0092702c0dd086637fc03982a49c030c440258fb49bff0aac15286352179026604c914c9bf315fc0aa9169181e19940624def8af63e8c33e8c0e9bdb23340424add8afa0f2c56e4deba1e643840ba4adf87fa04bc56f4d878e4a361a6eec4ff0ac92d361e58103169937062cb8bc897af2f5c3ee4d998e2603cc78e4d939b2244c418747a18b1a0fa47878f0b0f41364618786130625358e38e85309ac3061c7084c338b3e13142608189186530c623e84e7098e1aa46184b8f87ea2e3a42cc2d310b129e61b58773051603822a5c3110c1e29e224ac41f0a0e152c24a4d3d8486092c0368f569a77139c37f4d2f81d2041a67bc57b0d121d9a67ac01b020d33c67bc88a70fbe0ba2670c12f17bd315620081a098a701bc0994b5d87be3c2c4048b5d0875313e88a84a7189b01248164c4b8b360632624c19907de1042623c47d1c2131162b880fb0a1d310e3e787d31e16212c8b28770988301dc0a34c3f8b3604bc0c64c398f0e2fdc8b94c378c6e1cea61ac7a9114d30be1f88c2e9867026c241914e8443323463d8221192930c627384c70d5e17b433c8611094d30be3c58ae895ab02b456a80249857168478f4c299092142a5e1c62d1785309e7918402984b1c94611c4f9065b162c1964bf78d722fda443c887029930662b88c189843406400490029733438401e8b98983f13fc2984905830e04ac0928904983b1f340a64c1b8ae20ee460cc0fb02c5305e034806d054930562cf8f1e98270eac17d827898230f2413d830d02e9303e16280c50b4218cc5a74c0d8e461d32604c3c9061a09d40ba4b6187be2d82602c3c90afe18848b4830905ee440c0ba4bd387920bcc5e94c0381f63c72600c11108652ffe1e481cb17052ff63c3841097f718d43634bf98b3a1dfc3be86b910ed2fde35f91c897eb0f2438c86910ec12fce57686c697e3004c0fc4b458e3a04445a24bef8f221a2c37b4baf8c5e2ebc39d4bed815a027a5f5c2250452083c7184be98d32461a5f3c9670fb92f963908c0694bf458452f85ec96870fa42c68b43230d24f63628c810c6e24f25f1c44719652e461f48b9097c332641088cd497bf0b4c1a648cd80d623325edc7d317af1f340a44bd384da0ec25e8cabd1abd2f3e2a8855509952f3637986e709892f2623e84ca978f01ac0994bc38c5e1e025e0cfb7203209f25dfc59709812dbe5b78c9896a7165c5a94bbd8c6e01c40fe4bbb80d22ed40414bb98caa3f34317877a976b002c06f4bb38b160fa4258812116852ec61f38f78975f175432a4bad8792072c081830e973702cc5cd4bab8c6641cc39d4ba9807a09da5d3c71d0ee52e960378fb69723094c1528f2f018e1a645c887ea8477073411d4ba3a1ce46443bd4ba180d601a40c64b9d801a04e25cdc3c902d202b452d830e9733004c05e4b9780da405a5cac06d19c12e4e06e901297233c348c34b8f8256)))) (q (q (ReplayFast.packedGroup 6 0x305420a52598792105c21b847d0982157448683a704f206ac52f4c118792488c3b3871916ea304421b846f02aa1c5c38c85a324b2496a609c3c9182525a62b5856912d1496e29c819f0b2e03640c4890b1735496617b8539033e165c0c4890b1219495e92b85a324a9495e52a84eb0b46495c238847509d61be429c860d177e11f421b52578dda295427587910796488c2d1876724ae05d43a0847d0982167c0cf52578796055417e8c33833e03746194a558b46295492ac7910341494e007801124a30f345abd1c90ecd2956007801109d6488c0aa83cb020605d405980491ee611c4376864b16ae003c00892350b3e30cc7818a54a447154491142cd8b0a0b325f5cbeb24a208441138c8ca4a32fac64a820d1945493e2bd84a6a49b041c70e4ac785aa2b1a925c6830d1210da563c2d7158d49263a08174a48f0f2c35a8313062206ac5665245833e03742a252438afa129a8cfc155248215fc8cf8766a48305542bf8564a47f3d8c293523da47a2652918c1ab246148f64bb85f1134148ee45e82b3117146de2c391b702f548e64ee882d13cd48de46680bca46b002c00480dea46726dc50882b713c124361e4890c95e72bcc7365231835a0902917c7d10be148b67538ec5089e330a915c60d085d37d63928df4a0830e941ce83169bab0fdc396913290ff161c8db817c85ff0bfc43f422b85a64102110c5830b5108566ea82152456082c1118220842b37541158215044148ae63e82171b9537566ea922b040e087c110522b9c6208246514dd59bc237541098c84900f0f24024804d100d487690e899ca45301bc0388bdea44f168c0d04def93c60acc4e74b9b815a0f2c0aa8f29242e09ac5cd45459bde1512912ca01203e285a90bc3cb02aa296e7948a5b07612a8e1e5824b038a132c2aa849902e915164ef8545242e2a8a911c555098148863208752a43f265c4ce82b7132548764ca82b3132d057e2c383db02bd486e1e581550bc6223448e5217856226d290ac175004a154c07852138abe132a1bbce2906ee0d8c4d9520589d613128bfc6f30989459e41e85aca28f1d5c13d4def9bde271415e89ae9c530dac50048eb802623aa6f7c2b3056e26b246cc5e90bbe1cfa2a2c2b113950dc62f485d70e350d761fe8dee849b23641268f47228d0bae0ab9205031909364fd8a45049a23641b882eb137e282c1ae82d11c520fb40c78545134e07645c84e2994160b444df835d13d2076c2a2c3e3031e15144d34e058c42459c8b442eb91b226fc4ea81b5077609340c789a706e2282c16888d9137e0d745bd87db10020bac07e8a3686e30dc41f5824d078a055446c818f0822269c8a38253222e2e421b8ca4311b20dc261fc1f30d860aa2126c24d0331151608b8e2886e326fc15f89d4849b23644df89fb06e20fbc4c688d9137e290c4fd8a452426451c06e8433187e282c70283e305a209341298545036a275261fc3ef187e0cec51e82a90c7e1624390869923e21daa8a3ca4313d20ae44df50219f9a18b48104b8182921f243e588090fa20cac1c98c1890172e04168917f10152d7608c8bd705d123665ae859d1f4e1afc35c914711b20fc43be8199078a482a8a3d20f141627ec1af818f13f626349078a0b05a228dc82cc715228d2d7690a8359070629144fd8a0b05a20f8c3aa9199134e0fbc0c7898d02a20ef41e3921720b22d744f452178f9e1ffc90b52198ae61e7290bc3bd01f21e7417785670e261d8a714ce2916f548569078a4513f6282c1f192132332269a909c3ef24230f1c208520f878e42ba906c1fd06a50cc61d883310549482e0aa920aa15b0f14856520b8afe2d3a904c383070a0b7a20ad145082a17b25dac069176a0212903c60f03ad48168fc83b098a747f46294b8383822e0a6fcc3fd02aa0f4c7948df8a3f30d148fc5203808242d685a81d50c1e1d82900c03d200547fe2cc877ea3fb006c00a80de91cf3c7c4738564882b105400f80dea2e30b7c1d84c5198a245c43af4def82ae3ca46f74bb987e20f1c5dc86050c061d828fcc0eb23ef1c3416f500b87c2402a0b3c3bd02cd47d614b835682cf15c40b351f396c247c6705875092d70f3c4b551ed80e63d528f5c1751b2e09da662c20b1989412e1f9904aa3d331448b88760a2f743cc01f917aa3cf0ed417751e587f241628f1c04b04ed4786200819ea3bf04bc21951cf80921d028e1c4fd0ac946f67d290dca377166c0aa8ddd17a146e63908eeea35703f478e51a7901a2e028cccb7b0fba20343918b80a2ff093c1dd879897030b441af8b80a2f7005408551758ba2183c69e4cf187d233c28b6c35f05dd4596005801b0215458e0598174968b00fc238432787e607941f4858d09ba2d141a742858fb61f743cc880d050a0c9a0b7c3d102dd454e16883d72072477c194515187a20ec28a6c4bb2229452e308871aa28f0ef47fb9046a28b007400b80dea2870fdc2ce913f0d721e0280fc7250e991fd61fe81571e521fd43b24c0f8e2a3c723fac67f181d151607c83bd02a2407c17585450fe9407e1de80f9203e1e7289fc59d0bda21dc35f8780a2731c3c27f82dea26f0d6c81c513385b60d3a898c1e507e62e423f9c5510fe53af61ee8ebca2570b441ad91e0a24b0b741d851238036003405e4af79e1e3c2c57b511f8d321daa88ec3b521d9446e37f84bb0ded) (q (ReplayFast.packedGroup 6 0x13ea2acc5590b8549ee51384cf14610bce1e082f308210b2e2c282caa4f3135450f5277874e104293ac3c70ec149ce08b83e110fd49c63c98762a4df15e40ba505585a24152933c56d0ad22622930d1670805497e1e38791058d459e8b3882088ff19f423f50eb876a43aa929c787110949261de8162a48301c44884499977a126282fc3e705993d361c1905e84670fe47a640a380c208ca01bc037014547661de91d89d4703547514b558d7a2d5291cc3af000619c41d1827ca44b00b409142e587d20b9230ac57f0c2945f62bb917c8503392c14051c18afa47028dac58d2369456e2c4915a902f0f8c40b519787ba465a0b2c3b902c9390610e82051c8144960ac91248477181411d4aa38b0a2a8c2d452138b2e14e2902ccab08a233320b2cc2702c9476e7858d20a37718bc2534a9b8b0a161c2c18a9aa2ff16142c389aaa1b30f6c17450d180e64092449c3db1125421691c89969fbb165c2944ed78ab2484a67cc013001202ea066c0cd0b461e440cf443986f626d20b6ccf90a4d03c611182091c810336078816d07921b8c5cd86a90d5e1bac2cf8157019a10e2694cc9b088e3272692ce570892398a027c04f0861297e2f6825714bd03c62d18d250a7e1e4469280cd0b3e43440b680f1249213143798113170a48cc54fd2211be903c60b685a30f061a2c69280cd0b3e434454f83c902ae0d6426584c50aaa12142668b5717361c4c38c8307085e09e41d38d5f034203c48eb89050b5a21744308f0b0f4a34a42b5856916762c866908b209a5334a491283dd238e3de45044df5995649846664d298e7a499c51d8a0f148237d45194d25819a48120b6c0cd02da1b8c37884c498230efc0b14b57879a1d9a5a8ced7114d0b2e16585aa9547421442e449999f2388c8c842f3874a0e74188412ba1ce07f41fa812b1abd05b63c8816d05e612640669227079a1bcc12586eb0b3e15fc3b3830d154505b63c8816c95934364265416d89321bac17985a303420f342cf8157019a15fc2a28b63055210cc1fc91db07560964039816d1b2605d224cc2f3019a2b2491884990d5e1aa42cf8157087338541e6843895931e446088499819a1312179c40f05e510e65a8876685e7489c1e5859f031e15fc3b383070e2e1c640ab8f1f05e61b9c35786a916a23fa40d7824510b20e32179c0cd0b3e43441e5835902ae1e0c2d1818f0afe1d9c38987190e2e0c2418381751f4a45fc37c84cd09d610e429f819d0996157c24184850932494c5ab838d048a3f7480b8527027216b443087a51a4a2b24179925f0ea52b266688ccf195633346418cb5052209942238ac89a4b34a4630813f1a492d5e61f825d10b1067600d800d017d03363c885a3019a1b8c25e86af0d5212fc0ce83c916ae2e6e0d58b9a96af2d5c0d051458afe1d9a608c6b70a8906763c880cd097e1aa435784bd0d6e1b8c2d183cd182245140ce8b57a48215fc20d8b5698230f340668099097e1aa435784bd0dd61b8c0ab818903060ec47948c110af6313c56e91cd23762b1a608c5a303420f340ab81891e52060c9208c110afe106c92991baa4db2274238526b87ba17fa4acc07112b149a64468858a48b499c922925aa4cf28a48e38a02a4cb1154746485982ae21622e6c3bf0b99105646884cf119d03c608180b300a103363c880cd0792105434580f108fa139c2bd8cf7249e12b438c8049086949561dc8164a443497c74c84491d6103c62d180f1033d2e6e0d7827881e3036406980dd0b3e055c2d184150a7e03343c1868b079206840c481830afe3ca43b38f1f24aa2b343898c13087e02cc5cd8abd06b203c42af84ff098213342d6885d10c23c2c3d2922107020bcc3a99263a4be32ac930c4471969497e22784551d0949762b58569164d48869199221135e270c5d889bca4b728cc2678a28a42b0f2c56686b5242949666618db7028639a2764c671000525668c58d2d21fd12e62b585691455129e4ac8530819b03342d184a709ce12e43798ec9246209241258071038a1d04046879124ab0f340d0819f0afe034c0b68174a49320a4217879f0c220c52738ce71044a089c6664e71994208a4738416d82da3c7c56644a78b46129c92a5245899e41a68e38a04894f105425380cd1d9248c41e585a30f2215fc0cf859f01ba034c06c890b159a05d43a081c5169a092c12082d30c8e3d5a253cadd08fa15f425386890df13b262d18791248930ce302860906210bce5018a21143e28a42b791c6819b168c83484150a7e033427384b90de21bcc25a8385079a0e040d0819f030615fc60880dd01b21d9c2968307202e0912066c5a30f0641a41c283cd0702080c1ac84150a7e0b8c0d0819f030615fc2cf80dd01a603640c48f1f1e522b340ba84c11866157c23e82cf05e60bdc35a85290ece009c02486ed2492048c6bd8e8d1d9248b4066524994de492426792579bde284a924ca2320aa280a834c40f20d1467e2fa81fe894f1bb47d784a6a0d3168c9224c11879a15fc8cf800d0202492240cc819104129be4ec89ed05662872403c56d0ad615a4537404f809e201a20ac791082929563d28750882b495c1e48a5509d6488c2d1868b0ece1c6420a8471086e11f45ba9069098110561e4868b09d6488c3b387170e3219146098c1124b210540499071017910561e4827d21620e9c1d78257121a) (ReplayFast.packedGroup 6 0x21f602984cd2345014e43e8053116e15ec615927a916f236446d894f00a721f495b80531876068443e88e10d8a22bc46d88bf0b5a217c3e888c3057222da461c3f111b615b420d83850f3a230a455c25307f6175c01180110bd20f0c800827d04ee0ec4338841b241222ac0ea49558f0e05ba46cc87d00a616f47ea85b5185521f62f285df0d8e21f446c92db0832105c47288b3249e1a5496c92a70b2e33c446b48f987d22a8a477c4171d2e3abc2238ed091b323642c885970a72014a46cc5df0bca1b1c43e90011e3e15dc95392db033121f602985bd096e1a6426688db0b5a217478592a711ca16143b8839111aa236c2d6885f0fa2306445740538372014c46c81a080a721f402980ab24fd21f646a887d11b2008c0088787020e22bc07d8d8290fb2364029869910fa23e4472487d8bbe179436383ed11b2014c26681b90d32440c27a88e50372236c47785df0bae008c00c80110b0a16ac42e8f0b0ed61c7494c81391e9a020c32a887c91f306e446d84cd1e21236602984b7254d106e1e38bfc80a702ac20b805308de233a029c1b900a6167c00c8011082e0214041846d046e08fc20d92a70341106e02985df0bca4b6c363878711b1014e0dc85e50bbe175c0118019082e25c4029846f08da19541018237047e3f540cc86c7078a0fb420892a70b2e12fc3bb8135053623e40558dbb1b3e36cc4aa8da680a71a640dc88db015623ec2c3895d10ba3c2c20d918707ca014a4aec0ab0372236c2d4856912b925c60dc819e88373c2c78781b911b6106420d858702fa05fc8c38111018e3f74261859d05d225c296dc4190b3e037426148d98832106c7ea859d07e20b14261841103060e7c7ee834d11b14b6620c84171f3215ec2544f1191de17fc1f488b2929f253c4704d5b828a356a4a7c4d311a123f686c8f1123f523e647e894f023223e293dc4cd1fab167400c8419003e3f542605279a4f6134c93c4ea9882e3aa48d8844725af113c6544ea9882e3a0c5f18ea88dd3106420b86e90dc2490a443cc1901f6221a96ac11910fd4af622192bca5a70f6c968cfad080548be917885e96fb1e0c5be52cf86e24b123d6c16f0f5930ae0ab8c2aa59b100491352cb8032106400f859d0d66132c83d80df25931e0c7a3477b8d1245a2211c78b07e2108c3bd859911b14b1e07e85c4a55f063c459521382aa15f478f48ef8ada15ac477508190ba16b269ec6c709892bc65788410881b1e4431091690d160f4c2bf92af02ea10342ef80192102402420883eb2592484c96390f30ca234f2909d213254d4b2695e88cea1031e4431083d30afe4abc0ba802300224202963c41708de1bbc43e4c0f8ae2303a962c3d10d161d82774c3d11dd14b0e31d8752a34715ec8d152c1a08e405428552bf80f6053295ec53f015534a60a687cd103e100a692cd291a4a328a95dd0d902322f5a95cc10b02e94ade2ce92a6a56b1e44345918ca5671a2c35852b19fb21d4a86fc3dd21bd4abe008801f24be1e4405f868b22d14ab61e981749a4f0dfc69352a387824a8a876c3cd062534a6694844f08aa394286fc3b521be43b2955c2d106c21c9480552a98e460da40ed8e32a54f05542bf8f1e9e473c8c0b152a59d2e124c68d52a385a60dfc18952a185a60dfc1f5834ca53b4a342f848ed91da256c052891a82f7031c0bd528587ce2a8a941c3dd059906e694e92830371468e20c8417234506e62c8928509d206e42bb85c283734a14274890b0b22106426185e50bbe16e40dc86c701ba1e4c78f8155032d4a1694892a0a003006400890010119445e2bb85930f0a170a0dcd1170f1a06e4942511782aa15e488b52a1882e4a7494fc4e908d94a7605588ce9faf163c2944fc387da3f5a2fdc5fb1f854a562bb858f0b854a4e1328104a443099443540ab8022110c00c8085015537d61318d1c81574a5420b8df5244202ac20b8df52526488294dd0a30a1123f608b811b11f902ae37980aa9beb4a5494d929d0de637d294ec417015537d620b8df4a537105c931929319994a6620d903ca52f0c3413d5295882e4a546558cb5088a330a94ac417252a11342298e84a52b105c74684491d4d3e4e7c98148a39b15d48e6490b8b22242a28fc51f0eed4a4e22192918bbe175c3294be388aa2f8a8acc2d307924562947c0190022021261dc5bd0b7e16c42da8c3b1e3d4a0e00c8011082e13cc237928308d94a363e8885f0b591dde2ef85e90eee1ce2945c5bf1d2d4a263e9884b0a114a1e1ee840286f30de40b252858b6616e478f52838ca2020a88bc5931e3d0cde19b911699eb17442ed8696956333d43504a5781fa03e452b4a51956203ec52852718aee49c267ec20f00b233f2940c06d010544b6025912ca4ff138c467495f8c6e1ce2331c4470cc52526391894892ab0c7c4aa872112be1c0287ac8231f8e43d470445cf9f8e20c2270c48d0bf2173c270486b8c560814128886b020949c61e392709f8709947e14cfb84ca33ea826c06d008208bc0434ff38c5a18d4122486793ae270415e8a1a8fdf0eac82647e781f62f6c60c47bf8d3a17fa3decf3d0825171608b8fb106be2f5a055c8671d7100ce019826301561ef43df85c50fce04f23dec25101561ef43f7486799a6112474f47018c563fca01ac493006a1c04433527d9f8e1102439c87322bd3e5e2c385ab1f2e))) (q (ReplayFast.packedGroup 6 0x2a9a43bc00510ed0a06002828091c3001447448db800a458230ac0050c291aae00286aa91af00148eb48d5800a472a33cc0050cf1234600291c8919f001484c48cb800a3ffa463c0051fd121160028844917f00147cf45ed800a17b2012c005004922ee1e08af0916f060c29848b3808610c2457cd2d06a207e2455c04d1f5d1fb6042803f02e91f6647988f7056223d2014c28b005233f23bbd11320611d6693e87e08e97174439c474986da23f20b0c0fb02c119ce002827d04f2024c7a745f9800a0fcc12982d31e2e2b9c0ad9239119a009491490508bd30eac1d0830e8bcb0dd41bd8aac8bbf295c52845d7821e452c3b34537800a183c47440a9800a02a40464535801a410a28fc705226512be257851f1a261234686451f8922124c74644af9d8e34742478e9a883320243cd832b0726100a0dcc3b916d9014e390919680471c848af4005800a06e446d4005800a232c02985a3000a22bc0aa857f00462394953841911ae166c0cf441987ba1c84166856911a9008e6158f1f116649ec2cc85ad0046235a20bc37b0ada109c7d6801080a7168c002853480471f6486c40198b261de2008c3b9250d00160298011000a007c47240058372236c00c88d10ad6004428f802311c2001402985850b56217478587b9172622fa00fc5a10279006600881570af63052008c8b30046238400281b911b6106420b8011003e499c34a924f12aa133447283e90031007e00880050832105c2be80b90d2a12ba00cc2e50f7e22fa008c0110372236c468856b0046253c45980050032007c29b80df256e175a008c1b911b623442b58023129e22cc00280190022007c05e853701be22ac2ebc2e511c914de0dc88db11a215ac011894f11c2001402984192026132c45f859d07ca1efc472451f804606e446d8053099a433c4a7408987d60222211c37f1ef9106e2c287b8882b0f9c3df440d87e2106a1b8c3ed1e5d07fe5b7895d0452389a0e9cb511a41008e00281b900221034345925f0f2249d496783c3200e0c1c6244005800a008c4574005800a217c3e888bb077e306446a40058372236c00284cd0b5904f63c38fa681570efc60c408986fe43fa011c3c50afe06e420685e50bae02ac34b876706e21c4c8c6878711b625a49538581000a133401180190022007c05f818f0812103c0ba85970b5603cc17e813511ae1ddc42e885f06a23c2c4248f1d011102ae95385810372001426688db027a16742cf85970a6e02ac2d6896511f6258442e83e902323f4209ec4e30009030e10482231c9102264b78d211299021e207824a806b3e1410c821d040a38c2002c00500a6106401a9213177e433c2ce88d7116633c44724035a5b200160dc88db000a105400280190022105c01a80c31d563a4404480870a3d022620b803501863a4475581d3000a014c2ef85d70bd204f411f8383198e194c211873b089225944a48088827b105c01a80c31d223aac0e98005027a08dc28f413d806a030c73684171d2217e409186010406014c7698eab1c86019c33987b50fda3d9409e81ff1a2d19ce20b803501863a4475580050a3d17e601a80c31d56105c74881d3000a05cc28fccc70892233a061c1b90bca175c34b81d30dda001420692bd0022007c06188ed1a35074e2f285d703a625c434b41d3806a001420b8eab1d223b3c22388ce806b0014029867103a6147c45b80348a3f1e4437a41d383a619c402987910df5074e0029290806b246c4ad867312c500162f285d70022105c00f844317fa17e434b88c708e2001409181d3045e02fc28f87490e963a3c01a8d148e93014c68c82670e911d2e36588e08a3f014c20b8eab1da63a44767919f1c8500162f285d70bf21a5c5fe890b082e231c5fe8011003e001428f8e8f0eb22484249874a8eb3004400f82690e9702fc68a451f800a17e428f474980a6105c7498011003e248424980bf1a31147e13286d9125107fe82784c4800b105c2f285d70bf21a5c5fe8e910c02231c76780531da63aac002847108da110c0ff8ed50eb23c7c2078e6d0e92147c04441ff8e961d14736808920ca07fc721490b8022105c00f91691db2030c952890b1a35231e2f285d70bf21a5c0298c3b0bae17e42ef86550bf22ff40dc88db0f0e16b442e885f1e161f4446888e51176325469085f1118e22bc83392ae992b22ec47082b5117d17e64b887910bf200445fe85d70ca2074c0918011003e030c8f78d1a9877488c8c645f98372103201ac5f900692ff602984190982167c0dc88db129e10340dc819892e3014c3c886fc921709a4490490380b61f8a2e7c44b08ae329a0dcc05312e2242a029c5cf11b6014c0dc85b1254d014e2e788db120615d402984f1239a1a3420b84191f3212a24b8c5bd0371257610d8205043a3252481c5cf11b606e42d885b500a60064008801f1f1e3c7c061808c91df372c1078c7c90fb0f741bd81648b9f1a6443e80530b9e234435b88bf07ce15ac55148d999c6123c6ab48c39d2e3abc2248cca916f4a3c754487d80a64b2c472486d8782349a3d6ce270422375a3b5c5850ed51ba61f185fe8beb4a348ec45cf90fa122402986c90832105c3d686e90afa230c92184a90dc63a5c7578ed111de18742fa88b70246240c1018f891e6621b400085ce8f5b014c8d186eb0f59230e2738052916f17d401d821d1e65) (q (ReplayFast.packedGroup 6 0x86c646492f86b60b448f3492d87a209fa495c3d1256500761f68e42802f005c00e818901bd249e2b880ff06de2fe2492c5330a5924661848388922f1d7c3b283cd0e350bb62c9877e817b003c00e891705da384c05e4917835e06ac48b8da505d9245e0d781ab078e09dc0c0420b991e082c65b49138d3a2d0a487c96710c1241e1fa8ce091ff13e455e48f1870231d2469c5932339230640d8f0f1e161272405c5871f611f661eb85d88bd7045c61245d987722b3224ec7eb1e26461a181ccd31b7a04fc6c1402180421f641ac81811c96232424e83030bb222b40cb88f111c6004440e8ce311a517660c088c90fb2127401083030612003c00e88ff1b21127601085d90bd61c6a130c49d10350086483880b1162243c130800f0042042c48988c111a61c5407e8d7f0b7e1882489c181033d098648789070fb20d640d881ab07020f2c18b80f3122618846c88261122e25444a583b70b0e4b4c52b4261830224643c183fb04c124660c5897312da15a49394913918a045c5eb858d1202238a487c181032d241e0c088c892031e1431048ff8afe05d405f923b05da0fe4163878f033d23d6237823f08d923c61fe8f28901706040d7923b16c60bb23ecd231221606040078017010a194417647998afe4ab21b4c4031fb21d42176c8c911720b0446f426184c2243c49882c11275098613089190576249a130c2b3056a255a0c0ce8f07e2238c2f58e8f07e20fac2f0873b05da09841f683ef07aa06b400b802106d20e1409987d90b1a1e644838723022e3684144828b03011e660d681ab0e46045c6cd82051b410da674785eb07e20fac2f0873b05da0fb40d6879906d2202c954890086d306b40d589070e460da471982051bc91e6691882611d263a3c1f885e107da0fbc2f3800f002e007406f80850ca211a469e42ed9d1e0fac46242619d1e0fbc45882611d1e0fc4471426184c23a3c1f6879905d9202e15888b48f333a3c1f583d5118a1d540a988c111721c8c40542ed921e0fac1f6892f125a1d540a9811705da1f6c7ba42ed87d60fb4497835f05a20eec1ea880105da1e62203c2910516350a130c7131d1e0fac1f883ef07aa49c4130892b122623d448b89250e4634848d388a484c317ac74783f107d6178439d871324e20fb41f583f107de0f541ce88ff04c21d8c3108567080e161447889410e460b32478c3bb0e2a23c449b894b02a23a6a203c9470e2a25b2130c3ef07e20fac1f6871324e223fc3c8840704c225d415a893e84c309844a982b5125d09862c281ab0e4624e41b08c0b04c124e649682b51289098639183bb06c2205c1308de491ff25cc47f89511272250c1dd81530b1a3a6e12788169d270e148854e8f835e06c41e38e4b0761378e6f182631a0d392e0078017003a055405d808c9c8706bc0d883c317363b241d84e138d2a38361e88b9a9b9705740cb4db382ee065a0f1c59103c513be27785c29b4b0f4413b4d9f877a44326c8c15507a63ca26abc7970ec919be39a8c808aa319dc6ab877f0aa2156c3b283a10cdd355e1ce83a70eca15543374d2790ee3e1a68ec73117ed34661f98253055605541e783b105b20b6c29b80ad0166009263ac1e51ef92e76522872314152d2e5a5923907da2b9c12983c1075a23341408b9d06260c3c0d58d9118e931f62ae85610a4e16fc1714c758e2e24d2635cc6b18ea36940a28d5898d731f463581431ad931f60a0813f193d238615588e105492d2e63e8b9d07da0f042088d1904ea2d2a68cc3ed078231f478b8f1504a63c241468c130ece011c3e3857f200634346ff4c7d9e2e0fb478a825307823c8413b81cb18fa1ad406a8dfe98fb0f04129827707da42c4307891d1e5224d4809807106e12e7612983c107da2e7417c923907612e761f6804515ce41aa113cb9d18fa089c1128c8498fb2e746f0822918f92e7610c8b9c9a2f17b4316846c9a2b0aac72580d09a1b004c00480bc99fb165c02a45138a2605f2432c69510c9338e3e88c1a88ff096c23f4ca7883e15bc28744958ade125264acb73098a044434c8b42987729643be4c398b06295a618c7150a1530ae398872b0bd9309e1ee837b1ef21f54008486f88fa0f4c2bf86950f8e02e4437843f1e71216e34a885a90833c7442082e88a6f094c1528f270a6e09da611c253015a03548c04c1586f61f9a5fec5930f1a0fc43be4bf987723c8c0084bf78b321de2180c4e906012f5e1ed8bd197ae05f25c9c78516df0f343b14af18b2615dc3be8a590efd2b561dc837b159b309c60c4abd8ae203fc9604aad8232308a420c84b0fb9078635f86b90bd900b6016820900b221040f0427384da09cc1d84aa78c5e1c342f64a5f8b9640f252dc20f0f6920c622584d71fb620c252cc6330eca199445f4a578ad216a224ec58d093910ae21580b5095112761f48f0f1e161fac3b880c70d321272528c59d09061ae426349718092043c21b86110ecd00160029246921b0014486496f800a297a4b4c00524a11ad600286b492cb001490a4963800a296a4b0c005242d256e0028acc929f0014706494d800a44fa4a4c005228524d60028e128d77001435d4929800a2fda490c00518611fee00287fa923700145e8490b800a2b5247dc005187123de0028bf88f8300143e048f3800a2af2068c00501a123b60028a5891d3001449a48e5800a) (ReplayFast.packedGroup 6 0x26f489881a783162822048c091034d44fe1e78d7f22573aa451f911f8576279a0d9c1b305e144360c8898a8f430e9c3d0510b832a28f2876c7db114613ec7ba90e38e3a044404450c194ae28d285bc2d306fe0f041f58657147a28d42c28a5710ba217c78587a10fa226942f8885913a6094c4f3841b1f7228fa858cc19146942b61bd80bc8f871cd404441a7834e1f0a855c3d102de10bc91586110ec1429635c8710a13309644a7506b86fe2d2a832cfab129d1f5e3eb9046a0ab13f453d455d8efe15741ce88db0aca414633387648fb30dec3ec504385a20d8482c45518d4e1542800c6910ecd3ffe23e84e3177d3fee0c184c49fd3166c0aa84e308fa33f42b2842b09fe23ca7f1c59b11aa06327e8c62f1f5b3f6432a40b587a63f4421f8fad0f3102be05780b500493f7e3ba8a589fb3181430189749fab497c0cf4fd1809a44a489e89749f731e444364fad821e25d2192c3b50e2a0c942014f9f8e6a14c27ccc6ad1a3925c62bf89709f1313fc093810121493e1e16285231d713e1638987c69e671c847994f598b42005a7a7c59d002d25c62ce85e081970f4c2bf89710f32013406584370c1a25d2794c0fd1e513ce63c28f469e670dd43a64f2b8f2605ba40cd0dd21e21e62192c81906493ca638a8324968f11f42728b469e4711f427885750d121e3c0a7924f0ebe3c7e024905c8427164406e821296eb1a545ba4f158f3e174c9374f138ae6367a788c789120245a43058677185640ea76ac42f24563b4e308875e9d9f03f469443a987520e8c00e4ea987f6007255ec71515793a6e2b880fb2512306a749c39311893a3e40890c09c97405460c4e4387a60072008c37b0021301e2bc830097d33254063817f180e1f7c38e88a717d213a48748bbe9c670dec7f144ef8aea13ba709c4fd03c138362418c2a9bcb1c941f081210659143e1fb801c8a1b0f047f743258a1a150c287402d864a00b26d2c16923c6042a5b3c59d16cd368613582fe9b3703440c64d9785a60e045a68b8f0049364e129839f05b209e47938047004936461f981e5054e23041d58359064d17961be85e48a5f3c3c785852e9b0f0b4c8764d7f8d161e0c8b44d5589ca3d6228bc5430a821c8428b4d438cfa17b269ec04308c63eba558c0451561349e3778f2c9a330fcc1c1919a9a2f0fac26e91a103ca0eac38e911f054d338e34580cd22d1005e1f883c70af6005a109c4e52061081e1038ca10412377a103c2070426320a10fcdd3043e38ba58cc3a51e5529b62c884e5216d298653080f901fa29b2530ca6101f62c620eec6651fbd017e144805f03b904f630586670bd9005e00b813c8bc3005c2f045e7802e179a388c0170e21338600b8d2683c3005c0f04c2b802e30aa64cc0171a2d296600b8a58803b005c00e4c8d802e34622fcc0170bf119ce00b86729283005c4a04969802e25a24b2c01712c9239e00b88e692b7005c4ad4b4f802e482a4a7c017129d238e00b88e29293005c4a44935802e24d235dc0170d7524a600b89289243005c49047fb802e1fea48dc0171235242e00b890a91f7005c47d48ad802e22b23e0c0170f8123ce00b88f281a3005c0684877802e21da46dc017169d235e00b88da8c2b005c30a46ab802e1aaa46ac01711ad234600b88d48cf3005c33c48cf802e2342464c017119d211600b8844917f005c45f45ed802e17b2012c017004922d68558762897f005c3328633097e239a014c625005108662bd90e2841b086c64c4181841e322a00bc181002d0086106821918f5005e0108017057a2322010c8b5191a00820c0c181191b097c00b4c7583b6368a2aec3a90aba1dfa61dc10b0f3130960888d6285db0fec1764c0f87f24542605c1c30d6130160f380db05512fe62bd876697c71bf433286fe97371c848f88f7895e3072c35a4acd849201041214347868e0d041d84ac785b2463a554c44d1ff52a9e2b880ff0a15296e2de8eae92eb0f4c8a249738c0a180c3af496f801a002409c47bd8f7a47624b6cd6f027e32824a3c3b5128d0a661fb8298885715f421545eb87c217aa3a4c3b50e9105862b8816080471614011496781fe303a3e2c1570f89255e2288be28fdf0e943f7495386be4152095c1cf0255016602c8a5a8aa31e0c2a841b183622a9a4a8c03f1f2125361e1900888470fac21148e5874e239243ac68110e9242e059890a86630fcc1984905875e24124a5c3c722f9251e1ad9152928b0f3c8f549438796364a409c8eb1025013e915804e825718d409549418ff625ba49fc3ad158d24ee1da912a91ef0f848cc48e387ee253246fc60322e923161b58d86917b0dac554400f801e3ee245cc15518090a4e1ef82928477180c11d48b187d642b23fac3d10fe922b61fb88f68e231664615877c8bcf16642f0c3c707e204f2203c2db0e2104f63c38c3b027906be3e38695017225ac6cb827a835b412c40d40bda5a216a200ec78515e1005e45c85e70bc206b40d781b1003a02f41e18b9b0ce2000c456868b22a21b1c20488bd002e101c6aa82891c9922b60d781b107e20ec20d5c1db1ad502f645c8e0d003a22e4464868b117a0aec46f401d917222b40ae801d03560f4495980bc915b22b46c883f307f60fe446288e3031622c249cc3fb0761230646091fa8a5f14bc3f549378ae60592498c205043a3922477c8ef040a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26f41c083508a5f1e0c6fc449d93a6047c0af8a170122269415982bd13ce26f458b86b70866037460291ad0272204c07287988877047c0afc091031e269208fc15f023e1e1c50b8783147e02444d2843b06f3274c1adca6b223d047e520835b147e499c4c58091134a055c08f8a2d228617cc26989d310ba3c2c3dc89e704a60fe421980dd22a20de40758fc30fde0bd60398138823f02444d2859f14820d6c51f81570af611f421d89d30f8e047c50b8e110866447a08fc43b13a611f42bd8091134a167c520835b147e262c17a83bd13f2047c42e893f1e161f143dc89e68877262c1df82f5a4ce262c17a85a886b7057c4c58791142e4304434879b00210ca6345859f02ae1f1c2bd847d09ce069e9278fbb0c221fec867415f931602444d28157034e0f440b78a2d065229041fe80c5058a1a6451a815f147e17cc269885f10c621a43e887a70f36411c4fc8bf5125222b40f0876114121c3433882730dbe06e4188863f142e0e144de415f812226940af8329834e05bc5169267012226940ab8329147e17cc269885d1e161ee44f3825307f2454421980dd06b60de650b8f5d24d50d6e4a68fc300e60cca194c1a702de0f4404889a502ae1a2c962832913ce094c1fc892b1e4e4544309804720061c2435582aa8653069c51a816f145a262c19484cd099e288c1ad89f9208e1f4442f8a5686b74b143458bf50e2e1fec4a086450de90ca61f381a7146a1a2c0b78a2d24ce262c2d5885d10be3c2c3e8876f208e27e43918a09216e285c92a82b701422d6c4de42f590be1f4485841a7812226940d38a4105ea285c4e9832110f237a20d3c9d324ce262c0d382f5142e274c19082f5142e0f744c59267058e1a241e689f922ea3c2c3b886990652133437d43298b5621a43cd911c85eb274c17a83c724be28fc2bd8763012226940ab82b513ce167c23e8e1108650bd64e992671316069e51691bf0be1057e1518a40812310ec51e81a701220de46bf8a3f06b61e1c50b82f513ce216c516856b09a60ca40af443b86f2069c0488845227e285a1adc09106b60bd60d38379012235fc51f857f0b3a178417a437986f2285c0d383d101221a6c7c7912a86f305dc048884503310ca6063891e85eb0aec50b41a7834e0f4c17a8a1713a602441948a3d1d5237a21adcf4713cd0ca62d182f515810c861608a3e85eb069c4b88090834f36cc4c589d30122211451e8587185e28fc8a18f4f1459047e0b78793034d0246520809113ce16340a9811f13f20bd44e983bb056a0acc158824f147e285c4de83c70f2242bc40b8a0885eb0bd450b809113ce2904297881b023e27e41f490ea85eb047c4fc809113ce2904297885d0f9e16341f482f5147e0ae48c489bd114a229c40687df0fd60a248b0898b0642282416883610e460ca2190c8b10f2628f42f985ad145a13345ba42f58d161e448b491611315047e04889e7148214bc42e87cf0b1a047c4e982b5056628fc50b925f146a28b42f8898b032a295c51e411f8122279c520852f10ba16341908a3f05720aec34e89bd142e2d0c088811f070a0b4c1f58bdf01121ca40f682f486433e3c0d3d0c11479047e08b8a088123290404889f9034e274c1dd8379012227e40d389d30776047c1908a17057a26f421d8a0906b623040ec8723128d10ee0f2836f11810c864fc89d307760f4c3c88195218e26f48f481b50a7238820d3c09113f2047c0d38a3f06422bdc88541a793f20f4c2bf8f8f0d1624ac95a8a3d12ea3c9c023861303aa285c88e91311036476c5044091823e02444e981a7147e0b0450b90e32215069e04889d3023e0f4c2c69145142e0af41db89bd064e069c5044091823e05541298f17087621945048a17093a28fc1b18090893b3e3c51e84b9238d0de651f82c1057e285c86389bc864f0b4c1c08326834f34e43ea8b6c823f16341f4898b034e285c08f89f906f2274c15e89bd22ea3c3c785849d0ede07943918a0886f3047c4fc81a7142e262c1f483d106f228fc7c7868b1e4e28f4050856d06de05921bcc11f13f2069c190ca1701220b0c1ad89bd2262282208fc98b034e285c1dc83cd0642274c16082bd147e26f408f8a2d058e33dc3c787170e3228f4355856d1b22471c504411f87d217342f880a5023e0d643e7904b14110c861e681a7142e262c1f48321137a0b0c51f8f8f0d163c9c51e80a10ada0de20d3c1a7131627e41de90c7137a05dc0cc80f924e245f438989d32332460c51f880524be1ea42f88a2ca18f0fb483390c6834f0f1c1f681a708221e4c34dc69b14792bde1f6858d04a6219457b8a2d10ba17ca8ccc9d313f223dc5049067057e26f28bec65707da094c34a8af7145a1f3c90c51758f9e45868238a34a18f431c50450e3a1c6454e2b48a34a28b1e440d39008a1c70fa48e3887f059a438c5045143a45e17ca34dc177205510ee5a581a786fe069a190c3c904a644c40df8f2114121ac40508695145a047c50b83851695047e2b983e9126e0c8492a409185060f6c16182c1137a274c8988253141202444fc81bf1e42028408f83c90d62262c49b86951459047e16089d304a60b0c4de82832262282404889f91e42163405c8a2d1f623c3c42e91430be628f2048c58d0eaa0f6c0a983b505a23af48fd85130d36206c08f8f0f087602443f551439f1e28fc15d89e70586) (ReplayFast.packedGroup 6 0x40c025804d07120d6c7178e551cc232843158207213543961c4835b09ea49e47344f9f8b4615fc7cf50c789ea49e47664f9f879e431c0ba41a58afa02e423e81a4805b18a4300802c9e1316647cf4e139c261592778c72b0e62234c13d4ce39de23f648434b8f9856234c4ba861304f52c3e33f914912e925062bf83cf12521afc4ba88d31fbe4152495cb8f12350d6e1bd835a90e304c409480248dbf06fc7844427839e3d621adc36b06ea2c3a17ec5a3033e0bf451d886f146615ac50e85a306f60d6c4ff892b076a27b41ec90eb017a20742a388490f750d6e2d18bff0e2e1c641ad8f890b2e168c67187fb1de223cc20586df098a13ac444435b943a1e5c52391690576234c4f686c304650bf62d1819f06b621bc25c842710d21e6c941871d0b462ffc17e91c512561c8c4a0840b025e21c406c838f2419250688e89ee85fb0d6c43784b9084e21843d292830e3a0f7455185a317fe1c4c38b87191f121c8c4a0840b07ea23cc06c80b305f9250634c837b0ea618ec3698a0d0d16338c4a086f91de218e427590e486b7168c1ad819ea21730040a4435b8b36442c4f88a1510de284c2b585850b4624ac8e38a570d26280442f871d025e212429884f706b5442e2d1819f10de284c2b58f8902aa168c5ff87170e32471c500840b07ea04bc86090ff1eb20c2403889a50f31438e0258174a18f3bfc0cf47fd87561ff27acc2d306ad1a4e941905f13bd1a0634986810bd91fa67ac80248953295c51c40978bee025a13fc6950f8e1fa413f41a58952069425648898a7e474c29488891dad43061698737121942de324846ca16335f46dc81411cdd412e233845900a13a0e8d8895725ae3a0a807c12d11aa232c04f42fd82aa1e640818bff11960bf48a84eff815a3bfa36fc12d024e1b7a7aecf5d11e53dee2a984ff25713dce7bd803f08e5366e1fc8d9a9ee313f42954f5d89fe3f727acc8cb09013bfe05988d49707094c5c14ef181663af601f87989c23042c01280ad0f3137a6469897490e32ffc8a491c50afe166c1e78155030637a427f8565096a12f42988529117e1d5c29f88710f2d37a65ff9149238a15fc1e788f31c2237a43cb88be9c232ffc2cd818311e637a43cb91690d221c6c27e85309bd31a2c05981c104f52e0e1e78b829257094c1fc815517fe24ac8a89155024e10ca6ebced71fb936ce27e903c9b230ed489b4d39a30200924d2c0ad134924ae1e7815504a60fcc7bf892b0f2e18848b48d158d221c6a495c68b125625d4309871a989b1a2c7934bed8ad22fb2618c2d922a12ffe31089750d161e5a54ac5690ad62a525f6c56b16752d462b589a909a62d4420d4bad91960ec25c7c8f3025a1b7e46a88cb0dbd2dd6391900f1a4108361068dd696b70e146244b378e3a3d3257bc5e91dfe0c52520c1bf1e4209ec3ab8aa4947f10141c29156947b0054004810a946b04fc6b84a2d828236f2073c15504a6369407391509447006c073914e85f305544ad82f904aa454250bcc4d20e1282638b88cf0ff63dcc262904f00d213043cc848512b527e638a875285eb0bd415249e79f76452a192c36d01fa0c92490c47d1f7624820d3c68912ea05542bd84e708fa167c0d349d38ad215ac59b49bd8a5e067a4d2c0b30049262e79d894e928f03f40a4493f87a621641c086c105a6096477e80048f771c5407e87ba923f1c2c07685028d770fec129815522a20f445ff828d15ce247434886bb1a29234e348867f0bd921961c081bf05a621642f48b8f175a0954080802490c71c5407e91e6902f0d243868ef0900b159438785028f7f1e2c8c943738c7e0dcc3a947ab811608523d3c5bd19a51bd62e085bd1d3d141e20e85068d570d8c75e468784a60f3c1fc81570d0e24745ff86ab15ce345236fc48517d917d61ec8d9e8be70e1408945cd837e3c840b488ba8b0318fc8c183730f5510ee46b8d9286f315fc95a432187a2007208fc57b0f8e11f434a85650e0e2c6c88a86111ee200342814091812226941908a17023e41ec51f82c106f10d6e07e8c30823f02444d2811f1482161451e819113160c8450b83dd15aa28d2190c11f012226940c98a3d0b0a29043c38f4713ce12744c5907b147e3d6451682b513a6134c2c08a3507de1df400f86b902ae03ec29c85f51b063b344fc910311f63ed44b783c304560dfc43b81cd1549047e04889a5023e28f42bb8193142e10ec52087850fea274c1908091134a047c51e8193142e10ec52083fd003a0f344fc836d0322262c46989e707b20d6a21dc091134a047c51e910d0122269408f8a3d0326285c21d8a3f0b9a0b044e945cd8122269408f8a3d0326285c1dc843b147e0aec4f383f902ae094c1e8801106f6206c75e8f0b0d32457c39180dd086628241a382ae8877047c51e8f8f13a61e3c04889a50326285c1dc83dd0aee00441bd881f0b9a3af43d28a2d0d3213c4344875f0dea1c4c961435b8bb228d20afc6990465047e04889a5023e057c21d85f313a61b7c5208a1706b628fa36fca17147e0f740ab886f145a15ac269926b0f7e1a644f383f904a610cc06e9151055e1a6e1a082f581d60bd22f9c43b142e057c190449d8f0e37e20afc11f012226942978a41093a057c50b83dd170a454c4f390ad06f60ed42139283238e27e4430871d1412338c3e683f505a601dc0a582b70222)) (q (ReplayFast.packedGroup 6 0x16645b452a58c0e3f32784cddb1e1122be0348409081e0f0c17190e1253234dc5d2846b04ee00d41d588ae9e133c24923529980d210241718ba521c234dc5a9852d034609ea5d2c183174937c620784711be2089a5d2d2350786226c5d2806f0a1a2f0480c8f5a8cbb175432e4b7788162ddc7f15017a02e3d5c948c635220922262cb8fdd09fa2222867c597248e474c27a907517912ea60e08ba895bf0214563d28f0b36246c27f82d9158e3f742988adf15da0d34233834917f60424867919114814a3e0e0803d04ee09ec1d5834d03da4a2634891e6a4ff01a404281c1007a09ec46f927f172e474a93fd1f11e5a474a905d27f23a545c68fe904d20323edc2ee8f2122e1430627e873a9877430461d8113241530ee905853f251248d461d8198a51304bc34a90f91eb9482e11d90c190de066211dd28f0a7e4a22089c2e3025e063c2cd840901b219cc48d84ff158e14c4084872f022608ec8604673825e10241e1800d0382021c324864f23ce19cc8fbcf7f11a546662cb91fd234e1e6480c807124160904324864f04d646641d891f70a614a3e44d818f0b3649ec204891b01b213fc92a8fdd0a6206fc0e181b720ea0424124918f08ca3c0c0d851bb8b2e4a3c038806f241648bc8dd90e4a51f41348178635245d30ee29f9289031e47f49478a4118754a3e80c91b100e21cdc872528d838248d40438241031e18c4329823b021231aa944c89b0a5a49fe0db82490c5e439293ec1312475467600481c1209a021c31882409ef71a5487c87c708161024058819912d62904587827b238a46740e18f7aa4f700240e09254a3cf0eac12b83511ef71cbc2f64db38816066417183c30b2e36cc23280870492044c0e081c303da07ac8be923b1ef614c43978b0f0bd936ce205819905c610248f386490c9e36cc93d82570a1a2c3a93dc6c70bda469439790e89b67165c5b487351b6607828f3d1e7010d101e27e8406a4d70f0c0398f570bba471431a8bad179e3d541398766a4ab021c12086491ead455e0c791570f3141462968fdd20ea3b5a63ec1bf15ed087e2cc84090786021c12481130386225482881ef18fa087a058c0b7016149460f5813100fe01d2784c5971c2a13142e585311e121cdc8df52478b2e13142e590750a6102c605880b91a19490e23784750092193c21b523b8816066491bc9a502d248c60948ac6a09b3d5c8724ffd8b2e131426190e909063ff2203c72f080d147e13d87670386413428f871aa1cb09248728240a45f092412086091e4948661228ff31ead3ff63198ffca00f08e4803827aa42f070c12252158a5a13f4806521389fe232c89c51c998a63f7284dcf37213609e210fd1990a61081e8e48207043d48363168bbe9b5b15848cc4a35946a36b281ad1df2069482e0388069049147c60e08242a3df094c1e18f5b1e6d2eb61e183ef1abe049c16f8baca3d7102c0cc51e799fa227423951e38ac244e28edc1830331475e2078170a39b47dc86651918756095491b448184a63dbc29b8481038244940124c4b833210246254f6182b23d82686c19908123f8a5bccd0d21b907e68c590e703f246445bc51cb99a6083c72351c9840e324a243c257004a121c04f51bfa3ba1b1a8d8d01900de14b2896c277234644b28d3d1fd246a042a8d1c27d0c1e09da8cfce45041e332a8cec10b0fd243ba8cdd0730d8e1a0449c5139a2720ec204fc025134a027a8ccc4fd2272464e57685eca2fb04a44658346a2eb410c4f8516d85a203e48b651618d7e34728abca3d1ea5454e09382dea29f0314162872b03c1452e2698414a28b11b40218474a27f37743e047e9826204a43f451378c5e42fa18fc31f1365401e01e9006809f10bc308804ea0a31dd4828512b8a8e295a59dc0fb1675447e2bd8968a0a321d461548dba0a2236a886c3d10aa613f43b18d150ec943963048652981f094c60750c788fa139c260509b808e400a7d9c0431f651b2e76886cb1db13fa62d190c69f3f1c544bf4f73930a288482389f29de3260c82389f09c5328ec51c841513c9377e47987e89bbb05646ee4b8f8e361c1c293417182e2489a3f4c7e901620092003c007131203e44fb494188ea11bc30384369273095c13e42fd84a624e20d2c1a512d505c60b88d7f05f905c62d18171033d24ae1bd8e28920715f47f4417185fa168c495890312821cc439580f501b216641e78155171e05a40b889a5231e37741d584831856234c4ba861304f1338e50d84d314252e3e48185a305fa24ac4a087310e5603d406980d919c625945878b8e99c70bf42d1892b120625043cc804b1de1250607a80d907fa166443d853122061ae435f886f0196250427e84ff0bda338c708490392560bf407a80d910de240c7ee84ff1349240e17e852d0e6a03d41e785a31fba154c27f8f5d02ea240c081844321c924ae17e8ddf0a4644342d1819f05fa377c2918c810b4614fc7cf80e502aa0ff4097892b067221ec081803f009601342bf83890a4212cc2388fd904823f326efd09b08863e7c07282fd0b463dcc39a819f1207097c1fe8a6b12560ce4081803f009601341c4835b1c5e377c72a8e611942081c4814f73a1363e7c07282fd0b46067c81e84fd07fa24ac43d810303c23f647b9509b9f3e426c17e510d8f0640ea84dd11901ca168c0cf83fd14d604bc4958339004e) (q (ReplayFast.packedGroup 6 0xe0c1f5807f2476020413e8ac9038624e439b834f084a0b6469c4ac9848609ec32488d2929310941a98ba91f811fce2d184f5090f14fc7fe427d8e5e44ca043c17104d6168c13e808703da0e0c3c38db30733376c1cc40878b4613d4135827d03da05c41e18087224e1e1c329860320461fcc3b340878b4609ac13e81eb03da05c41e1838307d6044c04381c3038202a48be91e721960ec42f682d9090e06623bac999208e25da13ec17104d60e0c2d182410492070c0e0877504f924e64a4872f0bda234c49c4949a26610949574775870609243248241038636cc2cb8e15098a172c6ed91bf0eea37544a4427d82e20fac2d18f2d069e10941a982d924fa04c469c426b822605c41e1826b23fa09f40388d35178240648038f5701523c842ee82df081209ca13ec11304d6168c13e80691fc2406479091fd246a19ce708819884fb044c13591d702e2168c1208249037e09f43248ac908ca314c33991c90a5a0fc48604ac9822609ac06391d702e2168c62984b9234e31ac33983d507e22e7c8bf8d6d132e2d444d0467398a60f0c1719199033109f6089826b23ae168c27a91ba84d7044c13e826b172a2e5c339875b8b2e13142338ac88ce701b42d18085007a00fc3cc819884d709f43ad91d7022605c42d1807f01020f0c20482e3033219cc2338469048606fc909903d1fba46148fc83b104d61e62339c07f1c2a3ff4784846b1ea63d5433982428b4f20a42d3827895bf3f64329475b8b4613d413e81131ed2491a2a7c4c50c6a0e662cb84c51c2a172c8df427d84fa165c8eb811302e20f0c2d1840924f6153c1cc82e303321d6c828901708ca00540f780870be6042c0e18dad0a6247343cc475ba4f610240399255037e49aa1ccc5970731153e0b891d704fa49ec20481130786168c1208249038606fc3248dad0a9e11941718199256e414481e901b23f219ce86681748a9f05c41e1840923ae09040df81c304fa09243248dad0b2e131470a8ddb0f0e46fa13ed1d702e2168c27a8597081209f41cccddb1c2a172c26291dd17f624247e1427da45e455a11dcf69219d044e0b883c302ae0fbc2a7823b070604bc0c7827d022601a456f411382e208ec09783830a9e168c089853f09ea49e492c427d847604bc0b883830a9e0fbc0ab83c30b460024947867309ea49e4946423b8a9e05c41f7859b02ae080c1e185a323ae063c0c192671a1a400c11d8069010a110c1cc827d04ee3c8489c822f0f0e1d6c2b2809b096a00942988f61000e1c746b38d6d20be471c4ee4d6d948e134c5194d679ab235dc6b690a91acd0e6603480850756232c27f918f0a623f7408481b708d60e6211dc5a302e2153c8eb823a9a1b3434040927e9a1b49ec905454f82e2168c2a7859b031e102c2078f631a1a0fbc0c6812702ae0f0c3c39151201e12148d29073156231f416f4f6387862ea47b1454f82e20fbc2cd818d025a049c207840b0b46095c46587870a9d3d8e93d919c8a9f07042a78241007a44b413d454f9ec63d5c5fd854f0c62021a896c1c123e20904965808122ad153e2628ed70a4e119c2a74e498452083c724507d92d602e4896467ba0fa19ea19bc3c304a6432c1f683b1066e4b441b891a312694b460cc80b3134a258416c838aa583094c1f680dd0afe4b048a850e7a2d215fc96846f783f6439c31886f69db31b6476c52778a7e3b328c2c07f08ce3d4c7ee515789ea131287dc38b03f22faa2e6c38524ee173219ad1690d2218841e190af230a0cd4232871b20de1c24882915704de09d41d8840504950cd68b485970786375c81e83351ec647e45a782730c92101412443358b2e375c81e8f63169e192412242db87860fbc20890fb09d61bf437d92410c06191419a82db11ad2a869628bef17ea1c5c17b86451219243e48785ac866b1cbc39b83348c33430429640639db636e468d8ed11c8a048c55086190516018a24cc49925a6119c29652d38b2e126425352d1916a234a967c64d0bd94b2e332862d0dc21b1a90bc3eb039e192c3fd8ba50e5e0b6e16d8356a00f3edc80c82769dbb01a41e18bc1031e401a331cd7d1d2e3b4476e86631d5d464e6be8db9027e332a441c3c311061042388c3f10e2142961f890a4a2f3453c19c921684730f0c11c808104ee0e9c8078198a1970fac7bf443b83e210ec05483b09f8716643ba85308a6f0fb41e190131f8614dc0f8923a991b3f0c0f88c8ca137094c1e1909a89030fb412983c3202602c40c6812d090237fa140c3ed0d2a094c140888307860ec489c90ca85031a5479b80b70786094c13c8b5507da056405482810f821b0c7e1911f22f1432e2cb90cb01b63d54298870d201a464c1b852c38ce220aa5f9c40f16960b8c0cc83ed04a60f0c8a8857f01ce1e640598bf32583165c1f68253078644e42b290cb01b612f43e092c106e1432e2cb90131f861b0c8f690cb0a614b06892919288770b6c0f9843aa3273d5461b853097e70b643e089a503e23f0a4a3c36b128d0cd619a91928ac3165c29685291bae0d0c31b856117e54af68e28654a56f154c5e790752079438e93e813121c645f23b5c52d1bae1c7434c876aa56711a469b8034a55f234c13e52ad9dae40f2807cd5f024e3f8c242900e9be3103c92089591be141263019048a55318bc29650018c5e41dc8008654862b43cc69b8314a54f) (ReplayFast.packedGroup 6 0x63c17190d7071604bc8f582db242e446a0e1d18b03850c568e3899a85d71a642624239816226aa108cba1062907fe551918707ce265a0eac1710f2200a20b5c171185e00a2020ce47040a3882014c02902d601040b881f907d60f0c20881f906fe44340fc859722020cec29840358d3a2a8a014c16b02de075402081710786168c014841118920e9c8b4857f0c4225143488275015a1a8401a88bb257900a60b8804102d61014175835902de07542d182e307861024108802900ee363c23581ff10da480c25c833504720d242c28a3913fa16a407e8f9483ff05bc25c838b040e126419a4029808205ac0b784090422110c0b882eb09720f0c2d1802908ca40848cf9223040e1d8c4b9886d257900a6175816f078607fc44e9087093243ec85a80470a3e012c0148799000d147e811907309761c6c31091ea89332f4c18387608423472c7238205042238847728d3708d201a40358b7285d7165c44282eb0efd10262d1853f1fd10d2626982b913c50d0e506927313510cd6720812283ab165c0b5804102e205bc0ea83f1110a1dfc20682eb87162fd4852422f808610da10fc0690989081e6b691c7045e134c50241d5938226bc4dc89c30ad6452a0e1c40b17e22dda0b5c2eb0082081c0e1806d1a5a07f4041863500161d6c0b5849901bd070e10385a3068e0bac2cb821f05c605c4204840f00820f0c19a81c3174a073c0389241177a37c44ac8fff03fa089c29884cd0972174427b8e290b5a075442f92350fa221240c780070a163e7c82389fd0572276a0e1c1f905c6102420783c30a9e102c2328199044e070c28f800903ee15841a1834904e6479c30989748ac34414044902303a9147e696929103f90cd60fc8e71248224440398560840f168c1a3821f05d60b8c0b88409081e0104103851f1b1e11ac45783348a3f05c4020840f0812168c17182eb043e0d1c103851f00d24acc94c451f82e2010420784090b460b8c175821f068e081c7fe84cd256616b4035885d04723c2c3b542078b2e0f0c5f59021040e11945df84c52446157c5d290010a61081e5f582070c121954954862f174a4ab21a3c78702e10cd678490050069087e020821f02e10bae2d18171081e010432d808b0a7e39c410fc9bb0ad21e1c10f426b938226bc20a89c284770f9c4ee423993da0ae4523421f938226bc4e181ef8d3a4a120e1c1f902aa438c5698635179d02c69398a0e808307bc2d181710082070c933811301620f0c8578109000e05bc10f8443221a165c1e190af11363f7429881b7175641bc3b087632446119c232824504ea00a2117ca0d238e291a014cd6b1b1231cc0148cec843f168c29f924509ea35ea0f7c5a302e201041e181c3189202c40cc83f10b2e1dfc35c877d18561cac39883c3215e25544698edd0ec218148bc41c3816205c41e18041215e063c62985a30226165c8868b0f0afe188429891c5117d02c60b883c30082168c0e18c49080a070c0b885a3008206642cb818d024e0f0c17180b1022631240f790af0212443410f91a5098a2f3c24287650ec63f8c51f81c120de09bc825903c843f165c0c68127025a0f0c8398bad241207040408aed1fe61b1a0f7ccfd0b2e0f0c85783f10efa1dfc35c87110332193c175917904aa43dc11c41c38082070c0b8804102aa168c08980b1078642bc8868b0f0c42471485f86c707321d6c19a41c382e2165c1e183f10efa1dfc39886b9169d02c6020816f0161044e1e185cd16b502c62d1927909ea010493b40879352265c20a89aa808305c41e185a3010e01040588113070630ec03481c30d2a2f020e1c3c307d60e0c61d82e3031e060c56341138162010404381710b460f0c0e1806903de47f47f0901903323c8408941ef8386226c040859b1ffe23cc83a8c1e8387103c61d40b18082021c0b885a30162070c91a9113070630ea0e1c3c307d60e0c0c18c3b00d24a3c04241139b4a25aa058c041016205c42d1840f113649fa058c041010e05c41e1840f081246740588071036e413433a863122e217cc2cd8183242614c2058c40f048243940df91c50f8d01060438cfd010e05c42d1804107063dea020c041010e02c45ca8dc08163044c020808702e2168c6e083c30c6a02c48cd411382e210248eb8041010e168c2cc8909112a087c0f7865301624122020c08702e20f0c2d1804107d60e0c2058113129202c40cc87370e6a466c2be869510ea25a428f4113848209240e181c11e5a1fa41a940418b2e475c04381710786168c1178113008206fc11d8bc90c663f04298855309fe02c495c8c4a8477168c0b8808723ae08ec23e83c30162466c8d2423b845e044c0208ded0475044e2cb82430226449c3e3422f8b2e092487281138c5a2f22043c1710786168c089826b07d60e0c043822f068e07b40388d351782401c05491f6868f47f491a834700d23f8480c8f210ce50d1e13e82410492070c0df86490bda24e45878c20845f044c0438171078609ac1c183eb0b4613d493c87f300e234d480380a9068e143411791a718d51fce0438171078609ac1c183eb02261fcc0348fe1129240648d1873712711fce089808723fa48d40b8826b0706168c1208249038606fc796835300de38448ed408782e20f0c135838307d6168c04387f3010201fc171923b159207b4117827704f645f49444ac98786)))) (q (q (ReplayFast.packedGroup 6 0x273a2a7c7830aa2153a2b0c3b72159153e1e68421119e154c3b0868311a230ac53d453786da0ed405e451f80520742240c3e909010b2e1658f66894f45a433b86830afe3ba4310859701962822240c5971e1e3c2c0bf817d018e044426285cb0d322e9c29842eb973e2a8c06382ea8597284c02384cd059615ac2cd89df143a0f9c8e38aa30d26280434c871d025e129a210c3cd119e1d8a165c04708420b2c2408af909a62bfa240c421008e12044428a1b09a62a3458f925d24e51206266851f15222cac1f2856b0901147e26684d3151a0f9492e848190fe2e7c08880c71e11108683d8ce3008d0d1e1dd83750e2a03f4794874d0ea60bc40a691830076108420f861b22750b2e2d182118d6615443c1859917ee08448ff4047808e3d9a108cd1d073a2d3c0cd40478596011c108802913da0f744e283b7068d0b2e01480470422055c2d182cb0a9e0fd420581a101a60364240851f0a6e459c1ec82b321d6271a2a7c0290a9e15ac92b454f8b0a16ac42e82b31e1634844e442cb8052011c10882b313b108464ef80470b36055c2d1817104220fd409781a124ba168c28f85a3143a0f9c2ff82cb0d321c74298854f09d6474a2a7c55f177d14de1e9885903aa033404a91688a3f1e5c8b486210c161a5c2f186690d4908465008a13143a0f7c10844c7814a272a24cd1c7163d011e1fe859b02ae168c0b8922707a637e4023812f16d21cd4205852d22061ae404c80cb0902421c7bf8fd911c5121e04c885888772b6c0558b26868f0dec9304337879a1c643b040a18142058219ac8cf0ec10bfe5e6914483a716140e942e58d3a278a108c7230ad60b2a0e3c5f11389011e2d1819f05ca00a42d181c701a6036402380cd209e06840eac95b0f31011e0e382e503aa168c3cb91b30672068406c80d30b2e00a42bf921b1f121204065895b11e60cdc3cc863b17863f6402383470caa17b4120887b1e060d6438e84cd0b5a295443041c785ca07540e384eb098a385435786e30d5225a20e3c15705ca07542d1859700521e5c8d98339034203d41e6857f019604b421d82ff04220cd42398deb08ca090c46a81c7090a384c8d24211898a130c2388929090a08440408004887715fc2cb8bc31fb20d1c8d28e0d10f50d1e35c90fd12d10bfe2d1879701ea06842bf80290b2e0754172815723660ce4096838d05fe0cd426683590222032c2398077121d0cd60ab85230a4212cc43d42ff8afe13142618a510d7e121412e896912c20bfc87e846504890b962d1819f071207542d1802905ca0cd41a381a109d6055c0c181890196120423886ed087512062bf83d302ae165c232904f11e61e646ee848314450d1e27585970d6621ec7818c2b0c961be446f8544866b0b941c481d50b4600a43cb91b3067206842cb818301960cd45e18fd90caa075c120846b08ca3d7219ac57f07a6036419a833782ae165c2388473097612d48d4887a85cb07542cb85a305ca03d40d0879709d613142e586e3068e14c2172c1d50b46165c014812705ca13ac26284c30dc61aa4242833685cb04b41c485970f2e46cc19c81a105ca2f0c7ec865503ae090423584691ff9075e0eb804b008e1e62172c57f07a60e2417283359bd611948318243240e25d2172c389049215120eac5a3033e0b942d1833503aa1e0c066848101b2021423281a0890314fc4444465807a3af221dc5970afe25d47ec83490abe44dc29843498b2e39ea0eac2e503aa1b9c37983350b4614fc5a941d58692036419a80290b4607540db91d28693168c19a80f503420b941a486f112ea41bc8e9434985ca168c26291d30dc60d1e80e8974866b226c09682e50b460cd40668085223200f43cc81a0866b049c17285a30b2e00a419a86eb0de20d1c26543358b460b9409681270b2e00a419a81d50dce1bb42638347890a120c19bc25d0342055c1e9897522aa41b219acf570d5e1312172c5a309ea0b9429f852d20ea2d4a172c5a309ea226c24341d5871215140b5c2431c4a0922014c171005207542d1816b05c60fb41e182531efe14dc20890af23be035406d833682d705c401481d50b460f0c1f6841102d603740cc88b902e200a40ea85a301ba06647a382e307860fb4208838b17064b020b5c1d5005205c42d182e307860fb412990130d8605ac441891d11a505ae0ea802902e20f0c12983ed0b460b8c80986c302d6439c0cc416b82e20f0c01481d507da10447a38359031e10cc933811102d6001c2c28f930b510b6e129843a85031c8c4c041d582e20754014878b0b462e145f9423b8eea268a103c003258648e20eac1710052094c0ea8b4b06fe0e1449e9029050212e4103823b047107560b880290b460d1c0ea8bf284770b9418a41d5868e165c0b880290b46063c06e91df04661204933816b0d32081c2d686e910be27bc50391111301070e91f8fdc83571c8c4ee416b947627fc4c89043141d00a60b880290b460cd40b8802903aa063c93383c307de10442d182db022621b40e1859b05c605ac95a92c50aa60c240d5823b15460b3434c871d154214fc29341ab93da28ec4c88a0f138603ec0d5423b87c608ea16dc1710052168c16d833586f2066216dc5a303aa05c4014859b0d16443416d853f066a04bc29443358b4605c401481d502d61a2c96282db0a7e44342cd906f0a4d0b6e1e183ef0822) (q (ReplayFast.packedGroup 6 0x42520e9c56b090207241cd818f03a628021cdc029090215841cd856b0b0a16ac42f87d10be2074c4c04561873615ac25ac1d3139112060e48425a3be011a1a7c3831a2d0d1e2c283dd21590a6e063829a868b18343089274862b0e1480441c9862a072402385a3033e166401487bf1352134c2d6885f0fa2129c91e43158392011c2d18345033e134c2c385990ad61efc18a85a8868b07242d1819f0b0e15ac2d5885d1e1e3ec42cc80470f7e0c541a29143094e494c4c043458052494c4e44315a4a6179a0e4c3470392173437741c9868a217c3e8885d1e160d1c014856b008e26a48bf923d132a26ac2b08155062a0afc1f6857f13260e0c0f28d1704fa04a4240834f0f82119412081c9038a075a1a7c1e5187e0b241a787ef084912062cb8383090212d425d85650a4a3462240c1e50592120421247ef8e6e079416482a90536239487e81310a461834236816a890307942cb82a9053612cc7cd434f92ea2d5446785ed1fb2418a1a2c5a3033e0d1c42e834f068a40aa1a7c587099a12046b64345878a055402383ed10ba3c3c2c38fb1005215ac4318a47141e276415f89c30706079413e817b0e3a1cdc1a7812902620d141d888e904b23f64012846504910d3e0f288610f4a4a844ff83750e9a1c5451d417b83ca46841a7811102f61fba43ac111018e1a6438e91048acf295c4d143478ace168c1a3819e8ac326748bf899513560f742b04347a0560d1c42f88010ad61e443108713005226544d58315116221b44c98999230603f44d143478b460d1c0cf486587e63fba40ac6b70ea618ec37e47a9a1e63db21a3c85d1e1e161c7d888610f4a1f3442f884910021b2401487910e02283c4ec886d13fe0d1c51d4701906a21722b3d17f0acd1bbe2b385ad0b0a134c54e46e58afe45a467a842081cf039c3cc434786ea03f41a381150291198e0f988d08c6b161c96345e790ba3c3c7d88a0c8b9b161c2b3c56b0b51133e2cc87be80bb0264781888c808f017402389e2894f15fc2f342b18ace179c51940478972017402385cd056a28c2023c047185e01745198585008e017415885a9031e217441a89a08563011c02e82b0892b295c79e80aa856330bc147c5cd1466261c2c285a910be1f4414742918e3a04bc044428f815628aa116c18f135507fe3c58884811f18d4569405d808e0174047856b03fe133c014925b139a16142d4885d10be1f442f88985031e20d44cf41ff808e198c3c8805d0ad607fc116818f22d2168c29f80cb1d9a1b943778eed1dca0a441478d51173e2ed4931899e845b01742d1853f008e023c02e866303fe00a406087910ad6168c68f832320be0f9c551871d0d324ab48ed91d283ff16b442f8849102a217402386630f22017404785a3045a063c310871322d219c429f80cb1d3e07fc41a8b05092a2c32116c0470cc61e4402e85a3005208b4060853f1a3d07fe53f841f15050176158866309d6165c047856b22fe16a442e8f0b00ba07fc41a8699132e13145df902f20be157c0378d6280bb15ac04782b122fe16a443087a50f9a217c42488010fa2011c331802909d61e4436489ab13b227b42f883e5132221fc5cf84a700ba27fc1a38a3a8563198c0478047031e00a40608029031e13ac3c88597078e15ac15885850b52217c3e881c707ce417c551871d0d321c02158c0290b460c8c4ec89ed132228ec07d8ced02120ac45ad89c28cc715ac02380290cc616143d484cd09a627ac1f385a905d6217c4d487d1031e1d823d4c7a90ad6198c2c285ab10ba20d40478086906b3c2c7878597236a3dd441a84fa90c716142d5885d1e1e165c8da8f971eea20d62af8c248f5315ac33185850b56217c3e88029008e063c0e38029008e063c2b586630b0a16ac42f87d1082a1d864c785f113ad1c062628bbf0abe22da331c08f13da023c014824e881329f415a8a9c838f071c4be439b93224a744ec422d845a25f2191c991014a2762127c9d9056a291a047c0470f0e023c6178408811f023c02385e70afe40aa047c0470bce15fc3c39253067230bc01480c1011e13342698e15141a263c4eb89eb11360f7c0a885f1049e02941df8cef0f5234045c383230735023e01484430b321e1c1f8877d1f4e198c25d91030a4605dc2888f871c8e347c6a880670e02023c7fa88348cc71e1c3b084430bce15fc2ab85991f4e14447228e151d5e1c0406c80d3013220cc7a086630ffb04240038d7c8cc70fc43c383c711f60cdc4b186030c1a2d1433147f3879e41f204fc8cb013d1fa61e788648eeb0f8c5ba476b86f6218a33ac715154d019603286748ec342948b9475b877a45b2388c3c90ff914361f5850c8df3180c6934341868247b2379c3d118991bc601480908dd701a487046e384a60b2235fc3f311e11a963328c988a270f6c28946758c5643d2309c275121517e61b5901e8a3f0f242fc4033840a00ca165c3d3169d05c61e8868b0ecd011e165804702e237ba1cccad113c1084626283990c66297a023c2cb0c26168c28f82110cea15ac02384cd005245fc85685a9076e21744ca848113b119d61ec83dd07b62a12339c09d04b9184e28f907b0596184c325c3d907ba27b2309c0290ad6011c2cb82cb099a184c2c28aa3238e42b434c83b3076e0ed42628f03139249a44e34613805241ec53745ff93d60acc4eb45cd8052) (ReplayFast.packedGroup 6 0x58407d81c688cf1c548d540e784b2219205ec4011ecd021e2338087008e039c2b584d30122283c2c183630b5202f442e83930a13202446240e781ce119c043856b008e14242f983cb0c2202442c185a910ba3c3c86c89ab13b2216412c8395057a270a308c50913b20acc4f645f3808e021c23380e70a1215ac04885830b5221744348f0f0f3643642f989ed1356276415e89c3058207947868a468be70f6415990eb15ad14262b583cf0122160c2d4885d10be3c3c42490d90a1226ac51d85a513860adc16189ed0d0e291a2d2c2d3070206fc1878d990e511426048856b0b0616a442e8f0f21b2055428483f304a626ac8a882d901ae291c16189c30a7b2e0c06886e281af1a2c06b4509812215ac2c185a910d21e6c4ff864b21d5134e1eb8a0e899f426442c448b837e3dba233c0870ad61176023809105371c849414087810e0a6c50e442d9e3628521cac2d307022d344a784dc8537011c0438091166615ac175899d0b5221744288a150e423c6c600869284d7272c2f889828473406c877810a838311940e0824a82773d8408540d784a60fd41e781551e4e09e405682db07620a9406b8d9281cf489c043c087072a2764073856b0276291c15f89c3047227fc02380910b0635b42d2885d10a210b451d822d0232074c3d989ed0e3a1afa11cc13b148e0e544ec8d6d008e039c04885830ad6169415f89c310c21f3442e8f0f06ea09ac7d2819d056a27b40c789ab047204d43d78383053504ee1ca804701ce15ac09d83c50ad6168c216837f0f2242bc29c89c306fa39da09dc9ff06ea276402380910b060f142d4842d10c21f343d2879104d61884857813b20661c4c4e18753036a133a1cac56b008e039c0488395085b063c11c43958b0616a442e8f0f031e26ac0e987af13da031c646426b8f32063c07990db1355039e2b5804713220244209885f0fa217c407389d8838f14241ca845c81cf264402380910826217c3e8879d13fe21843d287cd10ba20240738a0f02361c941b580e102961d4403b82170c7617cc4e140e7808e02444c8841310be1f443ce89ff038e039c5238d6d078621843d285a310b20dfc83582d3232219bc135837d0c7e1d443a9871d0e2602247008d86838f26ac11c81d320d627b2073c9910826217c4248791258a28ec3898c02810f071c0c780470ad6024417580e70b0a16a4216885d1e1612c44d489951336134c043883f057e1a644c9834f03ca301429a82a9204a1d043cc442d8122063c3c886210e26217478584b110c21e941e2899b215e264c390837d0e99039e02380910b0a15ac2d4885d1e16063c2588379078a05542b589a91336134c1f5808704a641ac646915101b60b644d280e6882b124462b433b8e4e4572158ca0d083627720e3c3c7085a120481585850ad616a442e885f1e161f44258841509a61d843c8848b13020ac40e3843320120cec7864415890210b4815856b0b0a16a442f87d1008e122c4bd84670ec2105406e885d1e1612c44c0883f057e1a648d6897888cf15ac2c285a910ba3c2c258898112f621843d2885f0fa20f1c2d18791215e25e415881c7201221b41ac897f23d206d47108721024614f42338751099f08a4645448b8fa217c44e888490fa215ac27c80fb02c247542458508885b12042b584cf085a134c4c7841310ba217c78587d109621e7450689fd20d61842355d01306e2426c0f988d2885b40ac24084cf085919be5208112885b15ac21685850ad6169442e8f0b02be20fa216c5850b4a2174785885f0fa210542168c191c5118465d889ea882b263c20a897c899f120402385a3099e1e442d1873d0a7246e2267c79110da125629c8109000e360a240c047012110b61c88f78884b1b4c3a84347823604643908a8a85d70fa496a42b18e42417a0e9c3e525a9072626a85ac808f0ac402385a305d60724297842c839307240e9842506f60bac014804708660444519834707260edc3ba8ad8868f0d1c943856910363c2c59041d383a607245094425884a0bae2d181d3033d0ac60e99226852f299c5968adb164e161424a428f8fa2306451541d3808e072414781d3052e168c2168a32852f074c0c781c9008e074c2c2898724ce171c834829713e9074e0e489a103a6072402382b1146649cc3378a0483a707244d081d3099a12e4175428f851e011c2678480851f18440c78611078a0a3c266804703921e4431090090e260d644d08835111e2052308c28f099a011c3c8902b08661adc5b18f0d0dfa0e845ea900885d70fa417545e7a38e2a222d5c987096b1e744fa4481839228ca147c0470902063c26781c9100e0a3a240c047099e072451981c91342074e41a90808393072402385a303a610b483d81c8885b166c2198c810d8a037426291a5024e04b4291852509ea120c2428025185610b40b682ac885b10b4040864f08e5074e0e480470052074c24084cd09a612d46b689d701ba477c2c283b7098a283434c86aa896b16ac240c1d3005215ac24084b513b2283c1db83d706c6498225ac4b5076e0d1a2e6c3b7076a271a0e9c0290392011c2e681d3099a134c6b68a1b0b0a03748ef818f098a28343b0869907c630d214bc157081604bc2868297254117360e985ab839215ac02391df0fee49121cdc59b01ba132a0e9c39b0392063c0e98a1c8ac30dac1dd82d101fa))) (q (ReplayFast.packedGroup 6 0xe5c4e7876b05822ce225ac4b9044112664e782c11461119e0aa82fd05b214f222ed0eb07b2278a14bc7830aa210842e8829688770a6c7b3441796fa008a14dc11d12e2008a12ac19d1f4a04d208ec0230082011c81581c7130e0cdc2b6829b0b06104c42f87d1023a0ee460d90ad07b22ce416182c115c60b4c3e28254823b217c3e8801f0876007c19b8b2b05a6055c1fb87c5023a2be415c8ab6866f1e0c2a880c5058a1ab417cc72d10ee234419b429b803e055c594907b167a0fdc16182c1158a0474572401f879a21643c3801f06fe0b14336873310ee233c19b860f1549071e8158041008e071c4c3856d0536088442f87d109690a6e2b68b29163a0dec6cf91d901f20f643e98b090f9a442a0e3c1c700450a5e3568ce084df30bc011c0411466008c0238091008228140fbc58507c61c9c19d85430599008e240804108ba126401183d30afe168c3cb9169052e0fd414d88590cd21b9421080b304de241445c879905f207dc5ef429b9426437c4fa429788ce179c14d4023882e126422e80410c2219bc403822110ba3c2c20d8023107e0a5c0af8af88cdf2cac6138a728c2312648624417893201040238b29082e29c224cc481093211740c79267008228c42c2822110ba3c2c428841b13c61c8421981110be73c6c5154499890212e417580411341117624c8bed08b9145e1f08725065912660238041093211742f980910ad2168c0c780cb0a7249741bd802307ba22944538b9b10a620f431d85170b5a112c266846d166917ce22e804713a6179e6788a9488cf33c4546433b8962046c19d445d88ba0104519445d893211742c283d30082011c23380910442217478588510bce063c3908bb1164e3c6c6008af88bcf088442e8f0b05d62a342f3879106fe2ec48048a8088cf010402385f30122088442f88490082011c048818f162a119c59345f387a615fc04882eb04422a3454388610f221e943b187131e6516ae45288531e35126640384990082011c2d58a71053629d22d5c047008212642d5822110be1f447838417167516ae20b8b3e8933201c24c4495892a1f3a24cc041205612042d5822110ba3c2c2f98b2d09322ec41698af90f8a0a5a2f9c22110ba3c2c02087910be629d4258886d14c517ce110885f0fa2217478580411466011c2d185390f220f3402087211ef22ec477783910e7a30641bf9009160d16ae110885f0fa216aa2b5c0f906ea2f6a24ac8511e35044e06286a716160b141fe81570e0a1c3496283b104ba2234089442d92b605d21a5c11b0e4e3c6a156c503003600540ce81d484e70e842084161883e35ca043c94f1b35010613980410802021c023842d20f605840e8843319020374156834b1116204c3cc4161885a021c83d856b008e010413980910b0616a4434879b10ba20245358161084e27742c185a910d21e6c42e880902c2109c42f8849090e119c4f2448793d6276c16187e9135d109e21382bb141910b605e8040884f0f6415b82bb21d627043f489fc87bf0ff41e9815504a60bf478b8f7f05b214f455788d31fce25d21a1c38117bd09ce9668040823b0f4408e425587fa055c1e882d315da109c555416187ae3a4c5b6411d85a62bb4213411391d603d2059c00b001202cc0ea40418082021c2b58047092a04740b080910b0616a442e885104aa14bc4e58a1b02260afc50089b505a60e045a6893f03a109562b585830b52217c3e8826a82c33d9c08ec4950082021c2b583c1023a12042c185a910ba217c42887d1109212743c3801f058a1c7412a81610f66044408d80f5090e260212ac9890be2274208ec087092a011c2d184810f0e14e408e81371b7a066e08d8119133504763c3886c808315ac023819b0be601040488a010b0616a442e88510227046c392842c8083021c0238041031e15ac08980910b0616a442e8f0f068604748428b4b070a24f208ec5830b5221843d287cd10ba20241e481d313360f7c45e85f90e4a0dac3a888c501e61c4c31f82cf062e06fc4c941138122160c2d4885d1e1e0fc42d1818f0f1604dc089811d210a2e8c0e9899b04aa264a020c087205629ac02380872056055c2b580910b0616a443087cd07e20f242d183390f0e007c5fa8b5b058a23ec0f092750a721c341398041062e26cc07988bc8be7066c043856b008e17cc04885830b5221744048a0113e249cc4ce861107be29ac4ef461185a223122f9c08712e217ca12ac11b18e9066e2d1849505a609548358f170f8a05540cd4255892a021c2b580470c22095404889df03a626743f489b516fa0ae450d42558c22125404380470cde15ac2c185a910be21243e8885d05a60f2404383f716fa09540ab8aed084e1a1c0b08a5d14d20ae45294687965e2bec15c8ab8884f0b4c1fb83810d0d09562b585830b52217c42487d110ba1a4c0b08a8f03a62bea0e6c1bf0792216412a83f705a6055c57681cd039621dc4a7887b084e03d2349ca5d03a62922337c2d307920fdc57e8b7d166243140ab8aed0cde0ae455d86878e52233c39981ed1ef919be1c082b91575184604384950f0e2fd445645f3810e071e02381c689a70dd44f844958ad6011c24a84d30122160c2d4885f109227c42b584671429134e4b88086892b021c2b580470122160c2d4885f0fa2071c4c1879d13e1071e2d18787092905860a884f91832) (q (ReplayFast.packedGroup 6 0xb7e4b78fbd058f0eac17a429b8902024417080170b36055c0e9824f8af611f46e085650d861af427e8221a23e1a3c2f641d385c2037400b40d18c3214a205cc3c1062902c61fc8f8915ba034479d8fe2808f356c63b4017802e093c1638035008d02262ce84c8808f01041e08511008e0f9408c82e903a63c3c3ef854310ba229c19685ad0e3a133405c83eb01620224211853500e604d400d815912c615a42b685111e9e08845d88a7684431e644b588991a66131205cc0470a2204dc0e98569023214442d185391b7a1e1c14d8cf11645011e020925f0562010405c85a10442011c42e885f1e161f444248bb1153202ac6018f8514f902e6158804113460b7c34a87c712d602e494b42df987221747858bb108110ac67a78040816303cc1f285830a22074c08c854317a20cb41ac871d21fe43447be4017802e0242023ca4f03de2932014c6850dfd005e336824f058e19bc01480170ad228e415a89d0802f011c2d182e3002e0f942c3887f173e16a4088885d05be3c2c058905f0e460ac200bc0470b32005a336c24f058e00d4336866fa4be011a336c029132a0ad44d445f3812600922d0c56d0ad2292a19ac3cd1f420cd2209c3c9037e03cc6fb42c793b600d412782c704df497c13742c7858e010214dc11905350b1e2d18199132e161c14489971e9e055442e8f0f10160b1c2b48b0d15de0dfc2f9850c858f21744cb8f4f13da33c41f480911e1e202c0aa887f173e044416382df818e143404492a10e5e3704811866d118d0b1e5cf80c715ea2a8c13fc6991b81093e01a8f66848f0f0c8574035806a093c16382df031e1bc44f6897d24ce104c123885f072209fa16fc2df138a02440c7897d0826217c3e880ab13c90b7e0c7802913da27144be92670b0a0efc2d4885f04ff1f4460c89e4849f00d413f89de81431c3c16f4035806a1684050827f049e27c201ac0a10cde1cb44ff83e724ce00d44fe472d814209fc388c18f13e119be050827f0046497c4f84495946a05140a18d5c8653090c5669206861b31e4652814118e506be24a8c18814302840d782c78b42093e00b8040835f0284186907b0b4606840d78040819b1c9450740a1814209fc12780cd049e010492f83e7058e499c01a898e858f063c127c983058e01020b1c36b181903360c789908143008c066824f065202442b6841310be1f4405083bf02c603ec51d40a1849e104c42f87d10b3e055c4ec8a3b0142047a194c56d07ce0ca4551905f0d3a1c843788aea849f00a412780290ada0f9c1948aa30d3a275a194c3e70b0a15b42d48aa310be1a743e880ab147103360ae859f02ae0ca406643398ad22792186d07b03a10b1e0d3886f03a109fe966814f080207440d38040848f1c8416641af816615fc1e681570d2a1f1c0b780b912d606bc33787170e3246cc080871106120c343f485a1121a09fc19c8bc3048e232a0a7c86f008103362bd83cd058e053c67b80cd124200f601e902c8d5b28ec2588a068a0f208441e828994ae2792143c56914750a164c885d91475054e0a98117050a05e4144828722dd083e107822919fd122e9028cc2869715c42c484f91ef2122c45184791092141c92742f98b120d2a089c783052e0f3406282f90d5a044a386c2170e9d1bce1f4872115591bbe67a8d3e8dcb0dfc1698c330caa172431784228dc73f647e646df971a297a360c37d0d7718fc5cd46ab8e2a03fc8238f3523051a9e08c8b428d27045c1b587e68d0f0054004924c8cdf0f346ab45e792ce44bc2f346118e2e4152307ced320e1153e33e868f10ed075e1e9857f22d6075a16bc3a507560b5c47041ad835a100a17cc7831f32153a14bc5510f060a5c81b873305f1152e3ab854a8be70eac3d045e7877a425a0b3c3bd02ce1c547fb439382ce40544b3408f87ee3df487f808f0f0104862c5836502421c9480583930a2515ae27c8abc8aaf259c80a8cd88a7b3de444f90828a2f18b456f45098c7611c225cc3cd003912d61d386de893b1c5c468449991a21d92245c75509f23a3a1bcc57708410cc612983ed07860de43c892b50d161bcc96290090aae426c44191231fce0cc451f44878e4216242d58bb088bb094c1e38337219607cc0f889a511a63cda1b8d2710cae182c3c983c70aee0fb4129894d040e454445a819505ee234c49a83710d5607a416f800d224647ba21dc4e90a6611ba213c5290a5a13f48068e0e882f0f4434886050ecd0f7e1e8869118150cde12983f318610c5e72e8d0b091e39ba0e3c6e317061f0208ec3c90915044e16281130e7d021e2b5879c8083008c0e3811d010e01042d189bd033e284c24c8a3105860aec4dc86bb13c504769138087810e008c02080470b461e1c18b849d0a7204dc048811d1b790c5e01187870082201c81582c50e3a0c5c24085830442046c42e88510be50c5e02080871409071e02381c70122021c01180410b460cdc50289f505a20c5c5094337812212743c38137023a14e46de431787ae3644284881a8537145c2a19272823b046c08c8a88810f008c21d85a1023a05541fb8041008e0a6c1ef83cb05a621640488337096a21a43cd8a13082e1b043e290a704b225d434b860f062e040c0808086882f0b8418d81d1084e121a1efc29b087604740118041008e105c0488a1313ea12d442f886910021e6c22e90eb07be) (ReplayFast.packedGroup 6 0xa1e51c824f857628520bfc17f056205cc01a89910393093c51d417f82fe063c0b9417f82e600d40e4817f056226442fa8a1c83930a1c158802302e600d450e809107b243ac4818821034e28a441e81c9148d0a1e0b980350b060ac450e8a3b07b215a429b417f856215b42734173808205cc158917f02fe26a44cb89ab0f72229c41e856682ff00140bf8339050e024415889ed07d22a8c1668b9f10ea21fa143c33905620bac4f6417f850e01042ad809102fe161c51c870114ad05fe1f285870f72229c3ef883d02fe031c0f78569012233f40e48a208ab70a1c16482eb0ad228e2164c69d0d4d0a1e02082b113fe0a1c048859708fa0ac42bd8a3b0b0e0ac452b82c910be264442481550aca13dc3dd428787ca0ac414392d485630ac42d181a10082156c158852f10de16722f3ca39058227422cecf5103a115767788a148ab70ac47b342a593120a944bc45558d6e1fe2135c26b1241152e67c90dc826b01ac09a45438ad628e2014c64d005114d6347867d185514362c18a570ad21c5485191aa89cf15a453b40ff81fe1c5465344e386ea27e222ec15508b9119e1e784668677162419d43618ab60d8225bc571180512562c4919487371b0c1cd429b87b60a6a0adc3c702b50cc692f8330866f056419b447f82ae303a050c0ef0141018e2ce8062881b369408443958b2e14c21b0c55511b50d361d391e686930f2463e43478756205a1a2c3d115ed0c8e0ac8a22861715743bc42c9877a0b22174d25f0f220d1421742c98ad203fc16442e385c6099c67d42e39bea386216fce551ce614146b742c98b0e14d42d442a988aa088c89d42a58e2a0dca150c47d06910a6e1f483e5160109ae2738c4e84b70c8c519425992be0d32127d0470fa2217c8958abc82cf0294168836102cd088616883610bcd07de391875083eb15fc8b486770841074e16984dc830f17ac500415b8f224022073c15b01cd02ee1858836817309ac509401785820afc4da40058176168c0cf800505c2005c02080bb0b462d2c2078b4b017212540cc4005800a01020b9c5a31fa900160b9925f000905ce2d180bb033d00160028040828f0efc3f341399982145466f400585c2005c0028f470b4602ec002819f0133103c20640758b4233f2002c0bb0b46067c03a886d0b4615ec127809100ea0dfc169847d01762a6c29c82e1002e0fb41e0819905c62b7428682590272079435f83430e3a04440a380c724520264002875721160b7c0b983270bd246da0b9ca971e363cfc52b414785c2005c0f283ed06861afc2d182e30a1a096416983c1214e02ec0cc809106fe2a6c29c82a9187e3fe469185d5000a4a8c473806b01e612dc917846f083a051c4d18cf11475051e2b48a5709f24a6a09ccadd0af6152c7e289430e323e2a03ac24f0b4614e405d81370e7a01d46de8395068e024203ac5a30176066456e840f05c60b8400b83ed030e088405d85a3049e04dc39e8091030e066456e840f05c2005c1f683c100ea035406d813912b6001435a825b01320c3c3ab88cf028e05cc31c41478e26031c2d1819905d2470426685ad10ba218478787a50f5e150a03acadd0af602ec17080171e760aa415286990d861af41d58969119e1a3c0028313126a03cc53d807500ee172c26685ad10ba218478587cd028e046408d883f1515061e2d1857b049e02ec09b853905c2005c1f683c10332103c56e82a103a60a6c0c381f51f5a39c416481f7016a2a7a164c4e308e90a8606a80db05910a6e15482a50d861af41d5829a8443079c0f482211e7604e4002825b119d093e17080170176168c12781990afa2b742d0422187da0f0469a82a103d2247423f82208bd315a45a045a18b2e11f489f459d92621eb2127c5a305c2005c1718597049d150e4cd8163135514d6813885e83ef07dc55f44c9889a3ac20fbcab503ee2b0a24ac2530fe5120677b8ebb0a2a36fa204ce4917c10c3624a830c872b168c29c8eee85eb36dc28a8ea68537152c4b441d39bfe0eac12c894312c902ee05d8040830f01b469b8dff21e617a205dc0bb05c22c5c00b413995ba258205dc2e1002e0374170801703a60bd40c380bb1e8e04e20c3c80f072904e602080bb053614442d185390e7a3bbc170801703a60bd421981871aa2080c0bb81570afa11f42b280ed027201cc75c8e470c4e2f72196c6490c9e17b20e9c1d305c2005c21982e1002e02ec7a382f501760a6c28882e1002e168c29c8023031e2b7479d8f91129e334c1c68e77044a10e217ac2f5244d0c560ab8d6085eb0104170801708660f040ab80bb0af61d8c14d8511030e311a05dc0bb00810b7e16f86cf0da63b8216fcee70db23b8a164c1d50d6a250a05dc2e1002e168c05d8f510f2d0b1e0e28fa90bd102ee17080170866060c170801708660b7c17080170536144405d838507820b4c7a681e505920aa412c8d2320c902ee14d851105c2005c16f8385031e2d2c1e083f912de23ac7da80bb058e0c4c3ab8b59061d0ba60f4864904910b7e20782e1002e10cc170801716960ba41e082df05a6063c0928fbd119a3eac3ab84ab1fd6197c6fb42df85c2005c14d851116960f041fc818f05bd0ba620782e1002e10cc14d84cd0b5a217c42482e1002e2d2c28885a30a720f041fc818f05be0b4c3728efd1f7a1ea47388fab137625e438992671805))))) (q (q (q (ReplayFast.packedGroup 6 0x49c43c98577231a182c1e382e1208e41643f391490e3647143e982cf022222fc27e87cd06a214ac1c18533138208ec5134179882628340bc818b148d104e2098a1b13fa11a43c9886c882705e452383e90826263c56a8a388827147c0bc8a4713fa062c506838108d227f40bc8a470316283420981110b3e1c4c1698cf101220dec1f4858d169a0a2451391770e3a0d4c0f581ed20ba021456f8d248b3f27f40bc8a4703162834169851f07020c9c39485fe8a3f100443389c113fa05e4523818b141a055478b851e82f3167c4fe84690b46263c2bc81950796286c1bd85a90f0a12e475491690e2e143c1d289eb147228342f5817901221f743e6814902960acc079807713ae05d413a88d3061e34747f9838c8b5311a408b850f1419168e23490a1108a286a2cfc46913fa16762bb8b928b0f15dc5b7451f856e27aa289c195131d104e2c38a470b1a0dec28983b713ae147c4f582b717ae104c4e0458788d20fdc25c4585832611a20bcc82d01220f84234811702f2031c2bc85930f0a18848b089291dae0c2a2c1c04910ad15f61dc8c148adb06444bd45698b1216ac8af449590aa1252144c53309d20a222b3c58d07d22f9c0be455d86da03f495d41d38702074a2adc4e50aea285c11843af8aea41c2023c0471b4d0e8e03b85bd118611342298e8a85cf38fc6d185151c9d02360ac87c1000619c40aa81570012023405482e7105502a604680a9075e0e8c0018671104914de26a83e5031e0fe495588f70122129c16d451989aa0f944a982da8a1b0dec01145078c0e183437f44e787fa2d9a270c339057212a226cc45309b10016002883089bf00145ce44d9800a1382126c0050499135e0028b248147001405144d5800a282a254c00513d1122e00284d888d300145214463800a28ba215c00509bd106e0028a3687f300144d343e5800a27ea1ecc00513a90eee0028ab2869f00144c64339800a26fa175c00509ad0b6e0028a44859b001451242b1898a0a960348818851316345f4428780d611c213fce99020a385a13ecee51d3e111c75c426f81ba065a133c7230c7a47ca11dc37d257d07ce55688410e8e2d720f7c2b9056e286a0e4cde304ca099c67941b39d3e48ac77540ffa02a03fa0bdc48b02f63b142298e9882f7115c93240cd800a28644ea82b313d102f62c88564815f1c841f4917680eb0f747bc40538b12014a020c721019900d63c7877a80472864002c005017a02bc03a902b0ada16142d4885d10a200d406e859f02f602448ef82b1004611f42b685850b52217c3e880411b82130c34c84cd15461ba41c88c19162505ee15880230b0a00d421981110b3e11f40ab857b0aca13dc3908518817b010403a897e815f02bc020c07524ce01d405e80410b0a171c0bd91c714c905ee05e85850b5221843e6885f0fa2217478780750082171c01a898116f6251c600823a808302f42c280750b46171c62a807524ce02f42c285a910be1f440bd86f1017a16140208075006a1574003897b24be0eec4c7898910c21e9442f8801054a3e7c1ba81b303dd05ee3de807524ce01d405e85850b52217c42489891f3e46aa05ec075017a0ac40e440bd8562264203ac2b1004600d405e8b1702f600d405e83f900ea001415889ff13fa27dc1ee856915461a6406e82c11e96271a0bdc0bd00ea0014388414f88fa42e205ec0bd00ea00141588023133227dc1f4856925aa2e7c0a788f8817b01d400280af856227fa03ac2b1004602bc01a8075080209f2057c075017a00141588023006a168c05791e0817b05ec2c28075223a208441e8a5710363c2c05e82b1004600d404885ad03e60ac435641f3899a28e44d184d5144211f421980dd0856262a0bdc17b017a07cc01a82b10046001405741f3856226aa057d1df015d05ee0f98090817b01d40bb80bc80eb05ec137807483df21843e6885d1e160e0c1a781e502223104120407582f6063c03a414f83de024203ac17b00ea053c01a827f0ad228e44d189d103160a1a13fc2b1004615f40aa847d02f601d413f80910b2e159427b814f0b0a00d48e385a910be21243dd8a3913462744143ca0720ce0afc4dd427f8a1a33c44d1427d962e3d9a057c59b07f20f4c2be815508fa240c219839b1bba159405a812d0c2a455405784fd1636182c47441d7a3ea3dfa0bdc1d700ea09f42c28035140228540bd8a5684fb075c4ce8a010c6a28520ebc1d7006a069c7b3422d99e226720ebc50d142905ee43087cd1802251a03ac075056209bc50e407582f6133415880230afa00d452384d508fa28a421581f300ea02420bdc17b05622874507818f135618d451d417b8562287411681f3000a0ac450e8a470de202444ec81d70b0e0ac401180350b5a2174787817b057e270a0f9c2b10a1a28ea0f7c0c704fd069e8ef809082f7497c1f6857d07060794120824302f609f47ec87371e5a2394196846308d20a9c33285ae82ff0f3c0aa8c230d6e094c1f98f7f1e5e07cc16d88d704f105ce5d98a00806b05cc0f781a70b0a05fc01a897d23b21f4442f828883df05cc0c781a70b0a05fc01a89df0a0e44720d3c17f056227b20bfc17f04de489c0bf82b10046069c0b9417f82fe16140b98035050e063c0f791d90f9e1f44785885f083612a20f7d26703de263a143c17f07ce16140b98035050e15a429b81ef1435) (q (ReplayFast.packedGroup 6 0x376404b8e2c8177111c7e488331eca21346f340659cd636a47318e571c623784222806502090186007813d00a2097c0ab891d0aee0ec4536859b0a2216f42e084e90b0e1d945fa85a701760bdc17d88d30cfe185c14984cb1dae357c24290e9038623540d88027039609fc75c8d5100c21104419883b1eca44844268dd3052a386a13fcd4f1d6209fc03087588527060c148ce77145a360a0e5c2030f55014642c800f003a15dc536859b00a2072c2de85c10b0e1d9438c8cf50d2e03440c181dc8397003c2bb8a6d0b3613142608f030306157c0fc83950eca197434b4051801e064453680c102ae0ec416a891d10b200742bb859b09da1e3c2e184c509823c0c2c387650a66060c479855f0e3202ec17b82fb24560e540288c3703623e3209ec00f0aee055c1d8859b03960a4414984ed0f1e13043b18765116a04f2149c00f03260742148c00f0b3615dc0ab820f052204bc8fc91e30b7e149a148c1f9001d083e3b18765116a34520e5c00f0aee17748e28763039607e62df85c116a5072e097915282c30f3c8b140b38c9e14fa007c00f07ca02cc1a781cb02c21e1c3c882db02a6106c38a87d71152225c42781630cea13542a391df0f7212a20e5c0b303410586007824d054602cc1a7925f08c615cc16d8755001e0f941ba80f9077a042420d8715025a1fdc27584a907ce1f5c4548897109e2a9c79484f70a8e10740b084d509be0b443ad87730a9a1ffc404829282c3166c0978531110e1c7403b85090e9d04b620d925f08c60b3429f82e902c102ce0c7802301660b6c1ee800f07ca0db40968111025e135426f82d10656203440f90ea825b04b40c7802301660b6c1ee800f07ca0ed41b6841b223a03f438a8325103a207c69488010f9a1e9401782f10292138c77c860100ae186c154412d886612a40c781278576008a059c18f004641ec0a9841b001e0f941b680fd0e2a02cc088812f029213543e58801125d02ce21980b1857612a2007c127016602c40078fa30b0a083c1ec4127816602c4011815301eb0b041ec40b3a0f6003a058c00f20f6003c05980d301b202c40d08f89134a0752058c7870162458419a40b3801e03d41fe81271dfe02cc8074127801e054c53580f5025a049c0d081cb1bbe0b1c27041cb82a6003c53584a9039607e413d80b7058e0ae419c41f9801e02c63c38691229d003e05882db001e055c2bd814f09ee07e423e8157031e0d3c20d80fb0ae2497c0a9857b029e13f427b83c107b20efc60c87d31096142c38987670b5e0e6c107c2b5095107e692f8153031e0d3c3e3869508361c4c609857101f611fc28584a9108e0f9c34e8f0b16c21db414884d4801f02c40c783ef02ae003c10784d5058e40d40fc833909520d9c0ed83451c6a12d46d08b99041912d600783450162063c1639035041e07e426a833906ce12a40ed8e350a220ae420992c50d160c1c13d4345801e02c40c782c7206a12a419c851105721e4420942c787820e140df8c4914822ac41a2420f8782063c1f7837f20d6102c09782d321fe241c06c8d2d0b5a06fc3948c491562451a007c4630162063c1e083ef0a220f64060800f06fe477c205812f21fe241c25480d91a5a0ad42098791215d003e26a83d906d602c40c7834f0be21f4c3d280a5077e144400784a9056a104c3c884df1a16106c3a88385110e18ec0fc820f0671003e16d84d507c602c40c7834f0be21f3c40483bf02a21d541e083ef02ae14442198ea3024e04b401291e5059e429c1d8800f0826137c499400f814a0afc19c8385058e137c6848637001d02c625a8433034204b401185cf0f323bfc1ec80b109af0b040a940b1896a068401180b123be13541b184d7086604b42e787991dfe0f6406583b70fee0b348de84df0a7e498c1b445cf82d23a8c4ad45c78576054a25ac1a1096a3e2408188f3019a05a480783a71e42171a25ac4b50816068491880d31b2e171a25ad0570a22008c25484b5019a171c15d8b5f082512d620d80230c9614342ec834f0f32173c1c68f890952008c28880cd057602cc77f841312361a2c25a45cf861e03340df85c7804612a415b83388b5f1a3c6a145ad8702456210bc46f0cb5082610b8e3d041237f210bc223042e373a2d5c44b199903c609180f1198a3242264c4570991019603287e08b530e745a445a58aee105a2cfc59f1d06255c2e745a39cb239b42478d068b3f3a0c2cf8453088a32da2cfccad089a3a1a24acefb1dea1b5c76d4469a27a10c482e8bf8879312547bc423b879216920a9c46902a626a411d85498826144c523858908d2054c4d4819314360ee42a1c37b0a3f1c841a8451382a626a423487851bf2263c1fe84b913fa150c209ca3908d215dc0a989a90122064c0c88a1b131e306c3e988030826291c3c283fd0fea12e444289d713fa1584506441388d2054c4d48193143628e40c8898f18361f4440e801086a30f74439423b8322263a0bcc78d1109054e11d8177032e0f4c0bc823b14360db41ed83b508d228e407e8115148e3aa428785a913d628345e882d10a92054a08ac0fd0e2a0db41ed83b50b1a44748cb8bd1103a207c1928d290e3e045440087a5005e0bc42718601055108ee0bc823b012211a49388713147211a40ca88ff131d08ee234851302f211a44228a4711ee283451c83eb06ea03e41de84690b1e) (ReplayFast.packedGroup 6 0x64c4cf82cd05c205e40d087cf02ca2614514854902ca042416681b71e16461c32b9271238a182c329806083430b840b28109059a06dc3ca8f8f24be06820d3c18b034d072e0a4854718521f2a0e1c45d17210596166819502c9069e8768a0282cb28440afc15f02ca3cc20b8c78522d224043058e4307ee15dc2c9869719ea381418587790a363c120afc16502be28a4166851308023e3c0b8416582be28a479c82cc82bf057c1668165076e054c7c789cc82cb057c51382cd0aee1e3c0f18165133e14ec1ee88351c6505f67c784f10d12158c3c782190aee16441354165859a06441ee898502ca05f43db837b10fa24dc0e5417d859a057c7c78a2682cb0b342bb815f09ca084c0678f2316060acc57040cf8d2a0f44067911482bf0b0c4db815f038626140b282cd1e62084c4cf4165859a098479882c1112627341e886952262094c13c81bf1621057e1ee817d034e280c1b28723038626141dc81b906a2206c2a08f0b02ca2d843b6899f0f6e057c4f041c3859a06440be899e834f0b340be8f31034e26140c8899e834f05f44cf8c27034d05f60c58a031e6244c42c683dd07e60c9c0f281c303b6206c7878f0b21aa05f427d83ab16fd070e1b781c284031d344478419112d07e66c58d8d0e8a36120edd1fb223a0edc56741d999e202420e5c9850ae22cd20e1c2c1159d06de0ca8a608363154c2ac41a181821edc6764199932626ec4d8855d1369060646c8d5882ef285447f89f082e30e6450840f78b12150a067d071016e11a2062c6dd1de5030e236808a80bb14dc00fc19903420fbc00f80cf00ba0f641e187910821017612f80cf0186007c36480e1078e1e4492f90af00ba03040628d0a819f030c1f2801f0d920d3c1ac840f01c2497c1c18463067215cc3ce87d310061e94084925f069e03e41de80cf07b2030402e8cec819f4b14389841b05e2087427140c38782030c6248791003d03265d880648187007c364837f01c1007e1a780c9019e007c3c384d5058a106c1b580fb01ee424c0618e77001e14e2061c78702a60e14182820106722ee4879863f1c4e030c66a40f78f0e054c6b8838506722ee431f8d84819f03243c3824c8193106c06484d505b604f40a9834f0ae203ec07b88a311221ee4254817107ca41ac1ec8c11202a033a0b8c3750e2a0dcc3a68b37067103de1a780fb0ae21f444248171019f0d3c2b880cf0e263c7403240cf86fe0b4c1e383ef02ae4a8c7d5831121263ed408392a1019e18dc00780f70e7237cc2f181e50e520c8a064c06505b604f41f187230ede22943d2880d0636054c288873d0a220b6c1f18723063614641b588c516d617e408d83c10d762e6c16781d90e260ce431d8385049236ac064831282e31e741f2412d856a0f62089c78f252903860a980e102260fe40d0802309aa0d8c09687130a5e13541eb836309be14bc16d9177027b1624032412d8a5e15fc01184d502e2137c1ec80cd076e2db4859881a8227054c3c880e102a604f420d84d507f2063c089834f05b603ec09683d901561f3c42882f900c904b608983ef031e055c26a83c7258a1a2c5fa83311106312438b84df0952095c1c283090bda0ce437b812d0c8a076c5f786331ad104f60a9925f09aa118c29b83e5069e0b441af80f9077a15cc92487d310060bbc38992c507b2158420d40e182a604f456080e103620fa42c6876909aa12a408b8fb10fba1f7c40688a709be29e2070c1b10b1a1da40bb815b03320d64310871303020e1419c84d509be045c7d885670fba20343d2870d01c106060bb8180836330bc16d41818a6e066209ec177027a067a0b5c18b05b504f63c8815281ff48b426485ab196903de2ea874a818b0dd41be83ba817b08341028180812f15d423e80bc812b003c0cf4065801e024202ec463014a0d3a013c00f004e017426281850b7a375a02ec189004f003c02e84ed0326009c1d0839f02ae4544032802700ba0e7c0ab83a122a2003c276819303060aac0e840658866074202ec00f0322009c262818303f201741e687fc80bb13140c1802702ae166c260855f072a1c740078b530a6607e406280dd0322064c53683a107660e7c1e691510212001c02e89f3130a284450f87b706ea192c49b405d80ba260c50a8a13017203fc4f8405d86f6192c6bc844b06d1009e013805d001e17040624027804e060c2cd84cb025e003c02e85bd0b6e4ab432e84830b82064c27684e914da10bc3b286970df208cc032405d9ff6009e013800f0b36055c6af81f9012e13042af839500ba18bc1b040638746230c65884451981017637e92230b3613042af8395001e2d4c299843300ba3c0c06280d9032629b428880632456104c24a86cb0d9a1b4477940638eca22fc13680950c6e1cdc031808b0b3e48ca031c16b06b203dc031815309a22814519826713c502ee122824b067a06da04bc00f03f210cc0c980270b6e13a427685bd0a5a074412b88bf215618bc032c27d01ed01863698d8480a3191c9674027801e166c2bb802701ba0abc26584c51dae120c2de85c10a4e18dc45f404f9ca6397c2248c9e804f055c1d8813d05aa247442c800f003a064c536859b0a22014412f8061098a130478180d301b2060c479855f15e207e45a98027072a161c5fa83790a6630dc0d882f7009e185c0e5892b00ca399c05d8e531cb6))) (q (ReplayFast.packedGroup 6 0x1d8c1e889cb0b260e743be89011306063c4f8875f072608840528a010a9e284a11cc7130e2a063c4f8423392f20adc4be41ef936a07bc4ef422b8b12147a114c4430c850876221848a8437110c215421988863f2a10bc4430879018622a8060841b114c030420588a2018203cc07900c10806227806083ff113403041f5889601820edc44900c10766223806083af111403041cd88ae01820e2c64100c1070e31e80608003112c000417d806a05f20e0c02f09b106de1ee83c8835b0eb41a341a781c210820d0c929031d067e292891e8333161c007418f8b3a003a0bdc4b9001d05e61f481ac82eb1e2400c408781f2045c04385410b8905ae04a80650a6610ba0b2ce5f0daa399209ec4e91c2a0c02081c25307860fb41d840fd82a20d2a071c501012f025c00740bd8aea003a023c13d0206011a057d2b1223901c61bd84d280c70dec509402d8b7e18848b48191032a15dc4b985b10b7a018c221853308d605940578649005a1a5c6a985e30cce0ab42b2402d832a02448b483d30aee19fc21082cb005a3aa4129820f07e60e241ad80411d0100b62bb91690cfe0b2c210825f0406065404880cb03220f4c0a980bd24de038c07e831b0a1e4b2c262902f113201c41738bd9005a3aba05ec57722d219fc21080cb0c4206440ca80f302d2469c26286c711920c8448c835b07aa2d7418b89a0815f02443898fcd0caa41dc37785c9238a1de460480bd1386264c21c80ae82cb02448b4868b0c8a19440fa83190bca0e3c6528de704360662031c5bf22d205942de82b100c50596370851680c716f403080cb0b7e018a0a6c06708f5013e03085e5071e022c027414380c2149c7968a9e827b25b4023412d842e049a016c6d519ba3a947808e2b1b8a00b472641298c620192093c17b08ee018208dc4d100c1040e0a0814318d9040614d8b5c81ff124457940fd871204dc18640f59e4a1312070c577001d01f63068fd280030bac0028843000201f206bc507086d032602080908163470c33c404f809e46bc64d844d1ca101ee03d8060812b11d407f8060811f168c681848d1a090196238859f00c1017654f806080471c240eb401f883e0182007c0c9011e008c04a82db07ba1434007871303420192007c0c9001e007c02e83cb10b215fc1fa809505b602c4047850d00460b4c5ff8b570c420f643348797076e0d4407b871d0122102c0978407111a198c1ab4095801e017404a83810672023c0118297019b0b0c0a94095811e067c00f805d0796003c16980d71bee023c0e683d901c2387404a84dd01990386047802300ba071415e8338812b0174007801f0796023c04a40d780ba003c00f8155079608ac0478103020215fc06480d7120a025206bc3f712350326047819e812b133c066408f803e063c1fc805d001e0254048808f05b603240a980d70952069c19383d9057e0ce206bc01f00ba03240a9800f06fe0fac1e582b5057210441ec8339148205a41a440c9801e3ee402e408f803e0174007837f05a60f2c0aa822b110a07fc39a92a70b321f0c14c8153011e04c409484a9169a232c0964095803e063c1fc8cf112e20b6a007c4d5001e025401182db01921c9c08d856908350326032819e816316340b2409589aa003c00f818f02d60fe2007c01f09aa003c0c784a707f2106c2f58090801f038426a809501922b041fc802307ae003c04888bd0f92202405888c481932b041fc806500ba007c26a80e1004615fc2868ac107f20254079841b079605d41fe83d70a22046c392853904021c4c2828b57021e3a746d78fdf03063d2c07a40b180ba0b3c3e280f4812b038409384a880bb017400f802307ca02540e080b102a603846bf80d705b612a488e87d5019102c602e802307ca0db41da80b105b60f7420181c101620b6c09e805d00460f7404a881b1e161dc40bc86990952003c21980dd08fe1a6c58c40b187ca0174011841b01fa025412f836d076a02c440e881f100221243e687a50e2a3ca427182c3029a0bc40a4863d00ae1f8a058c05d004602c402e81c1003e025401183e506da0ed481c82c309aa119c19c41a18b121c848bb409580ba008c1f283b506da025404888fd07f206dc16d83dd0342100c40f87cd083603f4885409580ba02520e0c05d033d06de02e819f03420f6402e8023058221e40a941b58712090a0d0c05d019905e63dc918902cb04f41fc405d82ca054c3c8801f02ca054c02e83c5215e0ce41f2857f256a188462883d90e2606d420d80fd23063594400917b1122322c11484e282cb0f9402e841b0e2a05e416d80fd003e063c1fc83e906ea16348bb871d03420f640b2809107d60f142bf81a70d3a462445287a509c60dcc31d863d067201841c181c11c3e08e40638175246249444d241a787d6007c0c783f9038612a20d0c01f031e0fe42c08339056a419c2544179803e0594253809082cb0f9420d8715003e063c1fc85110a720dd407e81190afe02bc16d87870bc2360c6de8a3d20a502be2c580ae82bf0f2c216406182be2844166819302f201840b28f7282f3267c166884514520b343c9818b02f1018616680610326267a0bcc86d1405018603089f3059a21143e881a71451018603082cd0fa6211451487a524e21c4c0c981d91e662a4a030c2cd0f260b343e9880300c2280c0b289850eb61c4c9384061859a) (q (ReplayFast.packedGroup 6 0x6842084187801e01d40488193132a25ec42289d9031627241ac838306fe26b44e380f9077a0a8c0bb818713a10a8e007837f07061e4c93881530c7e04248e28f831b0906861f589c907de26541f8818b13b101d603a89cb0242003c0c981a08243211400740758546271c00783cd0242272428789d900ea229c3ef82a721b22652153c00f0322309c4bd41218546271c090899502f6276403a88a90f360a9c0dc897a854f0484130899482f70ff40bd42a3876a003c151819115962652151c97b0ad62742145c577093109962a888be84a339e472e81d91ccd093681e8a5f09fe1f048d88798846b14cc18041dba1ba1fb20b3c25d111a3f3a082c2ab006e3c9205fc0cd03dd01e611b82a680cf024c315806702ce037a01bc0bf0c0a00dc3019274806f02fc01b850d0c0618147bb40378c9e041405f80370c12181c3018e5d1cfa379c10192930fc2220403c8237194a076c73340799c6a0a2c73f84bb00f1041605f86050c063ddc30482d5017e00dc302864d1cde1434179824c817f003c05f82d50c0617042df8ec6817f193c846800f0b82180c303800f075e182416a81231fb216940608e8d1a26124c13489ce81670a8c74b40799cce38d46f392211a89017e2de8e7680b31e9c37a803b83b63ae201cd0f121ba49ba01bc00f0c0e01e437a803700f216f405980378c9e00dc0ed8079046a08fc30486030baa080c15b8e3b1bf64a4c3f0882300b23ad475c84bb1a92017c128831b0c52403475b403780f208d411f86090c061754101803718fe323c65c82ef252500de11a823f0c9e00dc01c8c9305a214fa01bc03700f208fc304864f0fc200ec89a8c82807701e411f86030c9e17bc101803b020a4a4c0dd910704be333c1708c590a7e01142729165017d00e6101864f047e01e4411862b04a2019c3da8fc7021a144429d82eb18c100de03c8235047e182430186050c9e080c1328039006e0ba465e8c9719ae17ec9108ff10fc2318c41187b50976336a132cc6918ce31946378067007617ec91087e118b6208c3da84bb18e100de1328079046a08fc30486030baa080c63f8c8f197200dc177c7e1104622041458cbb0976317c02f8251063618a465f900d19810a2e36786610516189435142658a0a00e403c8235047e18242f7820304ca10a4413882f10461e8c01b8c7b00ce18ac12887b518ba12ec64342658c9e01e4326848909ea099403c823f0c1216f464142658912193403c864f09ea08d411f86090c06080c01b87e110460b4415b8c9304ca019c3da82ef05d712ec66842d18b7a01e2086c067021901e603c82d5047e181c32780ff9d1a330c0ed8ea680f3182416a8123040608fc30380ff0c9e180c16885fb0fc23f1c29f80790a750b461758e9080f3144411a823f05aa181c32780791966324403382d080f3144432782d5047e181c11a807905a216fc75742ef98c2324c641886b19690bae75581db198d0ade15b8cce85d3380c0ed8c8885ab19340a9860505aa0b6e938800e85ab003c327811b099a181c30182d505b615dc20b82e78582273a16dc6070c060eba16ac3af14250b46220862b1922076c71b42cd89ca0eba165c01f1d2d0b1e6528e6f03fe399a030c061058e08341028ca280c3394c64f80611cd50b1e64d81cd1cad0b1661e8564857f1e14442414b8b7e049a03dc37d00f6052a15ecccf03fe3aca15cc2b903ae07fc65842b999820834745416d8b1e05b47eb42b783b63aca07fc123244a00ec654408f8b4603fc04742b187720edc4bd42ad9986105466742ab8dce196a154c579001d0a6604a85c119a60a641008ee48547332c0ed8eae85433b242b1429b8f0a13942ba849f0a9e183c45640c58db6031209dc25307e63c5c09d42999d5e16f475c41a388fa13945df8533124a068c19742978c1a08ba0e0c6db0381086e31186d504350a560768bc685270fcc1298c1685070bd4765427f82d2011a0d2c1a5032d09f65e68dcc84db32bc0eb8cbe84d73a5475681db1991099e24e81988437086c10b42618322003a0a6c62b0299095e0d88fd684373f6c10d421d9fb60872122c3b51d9d08e66d38e610a2a39d20bbc4f302ed0886093804d008d07860ca800e83bf064c00740c38186049a0d0c99513a21bcc4ec413d8a6604f20c7cfbb0ce622d20c3c07b110d05de299811282cf0a0c0ef87f11072085a052c11b03863b1200ec6071e49006600787850032024400e8a13014a0d7428781871339029600c809104720f4c1e681771305007600c8091003a0f4c1e683d1130627c42ab89ca803b003c00c809109f2007428783fd140237944ce4019814a003c3c2888502ce260c78891691c8624ac0a9860b07f6063c509916100321c1446981d080331e148b08885075215dc2c9801903c206847dd8389096643a429991270386046c735418f801e1e148b4860b075215dc29a801903420a820b3c00f0f0a221450080a50aee059c0c787050a6a245c38c9174831f003c3c2816702de272c1df888514020b14349899c82cf003c3c28a1302ce0b146e54167801e1e144428a01014a15dc382818f122e1d9438c83d113e2059c4e5418f8e0a1cc4007875d11a6234475489cb02a60ad44ef40a5801e1e142bb85930ebe063c480876313e2260c1ce83d10efa272c0528091110a14d450081671425029600785770f0a) (ReplayFast.packedGroup 6 0xe42af83b1053a027c27f80ed0a021d0c0204039801e06440f0810f00ba07941c481e903ce2e0c03a873d0cba00e42998435010a00dc03285bb010d00e6007805d04a60f3c0308155021e07940c881e11706079c0f48075186e0ec414e829f0e7a163c32e85291ea604cc4b588a1098a13a401c814280eb003c1c4835b079e01d409b8f530b1e49bc4b58527001e14cc7e085bd0ba600dc0324075801e01042c7853080c3003c087805d03ca07841c4835b03d2079c1e7825303220e94050834100c23d84611821680c3003c5c183cf032249bc4b589a505ba1cec020858f0a5616f42998075010a00dc030404180820242087c00f00ba07941e7819102aa0bf40508341190206b436282ed0b7e3f72085c9ff0e922872075c5bf001d030e2df830c810f0d6c1284075821e2274358405d801e01740c8814b10b60f3c75480870186094c0aa81e1071204b40858bc701d60ec41ea807512ea0394232806b010a064c2e0906f049901d60078bc701ca0e24061812d02aa15e42c782950aca11940358085079e49bc0c985c10222080c1ad8f8f0eae0a5c03a84bd001e054c11081650512019c4cd899d1276266203ac20f044232544d180751331088616f8a3a841f0b7c50a4193980e003a096c00f08ca0f3c0aa8533010a005451e926f005a16fc30991688217003c0c8885b079e3aa404380c30b1e119408591131fae109c886410b88ca01fc00781931c21030e007858f01162e242998fd701a2443495480cb0185021e00781e107120d6c1e78ea90322024409b873d0081017642d805d001e0554065802d010e003a02ec00f029607841c4835b10b60f3c75481910af2083c02e812d082e2e0c120810b001e163c1e7901b24de09d44ba906f171d042e00781930216011a107c091026e1cf411c412d801e3e3c2c7805d175e149c065812d22190176065805c808301040cd8daa838f16f4007414b82960cdc0e3414b801e0cdc1f9825310b63e3c1e785790442083c9378161134a3e4403782af0dc6052a107c00f07e60554129822110b63e3c1e7857912a20a2c016820f019604b62e0812c851708844a8885b04a60fcc0a5c00f079e15e40aa820f019617040a54221801e07841c78f8f07e60f3c129857902aa0d4c7e8828b08ca083c2e085bf04410a2e1e781550276003c0f0838f066e094c1f983cf24de2694149800f079e49bc2bc815504fe16fc1074145828a018a02ec47300b9030e2e080c2848b3d7c0074225801e16fc112423184a63d6c7934225801e02542668298806f196c01b8652804323bc1128020843f11f42cb80b0843b490426242179706079c01241c5843a085a04dc09b01263d120d1c1910a6633f406c80dd0306068c0c982cd0462156c0248dde836715dc3c785c2834313e474d419389fe3f5a0b8c3d122121d9446987051ee1051608d8152824f1cdc29640178022005c0a9411585c612bc4e740f98cb600dc79640b3857202ca057c78f051502261f1876c810f16f40324063801e018c5098087108a28ca043c08713ea018c509800f0f2602244368a048113049c0c589a080c710040318089130e049c4d083b923f60a3c40e4089810e27d40078155024e26841bd80af1466062c50280f9103647ec1db89cf1f1e3c5c044815281f302bc519812713423c2c8c386990b1a457c38e8f0f0fd6031c7ba811119e2441404840879456021c00780f9130e284c09389a107b61c542ae8091015e28cc144811481f3021c509800f1456249c2b590431466024415f8a04810f003c0ca8987108a28cc0438153024e26841f492710e2603e41708a2b129615c4823837105ca310a043c00f024e26840ca8987078e1e4c0438a051f1e42bc4e789b90d5628aa093c00f0326284c0a28a05024e28cc83d815311920b9a093c00f0326284c0c8898700c60f740934145801e064c5098191130e0d8c1eb81278bb228aa057c00f1c860fec4f1800f0566273c7c785c681130aec4f1405f9cce017c6608145001e3ae46bc85bd0f3e0ae4757405f9cce3ae40448d79028236d47e0804300be3a2a044ceb9011600fc878879f2226004c0368e8b1a961a8471f8d111cce003c04485bd1d763abc11e848f0066381a044ceb9001e081452d405f801e16f475782051d76017c515811b091a123c0a98ebf1a221b8410f90dc80bf003c733801f00c606544c380fb1af2424c87840118022003c02f878513b1017e008805f132a062c4e481871396003c3c7815313a216fc2e0807502e2271a03ac3dd06f61c541928245015e107403b863b024d017e0c389cb07ba0dec00789d10bb215b2008c187139601d4048805f12f627442be8c1b0fa2207400889d9110a272408b9043132a05ec4e3405f830e272c00783d300ea0244044805f13b23c4475481d080bf003c2bb823513a20dec31083d302aa003c2bb858f087e017c0c885c3132a062c4e4817102a61dec4e7802d003e3a8472e81c5070226b20b8c2c3057626b419389c480bf18848b483d3001e05c4250926f0612017a0b8c9d122d219c400789cf003e16f40d9408993a218848b4860b030e003c0aa8577139601d4048858f138e1c6c8a484fd1f76022424b84ed0d2d0226310871302aa003c2bb858f0322170c4ca8533022a2764788808902e104561bd80af038604520c3c00f032a061c1e3800f0f26)))) (q (q (ReplayFast.packedGroup 6 0x4842053c021007a089c10186fb014e087416f84c5005a056c13740b7825a079a037c2d31e3230cc1e58106808f080c05f401d840608c400e826d1a82011a00ec01d01d608841018d3101ca08c400e8203012a1b9c952401d81ca02f4037815702aa06a43389115044200740cb406f840606b401e80e5046201bc05b8d41008e01f48a080f104120bcc0fa895d190902de0d6820300de14ec110803d01ca11f40b280bd222a09b402486eb003a423c8a08f1f059608541c780971bba146c47982b721924102037c221035a00f407280bd040601bc88a826d0dd6117c204406f835a08c401e82031a82011c2308408808f088407280bd20f21bac032403d840608840e78230803b09ec0ef81e1003a08c40238069007a406436180b6808f08c400e84a500ca18b4370804501d60bec01b404588de03fa00ec47d02ca13040ef81e1052609b402480ef203201bc034801d008a103c075907f008d011683f8b65179604fc5db401d83be0784149826d009203bc80c8069012e0074022870b041e41cc09682fb22350076024801d01d614ec28d908f1a7610d41079022803b025400e81b0808b025c0ef81e1052609b402480ef203201bc03491fd017a011428182eb02d6103c02340ef811a1f0408180ef012d02de1f681df078602dc7db8681224a1f0217dc16504f602f414b847d08be493c88784c10ce2350419680031f760b6a13dc1df03c2030413b8c20808b011413d905a84b705ac12b4079847e077c12d8bb507da1adc03c42f981c23b52122c0f90506237200bcf17002d03a60748d2f1fd60114122427b9a5e025a139c1df026d096e1d382728457096c1bd822a84cb13f429d408f84f6072404741759b7603ac6e441438d66052c0a1877f073a05d427586fd0c8a052c070826485ef41ec0cb42f59f02031215fc4c71305082e86981088413082410542b19d720afc74f422981fe160c04a41bb83763dac114422b856208aa133c2670545082e1058c7e85e707fc10442f180fa1bfa102c2bd1fa6076610281d885df437412242ed947a0c320ecc0eb03b1076e0ed8db4834325e40d089ba85d705b40b580c485c70b8c1758e5f039a398a175c20103fe39aa165c2eb06aa03ac15e420581d60b2c0eb82051d75076613a81d91da10bae7ce806485d3497c95a80c085cf03ac05942e586fa10e215ec2e7057a0b940ff8cd485cf3b44757820119950b960fa82bc85c7327c64e81f519450b2e13a8e8b03ea3a82047c08f139d07660ec8eae84db02f4072907084d709ac136820d03fe3a2215ecebb039a330215bc38f1eb20e32156cecd19a607fc75c42838c5a00da01dce9f0076334a0edcdb103ae36e208dc11b059503d615d89ae80eb03ac156807501861bb415b4075818603ac03a922b01fd01d6156860305c61bb403a80a1018603ac887869707a204a40a2809101ea0a0c034818303b6065a156c0c301d6026c7d9822484d3030c0758063095e09a4459822484d3187c41480c301d60ab415e8d1302463b1c134827b00210af615e81ff0922343a171c6ed1e590b7e91181e285bb444c11042d9835a01d408290c681ff03fc16c8cab03ae32d216cc0ff03fe083474242d58576265a168d2151fb90b36166865a822b09ec08a42cd8a5a18bc0b6814b01a10afe0ec8ee4856f0acc01b855f24190ace0b680f90a4d0abe3ab80e101890aae7348e55041a328204dc09b1d1a3a140fa8e988137026c75381d91d89026e0eb82051d61003e04d800e8347068c00741b38366003a0b8c171001d02be057800e854f0ebc00742a39e86003a11ac235001d016602c800e84af095c007417782ee003a09ec13d001d09f613e800e85370a6c007429f9e56003a016c02d001d05f60be800e85334424007429789de003a0bac175001d06c60d8800e8227044c00742959fca003a149c55b001d0a26144800e851f390c0074035806a003a145c43b001d078e0f1800e84ff0c84007427786e2003a13ad28b001d094637a800e849b2d1c00742138426003a120cea9001d08e678a800e846329b400742219aaa003a10bc925001d083e5fe800e83e3445c00741e9a4de003a0f3c45b001d06b6197800e832b195c00741939192003a0c8c94b001d05ce808800e82db163c007416b8a66003a0b2c591001d05863c7800e82971e2400741438b26003a09dc785001d04ce2ca800e825b1e5400741298f26003a087c4ed001d0396272800e818b170c00740c38b82003a050c5b9001d027e2da800e80eb16cc0074073818a3b64768405d8c460712027c1731439012e007819506fe001a01cc00f0af205540c88253079e078402e8039009e01cc6f5804b24de25ac0b089a500ea0fcc16c83b080eb003c85e8387026e174413f85bd086e04a2025c00f007207840c883cf04a6432413b804b046101ce51e800f00ba01b403981e1007207c41c383cf032249bc0618074809f003c01c805d03c20f3c0c88579013e49bc4b58161250202840f88073070e01d429985bd0862013a050c00f134a48dc27f90bd02da174431885bd02d5027e04f83cf04a6103204fc03900ba0f3c0aa800d002a13fc072809f027642f204fc00f0b1e18dc29840398072021e7c7800e80eb43240234061a53e003a020c4e9001d00e6007805d03d2079c0f28b8303c20f3c129819102aa0d6c1c4810f00c2) (q (ReplayFast.packedGroup 6 0x26c03b80b102d602440498983143a277c50a83e71ef203ec60e88a4816302c4009409b85ca004c04d80b1821e04cc0d9409b802601ac042816b012209840878093130628744ef8a150ae203ec1f38b9b0a7a18ec20e80648127192c1428c270465022e50e89df090e2852042c013010a03ac049809b007a2f340458013021e490405882cd06a6241c39b85e521760aaa058c08b021e0e341c783f51eb21cdc85d80448137022c0878094812700f4009808b025e0e34087837703062f3417140858116043c15680210a7604bc1c68377058d01ae08781430296139c04582ad0042148c29d401380d6021c04280930a8a0384043816104ce3144087817d03c2065416d83c70822004c174810911a21c141f584db0bbe33ac0fd8ce5063e339a049c08502ca043c0d9817d02c2021c2ee85d10d5e024c0f082db078e104438d83a50d0e40ba049c161021e02c2042c165021e06cc0be8161010e024c04285dd0ba2176c0b3809b0163065c37e80af837a00b204dc0e102c2245c33882db078e10140018fbf0e3502160b0808701c20594133838f032a0b6c1e384050ce219dc042409382c2021c07081650d521abc0d3838f032a0b6c1e384050ce202164688003031d01ae0418bbb00d6043c0458093010a03ac04880010232487a049cbbb021e022c04184c50d5e0a54242866b02ca01546ed846100d602147f681e1173209c4096810f00c602440438267078e02bc12e80072196066c0c04083821e05940d9406b9fda022c087806b026a020c09e816b05fd02160b58b7280fb093c4f2404782a6011c07a81ee80e727c44ce8a1d142a16349634049809217ca036c08100fe009202cc05902c2135a02cc0e1046a01b412f899107a618848b48059218644a40f4405982da038403980c50c4245a430583d300fa1a5c0ee82a500b101f601084a103d2446402c40738c4245a430583d302aa00840708521016a199c34b8497093602cc88c81e880db043c0bb81131322055405a8035005a01ba033c19900bf0efc38980da80bb162c08c80fb0ae207cc1c880db0fce1d1c0d7405b87d20a22026c67b021900fe00180b080670c1c0cc402f8bee06ea010c02f004201340e382b0805f00840e3802f011608fc148802f011608f401f911321220084026802f038e3ae41288e211c8e3544435922104be098c77580bf1a3d0086026802f0002022c101805b047a08dc11f806721e201a4019802100b900ce87880691d5e3a5c0918e451a9a21ac12f82630136346a010c0331d1638e46a3862b063a2f7408c80208067075c7038e3f00be352c244803320fe3442033c02f0116016c11f804d000242c402e81411af2075c6ba405d9cce075c72e405b80de0136017804d00ba016c045823f00fa0bc4039815280b7013412b803d1d9a016c0a2405d805e010c042806d0116017469e824280b7016c017405d805e20a402dc04305b9013601780e5116500be01781c7009a18ec15e404d809a335402d8ccb1b2a0ae202dc04d19aa00bc5b28ccb0572181c01d404d805e013476880b3213e464a026c2bd016607fc01786071b2a30b401dc231012e0a0c13287fa805f00bc6698ee504023ae2017c0ff0075000600081031b71000601780011b6200ac6de402f80b600bc000804d1b6100be0008db1005e01743038db503fe36f47e98c7880bb00bc02dcdbf03ea36d2017c0011b6200ac0d640018002107426681da8003019c05e8489000210742668bcb012631e40178db500b637143168165054e11f404b8603221e17b447387071b92371c31385fd0f62422410c405b80b6019c244805c8127019c000846b035900060498000814701a403240938dba36fa000c067091236fc0008db480cf019c6de404d80ce13340b280c50c3e181c026817280cf019c0498c79039a08346df8d951b61024e03384cd1b6a076c0fa861f1b7d019e0158db1020e11ac6df8db50dba00042478cef014634ac900806901261bac8278261134a080c06f806700722b9c14e8da2820f00ac2668065020e31e46da805b1b62070410d8dc31b8a35043288152809b01341814107899a059436486db0daa370c6e286030c5a43f407083d114b200dc32a80c51b9211ac101802b18f236c46da802f0c4e2aa2015c02b08c2117c22c848918f236d402d8dbf0c3a04aa015c46118f2041c6ae802b1b6a117c6df861d08b236e444e8d9d04462aa2083c4591b7236d422f8dbf009a041c2448db500b6117c6df861d08b204ae0e28db8820f227421b8d9d0c1a1c0c36b8dc28207071c6de40ff91560c0a078c36b141d03be0b6816b052d036e72584b681ab043c0b68d95211e087c818914d046102fe25091bc813705a42a5406f83b2026a01ec0bf007a022c08780d50a76026c11e827d00d2437403792230dc2045206ac0bf116600f205fc03d021e059481880692226029e02182ee807b043c01e80a7017a0594863847d0dc212b484782a6814f029c08782e70089029e6ca803c80df078c03a8268807b043c29d80948043053470440138042080c1138013043a029c376812d007a131491180d501b6248c037804504de05fc8e7815f0bca0724008406f802603ac0534013804200f4113863104061b9c37086b716e22b4c0fe812b0026005400480bf032e0bb411382d3079601bc18784370d420df404740bf87d6) (ReplayFast.packedGroup 6 0x1ae40078091122a04dc0cd8bc511cd003e10780990a460082005c0070013287400c8a14800f0594000800708fa02f400580911bba0394500876902a600244ce8073022e2d0c489869913be065c3f28add0f8100260008007001228040a9821313be00147058b608017001c5008769009e26740ab809709ee0cea004c0071402002c4ce82610346260c04884b1114622943e887a50011002e3b4805b009e0242004c1630e261f1c00880ab1429001e3b481df007a0024003823101d60b42004d0450442053c629400781de0082001c0010006054a002c0011402054c4958003838607da000c16100f2000c087802d05520bac130800101ee021c01a80cb07a6095408181e880070004016801302ee000c1e390af04e5000e000802d010e05f40bb8091000a000c06081110286342c1bd808a800b00b40a1803a800700b40a08001032e06140168177037a021c07b80130cee000c005800912de0974199833f0702082c1d8875d000d000e0cb8003000200b40bb889902fa021c06080f7021e492c1438025230203841d0809d062a0a62001c001030a06f4043801b001a0054092838905460f3433b825d12c500060008003005a050407b804b0d5e04cc46881090a024182000c001005a000c00a801b007e024404383d3033a07a40ea814b01e609840f0802d028601c4080921c800700fc043800300f2024413081e1015e4872001c02d0002021c0608013000601fc040800501be065a002c005241e004a001c005000200b407b8013021e000c7118197070649b4125400382ca00040028079005a0504338800301ee012c021809f0026043c25e816724da3fac8e880bb0266279c01680f7000f001c0fc4005810e01e4000802d01ee012c0a0810f0d06008c0028b9500c90016000802d01ee012c03c81410d06008c0a1803f0e7a004c101810f0d9200141ce8299001e02441ff826103120304014838912320b8409980330c2e01940188ce9005e1202014c001000a00b40a18079001e0ffc13080c101ee004c1248acd00fe037a007c02d028203dc0258013080a0ca43578132800b00b401f8143000a357c01e4005800200b407b804b00f2050434180230ce2000c09f8043013e00fc009888d097a059c0228081076237441e683c7036900060b2808d00d200fc04880130052122401681410ce2000c07b813f0096010c04f810f0d920154028800f08c200ac000848100ae1454002400f805a03dc009810f00ca003c036408d802600a401680f70096038c3fd4079829600b2034c02d01ee050400980290ce2000c09f804b0086027c0288ec302ca00b407b8ebb002600a40a086710006012c021809f08fa1fec7dd87451d8101460b2863308fa239a002c0051dbd01160b2880480870594016810f018a050401680f7021e11b48a284a2807f00b4087825a807b0324046403b8456044a016c03d0076010c0868045013e00b423e8165021e493c338803e805b0114075803b021e02cc0228043005a004c087823f047a2de402884c50dc2065401e803b005a043c0cb808f081624aa028c09f01d600f4021812b005a004c0878069015201e40cb8027097a05b2022c03b008600b4009810f05b2011411e8b7904fa028c028807904de053496581148147043c3768114807705940218d951f5e028c095810f01aa02dc150803a81ab010c6ca80bd1a7a04340de80d501ad01be075816880870414021810f00dd05b60b291c30ff5010e0b2810f1166010c3bb4105821e089415e402d82ca043c0b08035036604148b4802d0c1605a206ac0f701a90456255811482d3071c1024167821e01920afc0410421056e921822882b303842eb40e787e6039a0a7c0bd0b41053608782de8053043c014402d82aa00b20a5c0f70aa9052605e814e828f05ac85b406182d601820a0d0d7002504fe0878be2827b01045df413982d640f209ac0130ca9038e0ac80e28267058413340478026011a096c29f04ed04ae3268012821b191c00940a38d1a43e40094051821e1acc0a5903b02ca30bc83d82f50286043429d84c515d20e7412682391e06004c39580512592028c81740e783ca0f2c1a1838105a6039c5a688708247048c1f483db1439048e4ce83dd1355046607d8b8082270afc031410d985e0bda083c7211d9504160b0862082070a1c81240f78ca2004a03bc04101ee02440b5807681ff3b140618ee481bf246c01288f3074e4602015c1390055035e11880e50a7606b40828094809308c423e80e502ca130c05e8095008a18b430380490bda443c25640bf82ca1a7c26140b182d203a2057c11900010236048819b0119026e07d809381b60e448ad408d826e1cf40ba4023802608bc011889d00124862041c1370122066c0004023821e035a009c01302ca1adc86380870045012e08786fc8047043c00986b702c21bf400986b7021e1314041801301ba008c05781968047004c0ad82db01060d6409686b7021e1bec33b83c70c06037404683ed03c2031c04f80930cb217b413388bf02d60e2c0118111009602440a487c90f963c3c3e887af2479024e0418165021e004c35b812d0df6056c260855f207e0d6416d81e12592191431791c50a7648ac1ca826b10da0444042c01100d6051c5038723147501ae14089908027004c0ef806a80ef1b7c262406b80260984035808505ca))) (q (ReplayFast.packedGroup 6 0x26c4d14011801600440048cf100b60242008c001001216341f48129000e018c0a9802102223dd448987db0fba1f7c3e887cd114e17c43b78187025a06ac03d8247135d002e000800902a625dc09482db078e062c6788713130202441f5800b111e016c0e18f490ea5002e004858d07d23c3c7858f750ede044438e8217004100260048129002228ec0008165000e0024031801103c226442b9801313fe1e743e9884b077a0dd40ef89ab0016024416d871301c21f9c6228191238a044400f816b02e1004e004886d002200240ef89ab05b61c4c0038063141e03c41f0811703c226442b98a3b01f6072c5e84011824200260018008801f0004003802300c5000e00080130006001c0a9840100c60b040088207001e281c03e8a3b1e2e0f744fb80391e262622009c0010006054c0078a0703260092001c001001e179c000800f07ae001c1bd815300c6004c4d1826113120ee42b98d9f037227dc40d881f02f63c2c3d28a3b16c2000c4f280dd00ed004e00083d1001e10040a9818b1476090403e400f802600540078001000e0dec0a9840101960a3c09d83f707f645a4161802b0576011c4ee85eb0051003e00080150026003c0a9828f07f60b5200ac013001e005c0008007019626ac200812306f6054c0318015003a264c0118029812205ac020828b00c223d473082371c5e0aec02640158002054c27c86c10676014c0db899305aa266c00a8998802f10040078123000e0dec031856f003a005c0488cf1021623f486c8aad13860edc3ed80c90022212411d4017803a001c009815502ba005c01480591386032c1e9801104a60f7c01c811d037e09e4056867f005601040b2816b037e04740a382af0d424104476402b8002001c0318153003e01d4128811a80530004003801300c6032c02d8023828a006e00f825104ea3a3200bc017003600040a9818b0576277200dc0010052054a00bc001003a100400781230026054c00d8713002e008c014800106f6054c00380630b1a0aec8bb871d0056276c192805b003d00ae1bd84010702184401685ad037e03cc5eb811121fe0d4c0f581ed246e234c2d44023800203d40a940178002004c00e81550802008c4e1801706f6100401c85cd071e05e2011c0230025006e0008407003a004c0038401003600ac0e880cb0c4225d46f480c3028e01d2015c013003a006c011c1e502ba0dec07380390b9a004446080588037001c00d89c2803b0004066401b8c4225d402d807480274274007c01b0022003c1fe827e801f098400d801102ae0dec007801313222b541cb864b20b200ba009c00102ca0fd40a983dd15aa004c0c680dd0045004e088812f036e0242007c00f13221f64507400f8002003c1bd815308020f7456a806b130211fc161897907be004c6c8897f051a09bc16b40139036207c78587a5084a1db2007c00102a6192c56a8022800f003c00380e503e1001e000801302a6009400340138062001c200801310b6065a009c03100560074009800102a6001c02d82d4802700c40038401002500c60b2801d001e02f40ab847d0346159427e84ff0442036447980a7009100b600081d0805700ac51d800102ae001c0a9837b005a09844c88ad5072e0f5c1609059141e2764017cf1713fd00b6003837b0c9617641308990805700ac437909d000d00a615d89ec803b0074015802910de2642014c01d1476001c20080910052372a015c001000e054c16089d880530004003815304c226441dc80db0e261f1c012401d8002001c0a9801d004b0b040084023857625f200ec165017a008c130815708fa007404880070f8e1a541e8811f012e3eec13680b109ee056420e81a1067616b461389808047001c1ee80e50122008c4d1801b132a21bc3e3869512ee1c4c07e4023800e10040cb8001000e054c1608091004621bc000815305922712011c0010122001c0a982c11766007442d89ad139227442ae8327138d006e00084d6802b04440e9401381ca0692007c0eb0002001c0a982c102de0042003c01b01d6001c0078a15000e003c00e89b50046055c0098097002a0244130898307ea287439080fb0ad603a44f88d8105a60e04385819f04b1008e003800f0026287400a8091133a2f94063816500aa001c0078013143a0054048822d0002006c0618007001e02f4067821303a1006e003800f002a02440098a1d045a09844c18a150ad605bc4f8806713950056003800f0026287400a801b00b6267200dc1a30029006650a80fb0ae227c403890470e2a41641cb8c42802b03940b28007001e02f400a80c5037a052427e80cf0036065c00c80b504d9006e097840b04c2049c2d78292802b0054003401980021d5c3478695080e08c449a81d080270a6c003400f8242004c048800f03be078467889a312ee0a7c16d805f0021004e009816b002b03ac0e38021026214740548096802704a40d6400f8002003c0098153038607844c8829f0252065416d80110d1e1c4c51d80fb0ae202ac3e9884b0a1613dc00a806f01f200dc3188423238900560008165017a031415984970589003e04881df03c226ac4c8800b80ba28ea003c0070016077c0078a0f06d626ac1f0811703c2264451d8119053e0212009c12901dd003e04c81df001e03bc041400f800205940a981df041e02647d38633017a070c122847d035a) (q (ReplayFast.packedGroup 4 0x24001822c801b157c002800f0186003407680be801b0594000855f001e030c075800b00121da4001800700c600342e584c1018e1a6470f899d04c2034c21990f7204641cc11786a5095d00360b28001001e03ac061855f000a024400580090ed2000c0038941001a140c2ee85e3045a130421986c6800b0594000800f018603ac050800b00121da4001800702a606f4002855f09fe004402d813d133a172c34c826104de060c47980d31306277c8118217228a0ad425f8633026a272c0688019070206fc036815b069a24b2008c0010016000c50a8007001e030c0758063028a006c459842f0c0e0252002c001000e003c0758153000a051400840058026001400580090006016c09c899d004e1c740978a010d320222009c165001e03ac29440058002229c3ef88a50f4a203445187d1001e03ac00580090ed2000c00381111eea2674130812f030602e450083e312560014391832b02be0b3c23f401180020042007c00b0006003c50a401183860acc07f400f81c2003c00882350121004600580030022260c07d8009000e018c2b7856b13e206643898092801f001c0074011800e000c005800904c22674116809100b6003a005c1df03c2001c00581290022004c4d1800f85f2003a009c2db0e2604a4070800700c615cc00482350122) (ReplayFast.packedGroup 2 0x40028091001e030c0758009000e018c0a98003028a029407c8106800705940068009000a02442c4800f0142002c3aa8003000e018c0de801104c2260c0a88573002a004c451401580020014048800f0186002c004800302a62e2c4ef80dd098a1a6441f40138aca11e440884f91429004600580050122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40438 : (runProg 6 (evenMask 217) (s40438,get4 s40438 0) p40438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h60 h64 h72 h76 h80 h99 h103 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have good : Claims4 f s40438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,(R (R Z4838 u8 8) u72 72),Z988,Z988⟩,⟨Z1606,(R Z6498 u99 99),Z1606,Z1606⟩,⟨(R u49 Z2532 49),(R Z7535 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z183,Z3818,Z183,Z183⟩,⟨(R Z1147 u88 88),Z5226,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),Z6798,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R Z7732 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z491,Z4254,Z491,Z491⟩,⟨Z1345,Z5541,Z1345,Z1345⟩,⟨(R u109 Z2128 109),(R Z6970 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,(R Z7851 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z750,(R (R Z4756 u8 8) u72 72),Z750,Z750⟩,⟨Z1441,Z6090,Z1441,Z1441⟩,⟨Z2382,(R Z7276 u44 44),Z2382,Z2382⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,(R (R (R Z4861 u8 8) u72 72) u106 106),Z1004,Z1004⟩,⟨Z1729,(R (R Z6574 u44 44) u99 99),Z1729,Z1729⟩,⟨(R u49 Z2586 49),(R (R Z7551 u44 44) u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1193,Z5314,Z1193,Z1193⟩,⟨Z1966,(R Z6832 u44 44),Z1966,Z1966⟩,⟨Z2809,(R Z7758 u64 64),Z2809,Z2809⟩⟩,⟨⟨Z531,Z4336,Z531,Z531⟩,⟨Z1370,(R Z5673 u106 106),Z1370,Z1370⟩,⟨Z2222,Z7029,Z2222,Z2222⟩,(R u60 Z3005 60)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4775 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1486 93),Z6178,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2424 109),Z7330,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1036 u88 88),(R (R Z4893 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1791 u39 39),(R Z6638 u44 44),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u60 Z2648 60),Z7606,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3998 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u24 Z1216 24),Z5378,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z6855 u64 64) u99 99),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2831,(R (R Z7795 u64 64) u99 99),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z568 12),Z4422,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1400,(R Z5849 u106 106),Z1400,Z1400⟩,⟨(R u45 Z2297 45),(R Z7094 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3050 u124 124)⟩,⟨⟨Z921,(R (R Z4795 u8 8) u72 72),Z921,Z921⟩,⟨(R u93 Z1527 93),(R Z6258 u99 99),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2481 80),Z7390,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1096 24),Z5117,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1859,(R Z6741 u44 44),Z1859,Z1859⟩,⟨(R u49 Z2682 49),(R (R Z7698 u44 44) u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,(R (R Z4036 u8 8) u72 72),Z406,Z406⟩,⟨Z1307,Z5469,Z1307,Z1307⟩,⟨(R Z2056 u8 8),Z6887,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2867,(R Z7818 u44 44),Z2867,Z2867⟩⟩,⟨⟨(R Z693 u16 16),Z4568,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 Z1417 60),Z6018,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2324 109),Z7207,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z960,(R (R Z4816 u8 8) u72 72),Z960,Z960⟩,⟨(R u29 Z1565 29),Z6386,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z7516,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,(R (R Z4843 u8 8) u72 72),Z992,Z992⟩,⟨(R u80 Z1642 80),Z6518,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2552 113),(R Z7539 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3829,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1154 24),Z5249,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1924,Z6803,Z1924,Z1924⟩,⟨(R u126 Z2774 126),(R Z7739 u99 99),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4265,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1349,Z5553,Z1349,Z1349⟩,⟨(R Z2158 u44 44),Z6990,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4761 u8 8) u72 72) u106 106),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6106,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2394 45),(R Z7289 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1008 24),(R (R Z4867 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1737,(R Z6590 u99 99),Z1737,Z1737⟩,⟨(R u49 Z2590 49),Z7559,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3886,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1197 u88 88),(R Z5320 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1972,Z6840,Z1972,Z1972⟩,⟨(R u103 Z2816 103),(R Z7770 u99 99),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z554,Z4356,Z554,Z554⟩,⟨Z1382,Z5719,Z1382,Z1382⟩,⟨(R Z2237 u99 99),(R Z7061 u44 44),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3025⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4780 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1491 93),(R Z6198 u99 99),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7347,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1040 u88 88),Z5062,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1822,Z6666,Z1822,Z1822⟩,⟨Z2664,(R Z7622 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4006 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5421,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6861,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2840,(R Z7800 u44 44),Z2840,Z2840⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4476,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1404,Z5962,Z1404,Z1404⟩,⟨(R u45 Z2304 45),(R (R Z7138 u44 44) u99 99),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u60 Z3061 60)⟩,⟨⟨Z925,(R (R Z4801 u8 8) u72 72),Z925,Z925⟩,⟨(R u93 Z1531 93),Z6278,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),(R Z7397 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z5144,Z1114,Z1114⟩,⟨Z1863,(R Z6755 u99 99),Z1863,Z1863⟩,⟨(R u113 Z2714 113),(R Z7705 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4136,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,Z5477,Z1327,Z1327⟩,⟨(R u103 Z2061 103),Z6907,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2872,(R Z7825 u44 44),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z708 80),(R Z4596 u106 106),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u60 Z1422 60),Z6034,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2330 45),Z7225,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3211⟩,⟨⟨Z969,(R (R Z4821 u8 8) u72 72),Z969,Z969⟩,⟨(R u29 Z1569 29),Z6406,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),(R Z7522 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z996 24),(R (R Z4849 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1654 u88 88),(R Z6542 u44 44),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2556 113),Z7543,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3859,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1158 24),Z5264,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1940,Z6810,Z1940,Z1940⟩,⟨(R u126 Z2778 126),Z7743,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z512,Z4316,Z512,Z512⟩,⟨Z1355,Z5588,Z1355,Z1355⟩,⟨Z2189,(R (R Z7008 u64 64) u99 99),Z2189,Z2189⟩,(R Z2942 u125 125)⟩,⟨⟨(R u80 Z807 80),(R (R Z4767 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1468 29),Z6130,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7309,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,(R (R Z4872 u8 8) u72 72),Z1019,Z1019⟩,⟨(R Z1760 u106 106),Z6606,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2605 113),Z7582,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z283,(R (R Z3982 u8 8) u72 72),Z283,Z283⟩,⟨(R u24 Z1202 24),(R Z5345 u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1976,(R Z6847 u64 64),Z1976,Z1976⟩,⟨Z2820,(R (R Z7776 u44 44) u99 99),Z2820,Z2820⟩⟩,⟨⟨Z558,Z4378,Z558,Z558⟩,⟨Z1388,Z5739,Z1388,Z1388⟩,⟨(R Z2241 u99 99),Z7085,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3042⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4786 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6214,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u80 Z2468 80),(R Z7361 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3352⟩⟩,⟨⟨⟨Z87,Z3716,Z87,Z87⟩,⟨Z1065,Z5075,Z1065,Z1065⟩,⟨Z1830,Z6682,Z1830,Z1830⟩,⟨Z2673,(R Z7688 u99 99),Z2673,Z2673⟩⟩,⟨⟨Z340,(R (R Z4016 u8 8) u72 72),Z340,Z340⟩,⟨(R u29 Z1255 29),Z5434,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2042,(R Z6865 u44 44),Z2042,Z2042⟩,⟨Z2846,(R Z7807 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4494,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1409,Z5986,Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R (R Z7157 u44 44) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z931,(R (R (R Z4806 u8 8) u72 72) u106 106),Z931,Z931⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6362,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2506 113),Z7493,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,Z5159,Z1138,Z1138⟩,⟨(R Z1867 u99 99),Z6760,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2734,(R Z7712 u44 44),Z2734,Z2734⟩⟩,⟨⟨Z455,(R Z4162 u106 106),Z455,Z455⟩,⟨Z1333,Z5526,Z1333,Z1333⟩,⟨Z2070,Z6946,Z2070,Z2070⟩,⟨Z2880,Z7835,Z2880,Z2880⟩⟩,⟨⟨(R u80 Z712 80),Z4692,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u12 Z1427 12),Z6058,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2336 45),(R Z7247 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z979,(R (R Z4827 u8 8) u72 72),Z979,Z979⟩,⟨(R u93 Z1583 93),(R Z6422 u44 44),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),Z7527,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1000 24),(R (R Z4854 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6558,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7547 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,(R Z5297 u106 106),Z1187,Z1187⟩,⟨Z1954,(R Z6817 u64 64),Z1954,Z1954⟩,⟨Z2787,(R Z7748 u44 44),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z519 12),Z4326,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1359,(R Z5610 u106 106),Z1359,Z1359⟩,⟨(R Z2212 u44 44),Z7012,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u126 Z2990 126)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4771 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1477 29),Z6150,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),Z7314,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1029,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1029,Z1029⟩,⟨(R Z1786 u39 39),Z6622,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2626 u99 99),(R Z7596 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z293,(R (R Z3990 u8 8) u72 72),Z293,Z293⟩,⟨(R u24 Z1208 24),(R Z5366 u106 106),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u103 Z2012 103),(R Z6851 u99 99),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2827 103),(R (R (R Z7781 u44 44) u64 64) u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z562 u76 76),Z4402,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1392,(R Z5798 u106 106),Z1392,Z1392⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z7089,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,(R Z3046 u124 124)⟩,⟨⟨Z906,(R (R Z4790 u8 8) u72 72),Z906,Z906⟩,⟨(R u29 Z1503 29),Z6238,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2477 80),(R Z7376 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z5092,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1855,Z6726,Z1855,Z1855⟩,⟨(R Z2678 u124 124),Z7692,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4030 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1292 93),Z5445,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6876,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u24 Z2853 24),(R Z7811 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4553,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1413,(R Z6002 u44 44),Z1413,Z1413⟩,⟨(R u109 Z2318 109),Z7180,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u126 Z3196 126)⟩,⟨⟨Z936,(R (R Z4812 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1555 29),Z6377,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z7512,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3811,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1143 u88 88),Z5193,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,(R Z6778 u64 64),Z1871,Z1871⟩,⟨Z2763,(R Z7722 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z471 12),Z4208,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1341,Z5533,Z1341,Z1341⟩,⟨(R u45 Z2084 45),Z6951,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2889 u88 88),Z7844,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4752 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u60 Z1431 60),(R Z6074 u44 44),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2359 109),(R (R Z7264 u64 64) u99 99),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3258 u125 125)⟩,⟨⟨Z983,(R (R Z4832 u8 8) u72 72),Z983,Z983⟩,⟨(R u93 Z1593 93),Z6438,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),(R Z7531 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z989,(R (R Z4839 u8 8) u72 72),Z989,Z989⟩,⟨(R (R Z1629 u16 16) u64 64),Z6502,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R Z7536 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3821,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1148,(R Z5228 u106 106),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6799 u44 44),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u126 Z2771 126),(R Z7733 u99 99),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z502,Z4256,Z502,Z502⟩,⟨Z1346,Z5547,Z1346,Z1346⟩,⟨(R Z2133 u106 106),Z6982,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u80 Z755 80),(R (R Z4757 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1444,Z6094,Z1444,Z1444⟩,⟨(R u45 Z2383 45),(R (R Z7277 u44 44) u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R (R Z4862 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1734,(R Z6578 u99 99),Z1734,Z1734⟩,⟨(R u49 Z2587 49),Z7552,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z255,Z3882,Z255,Z255⟩,⟨Z1194,Z5316,Z1194,Z1194⟩,⟨Z1967,Z6833,Z1967,Z1967⟩,⟨(R Z2810 u39 39),Z7761,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z538,Z4348,Z538,Z538⟩,⟨Z1374,(R Z5692 u106 106),Z1374,Z1374⟩,⟨Z2225,Z7039,Z2225,Z2225⟩,(R u60 Z3006 60)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4777 u8 8) u72 72) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1487 93),Z6182,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R Z7331 u64 64),Z2435,Z2435⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1037 u88 88),(R (R Z4894 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1818,Z6654,Z1818,Z1818⟩,⟨Z2651,Z7607,Z2651,Z2651⟩⟩,⟨⟨Z298,(R (R Z4000 u8 8) u72 72),Z298,Z298⟩,⟨(R u24 Z1219 24),Z5381,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z6856 u44 44),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u103 Z2832 103),(R (R Z7796 u64 64) u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z573 12),Z4450,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1401,Z5875,Z1401,Z1401⟩,⟨(R u45 Z2298 45),(R Z7106 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3051⟩,⟨⟨Z922,(R (R Z4798 u8 8) u72 72),Z922,Z922⟩,⟨(R u93 Z1528 93),(R Z6266 u44 44),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2482,(R Z7391 u64 64),Z2482,Z2482⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1107 24),Z5129,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1860,Z6745,Z1860,Z1860⟩,⟨(R u49 Z2687 49),(R Z7699 u99 99),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4046 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,(R Z5474 u106 106),Z1321,Z1321⟩,⟨(R u103 Z2057 103),Z6901,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2868,(R Z7819 u44 44),Z2868,Z2868⟩⟩,⟨⟨(R Z694 u16 16),Z4576,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u12 Z1419 12),Z6022,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2326 109),Z7209,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z962,(R (R Z4817 u8 8) u72 72),Z962,Z962⟩,⟨(R u29 Z1566 29),Z6390,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z7517,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,(R (R Z4844 u8 8) u72 72),Z993,Z993⟩,⟨(R u80 Z1644 80),Z6525,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2553 113),Z7540,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3854,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 Z1155 24),Z5257,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1931,(R Z6805 u64 64),Z1931,Z1931⟩,⟨(R u126 Z2775 126),(R (R Z7740 u64 64) u99 99),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4280,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1352,(R Z5568 u106 106),Z1352,Z1352⟩,⟨(R Z2159 u44 44),(R Z6991 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u113 Z2933 113)⟩,⟨⟨Z767,(R (R Z4762 u8 8) u72 72),Z767,Z767⟩,⟨(R (R Z1463 u76 76) u124 124),Z6114,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2395 45),(R Z7291 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1009,Z1009⟩,⟨Z1751,(R Z6594 u99 99),Z1751,Z1751⟩,⟨(R u49 Z2591 49),(R Z7563 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3922,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1198 u88 88),(R Z5333 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1973,(R Z6841 u44 44),Z1973,Z1973⟩,⟨Z2817,(R Z7771 u99 99),Z2817,Z2817⟩⟩,⟨⟨Z555,Z4366,Z555,Z555⟩,⟨Z1383,Z5721,Z1383,Z1383⟩,⟨Z2238,(R Z7067 u64 64),Z2238,Z2238⟩,Z3037⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4783 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),Z6202,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7351,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1041 u88 88),(R Z5066 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1824,(R Z6670 u64 64),Z1824,Z1824⟩,⟨Z2666,Z7625,Z2666,Z2666⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4008 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5422,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6862 u64 64),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2841,(R Z7801 u44 44),Z2841,Z2841⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4486 u106 106),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1406,Z5966,Z1406,Z1406⟩,⟨(R u45 Z2306 45),(R (R Z7144 u64 64) u99 99),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u60 Z3067 60)⟩,⟨⟨Z926,(R (R Z4802 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1532 93),(R Z6290 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),Z7490,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,Z5148,Z1127,Z1127⟩,⟨Z1864,Z6756,Z1864,Z1864⟩,⟨(R u113 Z2719 113),Z7706,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4149,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1328,Z5495,Z1328,Z1328⟩,⟨(R u103 Z2062 103),Z6915,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2874,(R (R Z7826 u44 44) u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u80 Z709 80),Z4608,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z6038,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2331 45),(R Z7226 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z970,(R (R Z4822 u8 8) u72 72),Z970,Z970⟩,⟨(R u93 Z1580 93),Z6410,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z7523,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,(R (R Z4850 u8 8) u72 72),Z997,Z997⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6546,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z7544,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1161,Z5271,Z1161,Z1161⟩,⟨Z1943,(R Z6811 u44 44),Z1943,Z1943⟩,⟨Z2779,Z7744,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z513 12),Z4318,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1356,(R Z5591 u106 106),Z1356,Z1356⟩,⟨Z2206,(R Z7009 u44 44),Z2206,Z2206⟩,Z2946⟩,⟨⟨(R u80 Z813 80),(R (R Z4768 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1469 29),(R Z6134 u99 99),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2411 109),(R Z7311 u99 99),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z4875 u8 8) u72 72),Z1023,Z1023⟩,⟨Z1761,Z6610,Z1761,Z1761⟩,⟨(R u113 Z2612 113),Z7586,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,(R (R Z3984 u8 8) u72 72),Z290,Z290⟩,⟨(R u24 Z1203 24),Z5347,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2006 103),(R Z6848 u99 99),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2821 103),(R (R Z7777 u44 44) u99 99),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z559 u76 76),Z4384,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1389,Z5742,Z1389,Z1389⟩,⟨Z2273,(R Z7086 u99 99),Z2273,Z2273⟩,Z3043⟩,⟨⟨Z883,(R (R Z4787 u8 8) u72 72),Z883,Z883⟩,⟨Z1500,Z6218,Z1500,Z1500⟩,⟨(R u80 Z2471 80),(R (R Z7363 u44 44) u99 99),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3353⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨(R u93 Z1070 93),Z5077,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z6690,Z1831,Z1831⟩,⟨(R Z2675 u124 124),Z7689,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1281 93),(R Z5436 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,(R (R Z6868 u44 44) u64 64),Z2044,Z2044⟩,⟨(R u24 Z2847 24),Z7808,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4498,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1410,Z5990,Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z7165,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z932,(R (R Z4807 u8 8) u72 72),Z932,Z932⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6366 u99 99),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2507 113),(R Z7494 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,Z5161,Z1139,Z1139⟩,⟨(R Z1868 u99 99),(R Z6763 u64 64),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2750,(R Z7715 u44 44),Z2750,Z2750⟩⟩,⟨⟨Z459,Z4190,Z459,Z459⟩,⟨Z1335,Z5528,Z1335,Z1335⟩,⟨Z2073,Z6948,Z2073,Z2073⟩,⟨Z2883,(R Z7836 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z715,Z4706,Z715,Z715⟩,⟨(R u60 Z1428 60),Z6062,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2338 45),(R Z7250 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3237⟩,⟨⟨Z980,(R (R Z4828 u8 8) u72 72),Z980,Z980⟩,⟨(R u93 Z1590 93),Z6426,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z7528,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1001 24),(R (R Z4855 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6562,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R Z7548 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1190,Z5302,Z1190,Z1190⟩,⟨Z1960,Z6829,Z1960,Z1960⟩,⟨Z2789,(R Z7749 u44 44),Z2789,Z2789⟩⟩,⟨⟨(R u12 Z522 12),Z4332,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1360,Z5613,Z1360,Z1360⟩,⟨Z2218,(R Z7015 u64 64),Z2218,Z2218⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4772 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1483 29),Z6154,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2421 109),Z7318,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1030,(R (R (R Z4888 u8 8) u72 72) u106 106),Z1030,Z1030⟩,⟨(R Z1787 u39 39),(R Z6626 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2628,(R (R Z7598 u44 44) u99 99),Z2628,Z2628⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3992 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1210 24),Z5367,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 Z2013 103),(R Z6852 u99 99),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2828,(R (R Z7786 u64 64) u99 99),Z2828,Z2828⟩⟩,⟨⟨(R Z563 u76 76),Z4406,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1394,(R Z5801 u106 106),Z1394,Z1394⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7091,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,(R Z3047 u124 124)⟩,⟨⟨Z907,(R (R (R Z4792 u8 8) u72 72) u106 106),Z907,Z907⟩,⟨(R u29 Z1505 29),Z6242,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2478,(R Z7381 u44 44),Z2478,Z2478⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z5093,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,Z6731,Z1856,Z1856⟩,⟨(R Z2679 u124 124),Z7693,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4032 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1293 93),Z5455,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6878,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u24 Z2856 24),(R Z7814 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4556,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1414,Z6006,Z1414,Z1414⟩,⟨(R u109 Z2319 109),(R Z7181 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u126 Z3198 126)⟩,⟨⟨Z941,(R (R Z4813 u8 8) u72 72),Z941,Z941⟩,⟨(R u29 Z1556 29),Z6378,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R Z7513 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3813,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1144 u88 88),Z5213,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1894 u39 39),Z6793,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2764,Z7725,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z472 12),Z4216,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1342,(R Z5535 u106 106),Z1342,Z1342⟩,⟨(R u45 Z2090 45),(R Z6952 u44 44),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2890 u88 88),(R Z7845 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4753 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z6078,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7265 u44 44),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,(R Z3259 u125 125)⟩,⟨⟨Z984,(R (R Z4833 u8 8) u72 72),Z984,Z984⟩,⟨(R u93 Z1594 93),Z6442,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R (R Z7532 u44 44) u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z990 24),(R (R Z4840 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u80 Z1638 80),Z6510,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2550 113),(R Z7537 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3823,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1149 24),Z5234,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6800,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2772,(R (R Z7734 u44 44) u99 99),Z2772,Z2772⟩⟩,⟨⟨(R Z506 u76 76),Z4257,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1347,Z5550,Z1347,Z1347⟩,⟨Z2156,Z6984,Z2156,Z2156⟩,(R u113 Z2921 113)⟩,⟨⟨(R u80 Z756 80),(R (R Z4758 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1450,(R Z6098 u64 64),Z1450,Z1450⟩,⟨(R u45 Z2385 45),(R Z7282 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1006 24),(R (R Z4863 u8 8) u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1735,(R Z6582 u99 99),Z1735,Z1735⟩,⟨(R u49 Z2588 49),Z7555,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z3883,Z267,Z267⟩,⟨(R Z1195 u88 88),Z5317,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,(R Z6838 u64 64),Z1969,Z1969⟩,⟨(R Z2812 u39 39),(R Z7765 u64 64),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z550,Z4350,Z550,Z550⟩,⟨Z1380,Z5701,Z1380,Z1380⟩,⟨Z2231,(R Z7046 u44 44),Z2231,Z2231⟩,(R u60 Z3009 60)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4778 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1489 93),Z6190,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7345,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),(R (R Z4897 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1819,Z6658,Z1819,Z1819⟩,⟨Z2660,(R Z7611 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4002 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5384,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6857,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u103 Z2833 103),(R Z7797 u44 44),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z579 12),Z4454,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1402,Z5954,Z1402,Z1402⟩,⟨(R u45 Z2300 45),(R Z7127 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u60 Z3054 60)⟩,⟨⟨Z923,(R (R Z4799 u8 8) u72 72),Z923,Z923⟩,⟨(R u93 Z1529 93),Z6270,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),(R Z7394 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1108 24),(R Z5131 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1861,Z6750,Z1861,Z1861⟩,⟨(R u113 Z2708 113),(R Z7701 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4048 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,Z5475,Z1322,Z1322⟩,⟨(R u103 Z2058 103),Z6904,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2869,(R (R Z7822 u44 44) u64 64),Z2869,Z2869⟩⟩,⟨⟨(R Z695 u16 16),Z4588,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1420 60),(R Z6026 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7214 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z967,(R (R (R Z4819 u8 8) u72 72) u106 106),Z967,Z967⟩,⟨(R u29 Z1567 29),Z6394,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z7520,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z994 24),(R (R Z4845 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1645,(R Z6534 u99 99),Z1645,Z1645⟩,⟨(R u113 Z2554 113),Z7541,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3856,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1156 24),Z5259,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1936,Z6807,Z1936,Z1936⟩,⟨Z2776,(R Z7741 u44 44),Z2776,Z2776⟩⟩,⟨⟨(R Z510 u106 106),(R Z4288 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1353,(R Z5571 u106 106),Z1353,Z1353⟩,⟨(R Z2160 u44 44),(R Z6994 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u113 Z2934 113)⟩,⟨⟨Z776,(R (R Z4763 u8 8) u72 72),Z776,Z776⟩,⟨(R (R Z1464 u76 76) u124 124),Z6118,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2398 45),(R Z7292 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1017,(R (R Z4870 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1754,(R (R Z6598 u64 64) u99 99),Z1754,Z1754⟩,⟨(R u113 Z2602 113),Z7578,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,(R (R Z3978 u8 8) u72 72),Z281,Z281⟩,⟨(R Z1199 u88 88),Z5341,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1974,Z6842,Z1974,Z1974⟩,⟨Z2818,(R Z7774 u99 99),Z2818,Z2818⟩⟩,⟨⟨Z556,Z4370,Z556,Z556⟩,⟨Z1384,Z5724,Z1384,Z1384⟩,⟨(R Z2239 u99 99),Z7082,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3038⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4784 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),(R Z6206 u44 44),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7352 u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,Z5069,Z1042,Z1042⟩,⟨Z1825,Z6674,Z1825,Z1825⟩,⟨Z2667,(R Z7629 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4010 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z5424 u106 106),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2030,(R Z6863 u44 44),Z2030,Z2030⟩,⟨Z2843,(R (R Z7802 u44 44) u64 64),Z2843,Z2843⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4488 u106 106),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1407,Z5974,Z1407,Z1407⟩,⟨(R u45 Z2308 45),(R Z7151 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z927,(R (R Z4803 u8 8) u72 72),Z927,Z927⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6350,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2498 49),Z7491,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,(R Z5150 u106 106),Z1128,Z1128⟩,⟨(R Z1865 u99 99),(R Z6757 u44 44),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2720 113),Z7707,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4152,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1329,(R Z5514 u106 106),Z1329,Z1329⟩,⟨(R u103 Z2064 103),(R Z6916 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2877,(R (R Z7829 u44 44) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u80 Z710 80),(R Z4670 u106 106),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u12 Z1425 12),Z6046,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2333 45),Z7240,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3233 u64 64)⟩,⟨⟨Z971,(R (R Z4825 u8 8) u72 72),Z971,Z971⟩,⟨(R u93 Z1581 93),(R Z6414 u99 99),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R Z7524 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R (R (R Z4852 u8 8) u72 72) u106 106),Z998,Z998⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6550,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7545 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,(R Z5278 u106 106),Z1167,Z1167⟩,⟨Z1945,Z6812,Z1945,Z1945⟩,⟨(R u126 Z2780 126),Z7746,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u12 Z517 12),Z4319,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1357,Z5599,Z1357,Z1357⟩,⟨Z2209,Z7010,Z2209,Z2209⟩,(R u60 Z2962 60)⟩,⟨⟨(R u80 Z819 80),(R (R Z4769 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1472 29),Z6138,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2412 109),Z7312,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1024,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1024,Z1024⟩,⟨(R Z1762 u106 106),Z6614,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2614 113),(R Z7587 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,(R (R Z3986 u8 8) u72 72),Z291,Z291⟩,⟨(R u24 Z1205 24),Z5353,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 Z2007 103),(R (R Z6849 u44 44) u99 99),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2822,(R (R Z7778 u44 44) u99 99),Z2822,Z2822⟩⟩,⟨⟨(R Z560 u76 76),Z4388,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1390,(R Z5754 u106 106),Z1390,Z1390⟩,⟨(R (R Z2289 u106 106) u124 124),Z7087,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3044⟩,⟨⟨Z894,(R (R Z4788 u8 8) u72 72),Z894,Z894⟩,⟨(R u29 Z1501 29),Z6226,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2474 80),(R (R Z7369 u64 64) u99 99),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z5079,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z6694,Z1834,Z1834⟩,⟨(R Z2676 u124 124),(R Z7690 u44 44),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1286 93),Z5439,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,(R Z6873 u64 64),Z2047,Z2047⟩,⟨(R u24 Z2850 24),Z7809,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4512,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1411,(R Z5994 u99 99),Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R Z7169 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z933,(R (R Z4808 u8 8) u72 72),Z933,Z933⟩,⟨Z1553,Z6370,Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z7495,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3456⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3800,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1140,Z5164,Z1140,Z1140⟩,⟨(R Z1869 u99 99),Z6771,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2757,(R Z7716 u44 44),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z460 12),Z4194,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1336,Z5531,Z1336,Z1336⟩,⟨(R Z2082 u72 72),Z6949,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2887,(R Z7839 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z722,Z4718,Z722,Z722⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z6066 u99 99),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2357 109),(R Z7256 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3242⟩,⟨⟨Z981,(R (R Z4829 u8 8) u72 72),Z981,Z981⟩,⟨(R u93 Z1591 93),Z6430,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),Z7529,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1002 24),(R (R Z4858 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1712,(R Z6566 u64 64),Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R Z7549 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1191,Z5309,Z1191,Z1191⟩,⟨Z1962,(R Z6830 u99 99),Z1962,Z1962⟩,⟨Z2796,(R Z7752 u44 44),Z2796,Z2796⟩⟩,⟨⟨Z525,Z4333,Z525,Z525⟩,⟨Z1368,Z5619,Z1368,Z1368⟩,⟨Z2219,(R Z7017 u44 44),Z2219,Z2219⟩,Z2999⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4773 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1484 93),Z6158,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7319 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,(R (R Z4889 u8 8) u72 72),Z1031,Z1031⟩,⟨(R Z1788 u39 39),(R Z6630 u44 44),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u60 Z2645 60),(R Z7599 u99 99),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z3994 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u24 Z1212 24),Z5373,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2019 103),(R Z6853 u99 99),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),(R Z7789 u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z564,Z4408,Z564,Z564⟩,⟨Z1395,Z5803,Z1395,Z1395⟩,⟨(R (R Z2293 u76 76) u124 124),Z7092,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R Z3048 u124 124)⟩,⟨⟨Z908,(R (R Z4793 u8 8) u72 72),Z908,Z908⟩,⟨(R u29 Z1506 29),Z6250,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2479 80),(R (R Z7382 u44 44) u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1091,Z5104,Z1091,Z1091⟩,⟨Z1857,Z6734,Z1857,Z1857⟩,⟨(R Z2680 u124 124),(R Z7696 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4033 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1299 93),Z5464,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z6880 u64 64),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u24 Z2859 24),(R Z7816 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z671,(R Z4564 u106 106),Z671,Z671⟩,⟨Z1415,Z6010,Z1415,Z1415⟩,⟨(R u109 Z2321 109),(R Z7187 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 Z3202 126)⟩,⟨⟨Z957,(R (R Z4814 u8 8) u72 72),Z957,Z957⟩,⟨(R u29 Z1557 29),Z6379,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),Z7514,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3463⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3816,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1145 u88 88),Z5221,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6795,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u126 Z2768 126),(R Z7726 u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u12 Z475 12),Z4232,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1343,Z5536,Z1343,Z1343⟩,⟨(R u109 Z2121 109),Z6953,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2891 u88 88),Z7846,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4754 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z6082,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2364 109),(R Z7271 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3260 u125 125)⟩,⟨⟨Z985,(R (R Z4834 u8 8) u72 72),Z985,Z985⟩,⟨(R u93 Z1595 93),(R Z6446 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),(R Z7533 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,(R (R (R Z4842 u8 8) u72 72) u106 106),Z991,Z991⟩,⟨Z1639,Z6514,Z1639,Z1639⟩,⟨(R u113 Z2551 113),(R (R Z7538 u64 64) u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3825,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1151 24),Z5238,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z1917 109),Z6802,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2773,(R Z7735 u99 99),Z2773,Z2773⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4258,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1348,(R Z5552 u106 106),Z1348,Z1348⟩,⟨(R Z2157 u44 44),Z6987,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u80 Z757 80),(R (R Z4759 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1460 u76 76),(R Z6099 u64 64),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2386 45),Z7285,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨(R u24 Z1007 24),(R (R Z4864 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1736,(R Z6586 u99 99),Z1736,Z1736⟩,⟨(R u49 Z2589 49),(R Z7556 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3885,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1196 u88 88),Z5318,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1971,(R Z6839 u99 99),Z1971,Z1971⟩,⟨Z2815,(R (R Z7769 u44 44) u99 99),Z2815,Z2815⟩⟩,⟨⟨Z551,Z4354,Z551,Z551⟩,⟨Z1381,(R Z5718 u106 106),Z1381,Z1381⟩,⟨(R Z2236 u99 99),Z7054,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3018⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4779 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1490 93),Z6194,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7346 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1039,(R (R Z4900 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1821,Z6662,Z1821,Z1821⟩,⟨Z2661,(R (R Z7617 u44 44) u64 64),Z2661,Z2661⟩⟩,⟨⟨Z300,(R (R Z4004 u8 8) u72 72),Z300,Z300⟩,⟨(R u24 Z1223 24),Z5418,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u103 Z2027 103),Z6858,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2835,(R Z7798 u44 44),Z2835,Z2835⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4466,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1403,Z5958,Z1403,Z1403⟩,⟨(R u45 Z2302 45),(R Z7136 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u60 Z3056 60)⟩,⟨⟨Z924,(R (R Z4800 u8 8) u72 72),Z924,Z924⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6274,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2491 49),(R Z7396 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1111 24),Z5139,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1862,Z6751,Z1862,Z1862⟩,⟨(R u113 Z2713 113),(R (R Z7704 u64 64) u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4128,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,Z5476,Z1323,Z1323⟩,⟨(R u103 Z2059 103),Z6906,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2871,(R Z7823 u44 44),Z2871,Z2871⟩⟩,⟨⟨Z696,(R Z4593 u106 106),Z696,Z696⟩,⟨(R u12 Z1421 12),Z6030,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2329,Z7219,Z2329,Z2329⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z968,(R (R Z4820 u8 8) u72 72),Z968,Z968⟩,⟨(R u29 Z1568 29),(R Z6398 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),(R Z7521 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z995 24),(R (R Z4848 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u80 Z1651 80),Z6538,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2555 113),Z7542,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1157 24),(R Z5261 u106 106),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1937,(R Z6809 u99 99),Z1937,Z1937⟩,⟨(R u126 Z2777 126),Z7742,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4314,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1354,Z5587,Z1354,Z1354⟩,⟨(R Z2162 u44 44),(R (R Z7002 u44 44) u99 99),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u80 Z806 80),(R (R Z4764 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6126,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2409 109),Z7307,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,(R (R Z4871 u8 8) u72 72),Z1018,Z1018⟩,⟨(R Z1759 u106 106),(R Z6602 u44 44),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2603 113),(R Z7581 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,(R (R Z3980 u8 8) u72 72),Z282,Z282⟩,⟨Z1200,Z5343,Z1200,Z1200⟩,⟨Z1975,Z6846,Z1975,Z1975⟩,⟨(R u103 Z2819 103),(R (R Z7775 u64 64) u99 99),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z557,Z4374,Z557,Z557⟩,⟨Z1385,(R Z5734 u106 106),Z1385,Z1385⟩,⟨(R Z2240 u99 99),Z7084,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3041⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4785 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1496 93),Z6210,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7355 u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z5072,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z6678,Z1828,Z1828⟩,⟨Z2670,(R Z7632 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4012 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1254,Z5433,Z1254,Z1254⟩,⟨Z2041,(R Z6864 u44 44),Z2041,Z2041⟩,⟨(R u24 Z2844 24),Z7803,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z618,Z4492,Z618,Z618⟩,⟨Z1408,Z5978,Z1408,Z1408⟩,⟨(R u45 Z2312 45),(R Z7152 u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u60 (R Z3076 u44 44) 60)⟩,⟨⟨Z930,(R (R Z4804 u8 8) u72 72),Z930,Z930⟩,⟨(R u93 Z1534 93),Z6358,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),(R Z7492 u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1131,(R Z5158 u106 106),Z1131,Z1131⟩,⟨(R Z1866 u99 99),Z6759,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R Z2731 u125 125),(R Z7711 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z452 65),Z4156,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1330,(R Z5525 u106 106),Z1330,Z1330⟩,⟨Z2067,(R Z6931 u64 64),Z2067,Z2067⟩,⟨Z2878,(R (R Z7832 u44 44) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u80 Z711 80),(R Z4672 u106 106),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u60 Z1426 60),Z6050,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2334 45),(R Z7241 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z972,(R (R Z4826 u8 8) u72 72),Z972,Z972⟩,⟨(R u93 Z1582 93),Z6418,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z7525,Z2522,Z2522⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,(R (R Z4853 u8 8) u72 72),Z999,Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6554,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R Z7546 u44 44),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,(R Z5294 u106 106),Z1186,Z1186⟩,⟨Z1953,Z6815,Z1953,Z1953⟩,⟨Z2783,(R Z7747 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u12 Z518 12),Z4322,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1358,Z5608,Z1358,Z1358⟩,⟨(R Z2210 u44 44),Z7011,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u126 Z2979 126)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4770 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1473 29),Z6146,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7313 u44 44),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1025,Z1025⟩,⟨(R Z1763 u106 106),Z6618,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2616 113),Z7589,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,(R (R Z3988 u8 8) u72 72),Z292,Z292⟩,⟨(R u24 Z1206 24),Z5364,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 Z2011 103),(R Z6850 u99 99),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2823 103),(R (R Z7780 u44 44) u99 99),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4394 u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1391,(R Z5796 u106 106),Z1391,Z1391⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7088 u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3045⟩,⟨⟨Z904,(R (R Z4789 u8 8) u72 72),Z904,Z904⟩,⟨(R u29 Z1502 29),(R Z6230 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2476 80),(R Z7370 u44 44),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),(R Z5081 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,(R Z6724 u44 44),Z1837,Z1837⟩,⟨Z2677,Z7691,Z2677,Z2677⟩⟩,⟨⟨Z343,(R (R Z4028 u8 8) u72 72),Z343,Z343⟩,⟨(R u93 Z1287 93),Z5442,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u39 39),Z6875,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2852,Z7810,Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4538,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1412,Z5998,Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z7178,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u126 Z3195 126)⟩,⟨⟨Z934,(R (R Z4809 u8 8) u72 72),Z934,Z934⟩,⟨(R u29 Z1554 29),(R Z6374 u44 44),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),(R Z7500 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3458⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨(R Z1142 u88 88),(R Z5177 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1870,(R Z6772 u44 44),Z1870,Z1870⟩,⟨(R u126 Z2762 126),(R (R Z7717 u44 44) u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z466,Z4198,Z466,Z466⟩,⟨Z1337,Z5532,Z1337,Z1337⟩,⟨Z2083,(R Z6950 u99 99),Z2083,Z2083⟩,⟨(R Z2888 u88 88),(R Z7842 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z724,(R (R Z4751 u8 8) u72 72),Z724,Z724⟩,⟨(R u12 Z1430 12),Z6070,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7257 u99 99),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3243⟩,⟨⟨Z982,(R (R (R Z4831 u8 8) u72 72) u106 106),Z982,Z982⟩,⟨(R u93 Z1592 93),Z6434,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R Z7530 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,(R (R Z4859 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1723,(R Z6570 u99 99),Z1723,Z1723⟩,⟨(R u49 Z2579 49),(R Z7550 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨Z1192,Z5313,Z1192,Z1192⟩,⟨Z1963,Z6831,Z1963,Z1963⟩,⟨Z2805,(R (R Z7753 u44 44) u64 64),Z2805,Z2805⟩⟩,⟨⟨Z529,Z4334,Z529,Z529⟩,⟨Z1369,Z5654,Z1369,Z1369⟩,⟨Z2221,(R (R Z7021 u44 44) u64 64),Z2221,Z2221⟩,(R u60 Z3004 60)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4774 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1485 93),(R Z6166 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7325 u44 44),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1035,(R (R Z4890 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1789,(R Z6634 u44 44),Z1789,Z1789⟩,⟨(R u60 Z2646 60),(R (R Z7604 u64 64) u99 99),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3996 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u24 Z1214 24),Z5376,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u103 Z2023 103),(R Z6854 u99 99),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2830 103),(R (R Z7790 u64 64) u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z567 12),Z4418,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1396,Z5806,Z1396,Z1396⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z7093,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R Z3049 u124 124)⟩,⟨⟨Z920,(R (R Z4794 u8 8) u72 72),Z920,Z920⟩,⟨(R u29 Z1508 29),Z6254,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2480 80),(R Z7387 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z5106,Z1095,Z1095⟩,⟨Z1858,(R Z6739 u99 99),Z1858,Z1858⟩,⟨Z2681,(R Z7697 u99 99),Z2681,Z2681⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4034 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1304,(R Z5466 u106 106),Z1304,Z1304⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6883 u64 64),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2861 u64 64),(R Z7817 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z688,Z4565,Z688,Z688⟩,⟨(R u12 Z1416 12),Z6014,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2322 109),(R Z7206 u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z959,(R (R Z4815 u8 8) u72 72),Z959,Z959⟩,⟨(R u29 Z1564 29),Z6382,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R Z7515 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3465⟩⟩,⟨⟨⟨Z177,Z3817,Z177,Z177⟩,⟨Z1146,Z5225,Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R Z6797 u99 99),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2769 126),(R Z7729 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z478,Z4234,Z478,Z478⟩,⟨Z1344,Z5538,Z1344,Z1344⟩,⟨(R u109 Z2122 109),Z6965,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2892 u88 88),(R Z7848 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4755 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1440,Z6086,Z1440,Z1440⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7275 u44 44),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,(R Z3261 u125 125)⟩,⟨⟨Z986,(R (R Z4837 u8 8) u72 72),Z986,Z986⟩,⟨Z1604,Z6494,Z1604,Z1604⟩,⟨(R u49 Z2531 49),(R Z7534 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40438 ok40438)
