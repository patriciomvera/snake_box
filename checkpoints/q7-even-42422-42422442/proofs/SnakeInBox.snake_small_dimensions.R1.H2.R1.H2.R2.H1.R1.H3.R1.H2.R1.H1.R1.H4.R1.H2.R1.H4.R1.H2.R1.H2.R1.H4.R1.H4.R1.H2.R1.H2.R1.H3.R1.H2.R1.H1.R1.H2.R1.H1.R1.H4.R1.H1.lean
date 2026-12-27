import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s37385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309881) (lf 57349) (lf 57349)) (node (lf 8707709976289488486540) (lf 12080119860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871749) (lf 9371909876321398472788) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 6789140487533087719438) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857884217955877012) (lf 139654889193596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 1130494775867523092) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 828759099465728036) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408773) (lf 17046683715) (lf 14295408773) (lf 14295408773)) (node (lf 16980091061) (lf 1144008871808335916) (lf 16980091061) (lf 16980091061)) (node (lf 193520556802136) (lf 1130511270958104632) (lf 193520556802136) (lf 193520556802136)) (node (lf 9372063017957968363734) (lf 1153035864956862502) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1026919682631049378) (lf 963886881576763476) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035937878814244998) (lf 9371846809433940754486) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 6125057697579801018376) (lf 16040911047) (lf 16040911047)) (node (lf 141304291885296) (lf 140750776631366) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 131953610063926) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436399631) (lf 1130493675550572552) (lf 5436399631) (lf 5436399631)) (node (lf 8523735143) (lf 9076861011850404134926) (lf 8523735143) (lf 8523735143))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669479) (lf 100062001020968) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 1130504671606538262) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028083) (lf 7674728330355460833316) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642887) (lf 131948911853603) (lf 14429642887) (lf 14429642887)) (node (lf 17114325175) (lf 9297978763947629002798) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 1130533261996294212) (lf 1876163) (lf 1876163)) (node (lf 1153058410315284712) (lf 1062957276011003972) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1035927981531652258) (lf 131954482479200) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120437257) (lf 1144024264971190336) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 1062946278210371592) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178761) (lf 140753863868504) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3342681) (lf 9463472261) (lf 9463472261)) (node (lf 12282405043) (lf 13422559304) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 1130484879725854732) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 1153022669609173012) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 11678277678) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 1135017065582231592) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549291054346960968) (lf 936838890701586468) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9298276040563618513108) (lf 8560226089090658467876) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1220749) (lf 136351521988660) (lf 1220749) (lf 1220749)) (node (lf 1663171) (lf 900818886352961588) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1130534362313244752) (lf 7315693637) (lf 7315693637)) (node (lf 14020088513050675216444) (lf 7305793459875714990136) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3020251147) (lf 14362001448) (lf 3020251147) (lf 3020251147)) (node (lf 128106595131529) (lf 1144046255204073536) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 1153030365385375752) (lf 7449960491) (lf 7449960491)) (lf 3408159))) (node (node (node (lf 1543626759) (lf 3342691) (lf 1543626759) (lf 1543626759)) (node (lf 101716973740197) (lf 138552693194836) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 738668412469018638) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347177) (lf 1153022669743390742) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 945853788350218387) (lf 1335392) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056381) (lf 136355548889128) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 1130533259983028262) (lf 6510321741) (lf 6510321741)) (node (lf 13798700558169410289718) (lf 1153051257985663012) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1351717) (lf 954873077803057187) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 1117009267900710964) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 1130534364192292972) (lf 1892455) (lf 1892455)) (node (lf 141304358953199) (lf 936856480538820676) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11068532865973856059404) (lf 16644407340) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535388921925) (lf 9298239987019668127816) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016382146554406048989228) (lf 675616915825278988) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3244331)))) (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (node (lf 61026049810471) (lf 117659824472116) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 1135043459767304276) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855504637150434525356) (lf 738668410120208398) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9740205152082650513412) (lf 3342709) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339772698647) (lf 954857684640038952) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 1130512368053829652) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 1044931881579905060) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295670933) (lf 100060054863912) (lf 14295670933) (lf 14295670933)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 1130531062167699512) (lf 942181) (lf 942181)) (node (lf 9372063017957162926262) (lf 9076861025044543668262) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1368103) (lf 136353669611587) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 1117009268034928694) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 738665111585325064) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 1153055658313941062) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715651726) (lf 13422362688) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449665551) (lf 1130511267736879112) (lf 7449665551) (lf 7449665551)) (node (lf 132507192090799) (lf 6789140490831622602772) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 105015642742935) (lf 1144014369366392872) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917328870719638) (lf 137998776336406) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664576181) (lf 9002893903664964468772) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870385950048390) (lf 16643547176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187619047702584) (lf 7822320302841473335342) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 140754334285892) (lf 1892515) (lf 1892515)) (node (lf 1153058410315186360) (lf 140750777352262) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 31338833174565) (lf 1135039055815114819) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333810761) (lf 1135019264605519936) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835899593) (lf 8560117987306438590472) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293449) (lf 9076897092324469669996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 10000375941) (lf 10000375941)) (node (lf 16308953267) (lf 139651399532616) (lf 16308953267) (lf 16308953267)) (node (lf 131955422757064) (lf 1130504670935449612) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129722695761) (lf 140747421188116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154239495) (lf 1335360) (lf 3154239495) (lf 3154239495)) (node (lf 12416639157) (lf 136353132675112) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 1130533259848810532) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 9076734923155465437220) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 19193315342) (lf 107214598307894) (lf 19193315342) (lf 19193315342)) (node (lf 55531042086981) (lf 1144013269854847028) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 138004279394392) (lf 6778560549) (lf 6778560549)) (node (lf 141304224719037) (lf 1153030368606601272) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11745468587) (lf 16912449576) (lf 11745468587) (lf 11745468587)) (node (lf 8560226109437932765320) (lf 7822338331533634011208) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 1044909887320686600) (lf 16040943787) (lf 16040943787)) (lf 3522847))) (node (node (node (lf 4764917767) (lf 3260777) (lf 4764917767) (lf 4764917767)) (node (lf 134702322573461) (lf 16644751446) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158341) (lf 1130504671069667342) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419347121) (lf 1153035863883120662) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1243039680132456466) (lf 16107462768) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1466539) (lf 1144052852273938472) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 140754334040102) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672231) (lf 882802295128490022) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 29140078338053) (lf 963880284506996808) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412634141899923931268) (lf 1117010367412355124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 140754334613612) (lf 7047274535) (lf 7047274535)) (node (lf 9445881521099734106334) (lf 1153035866970128452) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 95119232770189) (lf 100067235512366) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 8855392030659290234956) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 1153011673955860492) (lf 132507057873069) (lf 132507057873069)) (lf 3506477)))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 97318524510375) (lf 138550545711156) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 1135043459901522006) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1153011674090078222) (lf 1957999) (lf 1957999))) (node (node (lf 13490004103) (lf 3277175) (lf 13490004103) (lf 13490004103)) (node (lf 65424633258007) (lf 900818886352863272) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587207) (lf 1130533258775068692) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329415253) (lf 7231952429390097743908) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838659603) (lf 109964249595944) (lf 5838659603) (lf 5838659603)) (node (lf 8523358271) (lf 9298113870836938735660) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 1130538758749208632) (lf 843843) (lf 843843)) (node (lf 136905775554745) (lf 891813893100847160) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88859811120685952419553314) (lf 1144030866671910996) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933703852103) (lf 1135043457754038326) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129453998121) (lf 6789149491433807593480) (lf 62129453998121) (lf 62129453998121)) (node (lf 3285391) (lf 1153049061915164752) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 11879694508) (lf 786496) (lf 11879694508) (lf 11879694508)) (node (lf 1504262753647902734) (lf 137997836812296) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 140203773485231) (lf 738671708655091732) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9887797121270128132100) (lf 3441023) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651925158) (lf 131948912050216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1130537656955863062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028021) (lf 891802892078989348) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1237129) (lf 1144021519413788718) (lf 1237129) (lf 1237129)) (node (lf 175926223011896) (lf 9298077843139431333934) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990819) (lf 1130533262130511942) (lf 1990819) (lf 1990819)) (node (lf 1040507) (lf 134152230699096) (lf 1040507) (lf 1040507))) (node (node (lf 57728185999399) (lf 1144052852273938499) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 1135023662652096576) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 7674728314962298044424) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178773))) (node (node (node (lf 13221666949) (lf 3473761) (lf 13221666949) (lf 13221666949)) (node (lf 29140480991253) (lf 131955086458956) (lf 29140480991253) (lf 29140480991253)) (node (lf 131955422757064) (lf 137998105247756) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419363565) (lf 7231862349700968775702) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 95667109314694) (lf 13423370312) (lf 95667109314694) (lf 95667109314694)) (node (lf 136351858475188) (lf 1080980466318344232) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827019) (lf 140754334023716) (lf 1827019) (lf 1827019)) (node (lf 69826975260727) (lf 1098968476817227812) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 303139) (lf 109955995164736) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 8855337974269622157364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 138005219033176) (lf 15638241445) (lf 15638241445)) (node (lf 9445872513900345000124) (lf 9076861034940148318264) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15772016811) (lf 100067101294636) (lf 15772016811) (lf 15772016811)) (node (lf 630859) (lf 8855392028460266979400) (lf 630859) (lf 630859)) (node (lf 68726792478797) (lf 1107960283043397640) (lf 68726792478797) (lf 68726792478797)) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025317) (lf 2031712) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 1130531059349127182) (lf 64327403610133) (lf 64327403610133)) (node (lf 132506789224625) (lf 6789149506826970382372) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12147925139) (lf 2031779) (lf 12147925139) (lf 12147925139)) (node (lf 4362575925) (lf 7379508371979579588652) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 138002669371472) (lf 16980353229) (lf 16980353229)) (node (lf 136905775440055) (lf 1098975077242667046) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88255274378863047984037892) (lf 1144024264971190339) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5839069255) (lf 900819985864589366) (lf 5839069255) (lf 5839069255)) (node (lf 7986798663) (lf 1130538762775740532) (lf 7986798663) (lf 7986798663)) (node (lf 9408965512754617893054) (lf 9076861041537218084932) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 103915728511117) (lf 116559910174766) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 1117010369022967884) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 1153022669072302092) (lf 139104396091621) (lf 139104396091621)) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 105015240155279) (lf 112162400469046) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 1130480481410842632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210991) (lf 1153029266276384782) (lf 7584210991) (lf 7584210991))) (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 1080962874132037672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 140754333892628) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724936101522781798452) (lf 8560118002699601379364) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10256777044238822162438) (lf 116561319460904) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516143) (lf 9298239971626505338924) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 936856482887630916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956283625) (lf 1098979475960266808) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 100617059360903) (lf 1135024762163740739) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964745) (lf 963880277192015936) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282128667113555558440) (lf 828759097586679816) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3350935) (lf 140753058463832) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 16107577518) (lf 17046683712) (lf 16107577518) (lf 16107577518)) (node (lf 6510223433) (lf 1130537656016338952) (lf 6510223433) (lf 6510223433)) (node (lf 1080995317913796782) (lf 140749300727828) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11610988677) (lf 117660831105059) (lf 11610988677) (lf 11610988677)) (node (lf 9076653868811560468630) (lf 963880277192015912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 138000521789476) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664461525) (lf 9002902910864219226148) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515669) (lf 954862087988478004) (lf 1515669) (lf 1515669)) (node (lf 614467) (lf 7896026217641687826484) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 140754334302278) (lf 7852597349) (lf 7852597349)) (node (lf 2056427) (lf 140753327489132) (lf 2056427) (lf 2056427))) (node (node (lf 57727112224777) (lf 524328) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 1135024762163740736) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 7674737322161552801800) (lf 1925227) (lf 1925227)) (lf 3162391))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864341) (lf 117661971955796) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 1130537656284774412) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074417) (lf 8560027923010472411158) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 14227767363) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751533025017898) (lf 1080981565829988392) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056395) (lf 1130512369261789222) (lf 2056395) (lf 2056395)) (node (lf 69826975031351) (lf 9003056033251550101540) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351843) (lf 138546787147840) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 7822338320538517733428) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 1130534363923857512) (lf 16443547845) (lf 16443547845)) (node (lf 69826975227967) (lf 7674737355146901635140) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 59926403915789) (lf 116559775957036) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 1117010368754532424) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429613) (lf 1153051256106614792) (lf 68726792429613) (lf 68726792429613)) (lf 3260711))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 6936804533563976614036) (lf 138554572243056) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 1130538755930636302) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107209818288) (lf 747687704002871332) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1220741) (lf 16912769148) (lf 1220741) (lf 1220741)) (node (lf 8389107765) (lf 7822239236948668891180) (lf 8389107765) (lf 8389107765)) (node (lf 17047478486) (lf 138004682637422) (lf 17047478486) (lf 17047478486)) (node (lf 135805995245751) (lf 7305793449980110340134) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125906229502117) (lf 112163273048140) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 136351656181814) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 6051171642093026263048) (lf 16577798375) (lf 16577798375)) (node (lf 141304224751857) (lf 936857580050448454) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 130303739076749) (lf 16644423726) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 1135043459230433356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 6051198666989325418510) (lf 139104396091565) (lf 139104396091565)) (lf 3424567))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 8707709974640019669132) (lf 109963242962996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1117024663211212884) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 7231862345302922264590) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1122313) (lf 3195253) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424645268) (lf 810742494416699432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 138000521658388) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662547) (lf 891809494249029668) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295670933) (lf 17047249022) (lf 14295670933) (lf 14295670933)) (node (lf 1548461) (lf 7527172396562072010796) (lf 1548461) (lf 1548461)) (node (lf 193520556802128) (lf 1130512370469748792) (lf 193520556802128) (lf 193520556802128)) (node (lf 9372063017957968363702) (lf 1044926379995103270) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1026915284114751620) (lf 116561319559252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466154191170060422) (lf 7822338321638029361206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 792723703497785352) (lf 16040911015) (lf 16040911015)) (node (lf 141304291852528) (lf 9076861042636729712710) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 16644489270) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7449747471) (lf 1130494775062216712) (lf 7449747471) (lf 7449747471)) (node (lf 8523735087) (lf 1153052356020912142) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669463) (lf 1080963973643681832) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 1130511268676403222) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641320661) (lf 882795692824231972) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429905047) (lf 131948912074792) (lf 14429905047) (lf 14429905047)) (node (lf 17114325167) (lf 95663954591790) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 1130534361507938372) (lf 1925351) (lf 1925351)) (node (lf 9445854497302812360888) (lf 140750643134532) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1035923583015338118) (lf 138551552344160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745221) (lf 954875276826345536) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 1098975075229401096) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211529) (lf 140753998102616) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 12148170899) (lf 131954818023496) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 1130493675819008012) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 7674728321559367811092) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154239499) (lf 12080930868) (lf 3154239499) (lf 3154239499)) (node (lf 35737953542185) (lf 1144024264971190312) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 1130517866685792292) (lf 761931) (lf 761931)) (node (lf 9298276040563618513076) (lf 8707800041680603316260) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1810573) (lf 900819991971561526) (lf 1810573) (lf 1810573)) (node (lf 1728707) (lf 954862082686713908) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1130537660848177232) (lf 7315693605) (lf 7315693605)) (node (lf 14020088513050138345532) (lf 9002893914660080746552) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7181017131) (lf 786472) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035209) (lf 138555109113920) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 936823495189987336) (lf 16040960235) (lf 16040960235)) (lf 3440927))) (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025331) (lf 139652204838996) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 1130493675953225742) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1153029266813255702) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 786499) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 1135039055815114792) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 1130534359494672422) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672243) (lf 1153052357497307172) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 29140078370853) (lf 954873085252239432) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 9298113875234985246772) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 1130537662727225452) (lf 7449944167) (lf 7449944167)) (node (lf 141304358953151) (lf 8560226106682844512324) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11068532865973856010252) (lf 138550008840236) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928820162635) (lf 1135043458961997896) (lf 59928820162635) (lf 59928820162635)) (node (lf 110016824868412175078228012) (lf 7305649320498383061004) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3375405)))) (node (node (node (node (lf 286739) (lf 3375425) (lf 286739) (lf 286739)) (node (lf 61026049810447) (lf 12080382004) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323533) (lf 1144050659022061652) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368015970476) (lf 8560027918612425900046) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9740205152082650513412) (lf 3162487) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 65424767508519) (lf 1144008871808172072) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 1130517865612050452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 1062946280089419812) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283269) (lf 10939269160) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592311) (lf 1117004869317263404) (lf 4362592311) (lf 4362592311)) (node (lf 827459) (lf 1130533261190987832) (lf 827459) (lf 827459)) (node (lf 9372058511608756486326) (lf 1153051258119880742) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 56628540153895) (lf 136353670520916) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964805) (lf 9298113876334496874550) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 8560027915313891016712) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 1044949469739286608) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715618958) (lf 13690830912) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1504262754050588742) (lf 1130512367248523272) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 140203907735783) (lf 7231862348601457147924) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 909820592747806859) (lf 3359103) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135802505322663) (lf 109955995140136) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 1130531059885998102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 134706483601589) (lf 9076680879959936892964) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237141) (lf 16644595752) (lf 1237141) (lf 1237141)) (node (lf 1441187619047702584) (lf 1117002670428192814) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 1130517868967493702) (lf 1990891) (lf 1990891)) (node (lf 1153058410180968632) (lf 1098992670099800144) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 22542605918217) (lf 1144046255204073539) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 1144026463994478656) (lf 48933703852041) (lf 48933703852041)) (node (lf 136905372803273) (lf 9002839845076273135624) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326217) (lf 1153055660864077932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 16308920467) (lf 116561923440716) (lf 16308920467) (lf 16308920467)) (node (lf 14027423944) (lf 1130511268005314572) (lf 14027423944) (lf 14027423944)) (node (lf 1657386792662171728) (lf 9076861015148939018260) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 385039) (lf 548928) (lf 385039) (lf 385039)) (node (lf 136901614297269) (lf 1135019264605519912) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810635) (lf 1130534359360454692) (lf 1810635) (lf 1810635)) (node (lf 9298276040562678857908) (lf 1153035864822644772) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 19193643030) (lf 136351656206390) (lf 19193643030) (lf 19193643030)) (node (lf 46734412128261) (lf 7527172400960118521908) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 138004547862616) (lf 15906709733) (lf 15906709733)) (node (lf 141304224522429) (lf 1153035866164822072) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11611234443) (lf 17046683688) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 7896125307828606435400) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 1062924286098604040) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178789))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 103916265447589) (lf 138552827412566) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327672078421) (lf 1130511268139532302) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507057660081) (lf 140747555405846) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981059645083369476) (lf 16107044931) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056371) (lf 6715398563727063498796) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 138001058758712) (lf 14832804045) (lf 14832804045)) (node (lf 140204444672215) (lf 891809494383247398) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 55528894341157) (lf 1135017065582231619) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 9298122882434240004148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 1130537662861443182) (lf 7986864231) (lf 7986864231)) (node (lf 9445881521099734106302) (lf 1044942872669519940) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103915728511141) (lf 11677466670) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 1117009269511323724) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 882802293383659532) (lf 139104127639757) (lf 139104127639757)) (lf 3408175)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 105015240155303) (lf 139650057355316) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 1144050659156279382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574823) (lf 936845489046421518) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13490004101) (lf 3309943) (lf 13490004101) (lf 13490004101)) (node (lf 65425170161703) (lf 954862082686615592) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106587159) (lf 1130534358286712852) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329415221) (lf 7305739405685070168100) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3691175943) (lf 112155286634531) (lf 3691175943) (lf 3691175943)) (node (lf 4228309039) (lf 9371900847131911159852) (lf 4228309039) (lf 4228309039)) (node (lf 843811) (lf 140754334187576) (lf 843811) (lf 843811)) (node (lf 141303956300009) (lf 101166881636408) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88859811084653856798556166) (lf 117660831187030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 1144050657008795702) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 747672310840082440) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293443) (lf 9076861048134287851600) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 4630585349) (lf 4630585349)) (node (lf 131953275027628) (lf 16107044928) (lf 131953275027628) (lf 131953275027628)) (node (lf 1712209) (lf 1130531058946473992) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 8560027921910960783380) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1207006484530044938) (lf 3473791) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 9076653869361651925142) (lf 16643522600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 1130538756467507222) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641205973) (lf 8560181053094384680996) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1515671) (lf 900818892459933748) (lf 1515671) (lf 1515671)) (node (lf 1597507) (lf 9372080992216517935150) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 1130534361642156102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2072827) (lf 17181311064) (lf 2072827) (lf 2072827))) (node (node (lf 57727112241161) (lf 11677319208) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 1144030862041055296) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 882780299661443080) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195157))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412517) (lf 16644669516) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1130531059214909452) (lf 1728595) (lf 1728595)) (node (lf 132507192107217) (lf 7305649325995941199894) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11678113930) (lf 13691543628) (lf 11678113930) (lf 11678113930)) (node (lf 516157) (lf 136353669611560) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 138000521805862) (lf 2056415) (lf 2056415)) (node (lf 65428660084791) (lf 1107975676206186532) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 319523) (lf 112155286855744) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1117002670830846004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 17180876888) (lf 16443613413) (lf 16443613413)) (node (lf 9445872513899808129212) (lf 1153051259327840312) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8633859947400709554314) (lf 11543248940) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7181279307) (lf 1117009269242888264) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930637) (lf 140746615881736) (lf 68727060930637) (lf 68727060930637)) (lf 3326245))) (node (node (node (lf 13355786375) (lf 3260781) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025301) (lf 16912449632) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672045637) (lf 1130533258372415502) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419117745) (lf 7231871364596804927524) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14295408787) (lf 2031683) (lf 14295408787) (lf 14295408787)) (node (lf 4362575917) (lf 7527082324569524437036) (lf 4362575917) (lf 4362575917)) (node (lf 1810637) (lf 16845766744) (lf 1810637) (lf 1810637)) (node (lf 136905775308983) (lf 140749300875302) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88255274414891845003001860) (lf 954875276826345539) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912811079) (lf 954863182198341686) (lf 6912811079) (lf 6912811079)) (node (lf 7986798631) (lf 140754334679156) (lf 7986798631) (lf 7986798631)) (node (lf 141304359002361) (lf 1153051260133146692) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 130304812916909) (lf 117659421818926) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 1117024662674341964) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823949) (lf 1153030365653811212) (lf 132507057823949) (lf 132507057823949)) (lf 3424565)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 131404458762415) (lf 116560447045686) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854107422429315212) (lf 1130481580922486792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735147) (lf 1153030365788028942) (lf 8523735147) (lf 8523735147))) (node (node (lf 5033271307) (lf 3219847) (lf 5033271307) (lf 5033271307)) (node (lf 101717107957927) (lf 100059853537320) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003799) (lf 1130493676490096662) (lf 65426781003799) (lf 65426781003799)) (node (lf 13724936101522781667380) (lf 9076626836764408348708) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 12282159251) (lf 117653515862051) (lf 12282159251) (lf 12282159251)) (node (lf 8523341871) (lf 1144050656337707052) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 1130517868833275972) (lf 1892581) (lf 1892581)) (node (lf 141303956283577) (lf 1107986675215024184) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 127005875364007) (lf 1135024766928781398) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 1080973869248479296) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960348811304) (lf 882802293115224072) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3416479) (lf 1108015258624950360) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 2483200005) (lf 2483200005)) (node (lf 16107577516) (lf 112163608428616) (lf 16107577516) (lf 16107577516)) (node (lf 7583965257) (lf 1130538755527983112) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374702) (lf 7231952420594004721684) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 13758472325) (lf 1335336) (lf 13758472325) (lf 13758472325)) (node (lf 1515577) (lf 109957605818408) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 1130504672546062372) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664461493) (lf 9076689887159191650340) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416360585) (lf 107214464090164) (lf 12416360585) (lf 12416360585)) (node (lf 680003) (lf 819754094670823476) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 138002668650576) (lf 7047258181) (lf 7047258181)) (node (lf 2072701) (lf 140753461706862) (lf 2072701) (lf 2072701))) (node (node (lf 57728185999369) (lf 13422362664) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 139646433230912) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 891787498916200456) (lf 7449976939) (lf 7449976939)) (lf 3277079))) (node (node (node (lf 1543577607) (lf 3195235) (lf 1543577607) (lf 1543577607)) (node (lf 64324987297813) (lf 14227865684) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 1130538755796418572) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363537) (lf 9076536757075279380502) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (node (lf 1564861) (lf 136353803845672) (lf 1564861) (lf 1564861)) (node (lf 1126021967398977738) (lf 1130517866820010022) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 13798732086116386390102) (lf 9076843009546522525732) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1368227) (lf 139651063988288) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 9298077846437966217268) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 1130537662458789992) (lf 16443547813) (lf 16443547813)) (node (lf 1720444884832141374) (lf 891820484265033796) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 11068316684945203691532) (lf 117659287601196) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772246155) (lf 9298122893429356281928) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 1153052355618258952) (lf 68726792233005) (lf 68726792233005)) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424759972) (lf 139654083887216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 140754333843470) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818463007429755056) (lf 8560036937906308562980) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1482901) (lf 16912449603) (lf 1482901) (lf 1482901)) (node (lf 8389107757) (lf 9297978762848117375020) (lf 8389107757) (lf 8389107757)) (node (lf 53332555800657) (lf 138005085290612) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204310323415) (lf 1153029267886997542) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125905692565637) (lf 1080976073842098252) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044231) (lf 1144014369366474806) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 6789041405042750504968) (lf 15638257863) (lf 15638257863)) (node (lf 1157564759124410608) (lf 8560226107782356140102) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 6936768500368374268044) (lf 138550143057966) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 9372081008709192351820) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 6051207674188580175886) (lf 132507057627309) (lf 132507057627309)) (lf 3178809))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 286725) (lf 286725)) (node (lf 8707709976289488437388) (lf 112162266251316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 9298239993616737894484) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167116) (lf 7305649321597894688782) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1188972292462395396) (lf 3277173) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1499191) (lf 900814488306286632) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 1130504671472320532) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662515) (lf 936845490522816548) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925125) (lf 98966985670696) (lf 12147925125) (lf 12147925125)) (node (lf 16980091053) (lf 7822320301741961707564) (lf 16980091053) (lf 16980091053)) (node (lf 193520556769360) (lf 1130517868027969592) (lf 193520556769360) (lf 193520556769360)) (node (lf 9372063017957968232630) (lf 140748629147686) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1026919682161262724) (lf 1080980466318344259) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035945575395639430) (lf 9298077847537477845046) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 6789140484234552836104) (lf 16577781959) (lf 16577781959)) (node (lf 141304157634800) (lf 1153051260267364422) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 138550679928886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449698375) (lf 138000521560072) (lf 7449698375) (lf 7449698375)) (node (lf 110621361578709332567834670) (lf 6051207677487115059220) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13624254603) (lf 3473789) (lf 13624254603) (lf 13624254603)) (node (lf 100617327796375) (lf 136351656099880) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 1130512368188047382) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641320629) (lf 8560172045895129923620) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118209782145171) (lf 131954482479144) (lf 118209782145171) (lf 118209782145171)) (node (lf 139650796011694) (lf 1135002771931004974) (lf 139650796011694) (lf 139650796011694)) (node (lf 1990887) (lf 1130537660042870852) (lf 1990887) (lf 1990887)) (node (lf 1153058410315284664) (lf 1062958375522631750) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1035927981061849222) (lf 139651063988320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 1080976068271767616) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803301) (lf 140749300629512) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227913) (lf 9076861061328427384936) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 16308936883) (lf 16644636744) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192777) (lf 1130494775330652172) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 1153030366190682132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 122891) (lf 13087703092) (lf 122891) (lf 122891)) (node (lf 1405154423445291048) (lf 954875276826345512) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1558312547454173258) (lf 137999715860516) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 9298276040563618382004) (lf 8781587017975575740452) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12684796045) (lf 954870335600754742) (lf 12684796045) (lf 12684796045)) (node (lf 1613893) (lf 98962489475124) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1130538760359821392) (lf 7852564549) (lf 7852564549)) (node (lf 114852565098911132447113276) (lf 1153029269094957112) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7181033515) (lf 16107044904) (lf 7181033515) (lf 7181033515)) (node (lf 1044949476249747652) (lf 139654620758080) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726091) (lf 8560226073697495678984) (lf 15906726091) (lf 15906726091)) (lf 3473695))) (node (node (node (lf 4764852231) (lf 3211625) (lf 4764852231) (lf 4764852231)) (node (lf 99517816152213) (lf 14362083414) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610195) (lf 1130494775464869902) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507057856689) (lf 1153030366324899862) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243022085866012676) (lf 1597536) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1564843) (lf 138555109113896) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1130537658029604902) (lf 6241820749) (lf 6241820749)) (node (lf 136905775538391) (lf 1153055656032239652) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 24741763391493) (lf 963880277192015907) (lf 24741763391493) (lf 24741763391493)) (node (lf 8412670172896167502018) (lf 9371900851529957670964) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 1108015258960576620) (lf 7986815079) (lf 7986815079)) (node (lf 141304358887615) (lf 8707800059272789360708) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 97318390292645) (lf 139649520484396) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710789) (lf 1144050658216755272) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091627) (lf 7674584201973245181964) (lf 139104396091627) (lf 139104396091627)) (lf 3391789)))) (node (node (node (node (lf 548883) (lf 3408193) (lf 548883) (lf 548883)) (node (lf 61026049777679) (lf 131953475846196) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 9372081013107238862932) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 8781388847497343172622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1188989886728839174) (lf 3211639) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 65424767508503) (lf 900815587817930792) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653250196) (lf 137998642118676) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9224480056519836713138) (lf 1098975077108449316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 109962102112296) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 8855392013067104190508) (lf 4362592303) (lf 4362592303)) (node (lf 827427) (lf 1130534360702631992) (lf 827427) (lf 827427)) (node (lf 141303956300021) (lf 1153055656166457382) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 30239724199943) (lf 1135023662652096579) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259987013) (lf 1117010367546572854) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227529) (lf 1153011673687425032) (lf 62129454227529) (lf 62129454227529)) (node (lf 3219847) (lf 1107999865461997648) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 8781505959233624260750) (lf 14227767360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1504246260973486094) (lf 1130517864806744072) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 132507192058031) (lf 7305649324896429572116) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 135801968320663) (lf 116553870213160) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 1130533258909286422) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104933028069) (lf 1153029267752779812) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659209) (lf 878300894926897196) (lf 10134659209) (lf 10134659209)) (node (lf 175926223028284) (lf 7822338317239982850094) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925315) (lf 138001997561926) (lf 1925315) (lf 1925315)) (node (lf 2056315) (lf 140751448440912) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241189) (lf 138555109113923) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 1080980466318344256) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063176) (lf 1153022668803866632) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195149) (lf 1153056760375722092) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 8929043885775664726162) (lf 117661435084876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16107839692) (lf 1130512367516958732) (lf 16107839692) (lf 16107839692)) (node (lf 1657386792527921232) (lf 6125057705276382412822) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 95667109314694) (lf 1597504) (lf 95667109314694) (lf 95667109314694)) (node (lf 16711622839) (lf 1144026463994478632) (lf 16711622839) (lf 16711622839)) (node (lf 2056413) (lf 1130537657895387172) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 1044925280483475492) (lf 2023543) (lf 2023543))) (node (node (lf 19193643022) (lf 1144021519950659638) (lf 19193643022) (lf 19193643022)) (node (lf 97926681115943860034904130) (lf 7822320306140008218676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443580645) (lf 138004682096728) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513900345131228) (lf 140749837107256) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15772000427) (lf 95669054717996) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747592) (lf 8855355999663247949896) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 1071931485487562760) (lf 1941613) (lf 1941613)) (lf 3195173))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 134702859493557) (lf 139652339056726) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610181) (lf 1130512367651176462) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419314385) (lf 9076861016248450646038) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1243039680132456452) (lf 16107724912) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 2056363) (lf 7527055302971760164908) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 138001864065092) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672183) (lf 1044931881714122790) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 88253503491431971867082756) (lf 1135017070347386952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 1117024661063729204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927751) (lf 1130538762373087342) (lf 7449927751) (lf 7449927751)) (node (lf 9445881521099733975230) (lf 140750642413636) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318390243469) (lf 109962840309806) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 9298113888429124780108) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 1098975075497836556) (lf 139104127639725) (lf 139104127639725)) (lf 3506479)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 12214337590) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 136355548889184) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523751535) (lf 8560117990604973473806) (lf 8523751535) (lf 8523751535))) (node (node (lf 109960357789828) (lf 3342711) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424633159703) (lf 963869282075574312) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 1130537656821645332) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329169461) (lf 7674674287159932289060) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838659591) (lf 112163272884264) (lf 5838659591) (lf 5838659591)) (node (lf 516151) (lf 1117010366875484204) (lf 516151) (lf 516151)) (node (lf 942187) (lf 891820486613844036) (lf 942187) (lf 942187)) (node (lf 141303956299961) (lf 1044936280431722552) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88859811120682653817520134) (lf 1080981571400237142) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 918844280247222336) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040680) (lf 8560036922513145774088) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3318163) (lf 1153051260938453072) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 1409392645) (lf 1409392645)) (node (lf 131953275027628) (lf 2031680) (lf 131953275027628) (lf 131953275027628)) (node (lf 6510223437) (lf 1130533257969762312) (lf 6510223437) (lf 6510223437)) (node (lf 1144046262788374758) (lf 9076536755975767752724) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 9076626847213796245654) (lf 918844280247222312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 140754333909014) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641205941) (lf 8707755005684329529380) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416376969) (lf 900827139937992756) (lf 12416376969) (lf 12416376969)) (node (lf 565315) (lf 7379517383576880857140) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1130537660177088582) (lf 1876069) (lf 1876069)) (node (lf 2089211) (lf 140753059053672) (lf 2089211) (lf 2089211))) (node (node (lf 31338833158153) (lf 12080021544) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 1080981565829988416) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621465800) (lf 8560172030501967134728) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3277077))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339638464533) (lf 138552156323916) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1130533258238197772) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 7674584207470803320854) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11678113926) (lf 13690830915) (lf 11678113926) (lf 11678113926)) (node (lf 499755) (lf 1135023662652096552) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 1130504672680280102) (lf 1728715) (lf 1728715)) (node (lf 69826975162455) (lf 140748494929956) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 352291) (lf 117660831105088) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 9298059832039456702516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 17181925464) (lf 15906676933) (lf 15906676933)) (node (lf 9335178535360133824700) (lf 1153052358839484472) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 9298113886230101524552) (lf 5167996939) (lf 5167996939)) (node (lf 68727060930605) (lf 1153049057083326472) (lf 68727060930605) (lf 68727060930605)) (lf 3162407))) (node (node (node (lf 10134610055) (lf 3162479) (lf 10134610055) (lf 10134610055)) (node (lf 103915996881045) (lf 17046683744) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 1130534357884059662) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014928) (lf 7305658340891777351716) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12147925139) (lf 2031811) (lf 12147925139) (lf 12147925139)) (node (lf 8389140541) (lf 819749694476828716) (lf 8389140541) (lf 8389140541)) (node (lf 2072797) (lf 138004279984232) (lf 2072797) (lf 2072797)) (node (lf 140204310421719) (lf 8560118003799113007142) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274414894044026257412) (lf 963882483530252364) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 100062001102902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 140754334695542) (lf 6912794663) (lf 6912794663)) (node (lf 141304359002353) (lf 1153052359644790852) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 130304007577741) (lf 11677728814) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 9298239989218691383372) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823917) (lf 140746884317196) (lf 132507057823917) (lf 132507057823917)) (lf 3359031)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 131403519221903) (lf 117659958689846) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 1130484879457419272) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438324271) (lf 8781587005880947834894) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2885804043) (lf 3375485) (lf 2885804043) (lf 2885804043)) (node (lf 105015777091751) (lf 900819985864507432) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 1130494776001740822) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724904574675183108148) (lf 1153022670682914852) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14429642899) (lf 117660831105064) (lf 14429642899) (lf 14429642899)) (node (lf 1040447) (lf 819750793988456494) (lf 1040447) (lf 1040447)) (node (lf 1925349) (lf 138001863344196) (lf 1925349) (lf 1925349)) (node (lf 136905641238713) (lf 140749837828152) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 127005338427527) (lf 1144031966183538774) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852101) (lf 136352864206912) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282160193960214593576) (lf 96766150770696) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3482023) (lf 140753326932056) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 116561655005256) (lf 1466419) (lf 1466419)) (node (lf 7584096337) (lf 140754333794312) (lf 7584096337) (lf 7584096337)) (node (lf 1144046262788341934) (lf 7305739396888977145876) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 13758734477) (lf 1597480) (lf 13758734477) (lf 13758734477)) (node (lf 35737953558581) (lf 1080973869248479272) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549287205854937160) (lf 1130511269615927332) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 139104664330421) (lf 1153030367264423972) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1515657) (lf 1080971125033140276) (lf 1515657) (lf 1515657)) (node (lf 1614019) (lf 8855256909476329340980) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1130531063778312272) (lf 7047258149) (lf 7047258149)) (node (lf 68727329366077) (lf 140753864360052) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10920940896786378440740) (lf 13690830888) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128107132035269) (lf 136355548889152) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742795) (lf 8560181037701221892104) (lf 7315742795) (lf 7315742795)) (lf 3326231))) (node (node (node (lf 2617319431) (lf 3228003) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337380) (lf 131955623329876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 140754333827084) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363505) (lf 1153011674626949142) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (node (lf 1548467) (lf 1144031961552699432) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 137999850078246) (lf 1810525) (lf 1810525)) (node (lf 13798732086116386390070) (lf 1153049058962374692) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1400995) (lf 918844280247222307) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 7896161325630509187124) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 1130538761970434152) (lf 15369543845) (lf 15369543845)) (node (lf 1720444884832075838) (lf 8560181070686570725444) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11068532865973856059428) (lf 11543511084) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1053954476615417994) (lf 9371909869724328706120) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016824881924623630630988) (lf 1153055654153191432) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3326247))) (node (node (node (lf 13355901063) (lf 3408241) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759956) (lf 16913465468) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 1130485979774369812) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990771) (lf 9076545771971115532324) (lf 1990771) (lf 1990771))) (node (node (lf 1745045) (lf 16913031292) (lf 1745045) (lf 1745045)) (node (lf 12685058221) (lf 954857684640202796) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401323098192) (lf 138005219508342) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310323383) (lf 1153030367398641702) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125906229436549) (lf 1144026463994478659) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575462789314) (lf 7896107283534492270646) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 8559928836122088685576) (lf 15638257831) (lf 15638257831)) (node (lf 1157564759124410608) (lf 1153035867104346182) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 8707709976289488486564) (lf 139649654702126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 1117010369559838804) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 6125057700878335901710) (lf 139104127590605) (lf 139104127590605)) (lf 3211577))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 9372026969911710318676) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167084) (lf 7674584203072756809742) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1188989884648439812) (lf 3309941) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 34638441930775) (lf 918828887084204072) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269653364884) (lf 1130511268542185492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880275) (lf 96768029818916) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 100066497314856) (lf 14295408773) (lf 14295408773)) (node (lf 2072765) (lf 1117002670293975084) (lf 2072765) (lf 2072765)) (node (lf 843877) (lf 138001058037816) (lf 843877) (lf 843877)) (node (lf 9150697582724241866934) (lf 1153049059096592422) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8412526040113556504708) (lf 1080980471888609364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 9371864823832450269238) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 7674584199774221926408) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 1153052359779008582) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 8781442908838841073806) (lf 139650191573046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7449698319) (lf 1130504670667014152) (lf 7449698319) (lf 7449698319)) (node (lf 140203907735787) (lf 6125057704176870785044) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 1135007169977434152) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 1130517865746268182) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664576213) (lf 8781532974780047196196) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145159) (lf 16644333608) (lf 118209782145159) (lf 118209782145159)) (node (lf 1441187619047702584) (lf 1144009971319963694) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 1130538759554515012) (lf 1892547) (lf 1892547)) (node (lf 1121531563521933496) (lf 1098987172541661254) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8486322024707295297670) (lf 136355548889155) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 136353132675136) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 7231952413996934955016) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260681) (lf 9076870070726705397868) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 138551887888456) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 138000521592844) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 9002947938064399990804) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3154239499) (lf 524323) (lf 3154239499) (lf 3154239499)) (node (lf 1405158271937331240) (lf 1080976068271767592) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1827037) (lf 1130531060825522212) (lf 1827037) (lf 1827037)) (node (lf 9150688575524852891828) (lf 9002947946860493013028) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 120958896734348) (lf 963877534855512118) (lf 120958896734348) (lf 120958896734348)) (node (lf 46734412161093) (lf 1080962874132135988) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 140754334384208) (lf 7852564517) (lf 7852564517)) (node (lf 141304224719085) (lf 9002902921859335503928) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 90068884478223274941366282) (lf 2031656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936859236700815496) (lf 1144052852273938496) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943819) (lf 1153035862943596552) (lf 16040943819) (lf 16040943819)) (lf 3490079))) (node (node (node (lf 2617434119) (lf 3228009) (lf 2617434119) (lf 2617434119)) (node (lf 134702322573477) (lf 131955757547606) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369429) (lf 138000521609230) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419347153) (lf 936831191771381782) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1243039678052057092) (lf 16107044899) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 2056383) (lf 139654620758056) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 1130538757541249062) (lf 8389369941) (lf 8389369941)) (node (lf 136905775538359) (lf 828759099599945766) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 29139809902597) (lf 963880282359513160) (lf 29139809902597) (lf 29139809902597)) (node (lf 7822338331541218279556) (lf 8855401024664405458996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 1130538762238869612) (lf 7047274567) (lf 7047274567)) (node (lf 140204310388927) (lf 9002947964452679057476) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 97318390292621) (lf 98967723868206) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 9372081006510169096264) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873101) (lf 738667310608580620) (lf 132507057873101) (lf 132507057873101)) (lf 3457325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852366) (lf 16644472884) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793800333) (lf 1117024663345430614) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007367613317292) (lf 9076536752677232869390) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1188989886728839172) (lf 3252619) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 65424633258023) (lf 819754091852234792) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 1130531059751780372) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 140749300858916) (lf 2007157) (lf 2007157))) (node (node (lf 3691175955) (lf 109955995164712) (lf 3691175955) (lf 3691175955)) (node (lf 532543) (lf 1117009267363840044) (lf 532543) (lf 532543)) (node (lf 942183) (lf 1130537659237564472) (lf 942183) (lf 942183)) (node (lf 136905775554793) (lf 882806693846089784) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88858040197222780681601030) (lf 1135023667417153620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 9298239977124063477814) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731139051561) (lf 792724803009429512) (lf 57731139051561) (lf 57731139051561)) (node (lf 3260675) (lf 140751447720016) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 132503030849709) (lf 14362001472) (lf 132503030849709) (lf 132503030849709)) (node (lf 1504262754050588686) (lf 74775045799944) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 140203907735727) (lf 7674584206371291693076) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1206988890263601156) (lf 3408255) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 7010591510958326464662) (lf 6442975272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 1130534358420930582) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028053) (lf 7674737337554715590692) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416376981) (lf 1135002771931029550) (lf 12416376981) (lf 12416376981)) (node (lf 175926223028280) (lf 8855355985369596788782) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 1130531063107223622) (lf 1990851) (lf 1990851)) (node (lf 1024123) (lf 129754184122456) (lf 1024123) (lf 1024123))) (node (node (lf 31338833174537) (lf 139654620758083) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745161) (lf 136353669611584) (lf 57730333745161) (lf 57730333745161)) (node (lf 1117024664621465828) (lf 7305793433487435923464) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244301) (lf 1153055660998295662) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 13690994764) (lf 1482805) (lf 1482805)) (node (lf 16107839688) (lf 1130517865075179532) (lf 16107839688) (lf 16107839688)) (node (lf 132507192107241) (lf 6789140491931134230550) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9597698182) (lf 13422362691) (lf 9597698182) (lf 9597698182)) (node (lf 16711622837) (lf 963886874261880872) (lf 16711622837) (lf 16711622837)) (node (lf 1827027) (lf 1130538757407031332) (lf 1827027) (lf 1827027)) (node (lf 69826975260759) (lf 1062939679261392932) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 157234323701774) (lf 109955995140131) (lf 157234323701774) (lf 157234323701774)) (node (lf 97926090784102505085681668) (lf 7896107282434980642868) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 138005084799064) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513900345131196) (lf 1153049060304551992) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11745452171) (lf 98967589650476) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249731208) (lf 7896161336625625464904) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727060930667) (lf 1098953083654438920) (lf 68727060930667) (lf 68727060930667)) (lf 3260709))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 101716973625493) (lf 16107044960) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 1130517865209397262) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419314353) (lf 792724804888477732) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1220755) (lf 2031651) (lf 1220755) (lf 1220755)) (node (lf 1126004373065187498) (lf 9297942734051098345516) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810645) (lf 138001998282822) (lf 1810645) (lf 1810645)) (node (lf 136905775440087) (lf 1062946280223637542) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88255274414894044227608610) (lf 1144024264971190307) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 9298239976024551850036) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 140754334629998) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099197104318) (lf 1153049061109858372) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 130304007577765) (lf 112161863598126) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625468997) (lf 9371900864724097204300) (lf 59929625468997) (lf 59929625468997)) (node (lf 130307900154029) (lf 828739303156154380) (lf 130307900154029) (lf 130307900154029)) (lf 3522863)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 131403519221927) (lf 109963377180726) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 1135039055815114848) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574767) (lf 1153022669206519822) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855654) (lf 98962489376808) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 1130538756333289492) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781798484) (lf 828752497295687716) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5838921751) (lf 116553870016547) (lf 5838921751) (lf 5838921751)) (node (lf 8523341879) (lf 9371909854331165917228) (lf 8523341879) (lf 8523341879)) (node (lf 942147) (lf 1130512371275055172) (lf 942147) (lf 942147)) (node (lf 136905775456441) (lf 1062950678941237304) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88859811120685952352403462) (lf 136353803845699) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 954873077803057216) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807456308923179341512744) (lf 1153012773199069192) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326211) (lf 1153055658985029712) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 2483134469) (lf 2483134469)) (node (lf 131953275027628) (lf 16912449600) (lf 131953275027628) (lf 131953275027628)) (node (lf 7583965261) (lf 1130534357481406472) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762366017710) (lf 828759098391986196) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13758472331) (lf 3539327) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651826838) (lf 954873077803057192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1130494776941264932) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641074869) (lf 8781541981979301953572) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1220745) (lf 918841538447507508) (lf 1220745) (lf 1220745)) (node (lf 581699) (lf 7822239241346715402292) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1130538759688732742) (lf 7315726437) (lf 7315726437)) (node (lf 2056435) (lf 1108015262517346412) (lf 2056435) (lf 2056435))) (node (node (lf 57728185999397) (lf 12214255656) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 136353803845696) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621449416) (lf 1153029265873731592) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3293461))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 64325255864357) (lf 139651667968076) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 1130534357749841932) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074449) (lf 738672808166719510) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 13691805772) (lf 1204243) (lf 1204243)) (node (lf 417835) (lf 1144030862041055272) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 1130511269750145062) (lf 2056403) (lf 2056403)) (node (lf 69826975162423) (lf 8707908128071660404772) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 417827) (lf 16643547200) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 9371846808334429126708) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 1130533264412213352) (lf 15906676901) (lf 15906676901)) (node (lf 2089087) (lf 1153055657374416952) (lf 2089087) (lf 2089087))) (node (node (lf 59926403964965) (lf 112161729380396) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 9371900862525073948744) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 9076861008551869251592) (lf 62129722466349) (lf 62129722466349)) (lf 3211559))) (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (node (lf 134702322458773) (lf 16644964464) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1130537656418992142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8892402629997261095088) (lf 7674593222366639472676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14295408787) (lf 16912449571) (lf 14295408787) (lf 14295408787)) (node (lf 4094074925) (lf 7379517379178834346028) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 138004548419692) (lf 17114587351) (lf 17114587351)) (node (lf 140204310421687) (lf 1153022670817132582) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99517413499013) (lf 112156629106755) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 1080963973643763766) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 630578720528236552) (lf 16040927463) (lf 16040927463)) (node (lf 141304358969585) (lf 1153055658179723332) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 103915460010125) (lf 131953073193006) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 9372026965513663807564) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091597) (lf 9076861010750892507148) (lf 139104396091597) (lf 139104396091597)) (lf 3408183)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 131403384971431) (lf 12214599734) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449747527) (lf 1130485978969063432) (lf 7449747527) (lf 7449747527)) (node (lf 7449960495) (lf 1153035863346249742) (lf 7449960495) (lf 7449960495))) (node (node (lf 5033287691) (lf 3391869) (lf 5033287691) (lf 5033287691)) (node (lf 101717107859607) (lf 963870381587218472) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 138000521674774) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101521842143284) (lf 7305793448880598712356) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12282159239) (lf 13087014952) (lf 12282159239) (lf 12282159239)) (node (lf 12819292335) (lf 7822239238048180518958) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1130531062973005892) (lf 1990885) (lf 1990885)) (node (lf 141303956185273) (lf 936856486444400708) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 819750800901554310) (lf 131952334995552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874309) (lf 1135017065582231616) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 1044931879700856840) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 140753461166168) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 117661166649416) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1130481581190922252) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983726) (lf 828743701202665492) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828891447050372) (lf 13087637548) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772813353) (lf 136352864206888) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549291054346977352) (lf 1130512369127571492) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 134705544077493) (lf 936838888352776228) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101165137297544) (lf 136351522775092) (lf 101165137297544) (lf 101165137297544)) (node (lf 1630403) (lf 9297978767246163886132) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1130533262801600592) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050675347516) (lf 140753998577782) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3154485291) (lf 14227767336) (lf 3154485291) (lf 3154485291)) (node (lf 114912455598217) (lf 1135039055815114816) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960523) (lf 8707754990291166740488) (lf 7449960523) (lf 7449960523)) (lf 3359007))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337364) (lf 16644735060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1130485979371716622) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 140749300744214) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 14362894422) (lf 14161191059) (lf 14161191059)) (node (lf 1548459) (lf 16643784744) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 1130531060959739942) (lf 6510321749) (lf 6510321749)) (node (lf 13798732086116386258998) (lf 9076861023945032040484) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1466531) (lf 918844288233209928) (lf 1466531) (lf 1466531)) (node (lf 125907571875973) (lf 8855392017465150701620) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 140754334580840) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 14093884496544902529086) (lf 1153030369411907652) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11068532857727317475340) (lf 131952938975276) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 1117024662405906504) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630956) (lf 6051171644292049518604) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3457321))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 9002839869819446395028) (lf 17047683198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 1130493676355878932) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 1153012775078117412) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925125) (lf 17046986878) (lf 12147925125) (lf 12147925125)) (node (lf 1548469) (lf 963864884029161516) (lf 1548469) (lf 1548469)) (node (lf 1585320401323098192) (lf 17181925552) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310192311) (lf 936839987864404006) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 810742502000967812) (lf 1144026468625399884) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 963880284776317062) (lf 1117002670965063734) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 1153003977105915912) (lf 16577847527) (lf 16577847527)) (node (lf 141304291885304) (lf 1044943972181147718) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 8707655931444491223180) (lf 100067638165556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 9298122900026426048596) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590573) (lf 792723703900438542) (lf 139104127590573) (lf 139104127590573)) (lf 3277113))))))
set_option maxRecDepth 524288 in
private def p37385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38ba89fc52b0d8144f619a854508da0d4a06bc7a311361ecc094812b01ae38bc238802f04b203aa89dc7611d9544e686b8e06a16729dc30a8a7e895f0cfc1da90b2895b12b426784aea03f01fc80f513788ae12aa89ac6810ab214ca899c1371c5d44c62378352a25f449489381189f9b0cf47e6512d80b60464001808aa2570a5488c5129806200b46f25127a20e209a892c571093a0dd2891d0f700be4486435808b223f212c3d442b78b0a01cc1c142b5856a0b8c15b511d8a9a1c742d9511b80c20264007509b82a2426a88cc1532221445e0a9828b0362065485d859aa22b18e431f87770ed9444e0a981af032642fc04551118ad2019c0ca510f8d021c44383510d867e0df2885c15301b20a240ca811922131f64883c8790f750a0e03c838084ff0a0c16e827ea20b3efc0a5500180fe4002881c0fd09de121a880c5190db6216c44d888ca1ff133426383210ed943f637687b6a1f7159429c867f0b26218c44c888b0db91b2e0ac804b02fd1b16187908e8c1f1b2c28f86c48c17183c28e860aa1f322943f3c8810fcd43de2b38598a1eb1c3476550f38aba061a878c47d09b543be34085590d8543b619e855d030e03d40848029016e0db2875c31f055d43a62aa84110c1d439e404886c82e3054401b81d902e14396084827ca1c7028406650e1814202fa458c7350e661dfa384c6810d8d1c1638285250e11072e06881cb0142080a44bc29911621fe644b87f8a1bf1c0c38082ad0951437615184a8a1b7116434650d9904a220e44d8882a1af028406750d582ba072c01450d3a1720232868c28b0329433e1038638a19b007c29950cb843a08e2864c09701a1431e19b806b06e943163e7888590f22212861c24105dd43060ad85830a6542fe31e87a08f9b1f3485ec89b0f4542ee31e8862a173208c44c87a0a0ab007482a50b7875a0e4c61550b59a1e095464a487d8e5e21f2859c04706d542c629987370d0e136a857c5770b5d42b616c880b115a200a855c1511ff205d244fc30d06511e6e44f879b109e1402854c2f50e7d429e19a8350a14b226441150a385162a72850c15102e11cfe397873ea13b1cdc84e509f866a14ec1cf8350a13b1a0c26d509b84aa14f401d8172a13314ec1d18598a12f0b1484ac7d511321fea053c1c9014e0332849c6bd0ea142461e884e107e9423e8418500a11b1cd427b86ff0ed9422e18c80cb02994136186904ca1131ae43538532a10f0bec2ed8742a10b140c841c32d07f7214c42a881087ef0fdc26183faa103137c25c84fca0ff1ccc27686af0ea91d4e2788752a0fb1ccc3a887530d02154c299507b82b201142ad827103091e36007878d0f1541ce03e9072a0f31cd4371876d099e1a3283bc5030eba41d67de884ca0e70cfc2528585070941c61918770a0df15442d8506d8a7a05c2835c15b053e0692834c2cd0e511ede190876a8f2b1e543db50678e361e0a832c65f0c75418e11080d4a0c319c41db85b4a0bf0874069505d82b615f40d1505b88c60daa82cc21501a9415e37085090b31415601180cea0a7092417750518d6e1c9a827c2410561413617a832c907f40d43fe47918f2220fc25e504b85e63ee23b8c7350ee1412610a80d28fff21e43ff5047842a40da822c3b30fa53fce81f8598800f001c0008ff2a087226c3d94875913221d2443c795110d410663a84daa07f40d4432503d8aba014c1b4503b9096207a81cc671047140de0ad819e9fe703ac7f984bca06b226c3e65033876e1f4e2bd90228f331e643e9503184260844177502f90f220fa054c0a9019d40b600480011fee0d4a815c4db20530b840a35027867e0dfa812c15b0349408e19f8380a03f0cfc80f5019804604a23dfd0190f7d1f163088228885b10b43cec79d0f8922ce2be81a4906b22cc41a50218b8618d280fc589070140762c381a4a03713bc07e8146906720cc80cc8ad1099040607981010051405e0e48228a02b13ac2425013867e0e12808cffd0a05403e19f8589070940360ad8589034d1ebe44787aea01713bc07e848ca01322b441947b590f21ed2438c88f10e1401e34086c09fe73fcc3d950058e661d4a801c89b103140062c481a49fff21c4447881a8f3b1e7441a47e591421f927fecfc7109d3fee40e87910f6a039a7fcc81f10961f42326c5cd0c993fde25e8ff590323fce44d883c9f7714647dd88168ed71cd43b548a39032226c432487b90f6192a3f9c7f3112e228a7f8c57f0c693fbe0e482248b6f146c38145b58b6a146c2db4fed8a4a14ac31a4feb8a36147431a48ab8afe1c0a43dc8ab115a21ea43fc79d10fd3fa67de889c9fcf0ba41164fe582ba057c1774fe3839208027dcc7310c2a3ee27f0c7d51132205a7efc733060a180c3aa4fdd9fa20ca23f8c8a10fe13f6e1a0834309b53f6603e83809faf17540f04fd584823f4e0e482fd05dd3f467e3880c9f9f08e41004fcd8ab20daa31ec8990fa918ee31d85230c79034e069801b01a93f2e405832890b322dc409c3290f3f1e7c40947ef8f3e1fba3c4c78910b21462459c88111653f2622b848690fb192c3a1887d1f8f228444f4fc590163f0e45687be9f8305347dfc8b50f8f21543e34fbd915a22aa7ddc89910b13ee6188875d1f6f0cb4198c8ab115a202a197c43d0a050b4e19882d3065d3ed6187814a9f6710f47d8c43517e5) (ReplayFast.packedGroup 6 0x2024425882b0fb60dd48b8848f092e144473b40a39d82036c0515193876616c206dc0db2326468e8d182a8a2f7016c8bd51918ae246428d1c54b035e39dc742815b0afa068c33282150b62381c02c8ebf01ae3abc1d991a31d41464e06d854b232615ec8b251ad901222528c9c0db22723b242a580831d5e017c2b891930a4e15f473b81af1d2a3a1433285b51d7e0f1c8b188291046212c44c87db0f4246b41688087005600bc8948e2f0822040c1b651ad82a60a148d5c1972353081c11c51a79136216c28c51938a96459289cc54b0af2459206dc0db2272464a443c887103d222e44c888aa27344e406d8ebf234b15ec0ad81a31d0a085470380592346411475051a38066021c3d1889b103244f48d0cec70e323b2a06dd1390af63afc8cf8ea10066468473b805d234616bc2a680db1d8d468e8ca8e84a34344e475f857b22c1467e2bd83b32333153c2d9516182b6068c74282151c0e01648b0854f0a9a3a84763917b8066036e89e80db010d45868bd8ecaa2733abc89c91610afa464e73b81af0551458615480d7835e39dc742815b01ad44e67578ec322c23a548c98e772272149428d85770af23b142dd9198a33b46542da51999d9215d40a9805f066e3afc8b188251046226c44c885b0f421464043867f006600bc7638ea11c5e45be24082730d8d44e67618ebf1d0a017c8cc91931cee15d48cd815300be45bc0439129227200cc2d7854f1d4144e632c8ec5085244e28b7c3370f461eac44d880910b620ac8a3916f06e9466e142805f2322395415191999d92458c41188990f42021c0198ea10a9e465a8c8c05f066e125c8c88374a32f46542d751478a3e19f42d785190cb2451a8cac66f1d95464e02f833702b615f483581a51caa0a141508ec9224a12748c8c823104e226443c87a10f76463e04380030231458675781af1cee3a140ad857d01af45840d140a39d82028c8c780d685530aa474a518f9d7e463c04687a3113620642bd854b217a16c41d98ea100663b2c19a835308da1c64763518fa17a15ec2a585aea31b054c02e90d18ae643428c4c2850349023e2e18608811b0234000808ea30f0ecc2d6517f854206922dcc33500660d4a06bc0a31d823abc19b805f22fe39dc2ba85b922da1c5c3878e951d8e45cc72a808d0f561ea4404884b10561f6c1ba9179091e0a1406b8ebe8c3f170c31c45b99d5e15d402f833723123a542dc802f1c5e3afc8698497230516e62ba815300be0cdc04487a30f561ea444d88091096216c41587db06ea45e40c98207230e3b2436985190b72187c762864f0aee18e28c3c57502a6064c1038337230d4626757857500be45cc72a91410aea054c02f833701121e8c3d587a911362024425885b10561f6c8bc81930516081c8c4517f9d824634757805f1d7e02343d588091056458c8bf518d9d8215f40ad8eaf00be028c75f918b811a1eac404882b034a458c76483370a960ab472a849706ea15b4762864f215d462676491878af245c4295867d0a32187c762864f0c71459685e85aea27f44fc30250bd8cc23b2a288c707055a3952051cec11d86459475f80a31cee017485e8e95011a0aa43d1889b103214443e983b31d420cd4019835308de1c247178ec9052a460e0978e548e130cd4384451180ba054c3d187a91136212c40c87db032a14442b98ec90fa60ecc750870980660d4c89e846f0e123b1c1398e2ea17b017475f857b067e02343d187a91136212c40c87db217a461c144828b1caa3b242529182a30f054c0ca91858ae645fe8ae8ec8a17b017404687a3113620648bf4cc1894a395236fc153032a063c2b782071d8a19543b0863a81473afc2bd815b01463a548358e55034a016c14282a1011a3b243d0849911321ee408c80d906a304e471742a98e3e3b2a051c15b1d86028c80042a583a20bba051cebf02b615ec19f86df1caa0a9415480a31d4205161d98380814700cc051808f01b742f440c40a399860cd4019835306a211bc1f88e2f1bca036c02480290146051417746df850a3afc02d808d0f461eac3d4889b1012212c40c8841112a2004163917f230a3b2424c84bd097e137c1878ecb19821c64763867f0dc21b7c2b59076a30b15ec19f86f323071c3c1c18ec707663a848c0c033227945fe75f917f1d420cd4019835306a211bc1f88e2f028237928bfc3b314891c260198353227a118c763854d0e1145968b28ec0a2c345848bec2151d8a10a4703517b8afa19bc2d7517982a615d40ca51778afa41aa8bac8a1109e13fa8b9c153051245a60ca91690fa945c619b81530aea06541ba828522df123c38350d3a1a60dd28b6ceaf22d73afc02f8ec921a6458a8b4c8990f4202328b2ceaf22ca44ea8a3c5bb1d8944ee73b8ebf00be0cdc2ba808d0f562024415837502a61ea442587db03260654142848f22c63b2410380d31c0e10a4762913b228d459e1668adaa2cb3abc02f8ebf011a1eac404882b22c63b242be815b22ca395415681a4a2cb0cdc24b83750ada3b148b08e84a2c70cdc2b8849506e9458610b905ca2bf014409f515d8e263b2a8adc24f058945661d78ebea2af00bc8aac08b22a71eac404886d0b31454609c8e94a29f15a41449119217645228a6c7a10115452e42587daa29314dc2cc51478afe1c2c295863ea28b4294431514388523b128a0c02f0256)) (q (ReplayFast.packedGroup 6 0x3a8408c854f001a16c432c86651d8a3b0c29f800aa28f0cfc8bd4fd99fb23952446c33f00fa12941c148779d82207c2bd833f01460e1c43b8e768703019c885437d89d6121a1b5c81f1d8215ec0518387067e0dac039838086d7223473b8e95103e0cfc05183871d82361c02e81af228e004403e8e5505120df476485731d7e12641d2915d22163a847638e2f0a9e12041b5437da28e007c00891731b0e3b0440f857b067e028c1c38cc31d7e0e94750854f06d60da4275837d093e128437284db07ae14ca1bec81f067e3b04051838706f945ee1c38380a2e7361c0518ec122e6153c75083a51d7d45ce40f8ec10af6028c1c385b2a2bb06bc02e85732359451e40f80a3070e1f4c760488d9d82207c2bd833f01460e1c43bc07f0701002e2b5800a90df15dc32c85b0903f3abc40f886f1b0e01b47038ec110ee15dc8a14877903e21bc6c38eaf00da381c05183871d823afc1c58ea11d0a153c8e485b090df3abc05183991d7d216e44d886e903f3abc05183871d7e0e641c58d871d42200e02380948f67151423a869c8e1306bc145909721a11b7e05183871d8246747424351a21644ca154c8ad10060b62005c5bb0dc2223444a889b1012216c3de851900160462051cec10146015c3d9807f00fa01cc73b8e551b0e0aa41a887170e3a3afc7648ec7052a15cc24c867f0dc2224444a887910121e9c3de918e86a30aa403c8e0700e6361c03e8e5500fe39dc2bd80571d7e3a148cf8ea10dbe3b2414a8499232e0cd429a91a306a11b7e19a86df0cca3b0c2a08709103e206444d884b0fae21dc42f91468dbf45ec2d742a980fe39dc0398d8700fa395402b80211d2a0aa48c286de86fb15ec1be46df851206bc0a9857b032a1f543ec889910f21e843dd808b225a00cc2478ea107660df2154ce771d2a06bc72a82891d0a45742b9856f1d923b1432c82a91d4200cc04587a910961f6c36f8eca855315ec154515d835e45ca3d9c0a31d82457409e87b2a3170364237803d01d545a623884bc8f673b043d980a291271a0438047b39d5e45a473b85751b0e45743d987170e3a3afc7648ec72276125433f88291096224c370829523151ece8ae813322d239dc8ae80571caa361c7578575066e3afc24b8375104e21e43dd882511361ecc09c8e2f005e036408c828505a2093c0725169a2ba01ec03b8e551b0e3abc8b487170e3a3afc7648ec7092e44ec4118899107612f42388350a2d3381c2be91691d5d031601780d9018a021a8aeceaf22ba01c473b85751d2a01bc72a8289066e015c8dd5191892e4642062c7ab101220ac3d1889b0f160cdc1ba8513018a003a8aeceaf00ae457403d80751cee361c703812b0aea3a54717802f0196444a8c8c337236944be24e828d225d45767578e551b0e3a5402b91bd1cee01dc7038ebf23223b248ae8eaf1b0e46f473b857d22d345a474291c98cb2450a8dac1af236946461469190a2f7153c2a68ea122f63b1a8dec1af0aea45ca8dac575236a1236144917881473b040518d87238e12328d2c7471d9512360518d871d8204f40988e951d5e469472a848d1d7e125c03483c123823a82246c285051212328d2d1a500d2025400b804700863a8471791bd1d7e39dc24b857d034a0a148df51c7867e15ec1dd8380a38b056c80051ada1a219fc37091ad0fb922ce37982b4891b39dc0ad88b289131224264848ca32b01ac8ca51c3898e129a8e0d133237f03642378119097a1ef44048840a37b3a54144857500d20cdc8ddcebf092e0dd441388790f76046406c9132a3731bcc25651b7867a0daa8dad14b06e946ce28e8638a36315e42d751af89aa134425351ab85d2088a8d2c1311ca946661e09198a34700f423780d906a6046440b87b991321ee280cd01901991436286850723430a240ca5139867a013489c519b840e034a8cad163229643460a990d099830a2c1448cc11d91462e0998e54a30f16ec2f04fbb8b763eea8a3c1530c821964762856f041a16ec8a381970c4a0a143ab8702a2e3036408c516b8cb208e282ec21520b9452e8a58828a2d316bc2da854f078d459602e808aa2c3206444d87a3011544e62088368881f103c20184da8553153c8c342738272022c0178e2e81b7081c06840d79136206489e40a39d82028c06d827301ae468c76140d784e6036c29f8ec70e3a3afc74a81af1cee15f48d280d71d5d09ce29a8e8504e615ec8cf85af1d4219942a08ec284e709cc06d82a91cee3a140d78e951d5e3b2402e850d0a0e3afc8b188291046212c44c87db0f4244e48ca91aaa2733b2402e82951caa021c01790bd825e38ba139c0db055239dc74281af1d2a017429a850b0a0e15e489c85b31d8614fc2a08ec71d420ecc75f8eaf2336443c247837505a2208c13988991c5e1e840178086855315f48b08ebe81b7143428380db22e23b2485e8e77055201741459168a17b459476180db22d63abc85e857d0a6a16c41d98ecb1d421c642a28ec6a2d745ac8b8d15d01b545b63718532a2cb036c29f91a0a277017c8b141458d0a0bba06dc1450af6036a288c2a705560bba0a2c5110289036e06d853522c9051675780db2276056c75f8eaf00be462a06dcec30a823a8419e80db0af6051206dceaf01b614462bc916c81b7017c761853f1d8e3afc04687ab101220ac8b18ec90d02142c28387ab0f52) (q (ReplayFast.packedGroup 6 0x316717800d1d5e159c74a8ebf018a39dc0d887a90f150316757800d1d2a3afc1cb8e2f0ace0cdc04b815b00e21ea472a80d9092e03141ba8ec9104e161c43c87bb231245c23d4c131012d1e2e72a849722151d2601e909911461b7a33ec1b121a209b685d8598818b0cdc8974097801a361c04b81bb1d2a031402f8fd91d5d06961e79022818b069404b8d87001a06ec74a81b31cee031403f874b1d923afc14f8e5509320ebc742815b0b12159480082851986067c8b891bf0f7a3a844048841112a45a425e86e11d8e118c33e855904da1b243a48eca818b00346c3809703763a540998e55018a0696717800d1b0e025c0dd9150833f056c0d281a3053640c2062c00d1b0e3abc04b81b31cee056c0dd8e951d0a067c03b8e07018a3b2415085870342085c8a140c5801a361c04b81b31cee01dc703839b093a03120cfcd8701b20034757839b066e025c0d98e7702b606ec74a8e850e963b24892849d104e21e43dd8119050a06940cf858322f91d2e0ad881e812f361c0069159012d1b6e03f9022870b11dc139c84f034f228441c40979b0e1d2c73b805d034e025c7179183012e38bc6c38ebf034e1d2c73b800d0ad23a144008ea104e616642cd91490a7219047618ec7217a44a404587a910961f6c8958ec90e2221da139c0970faa38ba04bcd871d7e09cc0d383850e9639dc0068569091e45743d58809108221b444a91690b32166c76385090c82025c72a84a51d921b6c3ab90671d95025e7428d871d7e09cc1c2874b1cee00342b488011d4245743d5880910da16642cd8641091e21048b48ec722923b0c85e8de502a61ea442587db0326081c28587a311361e2c01780d9001e446c04b8e0700f203323a5c385034e09cc2478ebf22e6361a36fc3350a7644c236ec0330115069e139848f1d0a361c00683850dba015c02e805b00b239dc72a8e0702b6162425282151d92069c142905710121eac04646dd8dba04ac74a8385001a3afc1398d871caa43d476486df06f201fc73b8cc1157e1bcc54e46df84e6003475f8e95070a361c72a90f51d921b7c2c2849f09421b7419f8e8519861f5441185070ac615a42ce8ec51cee190410b81a70de61bfc31b85c90b8e144426d8ecb0e961df2411c00d1002434c75047d59b0e21ac42587a90116050489446df9d2a056c73b8cc1124e1bcc48346dd9d2a0e1475f8d87001a09cc2478e851c5e45743d587a91012212c420886d112a1f6c8b48ec7027e1294251807d1d92159486890570b3245242cd8e77050a1424761864102b616240d386dd20e23b2c3a38780870b3afc6c3800d04e6123c2c58eaf079a0cdc2b3805f06ea200441488231d42212c44c886b0f4216648a4808b0a6a3b0c89c912884e71b7c139812f0faa3b2413986df1d7e361c717905b1d5e0a7c73b805d04e6361c75f87d51d9238bc82d8eaf00fa0cfc00685650dbe457440087ab1d42202443685992292166c29a85391d861904763838506fe14942918ecb0e8e1c6c30283570d8142f68d290e8a0b7017c8b190b922b91f5613986df217a1b7c13982a31b0e00343ea8eaf0b0a01f4887906b1d8e39dc29c856900ba455a3eac02f001a017c891915d0a72416c76387d51ced09ce72a86df223239dc6c38ebf00b609cc00685690f561ea4404884b10da1f6c2cc912b0a723b248738ec6a2333afc36f800d0b16459c75783cd092e2ae2873c00d0faa39dc2b487ab0f522024425882b0fb64464142910f0b0a3abc4b4c33721cd1f562c382a1221d1b7e3ea812b0dbd2006019912121311b7e6c386df1cee0174006856912d23a54717915d0f52212c3ed90d11d92161440046dd82b6085c2e181a70c6e0a143ab86dca1d307d487447d59b0e3a540068e851caa016c36f8e770ad245fc8a787dd0faa3b0c404889910da1e842cd808b0c8244a40fa823aa1eb126489646df8dbe25a2400c7a9109620043d5880910da00342cc91490a6a14e47618ec70d023b2c38687470e0e456c36150f188fe43c2869c051001a16648a485350a723b0c7638681090244d41b685eb21ea1b024b4cebf1b0e00342c58eaf079a017c8698e5512d23b2480e8e772282416e0a9800d0ace1eac3d48809109621b43ed91490b36064c7618641040e45ea4b4c05f001a159c8b184951052208c4b4884b113221ac3d0883b0b32426404584bd0a6a3a84015905aa03b01ec0ad82ad2039434e7578ebf092e434a896c28d225a415e2b29056a31f11d41a9c33506a546160a98194a2ff054c2b491a0a1a700342b383371b0e017c869517b8c323b142bf861ea2eb1d84380515b850a456a82bc86d112a415a8b9c00d075e056c800829f050a45cc72a912d90121eac3de912ca2e72254436800d050a0a84764856520ad45be29c90f6853f056c14f516782b640041508ec90932459a8aec02f011545068a0808aa1cf125c1ba4fd980ba3f640ad8e769fb3017402d8e771caa0a7e14f90009d8311e48ba883890ef1a042ac916e903f161c8bf46df80fe403a1b5c8a321ed028e3d590e70b2d003640f80a3070e3b042bd833f1fb20dac76086df0e3a3b1c38b8ec90cfe21dc2b98ebf00ce126414a86e1112a20243de91711c5e003409d8d86801b3a141b58ec10dbe1c5c7648877052a15cc033871d1d8e19fc75f84990dc2225440487bd103e15ec0518387074a) (ReplayFast.packedGroup 6 0x219428984c1087a164a383c0711fa9193e2108e5288cf125c24c8eba856f003404d8287026201cc15b8ec5026e04f415a84fb00c2193c7518ecd1da639e42338e968c9f01843278edb1cf60a54887464f8c9e3a447148e9b1ce20cd429d82950e0d193e3278e731c4e39f419a853b051a1c1e24c91a28c9f0a2450b44fb9cb2393c7288e5b1c9a14ec031867c88cf14ec33e42879d9601cc761906b1d460e7c766409b82621c1c6ef864f001a382404d8e0b0a9e434c7028fd910de37fa04dcdfb18c243d4702833700d2125c2b3896506ea20944139107205e12fc27d8137027a37e470080d9006a45c43c68287097a026c0a684670f92131287acdfb00e60adc7628e0f1bfa0a5424c8b7d17b20b3415a4707801a108487a854f21a6011c8db8369026e04f43278131001a394c7588e931d6e21bc8858e750e0e0a2415a8ebb221f12645be510b80e2200a884c36906ce156424350f5827a04dc813864f008e04c400684211ca63acc6f18e931c5a018404c80d9006a142c73a90f380e202522cec59d0a0e166a876c1b10512125c36f450b82a60a2440f81b1018a1f5c285878ca1d3218c2c950e79ca63acc7498e751d72018414481b10a720312846ce971d9a06c473c4fcd89023f32813c073204d193e006908d0c9e434c86fce0507223822869c0731d85193e4018073003e011c846854f236e0da4275833d21a615dc8cc85b10c9e106426a85c70a661a8c86dc137090d434e75b800ca17b10e44e1509ba1363a0a383c4eb0a9e0cf42bb8707090e135422c84190c9e170c30f86350a660c8c0ae82228e0f15dc2a786810e1e16b438387010c4e0c8442e815f055d3ade21084231d6d426e1c88e86a11b003484680731d8d424e1ec80aaa12332fc26d400fa20e003a846c00d204e3b1a843c2890516396a837c3eb214d41b6451905aa0d70ea41ce8ea4a0cf416c29d803d10ca400c1a9505d912a3ad282dc53b0b2d415e70483a91c1540f68a58ebea01b0fac84f500188de09645a64ff58aaa0da27efc2850e153f66210841f1c193b1e7638eb107263b327ebce89036239ba7eac2170b06068a765cecb1d620e247514ecb873a0e4474f4ec98f6a003a763c3a907223aca762c58907053b0e2bd83829983161c86f40d580ea0352456c569222d228602e911291370e6c891489982b243b233ec5690cf91c2602e8708912301ac8c8488f8362453a440c73909b521e617d8fd68e930cf43a4486180ee025242fc39722dd1436033850c90bb0cf489a448d80d6123242ac15120d9214e397908690971ccc8494849886a42423a2c72f0e8905be0a8816e82eb05440ba416d82a205b20b9c15102e50d3619a834c869f0cd41a74355866a0d520cbc153032d063e0a9818e86eb0cdc1ba419382a6064a0c8c15303211d7e398875e8eb71cc43ad47418e5e1d023a1c72f0e851d76398875c902b0e8c66047c9902a1f22418c85510a5202642a88308f2f20243cb47ab90121eaa3c9c84b0f2520a64258828905f220441747df91021f7a3c7c8a10f1d0b6645082d8905b228441647e1915a1f823fac8ad0fe9211643c8890838f223c0e347ad91361eb23c3c8990f0d146643085189087217c28c480590ba1462262c84909891f8642184c48f1f211426242d9900a0b620e3c7e1038d003e3c7800e8f0f1e1c00747938f26003a3cbc797001d3afe0359178856f0cfc15b4eaf873244ea141c33f05053a860ac90f28a871cdc86d41718a8605c23a9c7330ea53a560db909a9d0b01ec8354e778afa41ba346c7370d19074e0ae81d28ed31cd43b4476d8e6a1db23b7c7350edd068e0ad81a28343056c0d043dd86820f720c3c159030d06160ac8184830305640c0418382b2060a1b3c33d06cd0db619e836c8b971ce42e547518e661d423a7c7330e9d1d36399874c87070cfc1c1424d82be09320bfc15902fd1d56399875486d30cf41b44365867a0d92446c5851119395603d91769c5f01dc82e4e07864242326f2c07f2019330e19e903c90db13c47ef47a99cea3a7c2b4819480cb01940358dfc8e9310241b4409785d20b94158400d812e04c400642058c8218d20cac3a30e9103162b4815304da0652006ce55018a01a47578097001a018470385891d0a07ce038815b042a068a062c7a9012e003403880c503e616248a341ff83fe0b7c10248478de61c9a420c3b5204500363d4800c903344f47fa84c0900f190c2c947dd898a0b6440388468dbf019c0a9917122124442288c3a30dbd0dfe2c2902286a30cfc247837e801b025c72a8e7700ce031400685691d2a07cc0d883871d7e0d4419f8511012d07ce75f8e55018a0cfc04b800d1d2a07cc73b81530ad206c414491110fba2024420886d213216647508535076a12bc23184bd0a23123c24c82b71d9107ce04b80c500e616248118e8502b6031404b9001050a3afc72a83b51d423794006853b02b603142c4809700e6068c10b8ec50ac608448008ebf198614440f98593103221920f9c00d0c82190c76181f30475379676484992381206644d8819198244ca6c3c0732045330601e86de924f160481148958aaa44e243bc31f1fa9201e42a8806907301c43a5482390121f7240fc1b122fd031604b81370189200626491c28fab004c06847bd8afe45d23ddd0bb0b2d031606287a9827a025a3c5c4f720e1)))) (q (q (ReplayFast.packedGroup 6 0x2540228edf027a3d44729c1b703523e947178f089c131ed43e747a980da3e6c09b8e4b0f523e947288f71007a38240228edf0a9204f47a8825502e61f3c3da918b1c1d38260368095070e3822728c047078202523d4c1311c1a3e6c09b8e4b032a3dc40368047012a0ed47c18337070e393c6fb80351cda12b406c896900d2125c3d4882512363c243c68215219138260368e091f4a38bc784809507763e0c7cd87a98aea04f409881371ea239b43d48e4a9c1338347048f9a9c1b15842b481f31e1138267278e0d1c123e4a706ce0d1f0601b41dc80949c1b159c70640cd842a0332727c0a100da033a706ce0d1c9b42944b48e0f826239b2706c53b10c643da704cdf7013619043238fa721963cda702cf711f36381471080630ad204f47a88ebb032a0a24725812d1cd938160d88e03827a3d423fbc5690366064a128c7a30f4240d431e81732142064c8c282f704a206fc18982d90fee0a6220ec05d0366457220bc417099610721a7c03d069d37ee5348df994e212cc52f49658bf619da1b5c53b06d639f204dd06d1cf90196032807112ca026c8078e0481372594032809b070e38247018e0d0ada04c46fd8069092e25a4413910700e204dc09e8df91c0245c4142828d204a161c7074e039c120cdc03883870b0640941428137026237e46fd8069092e45c4883882712d2141c2b391a31c160f04701496980d225a271ac6a10a6538ce33f913d0dc2211440e4e2d909a1402715c5011c531e3c4274bcb848209e24b2c965179537f62c381a28a8709242a14bcb9bfa2f2c7414e2583a214ca6ffc8a30b3937f60328071001a3f548078eb69bc721942c9448189020db25e5c06500e2403a4dfc81503cf228c2c9406583ce01946ff47bd8d6e120a0f3c96501360034032813d026204dc0f383bb1d05079e2108e6f056e018c1c38e871d060ed44df87bd1d11039e1f4909e80cb026c1c380e707760f040f38dfd1c12381470180650aea04c46fd849706ea209c8178bca9bbf11bc25e4bcb826e12f42378df883cf026c07383bb001a38a44b281e6869f11bc1a7496588420032327c49722e1119e2a685790e1e16ba0f3c09b01ce0eec1e08e9f1d620e1c32781311ca6018c09e81371d2638b414491bf08ce3af433787130f0608ec11c83230ec2079c116464f8136039c1dd83c11d3e3ac41c3800d1bc6018c0a98131026e394c5e58e2c81cf193c704864f01ce2594006464f81ce026c1c38ddf1bfa382c702864f00ca04c46fd849706ea20ac411881f1c4913068b184950981377e073800d1bbe38a62108e749bbf04f4073800d1bbe10847594e278a6e19242c94ddf81ce193c04d83c5067a0e1c0068131026e108475b8e931c5a439c72981b10ab20a241c08eb508ce170c2bf8681117614ca260c827205e12fa073c4c11cf6026c1da8e731cf2039c09b8e2681cf00f440a846f103a1ed40988e4d01b2039a260c09b076a13047058e091c06377c712c13d1c01377e2b481b1213206544318df90c7a04b46fd84fb80ce207a260c13d01360ed427d8e25211a00341c381311c5204dc74c8e590512018c71980d9007a11bc8df8ddf1c6a38ac2604e35866a018c0a9883d1076400c3c6863d06a6141c06181969c5711bc01e80d91ff63b7489e8353069e3b642a084430e1a3b5c3348a76979700f404c83eb179538a604d84fb076a42347128131036204dc7278e2901b200f440a846f1ff5389675281b11d2113ee09e84fa97970cd406c846f0f0e205c1a749bf937e3a9476d8e591bbe38cc14a91be937f15a44df853b032a031471282951c6926fe7288eab1c560a5424c86de89f7018c04d83b5070e13ec7668e971d460a240988e5689f7026c1da8387001a13ec0988063138e1ef409b8ea51c6611bc4df84890e1a3b723dec5690f7a218c31e81370ad22f2c40f8e51032a389227dc063076a0e1c27d8e9b1db63aac2b48ebb032a421c0968e3489f70ed41c3813109f60ad414a8499153d3a9e08887869d473aec75147bd8b32167429c853b0c8e3aa47538ead0d021c343de4eb580c6031429b84211d692f2e74c856917953aee29d80c49d7314e42cc4e7d8072403272dc54506a5377e76684991db5193e2b485751d650a1e2bc87170b65026e813828701360104098864f1bf63824702849700d204dc09e8df921e638046fe82890aea45c489383748c9f193c0068287204e04dc09e8421001a3a0c6ef886f1d6d377e7498e2d1d62153c2a68e9f091209fc8008eb88c9f193c038809b18c3010404a464f827a409c143809b026204dc3278dfb1bf238047058dfd1c1243b470247a9892e0e02327c00d0c9e1084749464f8c9e10847598eb11c5a39d40d8888f20ba1ea25e5ce911c523a640ca8e9692bb11bc8334287801a0a1c006895d21be01cc761905692bb409c4ae800c912715e4387889292bb3b1c2a78eb710de426a15bcfd71d01026e04d8131001a0a1c15b8ddf1c0637ec70483eb21ea381424b8bcb026e37e42378c61179d0ade006809b050e04c415b90d3026e193c4b28061001a108474f8de31c5a0cd401c809907d60364237834f102e1e1c4ae896118c313ac289c48509aa105215bc00d01360a1c09882b70c9e144c4b2c4211d61144e030813708423a7c7598de31c5a0cd401c900d0a7611bc04c80d9102e20748018787205e) (ReplayFast.packedGroup 6 0x1e41d98f710066036c4505087883e3e9a836d05d20d701d486b505d83123d4473682b520af0a2454e5049801e375c76dc3ab1f35067e7d38d671db607c48248f090afa38bc0cf8e599cb23882824c00f1bae3e4c8248edb03da3b7c01881d5019a3e9c02e856f0116003c6eb805d00621e8c3d090350c7a42840b691850a8e093c1428fa90e3a0b420cfc07f033d41260078dd70742403c823c54f1ee140e62b7805d069f083404481f7a17e064a066cfa7001e375c0fb802b019a3e94824834f1bee013402580491ee23b7c72581ab0a923c2479b8e2f1c42016404387a320063a7c7cd50339ee2003c6eb83a51f350d3e79b80cd1f4a00ac0088013001e375c10c8f09035606bc76f8f5100a6013c7b88e4b04323c241a78f830ade003c6eb805d1f3610a40438e210f461e84801863d227a3ea438e827101a2081c0cb828505a140060998e6c9ff70edc141434f801e375c02e80870f46400c8198f9307d60d3c7cd42199c5e388421490391f05033601580110026003c6eb81b303723c2479b8edf00a6013c7b88e4b04323e0c21480cd1c41086629d800f1bae0e9c0dc8edf1e6e06ec7a881b31e12359c7fd85891c42067c02c81eb04d6021c0c087a30ab6400c8c78fa883ef3e9c0078dd71ace07dc6fb821920023b7c8248fa5036606ec1cd8f091ea23cdc8238f82a093400476f85511e6e403e7cd8387001e375c1cc83ab1f063e4c2bd8e72a003003c6eb8387037206ac7d28f0920023e0c03f87d2a003003c6eb83991f3508660078dd7005a359c10c8f832002388402c80870f461eb48078fa5036606ec0dc8f091ea23cdc76f904780fe16240cf903f83d609ac0bf500f801e375c04c900f1dbe06ac784807f2073108c8198f92a01f15ec0078dd7005a15440c181d501620f7c8068f7107d63e4c1db85b10ce23cda806c3b306d140060078dd7005a3fec7d28f371c5e3c240d5805d035e3b7c0438f510aa21e8c0c2900304e23ea48008fad8e3e3eb2800d19f1ee244f47cd4ffb80f2003c6eb81b31e123cdc10a8fd98b12068a10cc00f1bae359c20f8f930852388410c8fa5036606ec0dc8f091ea23cdc76f8077042a40dc0d1829b053a146c7ebc185030609ac0f282ee8433003c6eb8d671e6e38bc78481ab035e3b7c7a88551030a060c0f581e504c20bbc10c903883ef3e9c0078dd71ace07dc76f81b9035606d47d28f091e6e3d44717857d1c423f5c0f8819f00fe396274dc00f1bae0e1c1ca838f1d353f5e0078dd703ee3b7c79b81b91f4a3b6e11d8ed98cde3eb20fbc00f1bae3b6c7a881f71e1206cc76c4edb801e375c0dd8ed99e6e3e9476bc1ed1d5107de6b38f3703ee07b40c186cb0a361474130819f2062006c0d081d3053a0bba0fbc26b03ed3b4e1f58ab49d97019c14491849d8f156c0c24ec3807e0e340b9903f21ed3aee120831f05653ade26384aa9d6b146c0c14eb385fa3f8a758c1031f913aae08e80e09c0701140388e029d5315440c14ea5807e152474f82551d4720843cc81729d3f11bc1a9400f801e3cda0fbc1f702fd3a6e7c98f711d27153c3a44e75892e0e441ba4e038afa15443d4d0250346061443b81828a1715740c2400f8f52388409b8e4b0a163c24038800f070e380c70280951ee201140208edf1bee054404c8f9b07460e2c7d28f83238a3b148308123059a39b47a8806104aa39d2007c50b1e121c1c7d387a91c42003c72c4e91878639ce33885b09c0b011c1df8094937f15740c1400f8a163c243838fa700e204dc725800f1bee010404a83b507760ee47b88f9b1f4a3e4c2b186470a7626fa007c50b1e1247141428071026e392c3d48e21013200d470183b91d8a02542478047008a048c7b88edf1cda0cd40a8806101b2003c08c4e038a163c243838fa70f5238842118f92900707b40c1450b8262142c7d28e6d10063e0c03991c6900704dc7258f9b10061ea471080630aea25a424b8827220e45c41448e028a173e6c40181371c961ea42b4850b036206b47a88edf20f601147d484711c0a3e0c09a8e6d1caf25a424b87918f22209a702c073012a0ed4702450b8ad23e6c40187a91c42018c09b8e4b1cae3b7c0228e731ea206547b8855d030607b46fb8099006a04c473680d90a1539ce3d48e21026e392c4018e571dbe01142b48f9b00c6054c83d8fa908e214e40ca85991ee221942ae8883030606140f6824f1bee1a7404c80350a2e1e3406c81351cd9395e2b48063007614f472b885503aa39cc431863d0326081c1184e738b2e190411d4e578ad21f2c81a863d10ca064c2cb82071c1f190411c4803870e3e6c7078fa5072e0e8c7c18f7100e6200a707cf9b1cae3e4c1c387a91c42018c0a981371c9619c47398f7107163e0c039857b012a16c402280410a9a3b7c6fb8fa904b602647078e75807a0cd406c8ec9231539ce1c387a91c42153c728886f00e63e9c72cc4291f05395e1c38f9b07520e447d28f831ca701cc3e94e4d8cba3eb2706c073077602523d4ce5900da1ea47268f711ca23e940238095076a3e0c7cd8e0d070e04c47368069092e25a4413910722e20a1409e8f510362411c7844e4d9c061ea47298edf1c9a3e940d890491e1139360228e57070e38bc1dd83c30aa23c247cd8f831f26060c2ba81ed1bee0fac7268e59826e392a726c34f1c9a205a72bc7a900da)) (q (ReplayFast.packedGroup 6 0x3cdc32c86da9cb33a7c7b84d67809e403a36dcfad215d1726342824c853b0ecc2108f828537013c2ad8277030903360668f3684671574029836c83d721ac2ce41d38ace0e6c01880a38a7a028a066c02b0b06003c6eb8d67042e03340d181a1003600440f586591f4a06ec0dc8f511dbe0a7414d903f05de07942e481d283d700ac10b8583236600ac10b8583034600440d0800f1bae359c0f58fa5037606e47a88edf053a0a6c7eb41eb801e375c0158d67215e3eb47a881b51dbe060c0c281eb03ca090417783210c7503360158217019a45ac7d240cd8056160c710800f1bae0334119838707361b6c7c14233801e375c02c83511bee08cc76f859b8062022a119c00f1bae07b402581830aba1b747b840cd8056085c2c18e211ace033476f81a30342004403f8f8308423e4c32f90650c720c8428e85c9030606140f590c281b714ac28e86c6819b1e8c81a800f1bae00c442a81d50a7a447c435802b042e160c0d1807f1f060e6c2b385970c8208ca015c02b1f4a3e9c06690bf01b63b7c29e85630b3242fc066800f1bae0236435911f01190d4601680590111036e7cd800f1bae3e9c06683511e12017485f8ed71bee036c71090cb0f4218f40158fa523361fda1a8d0cb211a39b40158fa51f4e01ec2cd86471f2641641a88e588b37432c88f886b217e3e9c0158fa50ac603342cd5059a11a39b403d90591e6d432e85f80cd001e02346eb508da17e003c6eb8ed71bee00b4066805b011642fc7d3802b1f4a158c066911f10d642347c986470b3542363d090a50c7a432c76f800f1bae016c85f8fa700563e942b18f9b12d23e0c8468351a1da3dc41d88350a1db447c4358fa700563e942b180cd21310d463d3902f0aba014c1a891b6a1cf09c40c2435188c642fc1a884bca1bf014c8db40a381460222865c02b1f4a14f40078dd700b642fc76b8df7005a3e9c2b180cd22a9432645190a6a17f00ac7d2800f20de375a846c02b1f4a3e9c0078dd700fe01e4784909b1c413b5e0158fa5001e375c76b906f875e3e6a76bcf37001e375c76b80591c420174784805720c308548714ed780563e9476b8edf0a7a41847d38563019a003c8aa8dd69daf4184066800f1bae3b5c7108059011641bc79b4ed79dae42347c1506f8096447c435906ea13708343fb5061801e41846eb508d80f2435a843c3b10e9141b60ea823a9daf3e9c76b906ca0df3e9c0158fa50ac603340f681830a6a1662836c4291c41418601781411c953b5e050800f1bae017c7d3802b1f4a158c06681411c9645743d08ed71e1201dc067402b80563cda82ec54f077a1d22824c0511f991d260268748a08b153c806500f8aa2400613781849ff701fc8224e9b84ae3a6a76cc54d0e3216b2769c00f010a375a704c07d0fa50d3e2a490a683e315ec7fd40db8ade00b41a7402b819a00ac0f88f9301b638242a78fa7083e3e0c2bd8ed90b613a6e2a381729c133e4c6fb800f1bae3dc420b83a11da507c67cd800f1bae40040078dd7005637dc0169049019a3e9c0f88f710a9e3a4c2b0857b0afa3e0c7848429201e38820f8c00f1bae00ac6fb802d209203348b080db0ce2003c6eb802b1bee00b489e8fa90a9a16c42bd81f081b7036c76f8e9b1c123e4a74dc387001e375c0158df7005a41240668fa701121e8c801905d1d363dc282ec54920dd38261c3905c81b7003c6eb802b1bee00b40668fa71c12036c2b0857b0afa3e0c78484291c424124007900f1bad036e2a880db1f2619c42d880db1f26382482ec3b703e307c47c1500fa29a3b5e31e919b032507c67d3856d0ce2003c6eb802b1bee00b482480cd01121e84214863d1c4238bc78489c50c32064a06dc0db1ee200ac6fb80cd086607c206dce090aa203347d380db1d263e4c4dd8e9b8766107c7c14e938ce20ef42d840db8aa2014c0c28e0901b607ac0668fa70af615f47c18f090852388420f8f93077a330c8db84eb0ce216d435b82cf20ba01d48728241048609947e481289c131544807423587ae172a10cc57b0b61036e2a88fa70306004406d82191e11072e12082b281b715440c180531f4e15bc7b8802b1bee412406680db0f4218f40c9820703963e4c0f8c41707d626f20e5c6710469036e0078dd7005a0212015c00f1bae036c01580311dae3b7a06dc0db0ce241240668fa7001e375c8308f090ade072c3d0808b070e3a6c7c1857b050616c47108551041a3b7c749819283973e9c2b78e091ea2036c3389049019a18f476581931cda081c10682351c4207b40f88075039541867048f5101b619c482480cd1f4e003c6eb857d1c5e3884830808b0f4e1ffc2148f83076e471473b85b1050a3b7c2a682c504ae3ea2830c57d070e3a6c73b85b11f063b7c29a854d238a3ea4142825702e620fe41f82c4a093003c6eb805d00b23c247178e20a08f003c6eb9001a01e0e948234e098272392c06d8671047640040f68edf03aa003c6eb802f1f36033482480d90e3a3ea42a3847104b6428470480eaa093003c6eb805b01b619c40668fa720c216d47c183870ada022c85c89689d27003c6eb80310fb6447c04583871f360e947b8804d1d253a6e0078dd71d360e3c0268f70833f081c45040db9f263e9c0cf80db1e1238bc82440db9f4e036c824c4231c41036e7d3856f001e375c7a880cd0142412483690871f06) (q (ReplayFast.packedGroup 6 0x45fe02f8086a2fb42ac853408580b602128bdc3f1074e429a8bcc30f0655212e276830110951e4624a879122c506061388180a2ef12e452245f38bce17cc299517589c640ca887c779221d45ce3bc830709ea453480286a122d5171e39c85c709b5042e08586b7091145be0e78228a1db1384876516b8be2179429951698d521aec29951678a4a146c36351618bee106a8adc1472092105a8acc559209246dc8abc0bb028d455626a84d10955454e0a681e38f7e14020efc1e305aa077a7bdcf631b8a0e3c7bd51519e1e3c4c1d28d98a29f0e841cf8dd49edf3da46db83ad1edd45361838750a28f13d4887514381f609fa0f0c2f303c145062ad818684571bac27b876c844f08ac1728226a27717dc209513988aa1f8289ac62f226144a637f9128a26703f424250df8bae10dc86f513186461dba897c32906630cc43ad41a18b0e0682070c45f01c144b630b9126a253048c1595127863a1d72892c0fb04f121ee221887a8fdf155c0c1420f841e1fbc217512389d21d0a88dc6890fd51f1606087c48fdb1fb410751198aae060288bc6ed0ed91fb63e387eca227058c0ee82d785ae0972888c55b0aae1d520f0c1bf03c11d162ed84e90e89443e183900490a713a4429510b8eee18bc87e50f581c611e2876c3d107f143ae3588750811f154c04750df8622185443d50d3833243aa865c793108542fe2fa85e90a6542e6188875a913f0b0c44f508d85f21a543a0506f863a3eb2832c2c30651418e268841887c30f8423b50598aaa46da823cfdd0e8140fe366810d056940ce19490199fa21d0a807c48709aa1062806c3d107e51fe608184868fe70be43f987408f871fe43e150098ab20da27fbc89d201210ba7ebcfbd0eb93f3622d80e09f8306ac7764fad8c2a1d727d4c55703093e9e07d827c9f4b115c2544f9b80ee00a27c9c5f9200913f6453883109f921ee43d875c9f070c747e0875a9ee316148864835906a10aa7a8c3d11e113cde311875c8fe71fcc12f4f098eba20d42174809901222d276fc6d90eb51fbe3f788369db716146c34ed78ab60602769c3dd09b539b6027817e9cb7043436682b29cb315440c04e4d80ba0e642ba808b21720dd2725c46f007a3fdc1a94e218aa2383e022818287770eec8694df79d36095c41f4dd7807e3a6c7fc913c81bf037c014481f8aea064a3eec4550fb91fae06e824c8627081c14ec075203100ae2b4805d0fee461411f83130539003e015800f0fd6087479b47eb81a6003a14ec2d90fd6083a0b6c079124d033623a8e5a815f01dc831400f801e375c0668f09015e05b40d5829d009e3b7a0b6c0af027205b223fc20720c9063e2b4909882db3d4423f800f1bae388402c816d1ee200cc04487a10c7a0334784802b1bee39b4144881f031e3e94103916b1e6d37de09580ae88ff05b4819435185521f8c0f0429d815e0334784800f1bae06ac0d781b31dbe3d448078fa482db05b46fb8141015d05b60578051019a3c24710800f1bae05b47d281b30ad20a747e68fa90a723e6c1d7915306a10a760668f09001e375c0b68fa50ad238840d9838706a21e8431e8059230a11fc14e8f5088ff033478480af051204ac736429d827202ba0b6ce2102da0ef414e8f9282db02bc2a7802b0aee02b402891b706d211fc0b684191acb195c2d8416d8a9e02bc028836902da3e0c71083fd08423e4a0b6c54f015e00ac2bb8051076646dc23e816d09a21f4c886851180fa12aa0b6c0af0a9e01441d991b708fe403401580ad0832195c22740c78096060a057ce4b001e375c0638f51019a3c240d7802f1c4201642888507010a1e8c3d090350c7a064c79b82071aca08dc0ea80af02da3b7a6b2ce4d005502be0078dd71c9600bc0668f09018e3d440d78e2100b202143d187ad015d1e36405832c82db09540b645119c96003c6eb80c71ea2033478481af005e388402c8d651f4a1444837808a8a2303347848d651f4a14447c98f371c961e340078dd7018e3d440178e2100b21e8c3d087ad206a18f474a87f71dbe081c11b80af83aa07b46fb8099015d35962888f931e6e392c3c6800f1bae031c7a880cd1e1206bc0178e211c1e1e8431e8239040e3592707c00f1bae01647694d65819a3c240078dd7035e388402c8193031e15d41448f831cda0edc704478d8056197c79b45119c96003c6eb80c71ea2033478481af005e388402c802b010a447c43585110c823cdc32c8fa50ad20eb42cb4511801e375c76d80c71ea20334784800f1bae06bc725802f1c42016404287a30a223e940158577200610847c18f9b1d3e3dc436dc54f232514460078dd71c9600bc0668f09018e3d440d78e2100b2021488f886b0ad20eb42cc40c7801e375c725802f019a3c247108059018e3e940d985691e6e3e6c1d7841d0f461e8488f90030c7a21ac28887f71ee2081c36d8e0f0b2d1b6e29a853d0a723b7c7d4805321cd09462ae90de818f0334784800f1bae1b6c76f81ab005e388402c80c70116094479b40c79e6e031c128d0471f35031e01586590f4218f43d19003019a3c240078dd70db63b7c0d58577057600bc0a98e2100b2359472c8f83066e15d421081931f26081c06386390f1a147406c8e9304a215247b84e599f36003c6eb802f1dae14d42a78e589daf00ac2bb90af0b621c741d98fa9227a3dc236dc02b0aa2) (ReplayFast.packedGroup 6 0x4b7e12092c310ee1cdc96f52ed85ea1d02975c6ff0ee14ba635892e78ef24532972c6cd1f054b8e366875aa5c317e43bc8f9aa5bf090443b831f0e7249022f3c5e704694b764df827ea5b71adc081827ea5b315fc38552d78d621dcc8a641ff8bf607fa95dc1e105e61f9495d52d580ea01b409f52d38bee1d4a968d1c509594b3e3528fa6a59b04841bc84aca5970d1c1fb5043a38a08b2076d04301d303b400180e89cb71d6c72d814aa593132426a841aa50f057c94352c7845e0724191862f240e49dc2c38feea5830c4496047c5a24e1f140a65063898e418a962c0fb24f94a4639c9290a5870bf40bc86b504f54b0644e88a91027486440952a185ea4a8295fc5ab0e4d4af60368094a4fb02f493e52bb901a0cb295cc6b50b4a1caa95bc1790d6a09fa94bd29706594ad63bb90fca567223409f52b1864e4abe7e2814aa55b1a3c955c45722053f4e1218fd2a5533c0473482891e95455e0829156a54f048409f52a580e604fa951c6c104f93ffe7ff85e081eb03d40828028a5433f0c3c6529f84fe4a764df8488a5370bfc8725299a09a4a5e40592959f86422a949c583034701ec0d15291839a0bba947c2450d194a162d492848f671ecc066528d84f609f40278182933f267c4d08532a5171d0c944d25111511e2e375878a9fa3448c7e880eaa50f090c01452858d6a1c9a941c6310c660c8c39a928185fa3f4c7f282450a65492e27583572496120a3f6d08b06321fb293fcfc3029949f62798146a4f702b40a35279a3be0a0292ec6fd24b949de112926f045138967f28e2505dd0a5e11e82e9052e0624116527580963aa2939c2d310163f0c92b5271937e0f2a937c077204903468668533004e034280bc323202d49b612282eea4d70cf419f83c4a47f48fc140526982620f32933c04d06d91a1e3438532a4cb01c481b526386ae104a130c26105dd49860848146a4bf18cc299525d8dee14ca92dc1cd046949661858fdca4af0c3c0a6525389e6494a92ac303017a0802929c303017a04e40a352518f3e0cb2927c1cd0b9548d605692349007012c401524d822e052a925c4d50825492617e8109017a051a891c5d32245491e0818488a48b1b9c915524386ae1222920c5332466066c158523f85d2080a91ec691234d48ee187832ca473115c914523783fe080c0e48238a46b05840ef52338dce1bc4299523181f60bfc0a3522f85fa08bc0bc922d839207f2915c6290c5a14ca8adc4f322b541de3989076a3ff0ebc8ff514b8aea452a8f2c66923c9473e2b491cea2eb0bd48ba519180ba46428cbc399232d3b0e2a48ec286d70e4c1b5409b873e026a44cc051113146f635b91bca2b315648ac522989de1fe2403c563100d489e29c919aa3ef151c8fb5129864244a2912c457226543b621a90eca2c313c48b04fa785fe3e9a0c7c1b1031d10761d7841c9d27153c7494e7580d239d20e9c1b903a5426e02e909a9d3f00f474f41c782aa071a76fc3171dbd3e6e1808f9aa0c301dc83051fd80e647f21a7c03f069d207e035881ea21f13d488741818ab60602846c4e721191b6e2bd86daa40b0e948c040cd807a03323a2c2fb0e8909a62ab920481bb09a406e44818ab212024dfc053137d453627a914c9d8b01fc7624ea180a63a82911c733060e1d542fe85eb09b61174299521f863a3f0c7de921ea44341bc83a832ea43f1d6c0a586cd021a12aa90ec4e10886140a16bc2d703b5041e0838146a37b090408491bca43722a43cf904c8eb70c743ad515986ca13cc8ac52199f863ef40a5828d0eb5485e35b8486a42b314426d40eb85820b4a01ac099006a03aa909c501242341d43ad44e587a21394262520f898e133c3fcc6b70ff13e6e358874e8143089411480a11f3548363758724a41701448789058a413180c3a95207864618bc3b5516d8dd245b2902c04b03f2061a206c401081a136a901c0330a76226a900c32301a51726018853d1135037606e85c88fef01743fb51ff8a76079c8c051fd87723182240c0510901201e29b8806a3f70f04729514b92d2452c76551f98b0218d289fc553227d47de12d81728f771eec0c9426d84da064a8fac289018947ce3578750a3e3101c30251ed8a9247b2751c549007e3a8a8f6c03f23d93a8e066825b1d45433e2ba806b0c7a433c0c951ef807e152485050cd804243328f6d0a71ff242828f5c53b214d46761d8919ca3d30ec48f35011a0221d0a8f3c4071985477e02591dea387152c38f91c2a3cb1d1c3be51e380a647628f0c8850d391ece44387b2a39719942be91caa3bf155c0fc8182a3bb0f1404a51b18e2e46c210cc6650a9608628edc57f0c7147660f787eea1cf156c8734e738aa239ca3d2c7af0f49475e0d58088a3ab12ac80951d3a1ce06148e8c26f090d473e29b81b30b2d47362c988a31cf93f6603f8fd88fcf1f9c4074fcb8e9612aa764cfc31f9503ae76480eaa397152c2d851c98dd6129a448c399112146662aa8047077e46628e3c1230de60aca8e1c6610b5d47063b98750a37f1a8434651bd859609f28ddc0190a6546d62bb863491b7237c25988daa36711b448c452b8a5618320e9c05f03a546b602f8374a34b170c86051a1867a0cfc1e5519d8aaa46628cdc5650b3146662038368a32f017c8c9c1b5011546460d7808aa31f1e6428c518985162a3a8c1c4951c99))))) (q (q (q (ReplayFast.packedGroup 6 0x33d461293cd8366334a9e5c31120ed4f2627184e115954f1e174824124ed43a617f90e880ab05dc02a53c5874e3d829e1c5f926b14f0612881ed082d07e60fc9142a777235c21f88d09eff4eec7b5838f1efd4efe9dd8db3277b0e346dd53bb87360e9c7ad4e8789c2137c5d14d9d9e2636740da8e86931f138c26f898ea6570bd499553b98aae1832755c45f1d554ede27084df14954ed6180873309ea0bbc1318754a7670e946eb4d939b2626ea943c54d0aa209ea77acef51489499e2a791b6a47f138c26f8bb0976f1b645db4eed86224a22609c0531dd9302e60984b318153c0e18091690ea914ae28f852a81eb0bfc943827d04f6056407a4ef5887e294a707c5571c1d3aae1218eaa9d9b27a45ba89f29d33138c2708a5484ef26fc2428277090539ee0d3847686cb15541b24e798aaa499a738c0ff00a936a608b81e29b1701cc6c2c04501291efe3df814a83c7078c0a5426b808a4af2130c26b04c136066c58da91b0a06b40dc8d809b53362c0dd81b11b0136166c281b31ce1362e6c58da9035206d46c04da99dea06ac6d44d8b9d3239ec0d78d8a9b2710fc4de4d899d9a36240d681b91b2536266c481b31cf13b367668dc903563c0a776c2fd009a014491f4d9f85d20b7c1404d8f9b3e3b9c77681bb1b1d367e9d98d9f036236629d9c1b3035e3c529d8c13d04fd4ebe2ab827ea75b2dd450a4ba989c613845d453aba2ee297a9d4c5250a361b029d3c68f25130bd494492eca74b0c3c9d1c5030f7e05329d0cbaf09722e729cfc4e309c2137c5f6539d861e454a340c27d0d024a8e99892a28d670bcc17a89e28d471a8c359536589da4d92047d14d011e451a9cdc5530c11489627690890ea13fa67f487429677047c0cc82b4955f435c0a34aa189de489254bcb3b15422a5c15e8aaea73313bc2425397827a3a2270ac0130022033a705d29123b51a1e7ed868709b535e66bc81bb1c1538067008e15037235e28ddd0e70ab646ea9cac5ff0d5a1d3a9c9c4f722614e46344824ca71f08fc14cc31505314e362768482a4fb1adc8725119860649f2750c2f11f71041e27783030172041a3e2c31f0f89269676b91190d963a8473689a484bf0bc412f538b85ea1d0a9c4c6e508ba129a858c58521614e1e2fd9254a70b04dc0a341dd8fca0b6412981dca4130c149045383860a1a843a84ec9857a3b229c0cfc50e7d4dfe18282eea6fb155c302537b8dd644da9bcc6ed0ee11a1634286c2a6ef1bfc89b468b8d16117c126537584920ac212ec23f04b92166188885888c3118434653738d26469a8f9c4ed23e54dc612382b2a6df0e642ba88a0a6d313c49b4536d8d5e1c929b5c6810e054da62fe92eb8d5a1d3271ac32125d51d4e27887530ea217ac2fe8e34a6cf15ec29953658d5e1d3272dcfc516e9225e18b86d9112e3b7a108c5510309025e10880968f8b3f0c7de8e5b05d21f12926c6f3024622cc7ec84ac9c1706d470547c5863a1f125bac31524991f0e0dc8f4e8a17014c2854299822e0a643e1814a968b15343614b3b968a2cec1618b74968b0afc1608b448d671acc2995363840207f4440c04b1d8d1a7e44090cc8d370d0c19e84828a131a7c284869a9f5b0c447d6525f8c62497a9b0d0d700f201b41e4535f8282031a9aec01b002202fa9adc31d02954d6618086bd09da1d5290cc31d24314d5e02090f2a6ab0c740a649a589d6106c26a848a9343269430a89a0a6a74cfc0228278a6a301ec116534f8362365a9a6c4211c2d4d2e0e780b721251cfe185832683af075c39f50afa15e4d262a8854d04fd4d1e30880c1044d405622b817d86ae4052082c10502fa09fa42cc8590eb94d160ae815b04494d0e17f90e90212031a9a0c229044a01dc86b533f84f24cc40c1533d9fd6060a99dc5570c0d4ce612086b50d4a4902152c73905494cde99a807b04450a4618b875b0522052a936c73724d90126024804b04fd4cd611482230b0640928e0c3010d6247028abc4f305fe455a2dbc6810b6e1b02999c2f30659031e99880c704f1396e18e8fc31f7a396a88bc321222d4cc613c855b04f936560df8d94a65f22d43af532d89e217dc3aa532b86220cb20edc1bf03b54ca637682b2a64f16ac395532587d20d3a991c5850e05365630c87ec9b2306dc7764d819b2236040db8d948bcf189c2f3531b89ae133424250c98de21ca27e0c3f121913a2698d8e891f82367a98dd31b036606e4737486790e2219a990c06d00e2088a869c11f21a54c7e17e827703f2051a98ecda51de606ac747531b9b0606b46c7526185fa05dc93053198a4e14b431a53178b0618da98ac0d301554c4e2cf8728a623117437286a5251d4c3e096827ca58b0bf4962530d871a36e2978c31d25e14c2e44e8fbd1dbd4c266128ceb037633d2977cceb19a606bc6125249a5de365a6bec8710bc135ee27792489af335e46bd81b71af94c1e6898d5f036e3342982cd131abe4c0e0dd8c3ca15f16bc85785790ed54c062bc8702a20b0c7476f811722094bfe61e81af19d14bf613282eea5f704c415952f99dee365c0da8e7ea5ef090437682b0a5e307241118fef01821844978814ca5eb08a4111858325e701c481252f19f7e449a917c46d1e8917d62fa922ea4c302e40fd50e989de498281bc6d10dae1e248744de58342379481b807b09594bbe6c681ad1ba9) (ReplayFast.packedGroup 6 0x37ac0d4804121e63ba22f1c38b06aa207444285091e4e47f46f6451584763a3a16ccead1dca11b476a42998a9e1694387871320da3ccc79e846d1e45094e78c846d1e1d062e2a58713228d059e2a585a90e26062c0b39147173d059e0c58a990a9e152c2d4870f0e26059c5609365268a4da455b8a8504a62ad20b3c7130e1e1c5c2d485510a96153c54c818b05320b0c74e87130e1e1c5c29a85a90aa216942a5854f1532062c14c82d905863d340b3854f0e2e1c3c3898f5710323d1216cc2c31e9a3d5c7a28f531d3a2b6401f816306a6206c40e8871110a1a5c28a85e307be110c2288f0a8533450c5aa9365268a4da45a68af11696094e2eb8faa83172a642a7854b0b4a15442d485350e2e1c3c2bc871322860a64129818b15222e041608b348317094c38985790e1e1c5c2d485510b4a152c2a78a9922860a6417a85350d9a0b64161818b1e8a3d5c7a98e9d06220cd434985d30b9e0544832834f1016205c7de87890c261d7a16cca9d057a3d147a98e9d0ba617548f6418b84a62a6438985790e1e1c5c2d485510b4a152c2a79143053214d41618f1d1e8a3d5c7a98e9d066a1a4c2e985cf02a20d3c40b8789129e3bdc0c582d9091e2d424a7d26f238a068470b8f49042e10a47aa42d9835615d46d683bb1e91094e3768a990e2615e438787170b5215442d2854b0a9e450c14c86cd04a60cc45ab42538b521bb414287130af21c3c38b85510b4a152c2a78a9922860a6417a872f0d9a0cc45618b5112e225bc161830f05a63d147ab8f531d3a202c40685d302ce094c7e1834f05b2052c0a68817013a0454753451d89ce1a54944429996820a64376851d0a6a253c5d08feb0c2a3b8c12b8fae929f2e844a8894f1e8a3d5c7a98e9d0d26174c2e7834f102e1e2430986351ea90a665558b410d9a2dc415f823f1e9a3d4c56c85d3172e2e54275848308ae0a645cc4b819e8a3d4c74e85d30baa00fc8be4b6795b23d325a8cb510de61bb45ee4b5196fa1bac5c0433186220cc49954b47a5e63c1259ecf81111a471473582891e092a6638787170aa2450c54c4ad9a45e3d5a558c7170e2616a42a78bbe95331c3c2a7900b0b4a2ac454c8b470e261c5c2d485510a9e2d7c56c8b3d245e3d3259ecb5f16a20b0459e86f316ce12d47b68ed5281611d40d48dd31c923c145bbc04321e52b662d285a915622d4454c8b470e261c3c56c82c1167a1bcc6d58b6695b316942d48ab115b22d42558c7130e1e1c5c2d485a50a96153c8a38b8f15622af45cd82c320162f4434a8f5695632ddc5584bbf9e9a15e46028f44976b153c2a88ed51d5a50141d283bb1b192dde2a7870f20152b662a787170e1e2ed2558c7130e1e1c5c2d2854b0a9e451c5c78b7715622b4434a8ad915460af45dacf430e261c5c7a6838b074a367256cc6f31b562b625bbc7130e1e1c5c2d485a50a96153c8a38b8f0af22efc6d38bad0d2a305c15f8b770de62ed46d5c4b51f41305e7a6838b074a3d1c6c38c169b4f1c4c38787170b4a152c2a785a9228e2e3c5df857905863d34602c38b074a30126cec70f0e2e16a42bc8f471b0e36aa602cdad1b0e3d225dfcbbf175a0b0c7a24bbf8d2a3db47a184b505860afc5da86f316ed2e3e2a785a50b521c3c5c78bbf201630125dfcbbf17c1305e6d3846d1b552efe25c8c16971f1c4c38787170b4a2efc57185511e9a0b0c1608b6f171e09fc12092c3026e2b8c11d8d9c9c7b0e2c7a38e3d08da5082a11cefd07163beaa10c25b16c541d628190750eb52bce1f881d915e5507ea06941708da377477281b51ead505ea0b8db6a837506c6c681a91b59506e97c8db71d8a0e2c6e05409948610fc5284faba8123eaa745c1b51d153c3601f81a928363c343e8846d283b40ec1aa541b82ea06a412b8f0ca833501477e81a91e9142ae01f846d04ae42aaa0bcead036a3d12a0ac00d1ed23e5c785803f08da42ae8558354a827111451d4f0b801a3e5c12b8f4a9dc33d4c77081a91e155046762940f8de6471240cc46d103150367a68ed5036a374aa05ced5036a3d327fccff906a950267ce846d1ee5501e8628508a80b3af41c58eaca807090416490e4a0330bd42ea901926654f7635893dca8030c8c3b5512f862244ba9ffc77926c94ff62d183c49c0317ac11a46b98bfa1ae43aa414f863a053a6bccd791c014fee18d9212a72b1e7c16952f785964bda899c4ef226517260dc85c8a3cb1c6c8f251978062465a9a2c30527293cde18d8f36a3ef0bfc8de4461807647da125c24b08c1488e018800c805706cc01551a389ea488a050d34501410b5e17b82d6a2270bdc8895011866a468a7ebc4e320211ef690d885282173f5c28040df8d6e1a6c08587bd01be12229fcc54f076646da9fbcdb3073e37229fad04904f14fce17d8740a373048c8dc529d82061adc94e92daa7e34b0442953ef8e161c9a738c1771ce14b6e16792daa7db12dc25c89809d5703c475553eb8ab20db29f4c31d24254f9e42989d2a7cb1efc2814bb98b1214ca5d8cbb109662ee235fc487090a1afc02683689cf3104473c53e389c2137c56253e1a7c22adc2598ab8a7c312e425b8ace9827304c1b353df9efe4ef66d993bd1b914f761808754a7b748442814fd79fae21329ecc05d11594f5e1889084a7ab0fec16953d38046005405f53d189ea1d529e7ce8904c2)) (q (ReplayFast.packedGroup 6 0x3a6c00641f1849e06147854167883213543fc408782ca1c5c2bc87131e9a059c04381f11b5a47ec7a483911e963a4478e41f18af20eac3e740878e2e1c4c0438dad05321c4c38b8167010e36b48fd8f4902ca3d343878f5707821d7c19e85790b620a7403881f0853b395c2ba856d1dee3d540ad92f3248a37f20f8cef70aea395a043c7130e2e0a74730805b081a37c401680870e261c5c7a6829d1cc207c47a4849702ce1c3c7ab81650f421e9c852902f0a2a25a425e8ef70ada1d7c7aa83bd1e9602bc9a6440d8e261c5c0f88f4902ce41747a5934d0e261c5c0b38f4d053a39840f88f49092e016c2068ef71c5e3c72206c51510561eac34c8e9d076e3c720f8c7130e2e059c041829d1cc20ecc8af904507be016c0b28579081a3d2c843919d03e237c47a98e17005a026404387a30f5a02c40ec8e9d1ce63c72206c7130af21c3c38b816502ce0a741d9808322be41142198887236e344c206840312de43c2206c16702ca0ecc389870f0e2e020c14e915f236e15e4822888708fa13ac689894f081a25be250910c929f05942bc84191ee21f4c1eb86e52199221e041915f236e13ac7e4910c8ebf118c23891b700a2390214ec1670e2e1c4c14e8f490766223214ec7130e2e407477b81670e2e1c4c2bc875f0f42429438b87131e3a145424781670e261c5c2bc8e931e96108420f8e171eaa196410e863b0dda0a723afc75f0f9f3d2c7498f1c8ebf017c2108e1700ea435c6f8802d010d1a6601891d6876f07b44df41678e2e1c4c0b38f1c86ab125c25e41678e261c5c7a28f4d0e1e3d5c1aa8dad240a20843d5803302ce0edc730805b010d1a5e0f69274876f1c4c38b83b71e960d540b2869720e60f1a34bc579111a3d242d88659083e3d521dbc1650af219c42d887130e2e3d147a6870f1eae0d540b383b71e9236b402f920510421eac6d68033010d0d560b387130e1e1c5c7a68ad91e8a3d5c0b285791e3a0d547488f4a86ab0d5425e8545107a400c1a6913d07d20fac01f8f531be2477c74e45158aea431a1aac48f07763d2424b8299826239820b3c7170e263d147a68579070e30120b2c7170e26153c0b382990a2a05947a4838b1e89059628a86970d320a640ba816502ce2a642a785a50aa214d438785790e26501411c823b040e07543af838b007e47bc1aa8f888ebf3d7c7bb825702de1f2c3e7863d0ffe207c162875f1df520667b4838b1ef91d7e14292f28d2f0a640ba81670a9e152c38986970ebd1a6614c81670a9e152c38985150d321d7e7b9838b1f091a6628a829902ca059c54c854f0aa214d438b870f0e265014791838b007e3d247c48e9b06ab0d5423687d10ba6507228ac57902ea16a46c3429982ea1a5c14c87131f010a6638987171e9a1c4c3878fa10e2615442d2816502ea15e42a78f6d05321f2c31e8f331daa00fc11c82071bee207c1428b4685b3081c40f42998e261c3c38b85510a9e05947b682991daa00fc78e8e9b1e610a6638985510b4a153c0b28f6d047607548f78ed482eb153c38981751eda1c4c0ba8dd30e261c5c2d4816702ea3d340b285510e1e00cc1c78ed51f4237dc1428b3c82eb05940b38a990a9e152c2a885a90a6a1c5c387871302ea0a6416c8ddd1b1a36b41aac03f08da095ca038e9a85b31c4c38787170a6a16a42a8854f1532059c0b2854b02ea36dc14cc399074a3ab47bb8f450062095c0b98df70f961f3c142863d110a1a642878f5f111a471477d8ecb1cc5062e862817282eb05d46ec83a51ee505d60ba8399074a3d147af8f771d5a22340188e631bee0a1414491c51df505d62ea85d31b1a37746db846d23de00fc7fc416582ce153c2a885a90e2e15e4389818b02ca505ca0683a50716506c6c686f303524be46e0807f20490596389870f0a96153c0b282991eda0cd40c58a990aa214d42bc8ed51f423e740a881a9007e095c2e985cf0baa3ccc78281750e0e4bcc3e587d11f3e1bcc81d83bb06aa3e04348856d0f110a660c5854f0aa215e438982991d5a06a47918efb1c5e1c1c9798e191eea1bcc1dd84291ebd0a660b28a99053217542e9818b02ce153c2a885a90a6a1c5c38785790e260e741c594150a2a1bcc97994191e1a39fc446807323fa07c449382d91bd2384472e80671dc600e4144820d0ade0d547f081968a2b0e2c29a83bb176a42ac7c4429982ce153c2a585510e2e15e43898f731dc20e2c03890251f0a1bcc1dd418b9562059a0b2c18b146e1c4c38787170b5215442a7816703160594a0f869716ce0b6416182c103520a6402190f328463c1214cc1670a9e1c5c387871326922cfc3798b6b096a3db47d084751c910596389870f0e2e15442a7816702ca14d428a87130e1e1c5c2d481670316059434b854f0aa214d414c94050ebe010c879941928460e2c0d48f448ebf15442a79405269212245b182c31c7a3d1234bc5a91ca5178e01f817485333b547b68fa11e9a00fc12b82988a2b505ca0683a51b1a36b46ee803f05860a6628490c502e905962d285510e26075414c85150476059c54c854f0a9615442d485350e2e1c3c38981651e5e3c8478b8e8b071606a46d08f251dde503c1dd416582ca058c2eb81d90ebe178c34b8f23073a3cca34bcf2b0d2e3c7a3afd151036a366c6d1869786aa221c28445e38d2e0d542f1881d1e62221428446979e1e) (q (ReplayFast.packedGroup 6 0x1c2a701c5d1069937f639b8735264537ce1c680cc9be330b46f6c3a91861242e482890b0a7233ea485ccf1075a242c2cb4deb8a6e14e46b18d4323d234d260bc56900ba305c6764de991461ee20f5d11f03d505b639c82ed05ce1cd42c0816d044618fa6eec7151abd0c4e6a4842918e2323c017831326dd226639b87350e021c0c24782851bb101d62478d491c9a10a4019802d005e31c468f8c53191e01d444c4ddb8efa357a6ecd03d0a2937063898c3c9b6f19b461e4dab8e721cdc19f93669b4f0f7c6d0c04b03da43825b5c66b16d5367639c84d909a613346938d17067e42c26cdc02d1135365e29b889a9b2b00b40178c409b0b33840078d4b00ba0ebc456489983da22625cac9050aba0cf439c84d909a613340ac90b10b022e546b68643001d2e564828581068a36146b08ce30a6e017433e83af172936162ae83450c86191c5cf8d3f231a421c3ed8c55223e00b46a583af232102361cd808c88ff158439a864116d6342c32186491a1a34148a488630c7a11fc0c94d7f8e6a4c6260bcc170a76166260bc86b223e1b72602c02d0a6e45ea5eec3f1214d2efe339877c976b0ebc66e4b9f99b6335c66c91e919c12e6e6718b998cba33a25b5c7390e662daa5cbc7390e6a47e25cacd2d1a3a35342c08904971f0e5c6184b818e721ccc3208643186a2dae0f7933a8dbb0e9c36e4b67874a35225abc5370c8616525aac3af1a592d466a4839b18612d2e69c8b479a520e3c61e4b418db23444673828919652cf659e8c311a5a0e3c68e4b3d967a30a41cc8d16967b0e2c1d28c2a960f2c1c68e839f1a752cd668383971a052c1e1d183a91a352bc6578838d072e3472578cd2d0746345a4b7c7390e6a25ba56cc13119552ac6681806b19a92a6666d806b1a5525be2c0863e929f33e43238cf09217191c67789098b0233e2482c7390e6e056419e855d0a65221e29f846d07d20d32440c5670ad23362437cd4b233234ea41fc53b0a72349240cc0711b091ff622185d31fad1fee3fd8a790bb629423fdc5d70baa29523e7c53b071a43da3e6c46d0a8a1a723ddc4950ae21b82132c2650fd51ee62b485988f5b15dc32a85b08f2b09bc365475f8ad21eea34fcb5302c62c1a343c31b2116188c3e3932e8caf185c83b450d861e4212246c0cb1b29103617d85d51fad00ee06c803b01ca1ec43ca863d0fa214340b943fd84e222021b4ce57092e143c25e869d110620f201ac03506d237020b7c7cd1d35046684b8ebe80071c4c001811900a2011c38b80110af20e1c1fe8e9302de369479483991e650ff61c392b3053b0a741fe8f81072a3e3a1fec39907563df214ecdd31b8e0e446e04167a5f206bc0d48d8c8233000c0088579070e1c4c0b3902302323df47af839d1f01059e00181650af20e1c2d8867100221c4c0b7816683e311c454941679e66059c794416f8af2408a001c1650af20e1c2d88713000605bc14e867103e23c8c1d28f3286d33d7c1d28f8083e305942bc85b10ce207c214ec29d1b6e374c1ce8dc6853b0a741d583a51ed10a767b683a11f1d05be38985790e1e0594043800302de0e1c2d891b706d213ac14e8dd31f423e047fd888d1e0a39ac0d78289081a0ff4219894f1e660edc76a80311bed10363328f32853b0e1c3898579000605bc14e83ab07fb10340b291b706d213ac3898f2d07fa3ca40b285791ee21f4c372849f09421a7a206c165236e0da427585790b62021c38b870f0e263a4c3328f7d1f2e253c4468ffb076e4aa47809223001a06bc6fb429d82ca46dc1b484eb0af216c4043870f0e2637746e08ffb111a365c6bf8067051207c474982190cb2253c6ed83b70ade363412b81a9058a42548c241f18e2636920b7c03502de0e441cc8dc71d2636920b7c0351ba60e5414e4035806a374c1c78f6c806b0e2c1cc8db6800705942bc8713000600d408c8e911e66059e1c58f22823304647b683891f1d04661b78391103100d600181650af21c4c01a8f5f1f020e7440c8e911e5100d62bc83871b0d000e1c38003023205941b491b70af216c4043870f0e2638348798e51257a3bf470d8f891be6015c0378e65051200d471081f1006e06a46fb4035810e0a240a987131be613ac0b2870f0af217ec01a81a903e23ca41088e9302cd00d67c48035030a07c401b8df6806b118c12782fd0206500c722890901b200d208cc0030e2604640f883b7081904661c38003023205941b48411010e1c3c389848d03aa38348798e511dfa3e247c2806f0a7e095c732816f051220fa246c387000604640b291b7010e1c3c3898e0d1f124a7412b89b488fb241c48582bd120910368fd8f288233021c3898118853306a477941f1a3f63af208cce0d21e63bf40d48ebd076e3ca2001c38702ca021c38b870f0e260a6482e840d07223e5c0f88003001a0edc7964003a0ba04648798e5100de39a49548497000510360b2905d0e263e3c2468f3285330e1c0b285790e260a642068f8f08fa1236437841f1f3d11f638982991e6510367488f32853b3ccc7498f8e85330e1c0b28369236e15e42d887170e1e1c4c1c8813121e6394400f82992332195c1fe813709d60df47e484cf09ae1164343823505d20b94157876f0e150a662758f2d0cca04dc8074119835243cc780400380d2351c16287fd0ff640d431e87b9091a046478080031c06) (ReplayFast.packedGroup 6 0x2adc34a8a909dfb04ec6464eef9dde33cc3398d549b6f352c4018db69df71b448d34eef9aaa3ba639987350f013b9615881af21453b8e66b8d011dc301ac33e4ecb99be1b3417382eb1a120ac40d7828b15453af60f6841a9d5b1ce439a8217262d35966b28c349d4f04d461e4e93987a06cc6744df39ae634a46f98c989317013c80046639a1606ec61a43699aae2dac67a42258366339206fc2250aa2198c1b480df1bda145e26b84cd0906134c1b786cd094e33b46798b8f19f5037e269836f09ae1b3425385510e721cdc26681590b4614cc86680270032084406f8ced19e612544c0846f08da320c14d8cfa86d3198c11285170aa20e3439c8737099a05644c585a30a66433401380190422037c676824f010633f4387871706d240746798cfb25de46ca1b4ccf319f6327c2a2846d06d1262e3318ced09ae13342a88ded0906198c39c873702b233f42bc853319e633ec236898a9cef135c266848309a60dbc2538d631a42352c5c7800e9c2f06bc8c64ded8e6e1ccc14d931b0d8137061c68d231a9a35846b680330a823abc4129003227a3a7c6b5829b1925198e34b86629b6f0fc490a4b3d9a5235548c08d728cc719c422642258a2e36dc331855116aa020c1c682ed05ce1cd459e85b51cee08946e092ef0e3e33fa6e0cac3157a185c5464db78aa22d5467c86638ce21a5c22845179b6e0f0c28b8663089d36de28b8d6596d6309228bcd650a2e30d26b2c3c3089e19c459ec66d19fd145e2a8836f09a6133426b8c290a8236dc28b8c39167a16bc2bc84831862129c61d8b8f88da12545fe4b3d967a370461d4b3d987230a42a8836f071a1ce439b84d3099a135c0ac86cd090630c4253846d092a2f3c4c0864f8b4614ca28bcc290aa20e3439b87330536307498d8c310d821c3c61d84951c950e361c38517071a193c6618b3c96ab15dc6b246978fb213642668b6b0d2e106a327c38d0a2e0e1c327825116791f6626c84cd082a477c209464f8fb2193c027810304212d2e6f68c2b1a560eac69647d98c9e0e1c5c785b516aa49d40f68b4b20ba1f626f6cded185a0e446184ded872a0e6469d4b4b8c9e0e1c5c785b516aa477c1c6851709b21334209866d16952d5626c84cd16aa26fc20a866308352e3e1c68517171e142c59e4b8f899a135c90b4b5585da136417084cd0bf6106433882008c9f193c1c68517186634bc1cc8b508c9f0e3428b864f07362d52327cb8f1855163e85b8c2d073634aa1c6c517008a163c108850b071a2bc4697438d8a2e163c28580450422193c1c68e168c9f2bc468f458f8a2e0e1c3278ded0b1e3a462c88cc29bdb193c3ecc7d919e20e4467947d98a2e33ba327c5170c9e1f646978e9319dd1f666f6806f0a2e32940388cd905ce0bac3ec82bb036221ce14482af136d193e6f6824f00de01c432783970fb233746548289036204623ecc517070e133426b8af1166a094483d91d08c9f37b4036806f00e2015c7488e9319be32ac753820710e615d414481970fb2441c09b8d490c9e323a753cea70cbe08e2753cc7108523562749c3870ce2113a748cded00da3a4467a857719f210a46334e919bda008439c873702b2241429985511a3e385e1c58d489bdb01141c38094973f0ea41c88d2e90df34b46a4839310dd163e2c78b9f1a5a0e2469d4b9f873a0e2c695458f9a2e346c1c88d1c8a2f0e1c2c78d8b0a2d2d9e1d48cf290e704f468445959cc233d22c8c4d9099a478c1db84188b1f163c7308b671a3e134c19f8159099a1ce426c855d216235745dc8cdf070e0944661850b0b2216546ad4591849e09c42c84595849e135c347837d04de16463848d088b1f2d9c1c383ad075e163c2ca8591037606cc439901f19ad21ce19f836f0e72136426984cd02b2014c4df855d0a162414661825103aa2ee4858824f0b020f7c2318b9f19aa339c67190e7230e3394439867f23c1165668e89050b02353448285610aba37b42ca8b570c82385c8f18d4a9bdb330c1ef89bf03aa219442d8ded1d1716ec32185e09bdb37b4732cd3f23c633c26f6d1e91a9537ae6908b6b19d9163e5b3833f06de0e1c39c84d909a613340ac85350b1e14dc5dc90b1173e347417382eb0a1609446f582710d6e0ac46838d510b1b0a2c552451796ce39841c38c33185226fc2858cc304a2145c2c785370a72163461a8c390bf61adc57045179cc230cc6f88ded0a2e2d9c61489050b0230dc0ac855d1772308c1c3825108c61584285824f137e398461982ed05c247a43a48e65040221cc42d8b81110a21942ca81b10d3a309c1388c389bdb05645b38c290aba2ee46118153120a160461b84d3067e133439c84d9216230ec2b0850b049e0e1c0298e61186637b461691e91cca30d443988710b761ffc402867f1872439c61381b105160b12734cc3523c63092732c9050b0230dc66183df137e07542ae8e6118660bb417091e90e92080461a8b81230d2d9e5b383a7070e0e8c6c58c309cc719cc61e4b679cc22d9c61983871b1539860ac85511b5505b639c87350b0205b472ec65f0c69394e32d8d389c8b016c36e40d799f6167467980d710c9390639c87350c82190c31a8cf89c7b00cc0734e1b8aae33da5dcc7390e6e0cfc5dc45dd90b648f42ee4e198c6a196c61e4e178e721ccc67b91f119e138463238cf8855b1cdc39a8587055a)))) (q (q (ReplayFast.packedGroup 6 0x3252283c567066e217c349886510c606543c490031c063242248c73515ae1ccc56a856706de1cb426984d709522b3c24a8497092232c475c886520060d3427483d10f1e22bc85c8aac844b035477780df06de0e3426984cd09ae347c11284831ab611b455b83cb0a2e141c09684a91956125c56745079a12356c17082eb191e0d5613e82591525089606f8d1f01aa3bbc1b7838d05364c6c647846f156e141c1e540d59dde037c1c687370e6603541128d1f1866017c1aa855b05364c6c64786c908de09c409f87911a1235740d7901d19bd0d5606f82251a3e035461980331dde0dbc1e5838d099a135c2418d5b08da48145e98817103a2084852902f0f563abc1aa8d5d1956407466f91911bba342225dc55b1bd908962b380d51dde0e341128c290366335c6768f1716d6348c690880710c6429475789691a4e407465142258976159c06f8eef06de03541e587370e661784112883d8ab60a6c3ddc27126361b22112ceef01aa159c11285cd16d63594399873519f647fc320878119fd089677784d7099a120c06f80d506de0f2c2b384bb0bc20cdc1c6822519f633dc399846d17a625845ea8c250a7647fc9028cff0b9e205c38a87890cfe33f2112ceef09ae1334241856701be0dbc06a83cb071a1cd41128d63186a11b40d991ff17ae338478b86151ac1089677784d7099a120c06f80d506de0f2c2b384bb0bc21eec41e8225187120f61c684d9099a1ccc2368bd5107a17542e98b051d7a2f2241ec46d23fe20f23ddceef09ae133424180df06de0f2c1c68f170f7630dc61c8b8108da20f67318bd08f77135c2668483071a1eec6b5880710ca400c602842918b2418463b47bb8ace0e348ff846d0c82190c5e98ead1ade1c546e045e1a612309c5b581b30cc633542f08d0f23fe19043218ead1a1917861c684d9099a156c14d88032636321420d85e1189112ee2b380df1dde0dbc06a83cb071a136426682bb037606c49848c29184635945b584bb0ab60a6c401931b183a106c60c85e188de0fc45e444bb98520aec1b783cb099a135c2418c3908da395c5e98c1f203a1c9a06aceef01be0e3402284bb0ab60a6c83d81830a0e035429d85e1190a06c46408c8316d61c1c0f68c911926310440380391f8103561c680df1dde12ec14d907b0a0e159c6808deb0362335c67687071a46201c43190a512d210a46518c6b042a03522f0c38d01be3bbc25d829b0ab637b483d85070ace4c6c29d881508de205c80190a510ca164c2f087bb0e1a344a3ddc36f0e721cdc269873509ae129c688849522c626046008ab12182185468645e1871a037c777804509760a6c2ad8ded1d8e093c283853b0ace205480188650b26190440b90a512d211bc0c184d9099a001c2f08cfd16d607b420d844c8bc306c45ff870d19d1141e68f8c8f08de04c465584971cae141c7254007892a001c3c844bb9dde037c1c684bb1a3e356c56c8545092e392c09b8c8e8a2f15141c6813b191e3a7c40e902f026a32ac24b8dde89773bbc1c68567107e12ec692851712d232c409a84bb1dde0e342b3883f1a4a145c4b48cb11a1e06c46728cfb203a2dac3838d630bc235aa28bc38d104a20a4801886b1d3e325409d8d0f0362339467d8b6b0e0e358c4038d6a89773bbc26b84cd09060dbc26984bb0a2e1eec0868497095220f45b48715071a159c7778969104a400c09d8df2907b3bbc1c6856712d220a443584d706de134c08684a90e6e0b9c39a82eb055e1c2c2bf883d03623434675880716d6342a41eccd708da395a3ddc517097620fc3dd8131107732740d88ca08f77159c777838d0e721cd441d81351e4204ec63e8815200621942c988070c823fc46574517897620fc777838d0a2e1eec2368d27194604d477147bb8976145c77780df108a2e3c3dd883b826a328a3ddc495071a1eec41e883b2006429489e800122c52e3e09a8cb2908b134c1b784d7094e13342418727171e2ff40d8849519cd1eee1c684bc8a2f134c1b78eef09ae129c41f8567099a120c06f838d092e25a44138829108a21ac2c986410a2e11b45fe8ee90e41145e6938cd70cfe0a543dd44bb9dde20fc2b384d7099a120c1c684bb0a2e25a4413884518be11b42388d27190e19fc3dd8285051a4bcc680851b1315317e1c68e568a2f3bbc26b84cd090620fc25d838d0a2e04d46598ca308da304624a902d0f212da63998c1117fa1a54236847116d209bc643451789ae1334241883f0976037c3938c5f0a2d2e3e269836f09ae129c6888b8f1a01145e28b8cfc98bf037c777872709a60dbc26b84a7099a120c5b587071cee17846b68b8f1a45178641f8045071a0b8417588070c8610a42dd886510b6317c096827d030a05fc28d81d503da07cc2f08c3f07e231aa62fc2e705d60acc62f821524c912ee2b38eef071a161c80e84bb12d2327c38381f3195e10a462f44bb89ae0dbc2698eef203a12a4366856708660e343998735104e20a4817886b0b262ffc7938deb08da12ea793c5670c86395c2368d231e4b1c1c6764bffa03a3c8464f86430e0e32ba25dc497180212ec5ff84e320e93c8664f8b6b19592486490923d15a13c5e32f8eac903f18f439c87370e6a244456185330b0e15fc66b8d230c46207a6dbc4d909a6133426b8b6b1b6d3c3639b87351e17161c15087029d273a4c2cb4f019582) (q (ReplayFast.packedGroup 6 0x346c39c873506d6190432291b51a450dae06a8d1b06d617341128d1f0aa2035468d87d90e720bb439b82e102b215dc29980190306173c625820107da19644bd45cf844a347c2a885ce8bc31ce4399855703de183228bc045092301b48ee422581aa346c0c7841f0842348c63580af19ae06c40d98d01027a30a20c7c18f0a2e321c1128141189508960c782251a3e145c643804f01aa346c3ec8ced23b234841f68649158e34a432e836a844b063c06a87d90e721ccc2a882251a421244302451781aa063c3ec87390e66145c69085570c1a07bc676451781c603540c78d1b0fb20e3439c87370e661cd40ac85cd044a347c2b385370c92165c431851712222b0455a8abd0bb60fb45428c4b03da19dc30d881f2182349c2f08cd68c370e34266873309ae156c0bc848b1e02349228bc2250a2d1786852863d066e054c75f85150da61b643c48ae90ba22b32112c18f01aa0e340ac8551044a346c39c8737122214cc2bb836a844b154406a818f1a361ce439b8159092208943228d230aee35fc29945cf900633b2248cd1b1a5219541b5c41f1a45089611289250c9e2b82112c5ab0b4224ac299418f81aa1f641c687390e6e0564112836b0aa2063c1f484911569063e1b58551044a063c07180d50fb20e340ac85cf26361cdc39986c10d921c3c1278d3b1a8a11bc00345cf81c61ce439b84cd0e66135c2458d430c3611d42488ad51232174c29985a115a10dae112818f007a038c06a87d9071a133439984d706d6156c24585cf0ace17846a1847515aa2b142e990668bc3039c45189168b9f34f46ad83e908ea2b121b5c2250a82063c01e80d50fb20cdc1c687390e6e1ccc39a815906d6178469e83e9159624544898acd214e2b1c2e78533102e19142b0863d1ab21e24860857f19be35743688ebe8bc30dac11280d50fb217841f48649158d1786112854101aa0e3425d8803189e20fc80188650f9d12ee06a8cf086d708942a0818f007a03541c6864106d6159c2cb906710ca11bc80180e71a750dae32082250a82063c01e80d50fb20dbc1c68d3d1abe0fa455a90a70792206c0228871030607548c38d590cba33d2112c18f01aa1f641c687390e66089469f85570c0a19042f08d3d0ace419c2378d3a844b063c07180d50fb20dbc1c687390e6e056498d86930ab612ec1b5891d08de2adc48c8224923b1ce439b87331a963524302859f0b562444299436b89b2134c26684d70ace06541b5891b9a96477c90a4693831e038c98d80d506de0e34349858b078a2adc23784751a9d1a4e0c780e3263603543ec836f071a246c44d8475156e24641e286930e721cdc399815923be155c62985330b42181248dc0e305c2133493d45078e6a355c449800e831f133426b818f0536120c28349178ace192482d489b9ac6477c62c48458e721ccc2f0860489232454248461b956e11b469d45078a0e063c06a87d90c3634fc14d8d4306de0e343998d3b08da2adc56a8ac515a60f142e985ab15a120fe01c8bdc8c370a6c6a18545071a1ce439991df0aae181462786410072178469e85670b2e2194801913d1a7517863308d468a0f063c28383e907d6186c2f046938aa21a4c62a461b809e154430d91df0d27200c67b461b98aa476462345e187d60fa41c68517156e0d241a581370bc2314c60c805f22421f3a2f0d1df1aae226c61a451781aa0dbc1e2450781aa1f6448a838d156a0dbc39c873702b20f142a884918a66168c564418f81aa1f641b7838d19160d5455a931b031e2b1464683c708da41ec64a435587d20fac162cc9123be31020c7cc8d190a03541b7838d05c21ccc17581592636063c2ad8551266232541e28f00831f0dbc39c873709a6135c0c784a7192e125448e8ab915b608969fe8532831f089498d836f0e721cdc26984d7058a12a480e8c8106aa1454647882910d6063a1aac7390e6e15e4299889912321c3c2368c94858b247455c85330af20f12112c48f19161ce439b8735083e324c2bf85330e0218d448880df8b5649aa06ac38d0e6e1ccc77780d5044a159c1aa855b053612ec98d86c9049e09c406f853b213206544348c850ffe0b1464b870d19310b161b783370e721cdc269873509ae1b3424a8ee1094e247456e891b19024304649861b0c2a40dc16240df86aa156c39b87331dde0a6c98d86c904e208942b380d506de0e3439c84d309ae05646438d0101be12a46518069092e25a48a5891d104e335c29991070b0e45c41468d2681bf0d542ad8eef053605641c680df01aa321c098836f079630a402f915d0f42429440f8eaf1a4d0d56112856701aa3bbc06f836f071a1cdc26687330e6a135c0ac8483107e1244692859910c621a485287ff12d2328c1aa8471190e04b41e58c291e023abc8d6824f04de349c2478d01103e0b1428d8fde86ab349426b84cd09060e3417082eb156e0f2c0968c87026a0d5468044919dde135c2668483044a159c06a80df06de0e3490184910a0e2adc1e5813b0a2e217c4318195214a25a409a8c7c8a2f159c64a8815102e42944b481351961141e236846f187204ec64a4491844a035477792030ace0e34248846d08de30e464a812d213232c443190a512d11246112883f1dde135c26684830ace035406f836f071a0b8439982eb156e245c56a83cb008a1244096827d030a2a4c2ab8507032a) (ReplayFast.packedGroup 6 0x14ec1c681571a820dac403415782ae34140688d2b1cc234f40c08d1b0a760e3439c87350b0212440c786410c6e33c40f68217189e336c6f4883e831f06040ac87370e720344695833f0b0214cc0bc8e611a7a055c6828491031e350c68d838d0b3a21944359003223e033464582250ad2159466d8d45203a329c7228137185908966a18d1b200634f429d8335099a1ccc26b8d3b090644f42368005069a2b5454985d126e5055e0688d2b1cc234f40c78d430302075468d838d0e5a089466d91c500fe0a141508d4502ae35047ea8cf082af159433f853b066a16ec321880721f62194431875910b6400c8d3888b1d16177c0aa800502ae1b841f283ef0e7a1f741a9422581a234ac0c78d430302346c1128e611a7a14ec1c6826b06d72194801883f0cf509ae3dc81b3027630b2112c2251cc234f42b4853b071a1cd464580cd200621942c988070c823fac6a042259cc234f42b481530a760cd419f838d0e72136439b84d3099a0564858898b0a66351464585810cfe03347dd8d40831f03446958e611a7a0cfc68d87390e6e1ccc0ac855b05362ee42998c8b0ac21eec66d8d050362065469d41819a3603446958e611a7a14ec3ec838d05c21ccc1758159044a313c1b58d3f07e220fc8018865031e350c2ad829b0976060476b8bb915962a1c9a98cdb0baa473c616418f9a3614ec41f900310ca1a3c1358d05100e35040c78491837606c46788c2d0e0e336a1b5c7390e664ee2135cd1b07e209ac3478d1b099a1ccc26b8d3b090611b45f6426b9a3614ec41f900310ca201c6a083f10d1e133426b8d4704d61c546a28d3b0906159423685930baa2c22135cb0b0baa33c432e8bf2844b03446958e611a7a346c3ec838d23be012c3658d3f0306093c2ad8d43044a09bc6458475019a1ecc06a881d0cfe22146a28d470a121c542e985d51615063e6a18d1b099a1ccc26b8d3b090611b45628a890bb62b5206ac53b019a1ecc801850f1bc5034606a87d901a2145c248818f189e012c0c18cf10e6a368463784291a823fac32e8d46844b012c0c186cb05c20bac07d9330831f03543ec818f044a03441358d3d06d6145c2488d3f0a76159c1c687390e6a20fc80188650f9e39b41378d050362336c67888070c9e35023e7c53b107e400c43283f11a86133439984d71916122c23a8b0917da17542c945178bc233c2248c1d5044a0354068826b1a7a14ec1c68d3f0a2e35042dd86430922313c1f886d39ffe20fa248c0d101aa124228bc0d101aa145c33dc491189d145e06880d504d634f40c7873905da0b8439a80ad0402193c66d81b3036230b409e8d0486d714ec1c687390e6a156c67885e1100634fc62783f1107e206c43884bb03aa3a2c6a0864f19b606cc0d8836a8977156c0c18181008a34140dd8c2c86d730b483d8d0484d7035406887d90aa221142a880d1044a03541b7838d0e721cdc0ac8d3f04d614cc2bc857d1a8a2a641b58c4f24ea12460f68cf086d7150441f8817214a458c69d426b81a2035469f826b1a8216ec11285410aa21f641c6873500323aa40ea836b1006313c1f8883f12fe206c30a8d7c86d7034425d426b81a2035413586551a8d09ae39c85770e6a18d2068c7390e6a034413585770c6a196432a8cfe84d70344112826b07d20fac1b5849123be194462e44918922089413583e919ed1246112826b07d20fac06a87d90bc231546d086d286d703543ec87350c1a355c62a836b1fd6200a1b5c49106d509ae068826b0a2e33d439a867b0d27087431d467b884231c228bc26b01aa1f641b7838d0d260344135867b1d5a03543ec860d031e0dbc3248ce1036630d428b86d3884231ca33dc0d50fb209ac30680d106de0e3417682e10e6a0dac24880ad040219ec022933c8cf733dc1e4864917990dae39c82ed05ce1cd431a863b0b06088a135c0d101aa1f64135836b23be17846298421092230fa1b5c0d106d6197467a80d106d6197413584910aeb10846334491815e311c669804b031e03541b781b3092230921b5c26b01a2063c06a87d906de1ce439a867b0c9e357c210836b1b4231140d9851718310dae63281b30362306c09e8c6884d71904068822501aa09ac1b5867b1abe1cd439c80d10c9e08942108e7d200621942ba464f842e160c31f4575844a14ec2b380d506de0e3463d85171d250dae320838d0cba0dac67a426b81a21944135436b8ace0daa135c0d50fb2178467f40d181aa1f6420f80d11ac2178467c40d18aea107c112838d0a820fa40688c370066429c801886504d633e43378d6e84d735642b38e2681a317342ba841f09b2134c26684d701a209ac210904084d7193c6ac40d18e720bb439b82e102b21544710842118ea393c100822f01a216841354575883e035411287d90da6356467c85510c1a35841f48541071a200c62b8039107e205c40d8821214a1ebc3d5857522fe30da2bac5511006315c26c84d3099a135c71081d50aea410404c80b08aeb01141088551071a0b8439a82eb1c5e338c2ba806b0a2a123c6a691631cea35b465791b111264c3a369c225083e03543ec860d1ac20fa41b7838d0b161924349c3c51799193e2c580d506de145a30dccf703da08ea306c7390e664df22e7c3eb188d0dae29d91cc844b03543ec87390e66089468f855106d6348430286611a510dae1128d1f01aa))) (q (ReplayFast.packedGroup 6 0x67e0c0804501ae191430885cd08661f64173873502b22ee40c1819f03da33b433b8fef07d22fdc3118b2e833f01140c181d50a6e035c1c6819f18960fb440388671d15067e022818303aa158c29b80d7071a0fa4745885b031f21947134181808a035c32285bb071a347c2a083e919ea06040c1880303aa1b4c62941818ab6356c06b8d1f07d21504022864508661f641c684cd09ae3524241846d110e206c40e8871110a461c0ea817f049e1a7439a846d17de1ccc5f6867f06622e8a0abc48308da2fa206bc0d102ae035c0c0819f1a5e063c619419f8aa2398461583c316aa0fbc699418181ae055c0c080d1071a067c68b8d2f066a15042a883e51ace1b846448d35019a205c1f88d390cda1c7c2d743f18ac215dc2bc857d1a6634dc66c85bb0cfe054c3c443e581a20b9c1758d0307ca0fc42bc857d0b4634dc66c82b1035e16321f8c18102b21cdc39c85510a66034468b8cef0d2e200c62683f111ad0f961c683691ce633ba1b4cd0305ce0bac2bc857d1a6e3b9466c426f8ce63ba20cfc19f01ae39840ab87330e6a357c135c6730f01067e7308cf501af055c068826f01ae345c6918b970cb634a206bc26f02ae035c135819f0c8203447748d38833f03441c684cd09ae067c1358d331a0634b41b4859d10ca400c40a8c89053634d4241846d1ca62b421b4c1b1097509ae39c873504d5067e39c8735033e09ae0c78c370b0238620cfc1810a6e03441c68c2b06d2400c43285930aca220441c8d3681af09bc2c5815701a20e3404180d71a66067c13586e107c912ee6778f1719b10f9669a84cd09ae34b41e5848308da394c5e8426b81a234cc041858b071a340c0dd83cb1ca62af20cfc033030214dc068838d0e721cd43208cef1e2e336444081b300ba09ac681867d1a6e15fc0cf863684d703441c686e11a6a09ac69640d784de055c0c0853701ae1b841f28d6b097619047748d6e897714246718569097514268e282a11ada159425dd1ff1a990ee60d983b887cb1ce439a85810c7e18d425d82070c820f949e6838d19a60ee602e875e81af09bc0ab80d7097634340dd833f0e661cd41dc86410f0235ba1dccd4d071a1ce439b81590772156c14d8533192615844ae44bb8e721cd42c08e5c877335346b58dff2409035e19f826f02ae06041c687390e6e05641dc85610a66156c2c58083261200cc72080d68773162c041930903020e341dc900310ca45221dcc33f0e721cdc0ac8cf919e6160490285330ab633ea137c157030214dc2c5838d0c86158c25d826f0a2e14246768c2519d64c2401985d10b2e400c435911f19e647fc40a9191077233ea284c1570a2e09bc25d85630302190c28485d12006177c0c0853701a20e340ac867b0376165c431886b0c7a447c3658d250ab62ee46ce8e1719ad1b2e29b838d006620fc8f586cb1a9e156c6db46cb871a00cc8f583df037620548c886dd00b20ee462c8da118ed0ee60ac855b05360ee233dcd011a0e343c40a829b1909177e0ab81810a2e190c2b184bb0a12174480185bb071a177c68092051a0d177e34785370b161ccc0dd85df15c62b94339872a8bbf1a3c26b84cd0906400c59e8673124624822e8c5630c8614dc1c68de28a13060429b838d1bc630a40c08537071a133426b9003110620fc60c81ed10061b2c2ad8c31049e30e4236850909060d342ed8c3d0ce62c3228bc26f0976158c0c086430a6e0e3428b886510c6400c31e85d10dc20f942ef8c29187220fc0668c190cf630722efc6e12006060429b838d0bbe426c66b8ce5107e03346228c810cf707b43ca45df83021844801873d0dc2158c29b838d0cf61d640a981b300ba1fdc8c282850bbd1d6666b8c65107e01e48718c448e7b14dc1c682ed05ce081c11687f719ae20fc0198c451b4e47aa33dc53719ca19ec10387f68dc31cdc399883c8cf7349463b883f00f2438c62c45df840e400c2b186430b761a3c2ef8dfd0e2a2cf22efc68f200614dc2c585df0cfe469c49489230ce61c822efcd2718f220fc03c90e318b517461c68c2507ca334c0d98c168a2f060429b838d0b25143e8e78cd284df12ec2b181810c8614dc068838d1a2e33bc615850f03ce0e3441f8c4d03da0ff43658d3504de0334644450f8ac6190c29b838d05c20bac68181bb20b62194801883f189a07b49af86ca89770604321853701a20e3426684d7031e345c6778d2d100e21948018883107e20546268c8903da0a6c36582771a6a093c2368509069a176c58686731a7112468018865100d0fbe0228611071a0bb41738819257a3364636822d041a27b21f2c4d309ae16248e2807f053e0a848ea43b9977232021b5c13719110da60688d17071a41ec69a80cd027632220c0c0d1030234c45b58cee844b46d469941819cc20da419f87390e6e1cd40ac81810b0214cc31a85570cb635a20b6d01f02d906060c08b6b1a4235842b1818f186a00cc1128d21071a352c1358d6305360654648426ba27a228c84c422596d6063c61a8033071a1ce439b81590cc606cc6708589238a3a148dd8285054232b46b1800f1a961264719418182b206041128e1b1771089666981b31aca063e1dc8d8a830333b40c0853b071a33e42b1859883030e34432900319ee477c623803923d60f7c306866719fd055e3ec81570a2e34fa0abc1811a3603446958e611a7a) (q (ReplayFast.packedGroup 6 0x1141c68005007239840198cf50c9238f480188650a1d00ce02280391cc2001404180d7071a05640368d1f19be00cc2a083e902a60174853881710421eac04481af1a121b846ad80d11ab203342b780b081a30cfc39c87370e6a16042998feb0cba357a066cc7108463562058cd1f0a820cd42198079016235642dd87890cfe35742c281a4816308744b7406d808a001406b84330fb20e3439c87350c9214dc0368cd70366473c1dc8863040e18f405883ed1896200c6d0851b18d6426c31f8d22816300e473080050106035c21987d9071a055a036c0d7008a192400284330fb20e341f48e3d200621948e7806d037633543708ce501620f9466e40b18ac6067c671406d871a001402280d70c9238f48018865239e0fa421987d9158e416c2b18b9a808b00e4730833f000a0e3439c873702b201b46908d57006601146b085810a66156c6b180b119c215a40d9805d0112447c4358eb8816301b401c80451ac201fc7ea8cf6808b01b469080391cc2355c00280d702b2191c2b1804519c22ee42ad8d6323fe352a022c06d01ae011469083eb18aa00e47308d57000a00cc21987d9071a06cc81c8c731b4233da036c04501ae10cc3ec91df0bc2173c06b84330fb207ca022c005010600e473080d708660f3c01c8e61000a035c21987d9071a2ad402285e11aae06cc80f8ce0808b00e4730800502b233d467b81b30aae2ee4669403981ae10cc3ec80d100720334698403981a2345c01c8d2f01ae10cc002808307921f641c687390e6a0fa471e8ab5200606cc4328cef19b2193c4038d32807300140688d170066020c06b84330fb20e3439c873702b2154401c8d310a820fa4853881b10e201140ea806d1a6615dc29983c712bd01b63229186808b034468b80d7007234c41f4800500660e342a090a7102e18f42a883350e721cdc0ac8e591d52006429985790afa0fc469b8cd91a6a385c1388d028073034473080d708661f6430686611a71001606880051cc233bc00280d11cc230ac71081d51a2e154406b84330fb20e3439c873502b217844018d31189a15041f4883f103621c401c86410c8a089201cc7390e6e461c69985770cb225ec299400581ae10cc0688005185634bc0228181016231348ee80d101aa34c4022806d007231b2058c181008a035c21987d903da4d748ee403981ae034468b83e90e6a00e473e809910361ebc058842303aa34cc0c18feb0cba34e20c0c0d119dd05fe2118c6c81ab034406b84330fb203362f08cee800b035c21987d9000a06040668c350bc23092066c0cd069a33dc06682c5069a07c462a820502b21cdc39c833f1ac21604299855b1ac614ec039804501ae0e347ea81ed19c205fc0c7824f01f603541aa42058c82186a0f8c0cd058a0d346a581590e6e1ce419f8d610b0214cc2ad8d6308da07c429d80d708661f6439a83eb1cfa400c432820500e60e342c98569092233821a6c33f01ae10cc3ec87390e6e05642ab85e1121214ca162c33f0e721cdc0ac8d211a46155c2c08532819b035c21987d9019a34840f9c5e119d903362b180d70c8e0e3429d859310ca400c73e81f3102a033444d829b058907ce26c84d3099a135c48d40cd871a158c06b86470a76164c4329003019a11b41a6813706a907c626684d726360a6c2414181800a035c21987d91aae178467a4005867e035c1c687390e6e0564002818103e2347c6ac85810a66156c6ad8d49110e20743da8131026e04f46558c8f1a1209648c541f183e6348c0ac87370e720cfc2c085330ab634941c684cd09ae34742418f2519ae04f468081b1111e328c0968d0105c20bac643933104b207c20f9c0d700e610cc3ec82e7099a0bac26b815907d207cc2c491c51772156c24184bb1faa35ac6a6846d20262fac1f791c6897705640f98bb90ab633ec0ac81f31772156c26b84cd0906035c1f484330fb201cc248847508da04dc646449182b22ee42ad91c50b12404c1f7884717d50fbe26984d7053e3f2a0f9c0d7067e0e3439c873702b207cc67c85810a66156c669856919f633cc1f2c3e5110d07ce1c681f319c604c409e8caf111e34320f9c0d707d2192429b833f08661f6439c873702b21604299855b031e067e67284cd09ae120c66e846d17322fa20c7c1590e6e1ce419f85810a66156c06b84330fb215a40c782bb03622b1c32e872b1591063e0ac87370e720cfc2c085330ab6035c1c6818f03ce427a0c7c38d007a079c1c6834d031e11b464a813b0cf5063e77e8d068303001419f80d708661f641c687390e6e05646198c37185216041f485330ab630e40c08e2710ca400c4438c30830330cc2b48565184630ec03f8fd50e964c240abc3cf1569001606b838d000a30cc6148563184a055c60c83e51cf9055e06b8c29071a200c2ad8c3907de30c2002c1810ac614dc03980d70c8a16ec21987d9071a067c28d855b02ae001468e8d25100e2194434902f084631ac0f98da119ae312c0a983ed2026123c25e88d50bb900161c680d7033e156c0c08563031e0e3406b800507de0fa429b80450c8a0bac42d9003230e20540ea8c9502fe04ec7d343ef8922221a002c0d707d2158c29b838d1a9e00141a683e5a006063a002c3e9066a158c29b86450b760e3440388652006177400280e682af191430885cd0866133426b8ced0cee33ec1f4815719e5) (ReplayFast.packedGroup 6 0xe340028905007209441de83b10466101c22380830376134c399873509ae03342bf80d70e661cd43bd8ae715c218546b740cd8e4e129c5698adb09662b7a041c7330e6a340c68580830e4e1dec689408d92d23282041c57f0b0e343466a88070366023201cc0050a160b8417590e4806708cc2c88cf0801f00e40198005120a03340418587001e08148f1821c801f0344002850b0e6a07c4041800f0e0a135c26687f8801f033400289050106161c3788585033e003a0f8c005120a020c37789c68107033406880390b160014482850b071a134c26b905103e2020c56d8abf06ee129a041c1f101a2001428580390b160334828800f006610cc4828083044a3a448f183b503e634c2112c4d309ae08742c484a714d1087666981b119d5020e066803900660014482838d0b02160c10291e3010633ca102cce10362342a0f8c21d091e08140f8421d800a00cc6a591e319e50336068800f000a157426684d720f60332102c00f000a0ed481341f1801e07c424b8495026232ca0f8cd37093204c465240d1800a157406884330466164439c833d0e6e430467c80050aba003c2578433046616440ab41819a6635b424a8d4c81ab33bc67e849519e503462198005046616442ae800f095e060421980050466164467980050aba003c25789050afe10cc119859100720e3406881f11906262c04140d1800a157400784af120a15fc21982330b2200e4285824f071a035406841f1800a157400784af086608cc2c88039071a11c467d80d5a0f6020e6778ceb19a6020c67e40d199f614e46778cd319fa01ac022c67f22c6436434e4039801e00cc00280390782355c8f18cf48073003c0d2803308660014482850b137e0e3466182511d2200e4677810308c6093c17084d305d6135c13e86b719ea15e42da84a70bf6141c64880071a9500e600282511986003c2ae84d720f60352007c033000a00e400780451cc216548f18d56808b0114002400f800a00e4019800f008b34c48f18cee801f07c4219800501a20564002855d1772334c00289050b023844285820502b215745dc858b008a134c19e84cd0e72136485881f104e200e401984330ac20e3402e800f0112447c435890a840b00140198e6883e307c461281f10072001448282050b1233ba102c1f1007208142ca8cee840b07c401c8cef000a24142ae833d071a1ce426c84d3099a056485885811c2233ac669805d115a33f20f8c039006600142ae833d0e72136426984cd02b2478c6988c351a1639845dc90b11aae36140dd8b94807300cc2198005120a0dbc01c8e9123c607c40f9c41f1ac107c62bb83cc81a31644068823280730dbc2198005120a142c2ae833d0e721cdc26684d7007215f486083cd04a207c49848271019907c600289bf0866330c4b2838d03e2384455e41f1883e356201ccc2500be00e43208033000a2414285838d0e6a33dc66991df188e00b40f88cf51c22011404487a10c7a0b6431d4039800a241401c8cf503e315dc036c41f19f100e6612858b000a00cc285838d00be01140f58089005a33dc8ef8c46801f162c002855d071a00bc01c91df001e3244456898b1a1500e6002855d071a00b46ca898b00d900ce01c8033184a00e40d28cef000a26fc2e682ed05c200e41008e4f0ae9069600283b51b1502c6210841f18e900e60198433000a24147488039078239842bb8c2b083e30da01cc039000a142c219859104661ccc39a80d101621adc06bc7810e5502c600284330b2200e439987350ef602c47d88c14807300144df822f007210cc2c882331d22241417382eb01a20f3406b858725f6499206bc433000a3a4401c83cd0b2208cc068850b05c20bac06b927d033f134c173873505d6135c09882af031f12a438240d7800a10cc2c8823301a200e41db850b071a136426984cd09ae414452983ed189a314c6228c5b242a3124041c1b1232900e600284330b2208cc1db8e910066142c2ae833d0e72136426984cd02b22ee485883b51846034460c8c33184e41441f681b1159100ce2e68433000a2414285855d067a0e3439c84d909a613340ac80830066190401c8e91076e16442d08233079a03445dc90b120a201b41f68a5280db314c6228c5b27b2312201cc433000a241401c8e610b0219da01cc005120a063c00289bf05da020c21983cd24aa330a019c0830b9a10cc002890500da00cc2ca8039031e0f3406b418f8aee060667c8157883e33ba01cc64519ea15dc67c4033810610cc002850b049e2414748859104660344019864502ae0f342c0803882af15dc2bc857d1ada34343848ce280670014219859104660344748806d120a157419e815902ae39842bb85a30065055e041873909b2134c26683cd177242c47658d5c80db020c2e684330b16192403680d7800a15741c684d9099a135c66182511d222af420c930907fa03564c5837c80db19242c5808308660014285855d02b20f345dc806d076e01144e2406d89a6001419e81590aba133439c84d9010610cc2c583cd216219242e6850b0e661cd420c823301a241443bd930500d90346002855d00a6133426b91d2819b262c24340b18c92357a036cac707da3172022c08305da0b9c9e79308807319243228d5880671cd4399877b1ade107c69c4005807200cc73080050106035c21983cf203d00ce0198ced01ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2541c385270a420cfc19e818b01a206942d8866d006906967bf8399075e0e947ae40d183160344189866d04e20692189c33d067e00d216cc4f709b509c619f833d05b208961c583971b69062e0c58224834b0cfc19e93bc81a30e1c293833f067a03441c493bf06aa3722068c3130a5a149c290833f0a5e03442478333071612dc1b7899f034a09c44bc86051346174c6df4333867e36ec1b880d084e30cf41a1938c81a30c4c19e833f070e149c2908389277e36ec6e78dc90a8a16b41a680d1130211a413883730eae264c26f88b9044a10cc19e833f277e37246178333006a000c84087731ba221344278955133619fc88087e11f8e0bd42de874284e326744ca852d0a4e18d413840d1869a149c1c4833f044a10cc6e78dbb185e0c4c296834301a2129c27b86351b9a26841c689870c2a26421c6c46908e61094714908081a30e2419e833f277e37241c385210a4e03421a6c5210a4e0e1c1c4833d067e4efc6e485ad0a5a0d0c0d28483098e13b43028dcb069a000c25343898a42149c1c3833f06260e2c1d185b11b790dbe9f68993096a260a1aaced900690d4e09584a8869b25d44ca85d31335079e27b81e686270e1c19e8db3089e062a16ccdaf058b0e8c6de42718c2a3732112c33f067a08946d98dbb0712370a112c33f067a08941ca83a11eb5089619f833d1ec20e3c7bc41f3862a4f920c5c18b067e0cf40f94205874e4c320f9c1f31b5e0e446d841f3873a0e2c6dc418b874a062a0f8c22f1d6507ae826895a83cf0cfc1a191c8834b13ac34d419f81d625120c5c33f067a0eac1cc8f5882330f0c33885b481db39f41cf81e681af146c291860881a3000c2d640898a8e00fc0c587cc80b301641d680888107016c04140cd8a7a165a041c0312325011635e940280730bec2ea84e30e8500ce2038667089100be01f8352801f161442e4005800a003c017803908c600ca01cc02f001e34ec0028905071a00e469e8e610af215f40224039805e003c69d8005120a0e3401c8d410b02160c2bf80459a562a643c88d448073003c0178cf1001e00bc01c829b19160014285824f071a478c69f880701da219201cc02f001e34ec00289050a16093c1c68d430a7200e46a08045100e3992022c00f005e0e3400289050a16093c69d8d430a720b8402282eb04fa162c2b0886511061a7433f8d450b0a34ac72b8ca719e204b41e68e90808b003c01780050a16157426684d704e2262c2438032807316042c1857f1a562a640228d44805f001406883b101a2046401780d7019a001428580390536003c48289bf071a020c347824f0e66118c35b8357033e2b7c57293c90a06213c7e392ed1565067e0dd81b1183a30ac61180070b0e30ea068c119005e035c01c80050a1615744df838d05da0b8412891e70e921adc1008abf01a24c0a08cc02f000a142c01c827100a60e3426982e7099a0bac26b83bf1032362c04a82510ff201bc55f8fa5055e20ec5ec811716fd00be06680050a1615744df8053071a0bb417084d3099a135c01783bf2332069404a82510e921fe403782011f4a03445ec8d3900eb125c65a402f81ae0014285803904e2093c482855d067a0e3439c84d909a613340ac802f00ea39845dc90b11866337c3848d5c80eb30ac69783bd06d100be06b80cd000a142c01c82710536093c482873705c21ccc39a82eb00ea094411992a3077a111c0178cdf0b0e1e04394402f991e30cc0178891035e1c2408c8cab1c9a3574142848f0afe0c4c6ac407581ae0334002850b00720a6c4828561049e0e3423186b71cae067c1de8c8f186632ac0038d5d0afe161c6ac8cdf035e046467a8075050a0c4a0cfc0d7000a24142ae89bf071a0bb417091e70e922afc10080d11abe15f497f40d7819a0014285803904e224141c6819f184e035c6848e610af215f41de83691a222ac412884630f21067e06680050a1600e413889050ac2014c1c683bf1b1602541288d0300de118c72b8ca081af0014285803904e215741c68159184e035c6818bb90762335412881b30d6e2afa06bc039053600142858271190a309c01780cd0aba0cf41c687390e6e017c06b8d111d5e1e44415882908c61eac4358233083a022c2038cd50cc643044038d0c81af017c01c829b000a142c1388c85019a24141c6858719aa10740d981eb08fe33aa066c039000a142c06686b7137e035c01c829b191a001428582711a0e24142b0838d19860efc1de83b118623524696802f0376017c045911f10d6113432085970a6e352c3338d5481af0bb41708409080e08046aa80d18e661cd45df40cd800a142c01c82711a0e0a6c1288233077e0ef41d88409080e30c46a48d2d1a9636540dd8d96807300144df80390aba262c26684d7090e020e88c8232807300144828561137e0e3417682e10072094411983bf077a102420384470402020c6848c3318a600b40668cdf23522282066c7330e6a161c3938dda810700144df80390466102417682e1080e0804128844707be0ec41de83bf03aa24142ae833d071a1ce439b84d309ae020c6138c311856359406681b1184643042c38c370e4e129c61d8b81092a303a066cc390a7230c42b084d309ae3ae406688650afe216c7458c368107001401c82330812101c128844707620ef4482838d010606ec0688d4f1a5a314429c8d9a81a3) (ReplayFast.packedGroup 6 0x19fc5a9893f0e1202241cc8ce91a5234e42a78bb887db006419e8d7500de30f46898d55000a33440da80310e721cdc2a683ed0a6636ac2be8d39230633a21f6c33d1aea01bc61e8d131aaa0b1c0028cd102b633a41458709128609541d28c99209234a219ec019058e344c0028cd10e721cdc17082eb0af207ac0b2870f000614cc6b9827b04ae24ca163c06f187a11146af833d02b60fb469c8bb9000a33446898031036a0a146fb8d730ab234a41d38ec5091e0b9c399873505d6048c65a82b301061bcc3d38d5517ca2f8c3ff902f058e12fc25ec4e31dd9111619e815b07da34e45dc8d13000a33440378c3d036a00c42a6854f1ae634a474d87d1207648146aa43ed80320cf40ad87390e6e11146af857d07da14ca222c00519a201bc2e48c3c867b0a14689800519a201bc61e81b505ce0bac67482b1055e223469c8ebf067a1f6a1f6cd13000a33440378c3d036a0b84175854d0a9e4a1c6b98b47071b095c548433da23e465c6aa406f80de33fa0f5c7370e6a4c020cfc01902b61ce439b83970716357c694857d0a9e14ca04dc57f0e6e1cd4455870b091e0dd41cb80031abd01be0f58ce90136344c17382eb033e01bc4398cb4833f0b842668c61033e02520f5c2e1099a4d5c879819f8086051a04dc09b1a26001466882ed09b20b8426682eb03ce4c1c0d48c9904f233a412a935700e2472c62e8e051ad2080c20d8af31a51026e689800503d60cf49838d5f013635d42b2838c813700646a387390e6e0fb4674815b26ae1c1c2c3853318ba067c6b785550ac6191c04d8d2887db0014668853d0ad216644328863206a18f474a84fb193204b465a438d800a334429e859910ca40d474a813719310cf600c81eb1a26001466887390e6e0b84266873305d6135c19e8ce90352243419f8d750af214cc2a692870a9e35cc2418f00867f0b9c17586cd0562428a19ed3572396067a0f5cd4703d634a41ce8d5483d7351c0f580471aaa0e447068d3883d7357c1d48d5483cf001466881e71a2606d40d48c3d16ee33a20f3c019000a334439c873709a6133426b8cff027630f40dc81ab1abe33a40ad8e550afa472c65a8533223a153c6b98d2903ce19c46aa848301be11b41d28d75095612645e741e79a5235a426c84cd1a8e104c1d083e91475067e6b48d47000a334417684d905c2133420c8c5d04060fb40ec8b0281bf16d42bc81750b610086305855508290066010801911e9034679b8fbf2115009e1648eba804323d4010880b11ca0cfc01384df067a263c1c680d1237213e2068c8cd033e2462013c0270042213447285030866037c25e40278042213406888e5119a0cf44b184df0a0607ac21981e7277625b4013844480430cfc46689031f7a42e43668fc31f6a0434256802109f20e3447e46578d62450a327c1510a9200fc865464985e2419231ac3112665150618884e30a81186e42593c30f05183624e8d748bc310847c345df85ea1b1218dc31b0cad177692481ab03723c1a2cec1bb036e363215bc2b70b3a06a46c845d1800a331465e846d1999173e3cd87428b230bb42c845bd9a8216b62148c6e8b3b3b9c0d68f148b2f3fa48934595861e4cca2c8c00503f915d618e810a8adf453c7b74551860243aa2a2c2f52245150617a908e8a5f0af4178852da7022dd225ec43d11d90d0627184bc803300841a0801911d90d061a0877311f9149e178852189c21432222c8ed088a234228bd4090886504a287c39b1b6110963b9920887730b341dc401991ea1ddc010842511fa0c1c96980188a1313fc283c82f10a10f2619183c8897b0bd428644bb87f60caa25ac4350a0512be2fb9146884b034421288d089231adc923433d81fa0cf223fd14d0cd21d52239c5f9221d11a62fb910e88930c142fc874e86270c147c9402789e20c4a00cc019004e13d4183910f0bf202fc9c244258b56468220ed21b0e810ff60df80cb0fd90fc67e282d287cb03f488c43c98c5e08a21e1c5f924590d0e358914c867b0cf41a1939887830c1c0a343bf830609fa1dec30104f90ee612083212651065e2b98196876f0bd4823438f85f23f74846438d8e6613d47ed43898636042a1b7c31124250d06466802111fa453435888c5117a453434791470b9a0b0c169880d10221f943f888312226239445f921d2412235a010c8cd00420bd41a0833d06860dbc49d84e303ce44cc0f5884f1f8e1d0c2e68389127a1ff42ea8937125a13cc05e841a87130dbc06889351276138c17a833f067a16ac1e284330a190dc64278fc721190dbe17a802106de0dc427181e7067a0d0c8998373123242347fe81ea86e70b0c16943719276247c161917886df008419e8343101a3f1c1b7893b226642344c1436f902220c44068fc703ce0d0c27192ed0d1e440c0f5c8db0a0100860f388e5068648a446f88db061e138c28081e310ae045c3cf82cf06de4cac12085270a42008400c82ff01f64cfc13c80050f5221dc1b881eb12610dc619092f686df079c17a833d068625244a384e3226625141aac4b30d89079e17a833f03ce46e41b7894d06220cb41aa880a86df079c48182f5067e0dbc39f880b069b3f0c7de834c86df0b0445e43559f7a3f0c19f91b903ce25341a6d0b90d9a12b40868fb486671b3485c431386820cf489d42718196388a0c5c0951b01034600c8021070e)) (q (ReplayFast.packedGroup 6 0x26c058894f19e902c604d864100d6407c0c980b10b7a34aa058c13b0162191c6994193842a08e204dc06b203e026c0bfcd3d0277356420f8d2e813701ac09d901f013600140bf800d1a5635040c981b9185a055c2d641938e6a2b0c3118429151a0854637417f80d604ec80f809b02fe067c0c941d3800a332c0dc8c36833f001420f8ccb03a630da0c9c00509b2134c266873509ae30ac8488d3303722b0c3118423151a0854636417f82ae02c40bf8d3282af01c443082150fa904ee6788cf902ae046603f83ef1d89026e80f813d0113163c69e8c33072a34ba043c4cd09ae4422037c7390e6a160c110863e80d701a4035806f0af61c7c26c84cd09ae467c2da91c3223a120c209866f19e633c467b8ced19f60fa41ce846d179101d60fb869880df19b4774406b80d201ac38f806d8b6a1954336866f00da33c2035c71f0b6a19bc6774069800a334403780891a7201d46af809b03ce32640348d290a9235541c58e9f102e42940438ce900d614548b1848f05060a7c6ba408780de022469c80751abe026c6aa81e71932001466880691a5215241c58e9f102e42940438c3d08de135c26684851caa04ec41c8cb50c1a2f3a043c2bb000a33440d58eaf19d235d40438f0c80d300640448d3900ea357c04d806f0a9e0a1c6ba857103ce32640028cd10e721cdc26984d71aaa129c24a811900d2259c4138533220e15f467481ab00d630f409a8cb5052a45c208ccd5500ea357c2a7809b03ce022469c806f099a135c1cc8391187a351c02391b719fe121c38e8118813701d46af80891a7201bc26984d70136064c38b8283094e35540cf83991d4d064e03a8d5f011201bc26984d7032607ac86e829e8327022426984d7094e064a0cfccb51aea0b9c175819f19d20ae414a8a9e83272b6c03a8d5f011234e42478193053f1cdc39a85790e01026e03a8d5f011234e4037809b157e0a0e38b81939aea12546aa409b80ea357c0448d3900de2ae404d8d6f0ada01a44158823027633a4035819302eb1cd43118ac28277134c26b8e55095101a628a837519d201a472a8cb48137006455c80751abe022469c806f000a334439c873709a61ccc26b8577121a2b0488e85331ae614d42a78d291d46326404d88250a2a33a472a813b096205d4786409b807e400c81a802f0d2a05ca03ac0891a72134c26b8d55072e01d46ba84a7092a2ae40028cd105c213340f381ad037233a461e9357028d01d6037800519a201d40d681b919d220e461e4075811234e46aa839700de1cd414f8f0d19d2226428d809b0e0a0a1415180751bb1026e0448d39013635bc6aa8397000a33442b3806f09a6135c24784a90a2a04d4141803118790a7e1cb8567000a334429e87110b3235cc4328863206a42942308969193204bc65a409b811234e46aa83970ace01bc0028cd10e6e134c39a84d7013633a42c1829f19820a8441c87110e1630f46b9848f037246b48a2885e853f006439b8739011234e46aa809b19d243042c1815b072e162c26984d71aea129c24a8bd90e421a8c2ac8bcf1a5211bc64c81e71571026e1cb800519a214f40d6806b013635d48cd914522c5026e035800519a206b41cb85670a7a1ee40628863050a429404d4283800a334439c8733104a20a481a886b10aa03340ea86410c86181c6b44089800a3344141829f1abe06b4044429f8506079c64c82c71aea01bc0028cd105c2133439982eb09ae15ec88e8d730502096c14f8d29091611d45b189391b56152c6b48d55067b19fc2a387cd16c222242d2879916be17542f1429f803232640028cd11ae6096c17582e105021ce439b84cd09ae153c2998d55090e11c449c42839aaa0b1c6ba84d305ce0bac26b82831a520a7c65a84ab09323b1467482b9052a2df41d183a51abe0eec61e429f85060b1c6ba829f1c12357a14fcd2900de15940ca812f19310a0e16382830b1215ec6af833d053e0ebc0988c3c853f0b1c14185890af60cf4674837f053e30f219ecd751abe33a426982e705d6135c65a84ab0572126414a8b8d0dbe0fb43904283858e35d40028cd109a6135c19e8d5f0a7a0a0c8cd88630c7a0e0c65a84ab22563b146744383858e0cf4141806f053e30f41bf8e8519d10dfe0028cd11aea357c29e919b006221ac88f9164853f04d40374283858e35d419e8d5f0aca01bc26984d7075e0ea461e8d4700e6249c8cc8283070635bc6b48c7b09562d5c14f886319d218f4106806303250cf639c87370a9e433481142c780de0aec39b87350b0a223465a82c71abe021c78681eb0e0233a42478067067a467c1428d5500de00146688d290a92404409c8c98867b0b1c6af8d550b0a0dfc39c873700e6433461e854f074a34a2163c585058e361c61e42c79aaa223465a800519a200c41d781b900b6022c88f886b0a7a1ee4044d01f19d101be0028cd11a2601bc61e81b5058e02246af853d067a111469c8dfd111a355465a83af00b647d4a088ce8888b00142e48cd0867b001466880891abe01bc61e833d203e172469c433d811235d419e87231abe344c0028cd100de30f40da8ce91c2e0cfc3eb83a7206a34a474a83eda092326219ec0891abe0b1c0378c3d000a33442e48d39238a344c0028cd1187a06d42c68ce88113344c0028cd100de30f40da82e105d6355419e8d7507da35cc13d872504ae) (q (ReplayFast.packedGroup 6 0xee0028ceb1972095c67d4009800e000403480050e6e0b84173873305d604c409b82790076010487982af0012017402c80638e322d1202ec4d709a612ac00282eb05c209e46758cf305ce0bac1578c9f19fa0a3424c8b3880b3001402c8cbb199a096463f4059a16a095c12d8c84807713348144037800a333c12a8c9680131c4c0f5400799ea00640028cc70002342403487390e6e0b9c39a82eb001230cc0da8031000e337c02e8059006e018c6ae82b1051643444838aa90fae40d474d8d5b00d614cc2c08d59007634f433986151d9501ae3998aa7000a331c01885350ab2154c8508d1f1aae0e842ea8d3d0ce62a8a031ccdf000a331c0188d09036a1cdc173873505d622342c28cab055e0a24381870d1bee356a02cc069000200240038cdf000a34246638c33036a0b9c175833f1aba01644468cab055e415a02cc0011a1201a4004800719be00146638c33036a0cfc6ae87350e6609ac39c873502fe19747f84007803200146638c33006234240da87390e6e1ccc39a815b000e32ac02c80830f46400c81a826b1d3634f46ad80631772430409d4063800a331c2ac85531a3e4c946ab4059986609bc69e803b87563522003c15b000a331c61980311a1206d40a882e105d6001c4468bb91aba14d46a4803b074a0eac68f8d3d0ab2155478b827b1ab61c9c6ab8d5904ae3a6c33f89410ad616ec8c7403b9a1235240028cc705c20bac01d8d1f0ab209ec6ad872704ae2d4a01dc005198e06d4752812b191d001e0028cc7186600c468481b50e6634bc02f803701161e8c3d09003206a429474d8d5b000e347c2a485b902e6118c127860f1a921c348b18d5c800f00640ad8005198e342439c873705c21ccc17590490ab209e464785330d9209542c384631aba001c6a440378e661cd413580888013001466380011a1201a417082eb04de34f409b813104f2323c6558255006e407c00440379a9232ac26984d7173e34bc2548497169d002666f81a900750006004806b00d200041378cf48057017c1cc84c080130004034802b006e334c004813d1849002602c8021001206e467e8cf3075e466c43190a51d5e407c67740598e2a3c3201bc02102a2002439a8569035a04f461288b10e361c5467d8cfd19e619fc1d7890f158616644328863234e18f401b87f70c3a33e201bd0a50e7205b432d8cef219e14542bf80d4805701a41378000804300141378cb88013001439a8008800301a4002873502320004004c53d0a6e064c65c91e519910006000806900de01ac03a80b10232018c010800900ba0a14002802b0f72218c43590a5223e00dc2cd8cce806f017400287350e2a00dc382848f0a2a166c65f402b823201a4037806b00ea02c400080630042002401588650f7100ae0518059023201a4037806b00ea02c40008063004200242b48153206a00ac8d340a380d201bc035807501620464000806300420024149856905761ccc39a897112d616644a8886305ea0ca431e880b0fee019e7de8f3680b301a4037806b00ea02c408c800100c60084004828f052615a415d872d0e661cd433f86d10b322f945f388630e3618f46b58ba10fee082417a90ad065100ae034806f00d601d405881190002018c01080090e6a2b0c2b480050e5a1664431886b0c7a447c3fb861d038a3504665803102e6215402c82f7005500261428063000a1ccc39a8cb719b6338c66981510a7a191c0338563019a002402f886519b200dc67380a3234e16ec67086690f01028e39a867f0da2339438d8be480c700140d981b9196d00860008119016201a4035806f00ea00140108ccb19c614f402e80c48043000408c80b100d2001439987350ac6028c02e8063230a008431e8cb9001a333c43186470e2a473c3be86691991028e08c8001016201bc66d806700b604cc64e4067800a32dc01885630c8e028a031c563000a1cd402e91850c7a218c913802119720034666864723ca473c66440218a7a0312000c13d023202c4034806b00de01d4002872d184a30b46118c37184215a4323853d035a033420f886510c630ac81a863d10ea018c60d8079004202b40cf800100ce05cc42a8c1f111a30ec0c6812f0321063617b800902a60634149823f03ce3bec31241e78b8216ec1a8419f800a30840d68569019a219481a802100f214f43af812f840e438a01bc7151bf900860028c210e7213642668733183200dc0b88855186a075433480210c0d018e10680630ebd0466035811900d601bc0028cc719be06ac4dd80b180d602c203ac07519ea33c45b38075025e33d40028cb919a606b455f412f99ea001465c853d19a606b42b4871b0e2a166467d8cfd10ca218c81a863d08c244ac641812f193d01d639987350cba1df438d8715027a1a4c03a4193800a14f429c8ccc80eb1cd40cf8b4b0c76081c03a8193185630b42108c1a833f001439c87350b0218dc10380b100ea064c61d8c211836308c2b2853d00c606b41364193832614f401881b903ce218c0cf863d0fee336a0f3c7b90b321594673419f90c621ac31e911f0fee01646324193800a32dc6668ccf03661fdc85d922680eb00146638cdf1aba31c42b98063186606ac03a40b1816234f46a483ab023304f461940b1827a026e6f883ad075e34ea037c069013601bc32e8eac80df01bc6788c6702321084677409b80d6) (ReplayFast.packedGroup 6 0x1cdc3999003206a00bc1a791ef02e6118c12786c90aa634c407385d70bb633bc695806f8ce62f8201dc53d0e6e134c39984d7185630e476190f7049e21948019035005e0d3c8f784630d92183c2a9870d186a129c61d85db092a2f6a010c1b7004200ea02fc865233634dc3868cc080773a941b54021836e3a946eb853d1d8643dc1278865200600bc231813726ae1cdc3998c9518821b2441f85531921003600284d909a6133426b8cbb197a42442b38021001a017c610803b1971017e0dd9202807714ec00293570e0e310c665864701d900ce80f800880570024003802b0002001c0048033000a00ec66281b7203e162c696856716a20e4c4378d3b00be40d44328b571a9a3c5c679405f9a5a162c5a88005198a136426984cd09ae05c49ab9214807700cc00283af072e0ea480f8cbf185634ac0db91991a6200ec699856316ae219481a817126ae313201dcf1719dd00ce80f8b348057407c5784009800e0004034800505da0b841758009005600ec04d806f010e017c0458c21186230e41d18c290ab24124019874904f2307461a8c1904060222045c00505da136417084d3099a0bac26b83af074e33146a78d1d0ab24124019874904f232346a58203242a022612a81d91505021e68383af184d01be5da8c2280bf001417582e10d1e09ec00482e700de30846188257072e017c615888d055e307c1448a8e80df001417582e10d1e09ec00483af07363314696803100da3a6c04487cb111a18f427d8ca88077001c00080050e6a0024561873315820b841758abb1556138c01d8a9104f61a3c776403b800e000439a800915861ccc56082e705d600ec54e82b10d9a0cc201dc24f000e00040048733158200ec071823f057a1fcc07e8f00807701a40008007001200143998ac105d60b8413c8a9100b21a3c17384d7099a00ec1588a9d0e6a2b0c18b8abb1556138c15e83b6805700ac034808b0cba19cc334800705da136417384cd00de2c1c02392bd026e08b40438231017a1062037c0690002001c004800505c20bac0988137116201bc13c870d00b22a42004c0050146002465d40a3800a06dc0d88cb6811704c40008005000e087403482e105ce1ccc39a82eb055e028c54e8ac1158601bc55586cd011642e417a827b116e2a443cf82bd0e7d028e000800705ce0bac1578005043a0b8409b827919d633cc6698c83193e2a5c25b8569070101d6269873509ae01d2045c4d30e6a135c38680759bfa063a037c73515860b9c17582af153a134c26b84ab16822ae201dc70d0c1e43bc242402b9dd201a2004c1b7035a3352003c00100d2001c004866f005616d438c803b026e0162036cd0704ae353a035cd3504ae340a01dc007001201a4337802b0b6a1c6426684d70076153c02390db236d00ee175800700d20024337802b0b6a1c4c17380010e3201ac158800505c209ec26984cd0e6a135c241803b15262d9459b806d0432129c5ae8b430db20b04688406d89ae1334241800505d60b8413d84d90e661cd4037806c80770bac17382b1000a0b8413d85d100ea02242368d0f19ca00ec6b8408985d60b9c1588d0719ba00ec6a8407585d60b9c1588d0119ae00ec693406f96be2d8c2e98b5904d6104a036c4d7099a120c00282eb05c209ec6a58d0b1a42358c6648ce108da06a4549406b85d6136426982e7099a135c2be935725e60acc096902a8057001c03480090cde000400282e1099a1ccc17584d70056309c6108c310b6a037c38c8c3b04f630e412b805f0afa472c2d88c350a9e120c614846d067a2d8a02fcc3b000a308461382e705d6308c158803b83524622015c007001201a4000866f0b6a037c38c803b086601ac0158b4b07560e8436d8d1c8057001417582e104f6136426684d700be00ac36d82190906104c03681b50356407c66a406d8e662af45608f01156a174c6b1405f800a0bac170827b1a0e353c0da838c8057135c26984a7000a0bac170827b005606d45488ab904ae35c424a8d348057135c26984a700563444681805f0f2100ae00282eb05c209ec231802b1a1e11c42368c851a020144933402b8e6606d478093e11ae200ac69a406b800a0bac170827b09b2134c266873309ae33146668ccf075601ac253909100be12543c88b4f0d2a2f6a035c433000a136426684d70db608642418cbd0ba2104c66483e9179100ee00287330e6a00ec135800c807719bc06f80310076153c36d87ad0b6215f4036806b036a06ac66a406d8e661cd41358b4a80d70bac173857d0562135c26984a70e6a2b0c1b48ab9153a1b640c08d511a22339c0ba936e807700ec3998735036a01761358d04807719bc2da8719000a0bac170827b0e661cd4036826b1a76350c9d98d1a8013001c00487330e6e01a4000806b00c6133426b805d00de153c2418cf319f600ec6128ced08da0e945a6406d89ae133424187331a1e01b4780406f8e2601ac17382eb00de056c158815b19d64bbc23e406f80321cdc39c87130e6601ac03184d309ae36ac29984a70afa00ec06a92ef15290176034800109ae1ccc39b806b00c6133402e854f090616d43368cf319f633c401d8ced184a11b41d58b4c80db341c68083a5184d017600c87390e6e0172035c019000a1ce439b82e105d609ec943871900bb01746d585330b6a19b45a5806d06d230aa02ec5290b65)))) (q (q (ReplayFast.packedGroup 6 0x35439240c585960312151c4eb0545046639b8118844b0e641124205873e0812241c12326ed09663ba825884470c8c1114019802a0062022c3010089101627886b881db101407642e185c2164223fc5ef24b5077617b81dc852f0b8c14b447d85fe4d7a062c31f0189118618692ba86cb0d94609444585c64f1a217c1ef2781026e165809a84c300141304421859e49f220fc4f720e2074c0cf43f389ee067c3b643ef8d5e4aaa1f6c0fd055d0fa6183886d0c0602f488c829b246d0f863b991f287bb1f1440543c38eea4b4a1e0c6af060e03f483f92430912225415743bb89c6272216ac1c9270d083e18684c3085e083c41b82d524a10ede25d850087374a5442643978e664dfa1cac32305dd0e4e1878ec916e90e46366826a84df0c14137438d847207ea14cc15b02b24c7409e82988717137c2814383860e13d423f4381826e0aba1bfd397056d0dd60658619086e38721b5c4e303290da6166924c86a312cc0f1434f85820caa141c2cd05050cfe09584ac867b0af4176c2f524b21d02175c4e325d90b9e9aa9347224d0b1e27185008573138c94442af89ea0f0212dc25b1c6d0ab617d87fc8533056c0ac8e8f05323c72151c44724c50a863ae86450a050a4e1498d82853f3a3477881ab1b450a4e0d78e6e851f3a046cc81ab1dcd0a2e15e82d2850f4b4c05f4283824622ca139c4f726f509be11783c284db1e0c802426b857a4e3a12cc5e504b21dbc26384d1200a0b7c2e5425985b60b9480284cb0b95095604687b684631bec0ba42238c5e1dc210ec6bd1d61086621c843d148508363fd89d713be174c4f140878452021c1114209844a36ba0fbc43514dd07ae01581530aee0f120f3c49119864b6a0ecc241059209f20e9c1d11c01071627a80ef028d06c6270830f0bb606520d6c3e10fc10066011801d0031067e37d86f50055065617a928a8327137c3cd908c832312cc22a84ff031f09cc23d418d821a06067e18fb482ff141c1f9417589ee1da20b9c4f5228e45340b6939a8127024c048802882e31d44263876d1fca0222036c52305960904292851b00d905b61829383268a40142f6802a82af15fc80285c3005d054e2e18581005504ee3769068825f0bd491d412d89be140208cc2eb0e660b8400282790d9104063df84fe81eb013473c836d0ab21d52076c5c5014a0f7200cc01901e9039e00c8f0281bf006491240d580321a8a066c0190ea5031600c93388163006492f40af80324a0a051c0192501028600c8e248137006496f408d80324972045c0190141022600c916c810f00648d2406f803242fa036c019248101ae00c91a280d300649154065803248ca02fc01922e5017600c916a80b300642f9403f803245a201dc019020100de00c90d480670064844402f803241f2015c0190a6500a600c8028804313dc3758768801b01cc42040098a7a3fcc74a400789c6173a000c019005e0084006802b0012056c003858b000201a439c873709a6135c019803b03261c9c2c3901d282214cc254803f0aaa159c02c8037194234346858969228a201a02cc5670b16001439a80af1fd6190432e865b0b264c244318065214a06dc046403b8032056c39c87370ab22ee4860803b007f001468181b7197d00ee0028037197634340dc8ceb184e055c2148c68806f00140db81bb199632e461081570852318a019c00d0002001439b82e10e660bac0198559209209e4361403380561cd45f2802f0012001c00080050e6e0b8426982e705d6135c13d8b5300b2407c66084a717b200dc1598032806f1cd45f2858b000a136426984cd09ae01ec09693091faa074c30a862317be2cac11782150d3e35e4214909080672dfc36c82bf1a2100be004901f00320084006802b0012056c0038001000a1ce426c873709a6133426b802f2122159c01980370076161c299885d0a6a016487b8863214a25a48d68c9b025a308201dc4d709b2001426984cd212200cc2538ab8806f0024010802f09ae136400284d3099a42440198001000e0034015858b05c20bac01b86cd094e2f645a793f50e4d00de004802f000a0004006802b02b61ce417082eb199e161c42e827b152100ce002848f092a125c66782ad193500be000800d0056001417082eb005e412413c8a9100320004004802b0e6e1ce40ad800d005e1564299904909ae134c2c384a7004200cc01b8495157100de6818255191100ce01b8d10805f0004003853d004200ac017806b00b2159c87b886310d6429488f8969006604ac650403384ae465c658812d187100be00282eb05c2000413d802b15210086006802b000e000400282e105d63314683853d036e00cc69690f710ca40d474a8c8d209209ec0368a90801b00ac0048007000201a40068d1d203e0014662803f1a0e06dc29e87370e6634b476190f7049e01b44329003206a00bc1a791ef08c61b242a98d4b01ce175c2ed8cf300de34ea006c02b0012001c00080690066003429e80211a02345c0db856721ee2194431886b206a429488f8e9512d2465c6438ca3025a30a2010c53d0e661cd40108d030ace00ec0dc8ceb184e1c1c686805f0b26191c02e405f8ace21944319003214a20544b48c85025a328201dc5670a7a480c87b8195184e218c642812d214a0232010c53d0e6e134c39a84d7036e375c010803b240634d402f803f0a7a) (q (ReplayFast.packedGroup 6 0x56c2408335066e112c7ac83630eea3d7a0adc56309ee10c424082890ee64e248a6914700421ab42e1815b0ca61132144c337066a158c21884811a2a14d44ab830f09a6043425686ff0df61594979813d1df23d04144894a8acb13d4183815707960f1c19d844d04b2057a2b1c4f708be0474254443188621bac2a684ac886313dc1c0854d095212b426a84308a9b0484216846782560aba218c73309ee13d426d845d060e0f0c37d806b0862153420484670795153615780fb0d8e17f42ac92c88703024421683808863119c1e6442d816e02ec01441578ec2055a19dc54d0a96121a19cc9b1131a137c25989ad1332256421889a9087a0cec21686110f1624ba0bfc12f11e60ce447d830720fe17341f0849513560f040bf897c867323cc09788fb060e41fc2e685650ac60f044a9817f866a0ce4270844302fe48722b2c49511d5158e24a84d989b223aa2a9c4b50a0e21222a4c4e1116a10ae41884b486770cbc419842a825f1cbc271833906761f84405812f1195151e4cb84b31311016622380588a7b237425988d88a77140c067c0cf0eb90146028904920b2121a29cc77900be1bbc98945379cf2121a289c62b04610fb6399840f07d9087627a821c886313dc19b83390eee44d4010892f061e184406584310f3a0532215c337067210aa284c62b00410fd647185130a120cd419c88d509c210d429b83f5055d14de27083350676038c07e8ec111b1142647d85370a12238a29bc4e309d225da29ac4df09c225ca284c72f0a11144e28988e311f60ce419d872f09c61e3c42782c68a27144c4714533859a14c611d87c48a27232c29985350a7214dc1838335067626144d584df025a14c44278773034e144c8a645398e6214dc4c284df0a1114de1838335067612bc99687790d1e262426f83850a0114ce2998535878223ca299c4d9066a0cec48088f311b21dcc26f812d229a213c3478e7a89b310f426c4531935e0f0c4d34481860e13d407a82af00a212041b68555090d142619d83391c550fd6056850907e90d8e1b188ce885b0c64216443b819e449a1b1c43b11d500ee01d802906c61212294c6bd10d9145624c875a89b30cdc19c84d8885b032c21645138d1e11da27dc241059244a221bc4371e1110b619b8339085a053227cc79f0b2913667d686151069134e19d8339098a1f240a544cd85ea45e220fc5d303290fce24c833084f3235421b88ea84c31e7c097400d8b0a00320f4c1e904c10426874810905fe4d0c0f48278877b10d452a4387a6b21af493c42a39e9e37540d78f0683fb072416e824703fa122c0258028854309041de429f839208bc9b142998bf21dd48a3429386720cec3c7405986ae13ac07e91330546144c22d845900b202dc04985a1079d0a3e186908484b70bcc9eb42559b4a06bc77941eb85c63f9a0d4c8111062202c7de831109c60a841b5419f8c9a121a0c5c5d30315005e00b83f281ab005c06a4173802e107a0b6c01704a9024e00b809282a7005c0a9415f802e067a0adc01703d5055e00b815682b3005c0b64145802e05ca036c01700d9003e00b800e81cf005c07340df802e037a066c0170199031600b80c48163005c058409b802e026a046c0170119022600b808880df005c037406b802e01aa034c01700d1019600b806480bf005c02f405d802e017202cc01700b100fe00b803e8077005c01d4063802e2172019c017006500be00b802e8057005c0154029802e00a2012c1450ea1007e02990e6802f057c17f825b11f20a64464802502b622ec0ac84cd056e005c00f85311186018c161828f1d023c647068e51012a151c478869503523c3c1c38f130e26304478d425b860e057e14c88c9004a056c45d8159099a0adc0af88f10e32230c16182931d023c6409b825a82bf0564266815f22490a4e45d802502b60564147829f04ae0a4a151c2a309aa05f2266c299117605640ad8025027a3a2438f88f0853322ec0128298835322ec012815b02b23a0c77581a91e21130e17893d6898310e484244bf8cde19948a343a78baa0e9a107c43d0c32032c10793a4897713840f942718c3209c21d3c43d09c621f20d5cf6f0ade3e441d38dc682cf059c77b8e9d035636b2258cf051daa06ac6e9418b89d206520aec5dd249239fc0d98edc804b062c464802511fe4cac408883110163ef4188875d1f8623842718503019f108c9aa402582ba056c25884bb0c5e0c8c116801f004a033a0c5c18b11f112ee0c588f91192238425884bf0e6a12ea25fc30f11fe0bd4196880b1f7a138c0ca93d70eba191447444bb864608ec1818fe48963062c47c88c925322302193c4e309fa4232143cfc31f7a4d6c81f875a8317062c47088c9061e04e427a8307028e23c418382bb1192005c01282cf11860bc41938811106212ec3bc8473050d062e45d88e111920c3c0ad8017003e0564478865711860b0c1788327102220c425d910f096219940c544bb847623a41f4921d11a512c6183815b002e0564012877908e616ac9698d81017e0e02147c15b02b20a3a0dbc4f10ea905be12380e08107020c0da816e801306dc00444978dce0924159440f89ee115c2078aa080071c94001872a892b1abc973448b845e3f8a243c30727a1120e9ea8500873f08cc71d4135895a04d41e5439989ee120a06ac777256a0b3437686270c56) (ReplayFast.packedGroup 6 0xa7c22442598c5e096489a84c7240e1ba4371851100ba4baa28cd345011113fe27084b9068e13fc283c50707ed1446044940089db0c7c1668b3b09d905ae05c802882d305a40b583f489db071415980b9048e00a2269c1390e4d067e2c58719033d07e627a80fb0d620b3c9ee81f9055d03762698323060e1ccc96b8773095e45348a386a10d5a035c05880a121fa037412693d3055d13662bc83ca895f0c1c3b9914d26d2033435084ae89a71dcc9a28159270612be05886e9280103de22d80f6891717fc2f6802a86730bc419c446b80de4d042454401a1f221e21fac3f5080107c63178323045e07249a081f08863138c2818ffd10a5100e285841a838f071c201442983764d3a206c73720a5061619187350392446405e830304ca080c28f926d009e0612132c303017a446417782650405003e007864e8817003c3cb4407801e1e1a005c00f0015100e00788048803003c42143ff801e14621fac00f0f250e9e2fd80bd20c507767e3872f03ba42a216ac22f05a907fe05e81fe85f70bec1d343b385f21ff21d8cfbd25c507f603781fc872f188c21a8f5086c70b3c95b433986223edc896433786220bcc7db8f36866b138c19a4293886a188c9e54291887a18549e540df887a1032067c0cf05222994149829101be451c2f685ff0b9a4824526914d019e0a6453384f5060a1cd490e884f105a0e6c4f9832303920e5c01280b121da05b405680dd055d0a465328a6b01be0a445338a2f061e0bd43fe8a4d22324b1407e8a0914b20ade34a82b885230a4419b80ce8523138c06f80cf0e6a0c0c15b89f3064607241778a2f061e0bd41488a67087a4212148c1c9064618bc11792071fde4d04344858700de122a06fca65052229ac517830f13b6033c19c8a672666202c4088fc31062053490e8a4d01be0a4e3b98a6881bf28bc18789db14ce4ccc4088831101e21fc1488a6b060e033c8a385cd0bd60a4c4f98323087a0cbc32584df0c2210a452c876b01be03f42c282af08163df2149c29313b50ce61488a6b13b628bc17980cf0eea12bc52684e1086a1432148ca6513b628bc18780cf09c640645338291066f1ddc534429189c6276c1488a4d066b214c170cffd09690a4606782b713e628bc18789db09c64064533913509a2131c31782f32666065428682911016173421984391f86104c33a8a3f029a0ecc2f042b7a53228ba149c48d14cd0a4618793330a1a202c211927e819f29b406780d113e506f618e87311f863ef414882a88313072418f887725e249b4170819b00dd033e5328a6d019e28bc15b8a6b05260c7450482f1065a2044418833514ce1e0c90e8a4d07d228bc15b8a6b05260cd411d89db063a282451782f1065a2044418880b1f7a20343f287f1101e1f7c7e1875d056e29ac149833514ce487452682e7031227041618163037a190c3239113210a14141e0846b14b10cd63bc8a6885270c7450482f1065a20444188a6505e20a4c8a385f7149a0cce27084b4856f28245178a6502fb0c74178832d10163ef43ae8fc326aa108c1a040f781ee05f2067ca6514da033c5358733056e299c517833313b621dc9628a1d149a4874426885724324e52199ca6d019e29ac517831d266620343f28a6909ea0bfc16793dd0b9a03ec32b9235028d0ade0678a6b25d229a20d4c1a92655033e18e8a2f06824cac4058fc31f7a033a149cfb914cd0a26358830103b109e627680330e9905fe3769117099e05fc87f90fd0c56189c02e92eb005505fe12491be82e34c447cd86b1059e0174377872482b71ccc8e08f9b06021ac426484c70be217940b8808905c61a343b4862b00b9054e167849125b61adc2ae8725264e02240f3862708fe26fa0a2c6ef0dca00aa097c45d251d03b63138258817717fc3aa40a58dfe088a007c00f11c501ae0528028805f4ccc298880a801f04bc47d88f31196003c0bf83f5005e14f446c84b9119e0ddc02f84d8805f003c0bf83f50a7a0c4439888d909be134c149810d115e0ccc256400f92020fd4097817f0672003c0ad40178ee600848a385810289003e29e800f060e13d427b806b01760ddc00b87750bca01748a6802f08ba427425580ed08cd005e27b82790bfa17ac015801702be11743a384ab049615320a2c3070ee60084066805f0b86051205dc06b017613dc3ba85e50be245340af81750b02054c81186830a2102ee05d800f04f102ee0358307078617f42f580bb002f057c00b81750646160431c40bb8ee64eaa035c00f228e1dcc3ba8279275613dc27a873306ee0de405d806b083509e619a8535089a09e468c85030526213a05dd1470eea121c27a833507ae0f6407381c507fe02f421680bb228204748aa86ff02be0cec1e7813d25e608ec15b8923087a3c7a0e2c307055e071407c8028801f0c1c240805106b60ec400791470ee6151c27b837905120f6420181c500510a2627a8733083201ae26d845f0859003e02884810802003c3b987470a8e13dc1bb806a801f39e415784810bd61004028835909ea4534007828909ee0ddc84e802a851301441d9854702721ca20adc30702b6151c3b9914d228e0a24240840722b203342d186e90e5204f41e64289866a0cdc7af415b82b60a24028c30700a2456429b82ae851310c418382890786056c19a833706c63d62218c30705120f0c0ad844e8513))) (q (ReplayFast.packedGroup 6 0x94600f80011d32094414d92cd00f213242638077021a02cc52a921f109a12d214dce990d9a42e445a88b710621e7c99584b514a9094600f80011d32094404d839684a3000412886cd259a01e403b810d04cb28ac50a843503e509465158a15062e484425a4211886a292a059c31105ea4d6c95887c105763f1c175868f014f1c9c39285ab0f0100b65168a37211a280200fc001003e0524016408581662a82016c01f00023a6424793ab005a1404426884f10ae3f0c7e3879f14fe4d6c0308fbd224e28d42b68a7c803f007c181808509de041c55080fd255615640a380b50ac6029c8778685259a03840b540a7820e0c0c27780fd028e02d42b192ab1d5601e4355809306f24b340408f0b027d02160008e9914fe021453e8a5305c207ba042c0011d32029c1bc80790992131c90f884d0109029e00080a70d9a4b344008078814f3a643ad88b510620216281843514a501e618180fb1d5615ca03bc4c91d6d007e181801f00f201dc27780fd155d01de06080011d32021406080011d32029c0f2807726a907fe7e38a7d03df283c8468a5e814f007c1bb80790182000474c830301f63aac0b58147014e034c05484c9098e07947c19355243e1b343e3889d095622d409991270c2207bc3478a7d05d628d20f7c12f04fa09fc222817903de07a62e5802a83cb28e452b84352749007e06080011d32007c04281499542041c059d009255502169d5802d8a0221347e1939d26aa28e200fc0c10606007c0168aa109de03f408392ab028e43bc05a8563095900b601686cd095a04340a4807794be1f047e38a7d211a283a016cf8314fd007e060877f00020c0c01680b5017205047558563012600a4256813f00ee0b240428aa12556007c9b58579079a057421989b907764e92042c0b906064edc2db80750e06147c122836d05020f1c0f4843306124e8a03ac51b0af20db41e5402da1d203ec0a384c9098e12a42538123026204cc2db868104fe091411984d8800300042b8886d0c06482488c80bd06061e0c016915b0ce60a6c0ff402d805a48243c1886d0c0602f4279837906ee111c20c841707b20f5c1ad8063005204748aa402d90da482488c802d0f061c3419f402d90da180c88c80bd005a41248b092c909a20d4a016c603223202f42798447074e106426a83528003094488c80bd09e60f7c18181d524a60f9407c8137025603bc153807500fe0de4000802d050602143c082d50bf60c940599155083610648ac866d09a502ce3c085fb05aa1b9438982650b7236040f28d8e810b07541ef80bd24a60f9488c8137025601d412880f901de0a9c03f8379005a0dec279830301321b94042821303920b547f1842f040502668aa8725209210542d0841a810b128424f86e508fe00ac0b2872b0ab6059c2dc402d8efe4eac2e08dd31e9a39ac6fa8f05005a06bc04280990f4a02ca03ac0bd04a2446407c80ef054e04ac09b92c5095a02042c3807523721b9488d8213042200046f2830320623f8a108d119025612b42c386e5042646e409b80f9017a0c0c6f281c90422080a109c6010bde00aa03ad119025612b436683e5080601d49d58501109a3ef43ad8a7e80eb4b141f2860f223204ac2568251026e02f407c80ef054e02042c380750df2084a153c59b0051084e05e830301020a9c1558211252200ac30083590abe169c91b4075a23204ac25680ef026e03e49628251017a0c0c88d80750a1607249a582ef00520204109821103f5142e9628a3507ca297c53e8a0f13f2486c846440389c6137c530425184a217141f44251a58a446412880790b8a494c07c813701de1e0401483d900f2029c2e280bd09e60c0c201850a885f113c21744039f52100a285c0d303f608540b389cb077648844e24251a23204ac06085bd07ca04dc25686cd0b8a1e042858251006a3e0c52445c585aa034a285c50b01a517069d58a3514fa138c9ce45bda2324b1407c813701a60b543c082110a17072488c81370256030405e83030b7a07ea108c2110a160f2a2dec21524a6059c25692e5139516e64e589b3137226ec1dd862308724f2a214c429054516d6358886c8b67113c2d8c41524161062287c07909590d96181915906c9001600292fc87b702ac8aa83db028908167bd82050a1e3d622d4c5a30b5200aa2d6c6e50e1a16622d0c5fb089d11fe2e3847e8b3700dc8494593890e17fc2f681450b2600aa021c043055d166624584868b27117434640238046117c769459181f60abc05a8eab017200a439988770ad616448a3858f0f0516467de8fc30bda07d401f819d05cd163e7de8fc3045e0b9c8e2834c8b1b0b541f4426184c222a22c5c4e109be2faa2b1c1210ac5161634a8eec8aff04ac2b9c14702d702d40b5426f8606072418f840d04de1e0c8a691470bfe1b1a137c5f904de121c2ad86c68ae311cc1f4456f815607122b6cfbd0eb63f0c7da82eb2716133433f853f2432002a2b5d14d090e17e43c14569839208bc0fd4567857a1a54176446b845e072427b83230c5e088c37a86fb08d51596317878a8ac70474014455d8866145c0498379078d136626c8702872f27ac18c80cb072d151e4f58a2b146e28b4500908d019610d41e88ff6802f1bac00b84ac8a7b0af44db439793d628e41cb8a2a81bb13d406e43fd8c220ff229bc30523e514d63bc83050bf2) (q (ReplayFast.packedGroup 6 0x864511815502f5060639a81c9072902f605e8603082d05ee73384ad1f1a0a5480f8efe8287100c280810183fe213a053c303005205ac05340b9860605ac01b80a781f2051a04cca23146a297c507856714f901ce962806f2756082a037c00100de46e4091828303ee06647ec406f80021bac27b8303017211ac3bb80d30a120084115862705ca029c0378099030201ca04cc0992232112a053c7770dd64b342d581f702661ca2039c00101721ddc11582e50042189c3088509060611ac06982990dd613dc03784ad095607dc039845d002243342d287290e420aec34792530806151c1b380a703560bb450b406f8606048408e816b124e46bc9c480ab00de00ac2b1817b040502e600086eb020202e4227844d259a446409581f682031bac27b8303262203ec75592c506c60604090813100f205ac26484cb094e050c1bb802b039a0154057907080ab034c08080ab00aa158a0a1c18106ca050a0c0c2cf01f61bac25692a503ed050e7558121026201e40b58e71028502e600086eb01724b340fb815508060434095911904ca084c16981811015084e109853d1369084e16182c113fd0406119838c8173000437584f70e6a02e427980bd223204ac8aa85b08173000418180b906ce050c0808121023a15fa080d3b70432000437584f70606005c25684ab03ee029c80f837b08ba117c080824d1f1a3e3c7338eff04260a543c5828482871bac27b84c90996050c03b84a7024204742b18927006e1e2c98a40b98dd613dc1818013002203e405c81c503ee051c09984c9094e408c3e985250a361b24393428d9432286c1a38a168203145c20181010a06213c42b8fc70f3e00b49c584cd0ba6288415e8a0c850b285411889e884df28d4128c9f90463032c9ce42138e6a1d9494882ef03924452105c78508a2145c7c740998dd601dc225844f017a494c3bb809883ef1bac27b8735060601dc255915500f2117422f816b028e03e4014803701564804069877105de088414187ea830b480406987710c66417c2458fe282ab048408e816b08cd052619d91b0803713d403c812100363aac07d84f706061bd437d81570916039c8a381cd0ec6172c9da84d5027e12a40498eda81b717b406d8486803f13dc0ba801f0edd02ce11c8f2c80cf381c27b830309e602f488c92c501f203bc0958067064644c431881850eda18040af40679c0e13dc39a80d3054e019c17280b30ece4b348aa85b2816705d411886f504263f3a033c76d0ede446c705401f85c61a02000c00100ce295c2708a39003e29fc0fc8473142629ec178809d88861432033c001003e027403383ef0ad61a9c083831101fa021415780b50ac6294c2a490b90eba1b343089155095a0ddc019848b249d01d62708a5280cf007c033847300024edc04e807502aa000404e93b7003e019c239807503aa07e418180b30392052409182cd23720a0c18f84ed22aa162424b80b50156122c10a820083ab13d437785ad02b10556281921d03ed05261488a2102aa2832059c291052627da03ac29114a1019e00f8001276e02742b58067275601d4529814904de02ca0a4ca23141e055425a407589ea1aa407d8079002204849668379012204fc03a82c90e05019e00093b7013a007c0a481d5144609bc4fc93b70a02019c42641d58a02283c0aac2f10325052604e831100024edc085836f0a02213400f84f500f2048407d86cd013a05240aa82c9056a01c409f4155813a007c2c880d113d1052614290b30b1e02ce06889f8813b000451584e1003e28d423992211465007e000809d0166007c52b8a49087e05245098a8114c612e4193401f8166027400f800103aa052474c815514aa2844523843f098505560aa81bda372407c141415582aa04040de82f52582064c281843f147a4234501419386222134409885682ab0bd41888501076e05540c941e582d608020c9ca1b032627fa0eac0b3013a000474c8a371452280451582f9087e140c4278fc7005a071e95687408167027400f80011d3248e40598a391502298c52482f509721b120aad219109902ce000801f013a48e41b2844b014e02cc04d8368814f298452a8a47068e12e405340b3803e000404e923906ca112c0598e990a8204040aa81bd943612e450b415585ea03ec96092ed02aa10fc1a04155947a11b423884351c85040652584b9147502ce04e8001003e48e474c8a2d145228ac18e84b9087e0404909810d0d9a03ec16784ad00ee04fc0398078814f10fc7b0409d803e000474c8303013a13bc0839239154203f49558147068a1a3c05680b50ac6029c0aa92ed0166229c2158a5682ab3a642a98a5481670c4417a92ed113a22a47de879f21720cac36682bb095a0ed409f40a79d3228dc5008a2b05f20b843a0409d80023a6404e8a8114ae298c05383091425029e04e8a3915020bd4000801f1d32079405380cb144e026c4fe40a794720c3c52b84b510ae1e7c1a789ca813b007c0008e9903aa094414d8311013a295450882f1014e0cac16189c8814f10ac408409d9d320a6c1558311013a0b349d380a6813b0a6c1558e9906620bd418880b3067e4b0414686d10dae0bac9c5832b10b214fc40585bb1f8606f49aa8155041602740e3433f9432286c4ff830985c24232155c6cd0de642e445b879f066228441458a2485373a6451582e10059) (ReplayFast.packedGroup 6 0x75c3f8825c807713ac01d41d78e5e202c40682a91f8e075a123c11b26e1055e1018156802b005400881288407091c10183a4848f0e741d483ab1b69055e9fb8dc2825f03445dd40ed8bee1dd407683c304f20b6c315876b0af219d2079c24701e63f32046c77501da05b404640db86024f7413640898ee64da41f086af26ca0b7416d90790bd60224015876b0aee1c8205cc32309ee055c3b886330c62036c01f85fd025e02e20abc30709ea1bd437d81570172074c2fe80da80870c1c27a911100850c6e1ee832a80cb0b349ff806526d90236076877504f200cc2f8808d00b9057e3ba851302bd08ce0768775063643fc37e823285cf0ec4173442b86424de20e5c321209e072c949877081ff110496540f181e203fc014435b8ee63e6c35882cf0bda0d6c39244299cb61652046c08d0a8505de0bb802888370f4430a8436882b1ddc88b418985fa0622207c30d069d103636c826a87eb0bcc9f843a59ec63e2c1d28dc484134f7c0d2820887d30f3c2bd83c687cf0aec2664181860606021efcb2f166200e4576431b8eea03b418d816d8a3605b2119c6f7011a0174119416d8c5605b20e7c1cf00510c4e076831308924d141ad84c70d421da4315802a87af1ddc31792b5258d0ed62638222875f2dd457a429b886a0a6a1c6c1cf07290db634782ea856327ec4fc92e913ed09ee17482df04f9068e05683e70719049e5db8b7880cb17c42f28064824b1ca415982b10b3e068a082c6f3063e0bfc165806d04824c441b68127054a00ac09280c526620414014827b039e00121d3c2f305e2273a1d1c65101cd0a0601f8280873311748df4397a7ce28da173cfbd1f864d6c173810d25a10e5618f90c2871b43d41574387868a40321b6c2cb1d750d9e30c82fa86cb41bc40490ec8157110c4fb4037806e02aa1afc301070d09d639a840e800b09d4002435b8ee6146206ec25901b905c63bc8170825b12cc09641538eee054a084c11d0a99020e1748108806300c40414359859e195a1a9d2e10a6909663b98258867f0004067415b8ee6056a19dc7770a1105fe3ba817e80db0c7c036419189be0642198c30f25610c1618285f90ea90c9e00089d682bf1dd40768301063600fc264874f0be201740af928e86370c0401f8750861310f421a8ba485db174c9c542e185e22162105c6f304150b660688baa85a30d2c1a483f4852b0c3414a42ab8f3e0a4a153c10d07710a8e3b9802085370c640ff42958bb60daa149c30d266508ce18086bb0e9d061e21a8a2a809f4c4435a802a8087061c027804b055d01060208042842f085c1194249849200aa148d08b13f1095612a8f1c851f0da46f241b983723a3a0fbc4e103ed0a360b5814101c10a1653c912d150109be91089fc84cb29ec2218a56804b1ccc8a384f5004907f62ce8dd4804b0094245419b8492066c0fe42338e6a0b62039c61f00e508ae2a791b080e701cc31c41cd85d2073415986f9005502061bc808082df05ac0a0812502dd011e1e2804707990806100846d08de04dc72342019ece04dc2388e42808f011c9f541b3854610a46d681b31ded04d61bb81350e5107ee100855703f5049e0cc81271165085e26b868b05dd02ae014816b0155084e27184e11661082e0a293912521080e1d783a31b6107fe06593a283ef110c18d41e987360cba0f2c43d1465068627b9134830b040c80a417b9f86422c4f84179886a295a0b9c6610b3e07a20a1c457094e01f489b41018af612b206dc4f101cd02ee21e8a0c817302c40b940af88722912052c4391405026627b80a480f3115c27b86eb04e61ddc03c8174810b12ac03cc4a70242249a00dc35f0795003618286ad01750006181800109ee006c22b84ef020e0f9455080fd073202140a380b50ac609cc89b84a9001a0de409f807905a101be7e1802280cf10f421a8a5080ab0bc4147401b800213dc181806f003638d437f8e07024613ec02a82990cba194420181010a024eac03b84ab259a117c05c81e480ab000400d84fb02460c8470386ff09ee38d403783030f0a036c0c293ab0432141442b879f00aa18e40e4840d0056122c19d84870ab64d8c10b82b505760b4c09e8d891371015609185810959006e03780010606006c14c846b146a29f494c89f88047422c4f5401f8342020200dc0230002007c02a801b030901560008023258a3aac00f84f500f203ec15780b509021574226806f275612040aa801b1ec205ec146401f8002008c962844d00de1e14033801f00aa01e4008837901220f341e3854f06d9015602a86fb1d5613dc18184c9099612a41bc816b0132072489880af02f2080c89f85550a96450c09e83ce813305ac18180d3047202643b782e5015649840144099a3b6187c039c1cd04010156966807700f1007e75580fb0606048403c816b099604cc098801f00aa12943b390af0799015627b876d05ca0c8c02a406780e6008e037800100460a642018098804701bc00084f70e6a050c03380db030a1bd437d815f09160cec24380630ab6008c1f4844c804713d418180bd079e008c048816b246d06160aa84f509ee0c0c96684ab22aa117422f816b017206142b7406780de0004201878500ce04040d5cfb30a05050e037800109ee1cd418193ab089e050c27a805101b602f49db802303564e440c0826e835701bc9d58143089e))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc86b90e9070a4eac10243bfa5aa4d421bcc2ff0e6a0904869838d01e2031c157824121a60bfc39a838d01e20de499f87850377455c0dd4379848208cc13ed34306f1039e9a0803f8c6618c4058803f275e039a008d33f04fa4ea40089024845349dc114851b275238541df43b5a76e1402075c8570f3e0ed40758b9c876b2bdc2ca8b7087570f149b0904287474d04316862907450e168ac92dc86f30bfc23e868104630ed40a34205828e105c26e850110ae1e7c1188379030e0814514437981d610bc5c8436f8c5e0c8c17f836f06f211f49989343028e401c1da437985d211149a090e927510dbe317832303b209fc13d83c924ee385475a435d84764cd219bd337045a18bc11d42318462081455f42ed8cb208b20ddc60b00ce11341068f94835f374c0d781bb204a15f47cc42d985b2033a175cedf14450b7e26f812d08aa0e1216cce5f1e66126479f42c58a0221347e1831d0216484c9aa935b093611aa112c5870959082651080df144906969ef8209034a089416242cb8d4a0282062c2a5018906e679a81b91b490ab617482df055906be78281af1ba50ab6943928c84db10f44e241cf839e4cd2128c1b31d52059a11ac43d14b908c685e89ba8457110c17641ff981a44145c541e5861a0a4c1f992ae828b10e45234101846a00aa01ec1bf080200e200fc0cf003e00f405581450202077e270829a830b2a040d889e4820306140b88100830b008416c4145946a02ac00f803d067e077c1ce4101a532295200fc0cf007a007c19f915709e648e417f810104da02ac010814504623aac16780fb028e02dc2b1813f01260cdc25c9299148d051627184df01a23032080c03d003e02ac010826d247248fc8ab84f305fe061475582cf01f603940a384b9016e158c09f809301a22e8200fc1010156007c19f81e4803f02ac01e810109f63aac0ef82ff09e6455c0a280fb01a6051c05b842d0ac607fc9d58eab003d07fe201825083bf057c0ef41e581a2422c7e1880b05262c6a0efc0d114fd06de17986c4820302ac08080d1178906160688bb2820300f40558101028b09d4874410182be48fc8ab84f305fe034c07293a11d5603ec27d8147016e10b42b1801f81260de400f92cc81cb0c6402bc0cb22a500863bb8020807b033c01e80ab00ae28cc072810103f208dc226806701a6032c70940e5815600f402b8a3301ca04061868001019605347e1880b0526413458c40e585fe1ac40db85fd0bd60514988802b059e0424080872680af02ac107803d01560394000805713a628ac0a4c2ad146d015e00082cf06321ac402b89d314560eac51c40e5815600f400082cb06021ac40db835922ae1fba02bc773241900f605580cf000208dc01e80570c161e1406cc20d1e71015e10e806706324edc0ff403d81f60bfc0678eab09e6455c0a380b7085a158c0a48785007a2a8480a840904323cb201ec7851cbe38e402b80cf000200f421981e508061acc36293ab259a02441bc813f079a08ac1e3403d81b20c64796840308124e8c79180c3007a03943d888ef080d0526000821d030a07940a489d9091a29720a4c43309be08c48ab82ff01f613cc0a380b70ac63aac216917707024b341bc813f02920f320c2c21d063200040c281df09be297a0efd08505e627820c2c001146612344e940ab93ce002e0ef800b015627ac17e80fb05d60764347818485d70cfc4f4910513f9072e34782d108ed02ae4fc81df001602ac4f54195896636a2055c33f05ea138c36284b313e2483c0e589e9061e4a845ba400b93f24a74005404985ea138c1aa400b93f2077c02489eb05ea138c4f8800b06aa033a005c9eb13fa2734005836913d1002e247800b05ea4b04175846509c61cbc995880b1f863ef43f09355084e449a005c30f05ea138c163939d03c6001c1b7810b109e064c03085d91f8e002c34882ea809327ac02486b702a60c3c2718341032a10cc05585cd13de492c10c42618eee09043768321024901264f584e3059e01243bb8021019e0d7425984b7165209841b6932686bb0c3c0f1810d022e0ee4224404993d60c3c17a84e306820cb40ca82b9086602ac40585cd0d1e27bc7e18fb5021a0ee476682cf0dd612b4393915500ee1064209804927f10ac6187908280430b3c19d920d0042189c0274253887e13fa0efc1df13f207e44fd41df93f2077c8fb9239019e094c9748153164244145994253a3ee014c5908b751f86202c23340538d6e0b3c94d8245247247dc17f92db0922014c1f093590782035c75493ee83bf27e40ef86410561077e4f889cd09be08dc07d82cf13f61ac41ac82af25ae0a242438161015a173473c81df0fc61fa43f28831101a140421b8253062a48649998b2680d7115c13a806b0d7d061618782b880d713dc39a8457030a3aac27790e9226600049ae84db06ba01aa235c4271c5511265758449163d0fee1fd8594882b13dc20a4467964a16545774437886e2c7222ec11703e51126179844789be1b1221bc59515d510d618092d2885f138c2ef43dd8eea212a1b3c44d030e3cb217dca5d13b20bec53042cb946e274c1b38a3283970b2c37681ca876312cc5b043ab8c2e175c43d43a989e2180c06d41db85e6076a19bc9d9066e298a1ceca7d13c20a5452942ed89fa0bb213cc0e3223109b63bc84f10aa1075e11f82f7101a) (ReplayFast.packedGroup 6 0x11c18781e3022e00d201fc0c7007e0c3c0db84b303fe40645109105180d031e06389e4818b03ec17f8241063e03140ec40c7a20a025c01a405b804e004407882cf00b603a49cf80c681d33aac07d82ff22ae13cc99f814704760402063c2f300db019c286405b802203c407d804f020a3aac16782ff017208ec4f282e7109a140c08c8066804f0044078923f01f6009c02780cf00da274c07484b300b62ec2036c3230e6a0b3c07d82ff048201b40ec93310595009e00880f1247e0b3c07a80cf004e08ec041884d109e3f0c7e38b75018e1f1450a4083825a28b2013c0cf1602020c18e9213220a078c366802715e903d64e980111d5603c416780fb05fe08ec07a8119a2ae13cc99f814702030b8c17480b7085a158c990813e81eb28ac0a48a3281e303ec27a82af06b2477c9ee40eb83c6045c4e840e98a0203664268fc32759035e2c581b6818f2f0401c8bc68173138c26f8b10812f12cc8828af8810f2c4c2598b1681072bf42598afe804f0434013407da44228e203dc3af15fd011e4ec89e1096612e416780cf008e2752027c2cf26221bac3c586330c6202c402793490e4d01ae33087190b4a167c15680690201017606f8a3280b7037c5d64047a6221bac3c5928501610046008805b008e040c9ac86bd1c1e4ec2023c01100b61ccc180805d01f60abc09e80c71c9e0b8c174824504864bd411d84bf07061aec034822d238a01c49ab842d008e19ac339914680c7018c58a405d84820b2402e405b80b628d2031c4b3161d0176073935280b7004407d830f00b604f494f868f01b1016e02d830f0d6600444f093ab08061434196880b1f8605340608dfb1d56024c9a58a5303620ef202dc42f14f9012e2148b90806b10bc57d4011946a0044164813302720bfc01a805b1d56012c10e82bb14fe297c26f82d324e6202c4088fbd1062449c211850280970abc05c815f26ba020c86b823b06460d740e7822705d2074402586330501016e008803509ea04e415782c90576033c02d805d01e2018c0358b7316f6137c09393e880c7018c1698811106204b45c4405d90964d641af87830cd20b8c17483a280b70abc164805b146a0aec067805d00c70fc45ba405d85a62044418812d1435016e19183dd26b21af41af823b09120ba4122804d082215548708086806b004401a805d00b628d415d82c900c6033c955868f061e0362031c06316f201ae8828bc480c70b4c4058fc316ea3ed45c983f31721016e127801100ba118c01a877f138e0bfc09c81330592081c6aa8dd31c9239ac02d80e90f6218f40318aa1255626fc1318f33206212c2031c705019e3e8c08b849d1f0247140cb8f0480bb004401a82bb00ba138c26f8c0880bb28d453f89e10d66096c42c842324e500fe27184df03fd00d60088139006a00fc87484ef00d500fe2018a3500220aec01a803f02720c3c02e878504764e4c30886b3065638e417d880d08e23f1c9768a7c80bb004415d8035007e0c3c27b83230e6a0bfc09c82c90c5e088c36686f50df6288c9d586b30a1a0cac9398433101603043fa829705de0a9405085a7079e26fc0318d9e807f0aec2018483146900d600882c90576033c51a8a230d6614b200ac2d316ea2a6a008c0fb007e03ec0088035055e11f41228015229a451c133805d00fa059a00ac011055e11f417482e3027e005410e81090902046427a8035074641ac33786730cba0eac116901f034a03ac9d583b4806b03ec01a803f807e004409f809700f60abc27a81090f0608ec23e80db011e0b8c17480d724ed01ee17f823b00f5025e17f8241018e0aba01ac0fb002204fc0868119002a08740908097086a12049f182af229a451c23e86bb0d52017417182e900d200d486b822c806b47142be803507962a746c981f2812f04fc00a821d02320bfc15784f5021211f407a906b05c60ba499b866f0ce619741e7822d203e069455f401582320bfc03d8015267e0b8c12282430706025c35d806882331ccc17f824121a60e3406381c481e3302c25991051711025e00a8129267e0ba41df4083a38a08948124011812e0bfc01f877f01f604fc008823b00f604844e38255204a146c2be81b90376060a03dc015267e0b8c12182048023271c07d813f00f6048401f877f012e0044874934309de020c22b906b05c609dc99b81a1204a01f62be807d03fa36b203ec07d0f863a7203ec1b50b3a3b72008c097007e1dfc07d813f00f604844e3807d05fe004407882e305d204640d091c5204a4ea42be93ab24e209fa0d0c2ed0365046610a8e1504a103c67d3868f14460c5451a80d9857229f203ec1af1e99004612a801105c6004481282e90c5a08a203dc0fb027e00fc3bf809705fe005499f82e305d2090c102812900f601f41df82510cb2197c934829d157d025e120831f05fe00fc3bf80fb1f4e11f49a19331267e046436081470d02455c1ca93750a56025c10f80d909ba1dfc33c84330a0621343e28a7e81cf0904869838d01e100fe1bc81a1064603ec15784f5027e11f417482450486039c01f823b077e057c0944205802a04a499f92d500f646aa0d0c1a106f20c8c3c280fb027e42bc08682050366407403d90250b065002102c26d077607cc55241a18c5e0c8c1bc82ff01f60dbc09f827d05d2090c1df812909ee0684111866f0ce619a4252901d24d2)) (q (ReplayFast.packedGroup 6 0xbcc6fd844714bd00be0178735009613dc37580a504e6115c0a1811d00750296017804b061e004406680c709c64064052856502060c3c99982b910161a540bd4103a53202aa052c011141a0adc52e404b861e0044066802f018e138c80c80cf0092040c0898059061e138c80c804902060354052852f00960d02052c0a508ba27fa089c30f0022033401780c709c640640678049020603f402dc30f06820ae4347805a82072974503852f2532286c88589f0818f284408180cf024e1654089880b018e100a093c6eb0eee15940ba83fd13f5044e17980270a19043e1c98a248207037c07e84f30b2a202c7e1852f1f6a289408682cd01e61bb4190813f056a0acc038810281bf0bcc031c40306aa2982017c0cd002200bc06780df00c603f480a92ab037a1a3c25e8731061e0bcc47b8a11144a0a2c11f82bd10162034154833110b23ef43f881c10386043c089862121720974368816880c7100c03140df805e033c066801114262a0427180df14c603f480a92ab037a1a3c19e8a2681bf0044509830f056d00be0668011005e037c0938059061e4ccc40588111f863ef441880690a8205142824127824e0044530817d140d049e398830f09be04b42598455109a4e7408584270fc1037e18782f314262a04271803f14c601642608a48807f0dc4096402f819a0c3c06f803f220a0824166802e81bf29ec06f8a80819b03340934129a69600a2066c469060e0c3c2578773046e033499986e910163f0c7da810d002e0b62093c3c108d20bcc0938a5d1f72298a093c46909be0c3c17993330a1a202c078843d14f5046e25981b682330c441db4103885a0b740a34101857e097207ac31d06322c9a032c06517f62fb406a8b8480cb09643bc8bef00ca2e1a079c11b01e5001e2ed889d010e001a078cfc31f7a10ea075c731096e0b12074c2cd023e04fa063c18d04e502e63768028812f0bc415840879f863ef4034c51526b5018e1878595101620447e18fbd106214ea014c2cd16760c7c123802880bb274c02e8a36807713ac26d83d90075013e21c89d4809710e450b4047896e291201fc63b046e1e0479d86230c2a27da013c43d14f100460138011001600f417f80fb007e13742718147080602b496d80b913c500fe031804b008e093c07d803d004e004400f848f00d2093c00f84b300160c64167804f052600fc4058a5d1f8609845ba8a1a809f12cc516404b808e093c01e80270022007c0058063253a12cc0254047809e011c1278011003e12cc07d803d004e123c4ec80698d6e47dc0a98068808f013c127801100160c64013801f03c604341dc8046809f093c008801f009e12cc01389d923ee279488289d0809f00f44f289d30a82278a025ca6114c607945164047863203aa01ec027049e004400f800b0d6203ec15792d7090e0a2405680470b9a00f426f89d908c228b201ec0c7096600f4230804f16e500f62478097010d009e1278011003e012c25b80e9004e002c87480ad13c229f401e8a35073a291403dc05914ed012e074824f004e040c008801f001601ec27182ff21d202b44f1804b05922f2c05cc161017228da025c04b178503a601390e9015a4d642e68011001627842308a34818f0c6428081e3109e045c3f28a1503c22742013c027049e004400f848f080637ec03dc0110016140442b8a350f3e0a4c4f04027849e004400f848f1bf60c041278011003e002c01382c900c6137c03d80fb055e2f2c0568161175e02e614987e703b501ee03184df13b1018e00880e50015009e01384df161e286c2148bae804f0c640f18501004e045c42b82ab1429009e18c848f00c603aa008c027253a0042034c0cf00b601a428184e3146e278c2ca880b1f8601ae5ba8a2480d3033c42688571f861e7c5ba80690b2a2742034c0cf16ea082403d405b80ce490c10c405396ea2de2023c49500a500d63bb9134804f009c01a8047019e004497480c500b6138c26f80e9247d016e02d8011018a011c0678035085201a202dc027002203141678047019e03ec17f805b0eee44d4263814708fa0ba450a862f0eee0b3c08b81f3030e4ae42f3851080d306dc2598a1a80b72854027c315220a045c1a88bb2808f009c0088171008e016c9cf4047802203140138171008e00d402d804f144a06c450c405ba62203141678eab01f60bfc8ab84f3267e051c17182e9085a048496a813f00d24bd2027c035008e004407d804f004e06dc0b882cf05e6016c96081930a060ef410883f525da26f4347847108da0b041cf914280b72a0452b81790861011e7558035004e03ec17f8011059e05c491f8047145a28dc25c8a29066a28ac2798147085a02dc04992a6808f03ec0279311018a05c41678501109a213c7e38a37142a28e41cb93f3062a48649098a2b0d1e3d34366806b0e4d00d601a80b900b6033c00880c513a60c3c063804701d5031e18780b913a2441408b808703c5016e00880c513a203ec0138eab00220b3c02789d326220bfc02d915709e64cfc0a382e305d202dc216856325aa04fc990806980e208b432e92b900d1016e02d8333064d016e4268857272a0b0490c8a8a806b009c9748010804f0044062805b004e03c40678035018e138c26f80e988522e2a063c30f036e12cc01f8429144100fe80c8a60806b00440788027018a016c067803f0172) (q (ReplayFast.packedGroup 6 0x1c02080590022010c270805d0bae110c1fb83f907a60f54018847514720c749ed85750c264d6c3678111022a003c76a8ecf0e8e3b42018c12d109e20b407f81a708aa12cc270847b00b600c202ec0071465016e096884f034e12cc22a84e108f20d2c1a4847b109a3f0c5ba882d08860fe41e983d5028238c40a8805b16f62d2416682571c7d016e18e93db0aea184c9ad86cf07fe044408a840a80630abc6f38137025604e46bb8de1006237ba02cc4e1015a0abc5168a3301c604b4259845508860644426884f0d1e069c8a681a30ee61f843988a388083001c0118a2a804f0bdc0b18100800f001c0138097066500d6043878c800f001c01189d6804f001c00889ce800f001c2ca881110620cca003c007006a4aac3478023004e0c3c15c8a54806b008c5258011004628140118027061e0adc52a402780b2001c1f780110046001c02182f3006a009a01dc2a30ee6023a01ac4810ef2017c29c859f0dde0aec1989179021a2044256883106ee407c1bd844b076a00d40208094806b080c0ae8ab4804f0bcc9db806c800f001c01d8035036229f2003c03b09c200d4013800705e60044067809d141e0bcc1c98a23011a29da02cc02314a500ee0118a53006b033c01a830f000e009c01782f30022016401d80d50092176c14a917501560af44f44059806a001c013802f05e6004401d910b066a01260878a1080771384179809d036229e201ac0cf061e001c013802f05e6008c01a832d10163f0c5ba803b01aa286201dc2f3061e0cb44068fc700220f7c0df8a0514aa08340ee4035861e001c013802f01fa118c3ab8023002200ec3bb8035240e133c36691030d1e0ae45ad826b00c900ee02d8a54805f0c1c1f04027805e009c6fd84e1036d00ce2598c02805f009c0118bf10046035c2598bea804f001c01380cf09c200cc017811b13e21ef406f402f802200ec01780490eee442c90386cd04d60cd45c5404989c20bcc04e8a5c8077138418782f3007602ac3de908f09662d8a01dc4e105e6027401d833516c500ee18784b30092078c5b7811722162cfa019c4e101ba00bc14d89f0805f138408d4027800e033c18780230022009c9cf802f02362fb480c8be900664a6459640338eee442c9038391170500be5ad804916b1009e18782f30046009c29793b7210a423c03384b302fe2e0a013c2f300222d6426f8354800f008c00880cf004e001c1fd8a7f14a613842808087141e202c1b989c6800f0bcc0118011005e3a64019803b000e0bcc50886c5010e202c026c373139100ee0118011140a05f452a40338046061452b402f81fa0bcc0118307092a1abc83f82af091217340568555009a118430480bf21c2170c01791050066138404e89f714420c7c11d916e806727bc50c85950a66202a017c2f314ae00bc53d40278076033c1798023004e00cc02c800700c501665318049150100ce52a80491495009e1798023276e009c04e8033220a0d5450d8a5d00730b343bc805f0b3e4322019c2f306aa298a013d3b7004d00be270809c800f001c429402787f614040968bef0b2a021c4054023804e274c008802f0066008c27b804b004e00e451a889d006a01ba011c02f0066012c0118027019e011c02c804f946e28a427184b70a01011e04180ce8067009c02e8027006600bc0848017146900ce013805d0046033c013812d145a0f0451a4023805e009c008884f1f8e008c02580330073280451b802d05ee138c0e34033819e21347e18011004e00bc4278fc70046012c0168b75142a035451a4023909e3f1c4268fc3005e009c5198039146e28d42578022805f009c4e98027002200bc51c8033146e138c023889d114e20c40788502808f28dc271802d27e601643478a29255603ac067403388d228d2017c02700ba28d40138a3914660f0451684df2441009e01389e10066009c02789e5005e02244f184e3058e140c023805913aa01e425b80ce809f009c017804f13c60f044f0404f804e00cc01784e30a0606a44ef8059009d00be0138011139e276418784df00d22794017812d0a06033c4f0843d13be11a420a89e30ace2742034c9d909be00444e780330a062784034858513c501a62348047887a277a019c30f005f00441d39082804f00cc01784f3002201ec07e802709ee0fb413a92ab202a115c550814721de0b6c0428770804f01ec019802f061e004406783fb004e138c80c8068804f033c07e8027008e165453e8a0f01ee490c1c0880d0a5e0abc34787e50fe2288c056842d023e04fc15d82d702c6271a013c5050866009c18380ed080a086407b835707020f3c1f485ae804f009c02c814480f700cc017830f00220fec03d80a5080629f480c8a0f14be29dc0f78695113a0cf47e18a2301320a42052c3070786297c53b84df065d01ee6fd80cf0a0204b42828403060e0f0c11a404b860e0f0a019c02f002200cc271807b009603f480a83fb015e140a025c4e303de227445388310096140a03dc30f09c64064067803b07f601a603d82c6806700bc18782f3014a01a43c680fd14fe115c955830f1f863ef41a6921f029a1d7425180c10c22405480f8a7d05220abc0e981eb006603841bd842c80d300bc067830f05e60ac453f80690f1901ee03d804680d33f0c7de80f100d21412052c02f07f616544058a5f0716012e0788a7e8077) (ReplayFast.packedGroup 6 0x23c4f84053800a09ba023c0d10066001453d8005000e07a426f83e514c5010e168805c8083001452b8a13076629ea019c005006627f44fb89ef007b13849104033809600140198a57140a0ce45284033811a033c270803303ee283417886c5010e202c03689c480670014509826500a9008e0028a7f14ee07dc5294005807a004417e80330e6a008c191862f03e217d40e4822f00f617a49a080a30ad2161c0028230804700f400892c5008e010402182f509c6008c055803d00220cfc019805302a6039425981df1495014e008833f1446045c19882c1138d011e019803d0592008c055826103be294a021c02301560104186803d00220cfc0198043008e4b840a98e99144a0654530404794fa00f40088001067e00cc0ad83dd00ea37ec6d48a22808700f4019823303be2952020c03d00224b1401e8011067e00cc0208a3502a603640234041807a004401982330106025201ec03d0086001c019822f0c5e405c06083d700820cfc01182d50606022480d939f07624e72026c30302d63f8a021c007007a008c055804125322842020c2990067015c02187350066010400883231fa6014c19f8a21009a4b14033850309c2138c5fa404d909a3f0c5ba404380ae010c0198041009a1cd400883231fa6014c19f81c905fa4b1407d926d00ce0d8c05880630a0613749cf814725b607b49a0404380ae013439a8033008200441918fd300a60cfc962806700c6487402181aa80c721347e1834100d5015e020801106b61cd401983231fa6014c00892c500ae01d40d5405780220cfc4268fc316ea288a029c2fd05920e3403182411796434c0bb404d8082004419f80330e6a4b1443b804d01060c2406c8502809b010400880330e6a21dc962833f06b601342708ba6809b06ac4268fc300a50106020803d004602ec1a08a10808300cc06e8023141d00f60118a008067001c02692c5009a0bf401e833f0066008c05580411d3201bc5288a790e5e0c3402b904d06d610bc405879f07c63f0c2628493029501be74c830d00ae110c52a92a1085e0ae45ba84b30d1e2864a018a4a80af0d04281884d1f862dd40a582a71449013602080230156083c506403d8066008c0558773084a034c033844d0196387a019c0230082001c019803d258a283a01ec03d03561384021c4e317f100f605588570f3e413453e4033800e010c0208023015600cc26f803d041e0f945af4033867e008c0558041061a083c5b685290066015a021c0750356008c1cd80aa8083010c0038083008228ca025ca331456012c90e4043946a001c3b98537012d00f6962803c808307a44f5402f89be04b422a84b3031d008e003804107ca008c017806f01aa0cfc178839300460f5c50c81df13d100be003804100de0f940178067068100be02083e5004600bc0378a791d320132020c08d000e008c03780990eee033c0208043014a0bc40874099819e026400380a1223203e4037830f007e008c05292a10dda422c92b89f1018204a204cc023019e028404c806f14f2100c026c43d0099029601f82f10726286a050c06f014a02bc01f80a114b902be033939f009b140c42b879f00990296226806700461dcc06e80b281430ecc525406f811a029406780a109de008c017800701fa0f941818083020e051c0c38503016a21347e1806f07ae02e45ba8a2080df061c003808300dd02960508023005e001c1f28a37076628aa050c08d0046025c067809d946e00fc5164047811a011a04bc09701331094003409781ba3a1c04ac18700df140c025c06f1099008e025808f004628d400382991f660bc42908a5280970254011804b00fa29dc21e800710da446434780e30322297a04ac023012a001c14c8a76812b19047d98a3505e2162c286408f87ca001a046c001000d02260e483230119008e0038a7d05f20004067803f0112023c04a830303020c8c5298a5f0766406c1c98a77016a288c3178022812b0f9452f408f860607241918001019e00fc5d783e520362e9c1d98bbd011b18bc1179340811329f40038001019e00fc52f83e514a6077c4fc4023804601ea041cba907ca48fa03ec33f000d01ee1178fee80f31bac3944043a56a189c02182cd0dda0c84885813b024a16941244035806a1b12036c2f1113d01a6161831a80cb174c15e90328063168c01840638592039a02ec4b305bd016e274822a804b0c0c01240238332008a007c5a5001d016618780f48087148c0b640418ef20c4a013c6e50731007e127801e804708bc0cd401585ca0732007c65502e5002612680a0800f001c51a800713a6001c01180410012061c21840098012001c51b40098082138400380230022002406783ef0902003c3bc910f00be4b9c29c85cd0b3e1a3c1668015015a00c4514843f04a6140c5a18aad16e6213c3f8802680631bbc09a401582720aba007c023000e010401884e100fa28ca004c041000e003c24a92e70d1e016451692e70d1e017c2cf8561221e17343bc80110086138409684b308aa094c426884f10ae3f0c0d3879f08f6354c76a8f99035a00247c78f4d0cd60b3409e81b90029016605682af145a038c25982df07d60642007c3070082001c00780fd0d5e41fc15784890b9a02b41a28a330886141c90e400f8046001c018800f145900c606e8773046e0d9a007c12d109a3f0c427882d0966)))) (q (q (ReplayFast.packedGroup 6 0xbe453a89dd13860b0c0b1838f0652296c40589a5010e3a5a016c011000e000c01280010016442c17c872f149e29d4274802d13ba176c4298597113a22947e18fbd105e42e41e887e12272114c24d8a5b029e13bc07e8423070e1212016c0010016442c53a830f059a0be411780691385000e0088007004a00b400082cd00161cec537803513ba00e4347869514b603f4921848906fa29041b084cf08b2000c3c080b1085500e62ea90a909f222a201ac001061e0f94019c51d14b500b60038025000229bc5278545061e00b4454402f867a287a012c00114e60094003802f0002103450f402f804a001c178801100160b340178039062214c43c6402f80160094003801106a600041888a6f1f5a22dc016c79f0c92270a012c001002229cc005800101ba29d2005c001001627d200fd30b0e81002e000800b0022009400f8029143e0004518800105ea2dd47e1880b081e270a014c00100464b5c50f910514e90096008800b003e0bfc07d91f703b20a243478023000228c452d82f509ce1072011c00114e5007e0008a0a8033423452d401380020c3417c8a6f149e287c274806480230004538400b801600044fa400b800e0c341789296800f00045184005814e004c01b400180220094005800700fa007c0168311004607241818001000a4414017808f2036041c0198e99035200a451089ff045e0b3c35b81e70842006495f82e3048a4b64045402f80fa0094882800b000e007c0168023080600d404d8a25005e286a01ac4031422281c017c2f506a900b6500809b220a2852012c0230016001c00f807d000a284c54092c50136138c513811702f207ca011c00b000e007c002835303f216345068a13007a281200fc07d004a0bc400f824f00460c44016808f1d3200a40be80488053001c181901b016a041c07e808f09de002c0e4831f01e600a405386cd01d24f6c9908091045e145a016c17d00fa100c1788a61139212cc1618118804b008c00f800700fa00bc04e4023803e093c03e800b000e0724181800515020be401f8a6309de023c07e901b1472010405a8393045e289c18f80f3014e4c84074401f849e002c003830300fa0d4c27a800d0b1a007c011840d004a1abc07e901b020e41fc24480b5220617b413481f51fea116c22c802b0b52024c053819d01d20dfc4db4025800e002c2c693b7003e0bc403393d68047001c005858d06a628ac01e8a32803f001451c82650a4e295a008c01f004a01f400580070022008c0478a3514a6283c53e910505ea1ff45118a77045e0622011c0050efe01f40038df9080614044268d550045009600f8011146a05f453e401f803e1ccc0058005000e01f42c6801100462134012861b141d00966fc83b48047002c7de82eb10ee283a00fc01f0022093c18384f50016001c047901b015a008c0028783228e29dc52985cd06c9007e00f824f060e13d40058023000d007e00287830022007c03e40238bf20a7c182401fa29a093c8b38a5f025a21347de800700160724012831f05d5002e005801f0046023c1098007060627e427780fd028e02d419f800513fa44144f482cd01e605ac074809300e227b414384b71c59008e03e8007003e002c1f280231d3200b4882802f006a0bc417a8032806b0c6401a4033944a47dc508402fa20a0c0c80d80b501fa285416680f302d603a40498071009e0a1c426402d800a077c52b40238606406c05a80fd1d3200448828a3514fa288c17a850d01e61b1477a816b010e024c08f880b07ce04fa005c01f001612544fc80d1003e002c24a8010803f001c00f8023005a0cfc068802e805b00145318a81000e001419f92c5007e284a011c08d019e008c016802f815627c401f89fa805b0234067831d080600b45168a6105ea00d2016c007060602340679105063a1cc4201812d08aa12cc4278e2b22a6078c9fd810b034e3f1c04f85bf00c2044436a86cf005a03ec019842f14aa23dc0178a24806728ac50a88c7005f072c0ec402d880600b421786c505e22842011c08d019e100c0028a6313fa2a04003803f025a12cc18c83031426213c0f180fb1f8e045c51381d906da28e200fc01f001617dc23484870d1e001c19f911901c600bc52f401f811a033c27a800b000e11cc182868f0022001402c808d276e37ec8a981e32426042c4fc8a5314be23bc03081110daa1b3c30e80c3008500460028a7e80170114019800b003e004401180471af62972023c005002204b4426885714ee3ef43cf85b5050a41345194023803e001453d91051442090416488e700160c6400882fd14a21384011842114ba04b42598455109e215c9fd838922a6078c0d3879f0d9e1b5430e80c901860444168804b08ee11e4826868f01c60a8453c40458066002c00f8011008e014c88281f7225a22d44188d7b0022011417e8e99143246f40d54045808a14a450c4053808e007c008800500a62a046bd800514ae1ff417a804a80a7004400280450a52289c52b8265022e12ea023c01f0016011c0fb912d116a20c40968a4b00a629840d48a2c808f002c00f800514c604b442b879f008e014c540904d1471014e00880050751011e002801f0966295c0238a8100b6012a023c005003e137c00583190966078c08b8a2704820b2400882fd000a03ec27a8fa717964c7c06d40338066011c4fb805309be) (q (ReplayFast.packedGroup 5 0x16002800d0012000c0678011037a0052002c00d0012000c0678011060613dc375801b003a0014095811d223205ac0a384c9094e007c00980850f15004e0008a0b13ea28c40098a72803f0cec811401d8006033c008801b0dd613dc0048121028612ac229868b0302000450589f5146229cc50f8a5b0e5e0af411f869521161f043e487f109ca097c13c8a4e80371bac27b8123050646e403f8004801b00240088003019e003400d80198de600560008a0b146229d450f801505e24b041f28018803700340048003019e006c091812b2232005200dc003019e4b3400680090606455403b801d028e44640b780158002000c0678a0b146229cc53a8a1f149e0bc496084e900324ab4976400d801a002400180cf00220c0c1eb84f70dd64b34002812b023a44640b5814709ba00045188a7314de293c187841e801b000c06780110606003400a8027024604c4095811d064a05ac0a384cb006e007c252820b02ca006a00fc003019e009c091801102660c0c004800d002a04ac08e816b028e137401492bf0d1e007c0008a0b005e29ca013c00d004e1b3400089f50d0e29d2014c0010f0218ec4fa827114dd009e0008003019e0c0c008800d002a455403b801d028e05bc54b800113ea29d4311802a80330004505801914e5007607c80ef006d00560908091051e0202006c003019e004418184f70dd64b3400281330256047488c816b028e13242538377001a16ac3bb8078801b1134013823900e50016255915500ee117c00240098006033c008815503aa0fbc00b84ad22aa005402881bd005a07240048927203e07ac146856e801313d4006801d06f601fc0ac800903d600a42c9400989ea072400684730e660c0c7f690210b32002410d9362805b11cc227863b017a009e00089f5149e0dd453740158002000c067801102aa07548aa84ad002e13d4006837702b2005401380290c222a5c015c001141628c41708a74804f05540ea84ad06ee4b3427a800d0b32009c12582e902d60f6c05340298d421d1c927802a802b000c067815503aa12b41bb92cd22aa13d400682cd02de00542b7401f800204bc591400b859e091496740038002000c0058011018a287c08b8a31061e007c01486b302963f0c405834f1385007e000800301f64464005802d00220b3c0628a31149e287c17a84e9022e00d453a801f0d1e3e9c4e1823d0582225a01ac0010006002c5188011018a287c01680fb2232293c17a83d714de3f444e1402d804600a6001800b0022031439d8028804b139c80c40038002282c0018007004a000450f82f90725000e000800b0022000c01682d5000e442c18782cd004a) (ReplayFast.packedGroup 4 0xda2000c001143d00660008a6e802f000452740158002296a009c00113b9003600089c28013000453a400580020044004800d146200041878a73000a27745058003019e004c07e92ab202a1a3c0de8a1f057a075c1454013800229cc18780331415003600080090006033c00884690212005c5058a3114de3a8453a4009800200440028003019e002495583ef0d1e27745398a4f09d20032004c0010012001450589dd14e6296c52784e70d2a00363a2889d1f86003484589f4801b00045188a73061e00144ee901914de004400180cf0aca3bb453a40098002000c0678011000a12040068a311482296c00992e70a721c7409e844b0011004e0008a41149e0d1c4ee8003019e114401d8a6f14ea11042eb86351ed23d947b0880f0e8e21fc100819f001100360028003019e00440098001001a28c2009c7790062017a006c001149e277401d8a6f21be29d2004c157040600241d283a11ed500261d693c4800b000c0678011000a1bac0ea8018800b00040088005001a000c0678009002600540608a0b146229d418793551f86270c4058648802b07241818003019e0c8c1eb878b20aa435c054863120be088402681fb05061814279821680270044002800d018211cc06e858d000228c453a8a4f14de0c3c20d400d81a60012004c1210a1d))) (q (ReplayFast.packedGroup 3 0x4c00480250032007c011800705ea0004002800301f60b3c0059239002a4b041fa84e70e82005c34784f322ae09ec91880b70ac6003c366800d058244ba014c009004a006400f8023000e0bd40008005000603ec88c801709d20044167800b25821d04347827b001a0b04198912f021a1b340074025800e009400f802305ea000418b800501f6446400b912311521e7c1a7800c804b001c0008317003e008c00880050006004c91c80250029007e002801f00520024003801103f2412c0094029800a4b5c00840038006033a013c30b000d007e00c80110ef20d0c002401d8316005a007d1550e4e003c392401b820a) (q (ReplayFast.packedGroup 1 0xc00080050022009c004801f0046001c0108019003a004400280090042006407d801f004648e400a84e7000e000401391192032004a004c0110052) (ReplayFast.packedGroup 0 0x11000a000400d80028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37385 : (runProg 6 (evenMask 217) (s37385,get4 s37385 0) p37385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h14 h15 h24 h39 h60 h64 h76 h78 h80 h84 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3586,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1145,(R (R (R Z4827 u8 8) u72 72) u96 96),Z1145,Z1145⟩,⟨Z1956,Z5842,Z1956,Z1956⟩,⟨Z2779,Z7084,Z2779,Z2779⟩⟩,⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z1358,(R (R Z4903 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2182,Z6184,Z2182,Z2182⟩,⟨(R u113 Z2921 113),(R Z7501 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4047 u8 8) u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1533 93),(R Z5463 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6496,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3046,(R Z7611 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R Z931 u84 84),Z4652,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1814 u103 103),Z5671,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),Z6793,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7781 u64 64) u108 108),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,(R (R Z4845 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u39 Z1984 39),Z5976,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u39 Z2804 39),Z7165,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1395,(R (R Z5358 u84 84) u112 112),Z1395,Z1395⟩,⟨Z2232,Z6252,Z2232,Z2232⟩,⟨Z2973,Z7523,Z2973,Z2973⟩⟩,⟨⟨(R u76 Z547 76),(R Z4297 u84 84),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1592 93),Z5530,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z6552,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3099 u108 108),(R Z7647 u24 24),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4696 u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1831,(R Z5716 u96 96),Z1831,Z1831⟩,⟨Z2660,(R Z6824 u24 24),Z2660,Z2660⟩,⟨Z3351,(R (R Z7831 u64 64) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z4863 u8 8) u72 72) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2042,Z6036,Z2042,Z2042⟩,⟨Z2840,(R Z7247 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z300,(R (R Z3994 u8 8) u72 72),Z300,Z300⟩,⟨Z1418,(R Z5380 u84 84),Z1418,Z1418⟩,⟨(R (R Z2268 u12 12) u60 60),Z6371,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2993,Z7540,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4459 u60 60),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5598 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6616,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3181 u64 64),Z7688,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u29 Z1050 29),(R (R (R Z4793 u8 8) u72 72) u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1860,(R Z5749 u96 96),Z1860,Z1860⟩,⟨(R u49 Z2694 49),(R Z6855 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3774,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1335,(R (R Z4887 u8 8) u72 72),Z1335,Z1335⟩,⟨(R u109 Z2128 109),Z6115,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2877,(R Z7352 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z455 u77 77),(R (R (R Z4030 u8 8) u72 72) u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1488 93),(R (R Z5412 u60 60) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z6432,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3023 u60 60),(R Z7560 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z883,Z4561,Z883,Z883⟩,⟨Z1755,(R Z5635 u60 60),Z1755,Z1755⟩,⟨Z2575,Z6676,Z2575,Z2575⟩,⟨Z3242,(R Z7741 u108 108),Z3242,Z3242⟩⟩,⟨⟨(R Z1119 u24 24),(R (R (R Z4810 u8 8) u60 60) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1925,Z5784,Z1925,Z1925⟩,⟨Z2757,(R Z6925 u108 108),Z2757,Z2757⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1161,(R (R Z4832 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1963,(R Z5850 u60 60),Z1963,Z1963⟩,⟨Z2783,(R Z7088 u108 108),Z2783,Z2783⟩⟩,⟨⟨(R Z164 u8 8),Z3849,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1368,(R Z5320 u84 84),Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z6200,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2934 113),(R Z7506 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z504 78),(R Z4267 u84 84),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1553,Z5474,Z1553,Z1553⟩,⟨(R u49 Z2492 49),Z6512,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3050,Z7625,Z3050,Z3050⟩⟩,⟨⟨Z936,(R Z4663 u60 60),Z936,Z936⟩,⟨Z1819,(R Z5690 u60 60),Z1819,Z1819⟩,⟨(R u113 Z2617 113),(R Z6799 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3318,(R Z7795 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1198,(R (R (R Z4849 u8 8) u72 72) u96 96),Z1198,Z1198⟩,⟨(R u39 Z1996 39),Z5992,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2817,Z7204,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1403,(R Z5362 u84 84),Z1403,Z1403⟩,⟨(R Z2237 u108 108),(R Z6268 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2979,Z7528,Z2979,Z2979⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4303 u60 60) u84 84),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5544,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6568 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3103 u108 108),(R (R Z7659 u24 24) u64 64),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z991,Z4715,Z991,Z991⟩,⟨Z1835,(R Z5723 u96 96),Z1835,Z1835⟩,⟨Z2668,Z6833,Z2668,Z2668⟩,⟨Z3357,Z7846,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1293 93),(R (R Z4867 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6060,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2852,(R (R Z7277 u64 64) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4006 u8 8) u72 72) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u76 Z1442 76),(R (R Z5387 u60 60) u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2314 109),Z6384,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,Z7544,Z2997,Z2997⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R Z4496 u112 112),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1729,(R Z5607 u96 96),Z1729,Z1729⟩,⟨(R u49 Z2532 49),(R Z6632 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3197,(R Z7704 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4797 u8 8) u72 72) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1867,Z5754,Z1867,Z1867⟩,⟨(R u113 Z2720 113),(R Z6863 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3797,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1343,(R (R (R Z4891 u8 8) u60 60) u72 72),Z1343,Z1343⟩,⟨Z2144,Z6128,Z2144,Z2144⟩,⟨Z2881,(R Z7376 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4034 u8 8) u72 72),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1493 93),(R Z5417 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R Z6448 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3030,(R Z7568 u24 24),Z3030,Z3030⟩⟩,⟨⟨Z900,Z4568,Z900,Z900⟩,⟨Z1761,(R Z5640 u60 60),Z1761,Z1761⟩,⟨(R u49 Z2579 49),(R Z6688 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3258,(R Z7747 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1127,(R (R Z4814 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1936,Z5798,Z1936,Z1936⟩,⟨Z2764,(R Z6958 u64 64),Z2764,Z2764⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1175,(R (R Z4836 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1969,(R Z5860 u60 60),Z1969,Z1969⟩,⟨Z2787,(R Z7094 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z176 76),Z3855,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1376,(R Z5342 u84 84),Z1376,Z1376⟩,⟨Z2191,Z6216,Z2191,Z2191⟩,⟨Z2952,Z7512,Z2952,Z2952⟩⟩,⟨⟨(R u15 Z525 15),(R Z4276 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1557 29),Z5492,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),Z6528,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3082,(R Z7634 u24 24),Z3082,Z3082⟩⟩,⟨⟨Z958,Z4672,Z958,Z958⟩,⟨Z1823,(R Z5705 u60 60),Z1823,Z1823⟩,⟨Z2647,Z6807,Z2647,Z2647⟩,⟨Z3324,(R Z7807 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R (R Z4854 u8 8) u72 72) u96 96) u112 112),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6004 u108 108),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2828,(R Z7208 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R Z270 u8 8),Z3883,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1408,(R (R Z5369 u84 84) u96 96),Z1408,Z1408⟩,⟨Z2241,Z6284,Z2241,Z2241⟩,⟨Z2985,(R Z7532 u108 108),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4420,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5557,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z6584,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7670 u24 24) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z998,Z4731,Z998,Z998⟩,⟨Z1845,(R Z5736 u96 96),Z1845,Z1845⟩,⟨(R Z2677 u84 84),Z6840,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1315,(R (R Z4872 u8 8) u72 72),Z1315,Z1315⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z6076 u108 108),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2868,Z7310,Z2868,Z2868⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4012 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z5399 u84 84),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u109 Z2319 109),(R Z6400 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3012,(R Z7549 u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4515 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5613,Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R Z6648 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3207,Z7725,Z3207,Z3207⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4801 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5770,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2742,(R Z6867 u108 108),Z2742,Z2742⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1348,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u112 112),Z1348,Z1348⟩,⟨Z2152,Z6148,Z2152,Z2152⟩,⟨Z2885,Z7490,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4038 u8 8) u60 60) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1501 29),Z5433,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),(R Z6464 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3034,(R Z7575 u24 24),Z3034,Z3034⟩⟩,⟨⟨Z906,Z4587,Z906,Z906⟩,⟨(R u39 Z1770 39),(R Z5653 u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2589 49),Z6704,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3263,Z7761,Z3263,Z3263⟩⟩,⟨⟨Z1135,(R (R Z4819 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1943,(R Z5804 u60 60),Z1943,Z1943⟩,⟨Z2771,(R Z6991 u64 64),Z2771,Z2771⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,(R (R Z4840 u8 8) u72 72),Z1182,Z1182⟩,⟨Z1974,Z5956,Z1974,Z1974⟩,⟨(R u39 Z2797 39),(R Z7136 u64 64),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,(R Z5348 u84 84),Z1383,Z1383⟩,⟨Z2199,(R Z6232 u64 64),Z2199,Z2199⟩,⟨(R Z2968 u60 60),Z7516,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4288 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5504,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2505 49),Z6539,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3089,(R Z7640 u24 24),Z3089,Z3089⟩⟩,⟨⟨Z979,Z4687,Z979,Z979⟩,⟨Z1827,(R Z5711 u96 96),Z1827,Z1827⟩,⟨(R Z2652 u60 60),(R Z6818 u24 24),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3328,(R (R Z7822 u64 64) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z4858 u8 8) u72 72) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R u39 Z2035 39),Z6020,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2836 u103 103),(R (R Z7237 u24 24) u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u78 Z290 78),Z3950,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1412,(R Z5376 u84 84),Z1412,Z1412⟩,⟨Z2253,(R Z6356 u24 24),Z2253,Z2253⟩,⟨Z2989,Z7536,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4442,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5592,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6600 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7681 u24 24) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1005,(R (R (R (R Z4788 u8 8) u72 72) u84 84) u96 96),Z1005,Z1005⟩,⟨Z1851,(R Z5741 u96 96),Z1851,Z1851⟩,⟨Z2681,Z6848,Z2681,Z2681⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1323,(R (R Z4883 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u109 Z2115 109),Z6092,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2873,Z7314,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4023 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5404 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2325 109),Z6416,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3018,Z7554,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4547 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1750,Z5618,Z1750,Z1750⟩,⟨(R u113 Z2556 113),Z6660,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3229,Z7733,Z3229,Z3229⟩⟩,⟨⟨Z1114,(R (R Z4806 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R Z5776 u60 60),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2752,(R Z6877 u64 64),Z2752,Z2752⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1354,(R (R Z4899 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2158,Z6164,Z2158,Z2158⟩,⟨Z2890,(R Z7494 u108 108),Z2890,Z2890⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R (R Z4042 u8 8) u72 72),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u29 Z1507 29),Z5447,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z6480 u24 24),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3041,Z7588,Z3041,Z3041⟩⟩,⟨⟨Z927,(R Z4604 u112 112),Z927,Z927⟩,⟨Z1800,(R (R Z5660 u60 60) u96 96),Z1800,Z1800⟩,⟨(R u113 Z2603 113),Z6734,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3301,(R Z7769 u108 108),Z3301,Z3301⟩⟩,⟨⟨Z1140,(R (R (R Z4823 u8 8) u60 60) u72 72),Z1140,Z1140⟩,⟨Z1948,(R Z5814 u60 60),Z1948,Z1948⟩,⟨Z2775,Z7039,Z2775,Z2775⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1146,(R (R Z4828 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1957,(R Z5847 u60 60),Z1957,Z1957⟩,⟨Z2780,Z7085,Z2780,Z2780⟩⟩,⟨⟨Z141,Z3843,Z141,Z141⟩,⟨Z1359,(R Z5314 u84 84),Z1359,Z1359⟩,⟨(R Z2183 u108 108),(R Z6188 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2927 113),(R Z7503 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4048 u8 8) u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5464,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6500,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3047,(R Z7612 u108 108),Z3047,Z3047⟩⟩,⟨⟨(R Z932 u84 84),(R Z4656 u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1815,Z5673,Z1815,Z1815⟩,⟨(R u113 Z2614 113),(R Z6794 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R (R Z3315 u96 96) u112 112),Z7789,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1195,(R (R (R Z4846 u8 8) u60 60) u72 72),Z1195,Z1195⟩,⟨(R u39 Z1987 39),Z5980,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u39 Z2807 39),(R Z7169 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1396,(R Z5359 u84 84),Z1396,Z1396⟩,⟨Z2233,Z6256,Z2233,Z2233⟩,⟨Z2975,(R Z7524 u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z548 76),(R Z4299 u84 84),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1594 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z6556,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3100,(R (R Z7651 u24 24) u64 64),Z3100,Z3100⟩⟩,⟨⟨(R Z985 u84 84),(R Z4704 u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1832,(R Z5718 u96 96),Z1832,Z1832⟩,⟨Z2662,(R Z6826 u24 24),Z2662,Z2662⟩,⟨Z3352,(R (R Z7832 u64 64) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1286 93),(R (R Z4864 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,Z6048,Z2044,Z2044⟩,⟨Z2841,Z7249,Z2841,Z2841⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z3998 u8 8) u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1424,(R Z5381 u84 84),Z1424,Z1424⟩,⟨(R u45 Z2299 45),Z6372,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2994,Z7541,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4474,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5601 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6620,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3182 u64 64),Z7694,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u29 Z1051 29),(R (R (R (R Z4794 u8 8) u72 72) u84 84) u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1863,(R (R Z5750 u60 60) u96 96),Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z6856 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1337,(R (R Z4888 u8 8) u72 72),Z1337,Z1337⟩,⟨Z2136,Z6116,Z2136,Z2136⟩,⟨Z2878,(R Z7361 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z459,(R (R (R Z4031 u8 8) u72 72) u112 112),Z459,Z459⟩,⟨(R u93 Z1489 93),(R Z5413 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z6436,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3026,(R Z7563 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z894,Z4564,Z894,Z894⟩,⟨Z1756,Z5636,Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z6680,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3244,Z7742,Z3244,Z3244⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4811 u8 8) u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1927,(R Z5786 u60 60),Z1927,Z1927⟩,⟨Z2759,Z6950,Z2759,Z2759⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1164,(R (R (R Z4833 u8 8) u72 72) u112 112),Z1164,Z1164⟩,⟨Z1966,(R Z5851 u60 60),Z1966,Z1966⟩,⟨Z2784,Z7089,Z2784,Z2784⟩⟩,⟨⟨(R Z165 u12 12),Z3850,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1369,(R Z5326 u84 84),Z1369,Z1369⟩,⟨Z2187,Z6204,Z2187,Z2187⟩,⟨(R u113 Z2939 113),(R Z7507 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z505,(R (R Z4270 u84 84) u96 96),Z505,Z505⟩,⟨(R u29 Z1554 29),(R Z5478 u60 60),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2493 49),Z6516,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3051,(R Z7626 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z945,(R Z4664 u60 60),Z945,Z945⟩,⟨Z1820,Z5691,Z1820,Z1820⟩,⟨Z2628,Z6800,Z2628,Z2628⟩,⟨Z3319,(R Z7797 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z1199,(R (R (R Z4850 u8 8) u72 72) u96 96),Z1199,Z1199⟩,⟨(R (R u39 Z1998 39) u47 47),Z5996,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2818,Z7205,Z2818,Z2818⟩⟩,⟨⟨(R Z244 u77 77),Z3880,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1404,(R (R Z5363 u84 84) u96 96),Z1404,Z1404⟩,⟨(R Z2238 u108 108),Z6272,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2982,Z7529,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4304 u60 60) u84 84),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5548 u60 60),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6572,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3104 u108 108),(R Z7664 u24 24),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z992,Z4719,Z992,Z992⟩,⟨Z1836,(R Z5724 u96 96),Z1836,Z1836⟩,⟨Z2671,Z6836,Z2671,Z2671⟩,⟨Z3359,(R Z7847 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1299 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6064,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7285,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R (R Z4007 u8 8) u72 72) u96 96),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1443,(R Z5388 u84 84),Z1443,Z1443⟩,⟨(R u109 Z2315 109),Z6388,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2998,(R Z7545 u64 64),Z2998,Z2998⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z4503 u60 60),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1730,Z5608,Z1730,Z1730⟩,⟨(R u113 Z2549 113),(R Z6636 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3200,(R Z7711 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4798 u8 8) u72 72) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1868 u108 108),Z5755,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2731,(R Z6864 u108 108),Z2731,Z2731⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1344,(R (R Z4892 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2148,Z6132,Z2148,Z2148⟩,⟨Z2882,(R (R Z7382 u64 64) u108 108),Z2882,Z2882⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4035 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1495 93),Z5419,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),(R Z6452 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3031,(R Z7569 u24 24),Z3031,Z3031⟩⟩,⟨⟨Z901,Z4583,Z901,Z901⟩,⟨Z1762,Z5641,Z1762,Z1762⟩,⟨(R u49 Z2586 49),Z6692,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3259,(R Z7748 u108 108),Z3259,Z3259⟩⟩,⟨⟨Z1132,(R (R (R Z4815 u8 8) u72 72) u96 96),Z1132,Z1132⟩,⟨Z1937,(R Z5799 u60 60),Z1937,Z1937⟩,⟨Z2768,(R Z6972 u24 24),Z2768,Z2768⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1179,(R (R Z4837 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1971,(R Z5861 u60 60),Z1971,Z1971⟩,⟨Z2792,(R Z7110 u24 24),Z2792,Z2792⟩⟩,⟨⟨(R u76 Z182 76),Z3856,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1378,(R Z5345 u84 84),Z1378,Z1378⟩,⟨Z2193,Z6220,Z2193,Z2193⟩,⟨Z2953,Z7513,Z2953,Z2953⟩⟩,⟨⟨(R u15 Z529 15),(R Z4277 u84 84),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u29 Z1564 29),Z5493,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2498 49),(R Z6532 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3083,(R (R Z7636 u24 24) u108 108),Z3083,Z3083⟩⟩,⟨⟨Z959,(R Z4676 u112 112),Z959,Z959⟩,⟨Z1824,(R Z5706 u60 60),Z1824,Z1824⟩,⟨(R Z2649 u60 60),(R Z6811 u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3325,Z7810,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1249 u84 84) u96 96),(R (R (R Z4855 u8 8) u72 72) u96 96),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z2030,Z6008,Z2030,Z2030⟩,⟨Z2831,Z7209,Z2831,Z2831⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3884,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1409,(R (R (R Z5370 u60 60) u84 84) u96 96),Z1409,Z1409⟩,⟨Z2243,Z6288,Z2243,Z2243⟩,⟨Z2986,Z7533,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4430,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1659,Z5586,Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z6588,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7672 u24 24) u64 64) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z999,(R (R (R Z4785 u8 8) u72 72) u84 84),Z999,Z999⟩,⟨Z1847,(R Z5737 u96 96),Z1847,Z1847⟩,⟨(R Z2678 u84 84),(R Z6841 u108 108),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1316,(R (R (R Z4873 u8 8) u60 60) u72 72),Z1316,Z1316⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨Z2869,Z7311,Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4014 u8 8) u72 72),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1468 29),(R (R Z5400 u60 60) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R Z6404 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3015,(R Z7550 u108 108),Z3015,Z3015⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4519 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R Z5614 u60 60),Z1736,Z1736⟩,⟨(R u113 Z2553 113),(R (R Z6651 u64 64) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3208,(R Z7726 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z1091,(R (R (R Z4802 u8 8) u72 72) u96 96),Z1091,Z1091⟩,⟨(R u45 Z1879 45),(R Z5771 u60 60),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2748,(R (R Z6868 u64 64) u108 108),Z2748,Z2748⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3814,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1349,(R (R (R Z4896 u8 8) u72 72) u112 112),Z1349,Z1349⟩,⟨Z2153,Z6152,Z2153,Z2153⟩,⟨Z2886,Z7491,Z2886,Z2886⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4039 u8 8) u60 60) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1502 29),Z5434,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6468 u24 24) u108 108),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3035,(R (R Z7577 u24 24) u64 64),Z3035,Z3035⟩⟩,⟨⟨Z907,Z4595,Z907,Z907⟩,⟨(R u39 Z1771 39),(R Z5656 u96 96),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2590 49),(R Z6708 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3291,(R Z7762 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z1136,(R (R Z4820 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1945,(R Z5811 u60 60),Z1945,Z1945⟩,⟨Z2772,(R Z7008 u64 64),Z2772,Z2772⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1183,(R (R Z4842 u8 8) u72 72),Z1183,Z1183⟩,⟨Z1975,Z5960,Z1975,Z1975⟩,⟨(R u39 Z2801 39),(R Z7144 u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u1 Z201 1),Z3868,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1388,(R (R Z5352 u84 84) u96 96),Z1388,Z1388⟩,⟨Z2205,Z6240,Z2205,Z2205⟩,⟨(R Z2969 u60 60),Z7520,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4289 u84 84),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1568 29),(R Z5507 u60 60),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),Z6540,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3091,(R Z7641 u24 24),Z3091,Z3091⟩⟩,⟨⟨Z980,Z4688,Z980,Z980⟩,⟨Z1828,(R Z5713 u96 96),Z1828,Z1828⟩,⟨(R Z2653 u60 60),(R Z6819 u24 24),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3331,(R Z7825 u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R Z4859 u8 8) u72 72),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u39 Z2036 39),Z6024,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R Z2837 u103 103),Z7238,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1413,(R (R Z5377 u84 84) u112 112),Z1413,Z1413⟩,⟨(R Z2263 u60 60),Z6360,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2990,Z7537,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z605 76),(R Z4452 u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5593 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6604 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3158,(R (R Z7684 u24 24) u64 64),Z3158,Z3158⟩⟩,⟨⟨Z1009,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1009,Z1009⟩,⟨Z1854,(R (R Z5746 u96 96) u112 112),Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R Z6849 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1327,(R (R (R Z4884 u8 8) u72 72) u112 112),Z1327,Z1327⟩,⟨(R u109 Z2116 109),Z6096,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2874,Z7318,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4024 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),(R (R Z5405 u60 60) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6420,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3020 u60 60),Z7555,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4552 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1751,Z5623,Z1751,Z1751⟩,⟨(R u113 Z2557 113),Z6664,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7734 u108 108),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4807 u8 8) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1917 109),Z5777,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,(R Z6880 u64 64),Z2754,Z2754⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1355,(R (R Z4900 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2159,(R Z6168 u64 64),Z2159,Z2159⟩,⟨Z2892,Z7495,Z2892,Z2892⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R (R Z4043 u8 8) u72 72),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u29 Z1509 29),Z5452,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2446,(R Z6484 u24 24),Z2446,Z2446⟩,⟨Z3042,(R Z7596 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z928,Z4608,Z928,Z928⟩,⟨Z1811,(R Z5662 u96 96),Z1811,Z1811⟩,⟨(R u113 Z2604 113),Z6737,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3311 u112 112),Z7770,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z1142,(R (R Z4824 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1950,Z5816,Z1950,Z1950⟩,⟨Z2776,Z7054,Z2776,Z2776⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1147,(R (R Z4829 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1960,Z5848,Z1960,Z1960⟩,⟨Z2781,Z7086,Z2781,Z2781⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3847,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1360,(R Z5317 u84 84),Z1360,Z1360⟩,⟨(R Z2184 u108 108),Z6192,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2928 113),(R Z7504 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4262 u84 84),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1535 93),Z5466,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6504,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3048,(R (R Z7617 u64 64) u108 108),Z3048,Z3048⟩⟩,⟨⟨(R Z933 u84 84),Z4659,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1817 u103 103),Z5678,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z6795,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7790 u64 64),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1196,(R (R Z4847 u8 8) u72 72),Z1196,Z1196⟩,⟨(R u39 Z1989 39),(R Z5984 u24 24),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2809,Z7174,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1400,(R (R Z5360 u60 60) u84 84),Z1400,Z1400⟩,⟨Z2235,Z6260,Z2235,Z2235⟩,⟨Z2976,Z7525,Z2976,Z2976⟩⟩,⟨⟨Z554,(R Z4300 u84 84),Z554,Z554⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5540 u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2512 113),Z6560,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3101 u108 108),(R Z7655 u24 24),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4708 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1833,(R Z5721 u96 96),Z1833,Z1833⟩,⟨Z2665,(R (R Z6828 u24 24) u64 64),Z2665,Z2665⟩,⟨Z3353,Z7835,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z4865 u8 8) u60 60) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2047,Z6052,Z2047,Z2047⟩,⟨Z2843,(R Z7264 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z4000 u8 8) u72 72),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5383 u84 84),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z6376 u108 108),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z2995,Z7542,Z2995,Z2995⟩⟩,⟨⟨(R u78 Z714 78),Z4488,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1712,(R (R Z5603 u96 96) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6624,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3183,(R Z7696 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u29 Z1057 29),(R (R (R Z4795 u8 8) u72 72) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1865 u108 108),(R (R Z5751 u60 60) u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2713 113),Z6857,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1341,(R (R (R Z4889 u8 8) u72 72) u112 112),Z1341,Z1341⟩,⟨Z2139,Z6120,Z2139,Z2139⟩,⟨Z2879,(R Z7369 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R (R Z4032 u8 8) u72 72) u112 112),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1490 93),(R (R Z5415 u60 60) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6440,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3028,(R Z7565 u64 64),Z3028,Z3028⟩⟩,⟨⟨Z895,Z4565,Z895,Z895⟩,⟨Z1759,Z5637,Z1759,Z1759⟩,⟨(R u49 Z2577 49),Z6683,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3246,Z7743,Z3246,Z3246⟩⟩,⟨⟨Z1122,(R (R Z4812 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1930,(R Z5787 u60 60),Z1930,Z1930⟩,⟨Z2762,Z6951,Z2762,Z2762⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1167,(R (R Z4834 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1967,Z5852,Z1967,Z1967⟩,⟨Z2785,Z7091,Z2785,Z2785⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3852,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1370,(R Z5330 u84 84),Z1370,Z1370⟩,⟨(R Z2188 u108 108),(R Z6208 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2942,(R Z7509 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z512,(R Z4274 u84 84),Z512,Z512⟩,⟨(R u29 Z1555 29),Z5490,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2494 49),Z6520,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3079,(R Z7631 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z953,Z4667,Z953,Z953⟩,⟨Z1821,(R Z5695 u60 60),Z1821,Z1821⟩,⟨Z2640,(R Z6805 u64 64),Z2640,Z2640⟩,⟨Z3320,(R Z7801 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1200,(R (R (R Z4852 u8 8) u72 72) u96 96),Z1200,Z1200⟩,⟨(R (R u39 Z1999 39) u47 47),Z6000,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2820,Z7206,Z2820,Z2820⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1406,(R (R Z5366 u84 84) u96 96),Z1406,Z1406⟩,⟨(R Z2239 u108 108),Z6276,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2983,(R Z7530 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z593 76),Z4320,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5552,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6576 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3105,(R (R Z7666 u24 24) u64 64),Z3105,Z3105⟩⟩,⟨⟨Z993,(R Z4723 u60 60),Z993,Z993⟩,⟨Z1837,(R Z5734 u96 96),Z1837,Z1837⟩,⟨Z2675,(R Z6838 u64 64),Z2675,Z2675⟩,⟨Z3373,(R Z7848 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1304,(R (R Z4870 u8 8) u72 72),Z1304,Z1304⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z6068,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7307,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R (R Z4008 u8 8) u72 72) u96 96),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u76 Z1449 76),(R Z5389 u84 84),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2316 109),Z6392,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R Z7546 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4512,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1733,Z5610,Z1733,Z1733⟩,⟨(R u113 Z2550 113),(R Z6640 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3205,(R (R Z7717 u64 64) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4799 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u108 108),Z5757,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2734,(R Z6865 u108 108),Z2734,Z2734⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1346,(R (R Z4893 u8 8) u72 72),Z1346,Z1346⟩,⟨Z2150,Z6136,Z2150,Z2150⟩,⟨Z2883,Z7390,Z2883,Z2883⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4036 u8 8) u72 72),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1497 93),Z5422,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),(R Z6456 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3032,(R Z7572 u24 24),Z3032,Z3032⟩⟩,⟨⟨Z904,Z4584,Z904,Z904⟩,⟨Z1763,(R Z5647 u60 60),Z1763,Z1763⟩,⟨(R u49 Z2587 49),Z6696,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3260,(R (R Z7753 u64 64) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z1133,(R (R Z4816 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1940,Z5800,Z1940,Z1940⟩,⟨Z2769,(R Z6979 u24 24),Z2769,Z2769⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1180,(R (R (R Z4838 u8 8) u72 72) u96 96),Z1180,Z1180⟩,⟨Z1972,(R (R Z5863 u60 60) u112 112),Z1972,Z1972⟩,⟨(R u39 Z2795 39),Z7122,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3857,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1380,(R Z5346 u84 84),Z1380,Z1380⟩,⟨Z2197,Z6224,Z2197,Z2197⟩,⟨Z2965,Z7514,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z530 15),(R Z4280 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5496 u60 60),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2499 49),Z6535,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3085,(R Z7637 u24 24),Z3085,Z3085⟩⟩,⟨⟨Z960,Z4680,Z960,Z960⟩,⟨Z1825,(R Z5708 u96 96),Z1825,Z1825⟩,⟨(R Z2650 u60 60),Z6812,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3326,(R Z7811 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u96 96),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u39 Z2032 39),Z6012,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2834 u103 103),Z7213,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u78 Z281 78),Z3885,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1410,(R Z5373 u84 84),Z1410,Z1410⟩,⟨Z2244,(R Z6292 u64 64),Z2244,Z2244⟩,⟨Z2987,Z7534,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z599 76),Z4432,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5588,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6592,Z2522,Z2522⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7677 u24 24) u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1003,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1003,Z1003⟩,⟨Z1848,(R Z5739 u96 96),Z1848,Z1848⟩,⟨(R Z2679 u84 84),Z6842,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3417⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,⟨Z1321,(R (R Z4874 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z6084,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2871,Z7312,Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4015 u8 8) u72 72),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1470 29),(R Z5401 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),Z6408,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3016,(R (R Z7551 u64 64) u108 108),Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4532 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,Z5615,Z1737,Z1737⟩,⟨(R u113 Z2554 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3209,(R Z7729 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z1095,(R (R Z4803 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u45 Z1880 45),Z5772,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2749,(R Z6873 u64 64),Z2749,Z2749⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1350,(R (R (R Z4897 u8 8) u72 72) u112 112),Z1350,Z1350⟩,⟨Z2156,Z6156,Z2156,Z2156⟩,⟨Z2887,Z7492,Z2887,Z2887⟩⟩,⟨⟨(R u78 Z491 78),(R (R (R Z4040 u8 8) u60 60) u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1504 29),(R Z5443 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6472 u24 24),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3037,Z7582,Z3037,Z3037⟩⟩,⟨⟨Z908,Z4600,Z908,Z908⟩,⟨Z1789,(R (R Z5658 u96 96) u112 112),Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R Z6712 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3292,(R Z7765 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z1137,(R (R (R Z4821 u8 8) u72 72) u112 112),Z1137,Z1137⟩,⟨Z1946,Z5812,Z1946,Z1946⟩,⟨Z2773,(R (R Z7021 u64 64) u108 108),Z2773,Z2773⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1184,(R (R Z4843 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1976,Z5964,Z1976,Z1976⟩,⟨Z2802,Z7148,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z206 1),Z3873,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1391,(R Z5353 u84 84),Z1391,Z1391⟩,⟨Z2209,Z6244,Z2209,Z2209⟩,⟨(R Z2970 u60 60),(R Z7521 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4292 u84 84),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5521 u96 96),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2507 113),(R Z6544 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3093,(R (R Z7642 u24 24) u64 64),Z3093,Z3093⟩⟩,⟨⟨Z981,Z4692,Z981,Z981⟩,⟨Z1829,(R (R Z5714 u60 60) u96 96),Z1829,Z1829⟩,⟨(R Z2654 u60 60),(R (R Z6822 u24 24) u108 108),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3335,(R (R Z7826 u64 64) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,(R (R Z4861 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u39 Z2038 39),(R Z6028 u64 64),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R Z2838 u103 103),Z7239,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1414,(R Z5378 u84 84),Z1414,Z1414⟩,⟨(R (R Z2266 u12 12) u60 60),Z6364,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2991,(R Z7538 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4456,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5594,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z6608,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3176,(R (R Z7686 u24 24) u64 64),Z3176,Z3176⟩⟩,⟨⟨(R Z1011 u24 24),(R (R (R Z4790 u8 8) u72 72) u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1856,(R (R Z5747 u60 60) u96 96),Z1856,Z1856⟩,⟨(R u49 Z2687 49),Z6850,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1329,(R (R Z4885 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u109 Z2121 109),(R Z6100 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2875,(R Z7319 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4027 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),(R Z5407 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R Z6424 u108 108),Z2329,Z2329⟩,⟨(R Z3021 u60 60),(R Z7556 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4553,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,Z5632,Z1753,Z1753⟩,⟨(R u113 Z2558 113),Z6668,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7735,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z4808 u8 8) u72 72) u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1920 u103 103),Z5778,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2755,(R Z6882 u64 64),Z2755,Z2755⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,(R (R (R Z4901 u8 8) u60 60) u72 72),Z1356,Z1356⟩,⟨Z2171,Z6172,Z2171,Z2171⟩,⟨Z2893,Z7499,Z2893,Z2893⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R (R Z4044 u8 8) u72 72),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u93 Z1531 93),(R Z5457 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6488 u24 24),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3043,(R Z7604 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z929,Z4619,Z929,Z929⟩,⟨(R Z1812 u103 103),Z5666,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),Z6742,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3312 u96 96),(R Z7775 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z1143,(R (R Z4825 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1951,(R Z5840 u60 60),Z1951,Z1951⟩,⟨Z2777,Z7082,Z2777,Z2777⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,(R (R Z4831 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1962,Z5849,Z1962,Z1962⟩,⟨Z2782,Z7087,Z2782,Z2782⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3848,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1366,(R Z5318 u84 84),Z1366,Z1366⟩,⟨(R Z2185 u108 108),Z6196,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2933 113),(R (R Z7505 u24 24) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4266 u84 84),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5470 u60 60),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2490 49),(R Z6508 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3049,(R Z7622 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z934,Z4660,Z934,Z934⟩,⟨Z1818,Z5679,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6798,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3317,(R Z7793 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1197,(R (R Z4848 u8 8) u72 72),Z1197,Z1197⟩,⟨(R u39 Z1993 39),Z5988,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2815,Z7202,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1401,(R Z5361 u84 84),Z1401,Z1401⟩,⟨(R Z2236 u108 108),Z6264,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2978,Z7527,Z2978,Z2978⟩⟩,⟨⟨Z558,(R (R Z4302 u60 60) u84 84),Z558,Z558⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5541 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2513 113),Z6564,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3102 u108 108),(R Z7657 u24 24),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z988,(R Z4711 u60 60),Z988,Z988⟩,⟨Z1834,(R (R Z5722 u60 60) u96 96),Z1834,Z1834⟩,⟨Z2666,Z6829,Z2666,Z2666⟩,⟨Z3355,Z7844,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1292 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,(R Z6056 u24 24),Z2068,Z2068⟩,⟨Z2846,Z7269,Z2846,Z2846⟩⟩,⟨⟨(R u39 Z316 39),(R (R (R Z4005 u8 8) u72 72) u96 96),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5386 u84 84),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2313 109),Z6380,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2996,Z7543,Z2996,Z2996⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4492,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1723,(R Z5604 u96 96),Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R Z6628 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3195,Z7702,Z3195,Z3195⟩⟩,⟨⟨Z1065,(R (R (R (R Z4796 u8 8) u60 60) u72 72) u84 84),Z1065,Z1065⟩,⟨(R Z1866 u108 108),(R Z5752 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2719 113),(R Z6862 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1342,(R (R Z4890 u8 8) u72 72),Z1342,Z1342⟩,⟨Z2140,(R Z6124 u24 24),Z2140,Z2140⟩,⟨Z2880,(R Z7370 u108 108),Z2880,Z2880⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4033 u8 8) u72 72),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1492 93),(R (R Z5416 u60 60) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),Z6444,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3029,(R Z7567 u24 24),Z3029,Z3029⟩⟩,⟨⟨Z897,Z4566,Z897,Z897⟩,⟨Z1760,Z5639,Z1760,Z1760⟩,⟨(R u49 Z2578 49),Z6684,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3255,Z7745,Z3255,Z3255⟩⟩,⟨⟨Z1124,(R (R Z4813 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1931,Z5788,Z1931,Z1931⟩,⟨Z2763,(R Z6952 u108 108),Z2763,Z2763⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1172 u24 24),(R (R (R Z4835 u8 8) u60 60) u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1968,(R Z5857 u60 60),Z1968,Z1968⟩,⟨Z2786,Z7093,Z2786,Z2786⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3854,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1375,(R Z5340 u84 84),Z1375,Z1375⟩,⟨Z2189,Z6212,Z2189,Z2189⟩,⟨Z2946,(R (R Z7511 u24 24) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z524 15),(R Z4275 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5491 u60 60),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2496 49),Z6524,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3080,(R Z7633 u24 24),Z3080,Z3080⟩⟩,⟨⟨Z957,Z4668,Z957,Z957⟩,⟨Z1822,Z5703,Z1822,Z1822⟩,⟨Z2644,(R Z6806 u24 24),Z2644,Z2644⟩,⟨Z3323,(R (R Z7802 u64 64) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1231,(R (R (R Z4853 u8 8) u72 72) u96 96),Z1231,Z1231⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6003 u108 108),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2822,Z7207,Z2822,Z2822⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3882,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1407,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1407,Z1407⟩,⟨(R Z2240 u108 108),Z6280,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2984,Z7531,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z594 76),Z4415,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5555,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z6580,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7668 u24 24) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z997,(R Z4727 u60 60),Z997,Z997⟩,⟨Z1838,(R (R Z5735 u60 60) u96 96),Z1838,Z1838⟩,⟨(R Z2676 u84 84),Z6839,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3375,(R Z7850 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1307,(R (R (R Z4871 u8 8) u72 72) u112 112),Z1307,Z1307⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z6072,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2867,Z7309,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4011 u8 8) u72 72),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u76 Z1455 76),(R Z5397 u84 84),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2318 109),Z6396,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3011,(R Z7547 u108 108),Z3011,Z3011⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4513 u96 96),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1734,Z5611,Z1734,Z1734⟩,⟨(R u113 Z2551 113),(R Z6644 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3206,(R Z7722 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4800 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u108 108),Z5768,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2736,(R Z6866 u108 108),Z2736,Z2736⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1347,(R (R (R Z4894 u8 8) u72 72) u112 112),Z1347,Z1347⟩,⟨Z2151,Z6140,Z2151,Z2151⟩,⟨Z2884,(R Z7489 u24 24),Z2884,Z2884⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R (R (R Z4037 u8 8) u60 60) u72 72),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5429,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6460 u24 24),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3033,(R Z7573 u24 24),Z3033,Z3033⟩⟩,⟨⟨Z905,Z4585,Z905,Z905⟩,⟨Z1765,Z5648,Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R Z6700 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3261,(R Z7758 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z1134,(R (R Z4817 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1941,Z5801,Z1941,Z1941⟩,⟨Z2770,(R Z6985 u108 108),Z2770,Z2770⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1181,(R (R Z4839 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1973,(R Z5864 u112 112),Z1973,Z1973⟩,⟨Z2796,(R Z7127 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨Z1382,(R (R Z5347 u84 84) u112 112),Z1382,Z1382⟩,⟨Z2198,Z6228,Z2198,Z2198⟩,⟨(R Z2967 u60 60),(R Z7515 u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4285 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1566 29),Z5498,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2502 49),Z6536,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3087,(R Z7638 u24 24),Z3087,Z3087⟩⟩,⟨⟨Z962,(R Z4683 u60 60),Z962,Z962⟩,⟨Z1826,(R Z5710 u96 96),Z1826,Z1826⟩,⟨Z2651,(R Z6817 u64 64),Z2651,Z2651⟩,⟨Z3327,(R Z7816 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R (R Z4857 u8 8) u72 72) u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u39 Z2033 39),Z6016,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2835,(R Z7227 u24 24),Z2835,Z2835⟩⟩,⟨⟨(R u78 Z282 78),Z3886,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1411,(R Z5375 u84 84),Z1411,Z1411⟩,⟨Z2247,Z6352,Z2247,Z2247⟩,⟨Z2988,Z7535,Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4436,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5591,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6596,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7680 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1004,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1004,Z1004⟩,⟨Z1850,(R (R Z5740 u60 60) u96 96),Z1850,Z1850⟩,⟨(R Z2680 u84 84),(R Z6847 u64 64),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3418⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨Z1322,(R (R Z4875 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u109 Z2110 109),Z6088,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2872,(R Z7313 u108 108),Z2872,Z2872⟩⟩,⟨⟨Z406,(R (R Z4016 u8 8) u72 72),Z406,Z406⟩,⟨(R u29 Z1477 29),(R Z5402 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z6412,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3017,Z7552,Z3017,Z3017⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4543 u60 60) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1749,Z5616,Z1749,Z1749⟩,⟨(R u113 Z2555 113),Z6656,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3211,(R Z7731 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z1102,(R (R Z4804 u8 8) u72 72),Z1102,Z1102⟩,⟨(R u109 Z1905 109),Z5773,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,Z6876,Z2750,Z2750⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1353,(R (R (R Z4898 u8 8) u60 60) u72 72),Z1353,Z1353⟩,⟨Z2157,Z6160,Z2157,Z2157⟩,⟨Z2889,Z7493,Z2889,Z2889⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4041 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1505 29),Z5444,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),(R Z6476 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3038,(R Z7587 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z926,(R Z4603 u112 112),Z926,Z926⟩,⟨Z1799,(R Z5659 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2602 113),(R Z6724 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3295,(R Z7767 u64 64),Z3295,Z3295⟩⟩,⟨⟨Z1138,(R (R Z4822 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1947,Z5813,Z1947,Z1947⟩,⟨Z2774,Z7029,Z2774,Z2774⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1187,(R (R (R Z4844 u8 8) u72 72) u112 112),Z1187,Z1187⟩,⟨(R u39 Z1983 39),Z5968,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2803 39),(R Z7151 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u1 Z207 1),Z3874,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1394,(R Z5357 u84 84),Z1394,Z1394⟩,⟨Z2229,(R Z6248 u24 24),Z2229,Z2229⟩,⟨(R Z2972 u60 60),Z7522,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4296 u84 84) u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1590 93),Z5525,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6548,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3096,(R Z7644 u24 24),Z3096,Z3096⟩⟩,⟨⟨(R Z983 u84 84),(R Z4694 u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1830,(R Z5715 u96 96),Z1830,Z1830⟩,⟨Z2659,(R Z6823 u24 24),Z2659,Z2659⟩,⟨Z3339,(R (R Z7829 u64 64) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1255 29),(R (R Z4862 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,Z6032,Z2041,Z2041⟩,⟨(R Z2839 u103 103),(R Z7241 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3992 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1415,(R (R Z5379 u60 60) u84 84),Z1415,Z1415⟩,⟨(R (R Z2267 u12 12) u60 60),Z6368,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2992,(R Z7539 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4458 u60 60),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5596,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6612,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3180 u64 64),(R (R Z7687 u24 24) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4792 u8 8) u72 72) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1857,(R Z5748 u96 96),Z1857,Z1857⟩,⟨(R u49 Z2693 49),Z6851,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1330,(R (R (R Z4886 u8 8) u60 60) u72 72),Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6108,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2876,(R (R Z7342 u24 24) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4028 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),(R (R (R Z5409 u60 60) u84 84) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z6428,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3022 u60 60),Z7559,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4556,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z5634,Z1754,Z1754⟩,⟨Z2574,(R Z6672 u64 64),Z2574,Z2574⟩,⟨(R Z3237 u47 47),(R Z7740 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z4809 u8 8) u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1924,(R Z5783 u60 60),Z1924,Z1924⟩,⟨Z2756,Z6887,Z2756,Z2756⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1357,(R (R (R Z4902 u8 8) u60 60) u72 72),Z1357,Z1357⟩,⟨Z2180,Z6180,Z2180,Z2180⟩,⟨(R u49 Z2895 49),(R Z7500 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4046 u8 8) u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5458 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6492 u24 24) u64 64),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3044,(R Z7605 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R Z930 u84 84),Z4620,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1813 u103 103),(R Z5669 u60 60),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),(R Z6778 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7776 u108 108),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z1144,(R (R Z4826 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1954,Z5841,Z1954,Z1954⟩,⟨Z2778,(R Z7083 u24 24),Z2778,Z2778⟩,Z3585⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37385 ok37385)
