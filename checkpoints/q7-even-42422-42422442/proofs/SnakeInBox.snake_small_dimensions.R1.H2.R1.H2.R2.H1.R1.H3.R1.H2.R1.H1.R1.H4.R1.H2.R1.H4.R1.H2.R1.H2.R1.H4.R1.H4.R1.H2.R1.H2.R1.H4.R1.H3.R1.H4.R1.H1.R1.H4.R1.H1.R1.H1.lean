import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s32293 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473723) (lf 882802293115224112) (lf 286725)) (node (lf 130303739076749) (lf 107214598111286) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 9297969747952281223198) (lf 1663115) (lf 1663115)) (node (lf 16577798375) (lf 127553751810152) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3228009) (lf 9002839847275296391180) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 1135023667417153620) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 9371864818334892130348) (lf 14430134419) (lf 14430134419)) (node (lf 16040960233) (lf 882790749048438804) (lf 16040960233) (lf 16040960233))) (node (node (lf 5838725143) (lf 117658683621392) (lf 8707691955289546227748) (lf 5838725143)) (node (lf 466997) (lf 819754091852234768) (lf 466997) (lf 466997)) (node (lf 5973385289) (lf 963869282075738164) (lf 5973385289) (lf 5973385289)) (node (lf 9372058511608756486326) (lf 1130512369932877872) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3557072901) (lf 1144003926154002462) (lf 3557072901) (lf 3557072901)) (node (lf 12819292335) (lf 1144008871808172060) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 963882476215304264) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 738667313829806092) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3227975) (lf 1044942874817134660) (lf 1597587)) (node (lf 91276186993368266130636814) (lf 954868685058244672) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724082885) (lf 7822338308443889827870) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960523) (lf 1130484879725854732) (lf 7449960523) (lf 7449960523))) (node (node (lf 112161729912964) (lf 3195253) (lf 6493929531958414721038) (lf 112161729912964)) (node (lf 103916265447573) (lf 1135030264486920288) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 9371756733043346669614) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 792718756635082774) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551422750854) (lf 107213926793244) (lf 9076689904751377694788) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 105557948629008) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 9298167918430513791028) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 134155989614776) (lf 972878684984377400) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 127005875364007) (lf 954857684640227372) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 1144013269854748700) (lf 581699) (lf 581699)) (node (lf 827459) (lf 9371900864724097204300) (lf 827459) (lf 827459)) (node (lf 3490073) (lf 891790800672309262) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 1098992667415445584) (lf 13221666949)) (node (lf 8781505959783715651726) (lf 116553870278723) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730823) (lf 9297942734051098345516) (lf 16040730823) (lf 16040730823)) (node (lf 139104127639725) (lf 972862741059141644) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225005488064806924) (lf 3539325) (lf 8781442893991406600212) (lf 1225005488064806924)) (node (lf 31339772698647) (lf 123151744991248) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 963865983540854830) (lf 65426781003799) (lf 65426781003799)) (node (lf 13724936101521842143284) (lf 1130500274499485732) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10478020865789331144716) (lf 116559171977244) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224227824150015983770) (lf 1135019264605519888) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 7822338321638029361206) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703804) (lf 1130531062973005892) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1333096279248781348) (lf 918829992434565166) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1026937276964839618) (lf 116553870278684) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925283) (lf 138002668584987) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 1062930885047582740) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3473755) (lf 6789068428839538032652) (lf 13355901063)) (node (lf 12953460911) (lf 954875284275494988) (lf 12953460911) (lf 12953460911)) (node (lf 53331750395921) (lf 864785691287486508) (lf 53331750395921) (lf 53331750395921)) (node (lf 1648386740300103726) (lf 1130531059349127182) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 5704491029) (lf 107213926793232) (lf 8560036930209727168534) (lf 5704491029)) (node (lf 105015642742935) (lf 864785690750451728) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 9372080992216517935150) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162423) (lf 1130511269750145062) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1573022) (lf 810737553727979550) (lf 1573022) (lf 1573022)) (node (lf 16980091053) (lf 918821190502694940) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 1135012667535720512) (lf 16980353229) (lf 16980353229)) (node (lf 8523849793) (lf 1130534362313244752) (lf 8523849793) (lf 8523849793))) (node (node (lf 26941055082509) (lf 918841538447507508) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 1135030259721961500) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 101165472743480) (lf 15906676933) (lf 15906676933)) (node (lf 3506479) (lf 828752500516913188) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1044931879700856880) (lf 1138821)) (node (lf 8707709976289488486540) (lf 963870386754863158) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 7527091324072197799966) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 138004548092012) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 3244397) (lf 7674737324360576057356) (lf 42333143965709)) (node (lf 64325255864357) (lf 1008923975214694486) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 9371900847131911159852) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040927409) (lf 1130517865612050452) (lf 16040927409) (lf 16040927409))) (node (node (lf 47832447049751) (lf 123151745310736) (lf 9076590809066900946982) (lf 47832447049751)) (node (lf 12953526455) (lf 963869282075574288) (lf 12953526455) (lf 12953526455)) (node (lf 15101272279) (lf 7822338320538517733428) (lf 15101272279) (lf 15101272279)) (node (lf 16577798361) (lf 1130522265537675312) (lf 16577798361) (lf 16577798361))) (node (node (lf 125906229502117) (lf 878297596391964716) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 954858784151683100) (lf 17114325167) (lf 17114325167)) (node (lf 6510338137) (lf 1008922871206674504) (lf 6510338137) (lf 6510338137)) (node (lf 3244303) (lf 882782501905924108) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3408201) (lf 1107993269600436292) (lf 4630618117)) (node (lf 97318524510375) (lf 963877535526600768) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724033677) (lf 7896161313535881281566) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1130494775330652172) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879765196810) (lf 3162487) (lf 6493929535256949604372) (lf 9961448981879765196810)) (node (lf 134702591025301) (lf 1144052854756982908) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 7896026214343152943150) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 891797948437413910) (lf 16577880275) (lf 16577880275))) (node (node (lf 5973155861) (lf 107214463729692) (lf 8781623064364780814404) (lf 5973155861)) (node (lf 1548443) (lf 1008911876090232848) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 7527136373262611120182) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 1098979474550980664) (lf 2072827) (lf 2072827))) (node (node (lf 1035927981061849222) (lf 1008913530458210348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 954863182198259740) (lf 1630403) (lf 1630403)) (node (lf 942147) (lf 9298167931624653324364) (lf 942147) (lf 942147)) (node (lf 3473693) (lf 1062927586512699406) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 1071975467697684568) (lf 1543626759)) (node (lf 3288719405) (lf 117660831105096) (lf 3288719405) (lf 3288719405)) (node (lf 13624729743) (lf 7822230229749414133804) (lf 13624729743) (lf 13624729743)) (node (lf 15906676909) (lf 1062934733606715404) (lf 15906676909) (lf 15906676909))) (node (node (lf 1225023082331250700) (lf 3441023) (lf 8560117993903508357140) (lf 1225023082331250700)) (node (lf 65424633159703) (lf 810734797835190288) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 7822338317239982850094) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576181) (lf 1044925283906158628) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663780156267462668) (lf 117653516083228) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 1135023662652096528) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 9371864823832450269238) (lf 6510321693) (lf 6510321693)) (node (lf 2089087) (lf 1130537660042870852) (lf 2089087) (lf 2089087))) (node (node (lf 3154485291) (lf 1008913530592428078) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172895966150788) (lf 139646433034268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 137998239858702) (lf 7315726437) (lf 7315726437)) (node (lf 3375401) (lf 747680010642702358) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9195012228) (lf 3375457) (lf 9002677717688710758412) (lf 9195012228)) (node (lf 3691421747) (lf 1135019267223158860) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632368042000) (lf 9298023798844391161900) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040943791) (lf 1130534357884059662) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136283269) (lf 107214463729680) (lf 7674674279463350894614) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 963864884028997648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 7822239241346715402292) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783987) (lf 1130522264866586662) (lf 17114783987) (lf 17114783987))) (node (node (lf 15033958558) (lf 86866250981406) (lf 15033958558) (lf 15033958558)) (node (lf 4362592287) (lf 1134993975837704220) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 8265060184905422045248) (lf 8523620447) (lf 8523620447)) (node (lf 211114689265728) (lf 1130533263338471512) (lf 211114689265728) (lf 211114689265728))) (node (node (lf 90671650296583557193433100) (lf 1008905283517022260) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852101) (lf 7527046288075924013086) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 107761267335236) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 972867688593031204) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 891813890416492600) (lf 1138823)) (node (lf 26941189349415) (lf 1135007172595253302) (lf 26941189349415) (lf 26941189349415)) (node (lf 59929625468997) (lf 7822284265248361283614) (lf 59929625468997) (lf 59929625468997)) (node (lf 15503777959) (lf 138005084962932) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 8781587004781436207116) (lf 81000834017446539126980612)) (node (lf 93089501971846011145191444) (lf 1135024764781297750) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632900) (lf 9298167914032467279916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906513073) (lf 1130531059751780372) (lf 15906513073) (lf 15906513073))) (node (node (lf 100615985488007) (lf 138551552344080) (lf 8560118009296671146032) (lf 100615985488007)) (node (lf 499763) (lf 864791188308672528) (lf 499763) (lf 499763)) (node (lf 761939) (lf 9371864822732938641460) (lf 761939) (lf 761939)) (node (lf 16443580601) (lf 1130533260654116912) (lf 16443580601) (lf 16443580601))) (node (node (lf 1026919682631049378) (lf 864785697394393132) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11806208975238779568176) (lf 1144009971319816220) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321425) (lf 1135024762163740744) (lf 15101321425) (lf 15101321425)) (node (lf 3440913) (lf 1044912088491556876) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9463472261) (lf 3260747) (lf 1062958372838277190) (lf 9463472261)) (node (lf 96218744414351) (lf 1135012670153392192) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 9298122870339612098590) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944845590572) (lf 1130504670935449612) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 96217938911367) (lf 3277175) (lf 6125057704176870785044) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 94560953008144) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 7527136368864564609070) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 1130522263792844822) (lf 2007157) (lf 2007157))) (node (node (lf 153937533927446) (lf 105557613084700) (lf 8707800060372300988486) (lf 153937533927446)) (node (lf 1564827) (lf 116553870278672) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 9298023804341949300790) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 891820488761327684) (lf 2072701) (lf 2072701))) (node (node (lf 7046750245) (lf 1144008874291871788) (lf 7046750245) (lf 7046750245)) (node (lf 46734412161093) (lf 105557948629020) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 9371909876321398472788) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 747678911131074580) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 1071984263790706792) (lf 9597689991)) (node (lf 3288719377) (lf 138546787188803) (lf 3288719377) (lf 3288719377)) (node (lf 999913480043151502) (lf 9371756731943835041836) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 139104127590605) (lf 1107970729880502284) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 10938974224) (lf 9076680871163843870740) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 954849988058529808) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 9371864819434403758126) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547861) (lf 1130534359360454692) (lf 16443547861) (lf 16443547861))) (node (node (lf 10551960982613777399830) (lf 138549404860444) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 1144031961552699408) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 9298122883533751631926) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227967) (lf 1130531063107223622) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11611234443) (lf 1144009973803499566) (lf 11611234443) (lf 11611234443)) (node (lf 12027736542807803314182) (lf 1135019264605519900) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 137998776729622) (lf 7315693605) (lf 7315693605)) (node (lf 3375405) (lf 891795198718820374) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122436) (lf 3514795) (lf 6494001588452941152268) (lf 1122436)) (node (lf 16308936883) (lf 1144026463994478659) (lf 16308936883) (lf 16308936883)) (node (lf 15101206733) (lf 963864884029227052) (lf 15101206733) (lf 15101206733)) (node (lf 2089199) (lf 747682760227078164) (lf 2089199) (lf 2089199))) (node (node (lf 954862087049461892) (lf 105557613084688) (lf 8781695096670051434518) (lf 954862087049461892)) (node (lf 1515577) (lf 864786790262095888) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 7527136372163099492404) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783959) (lf 1130533259983028262) (lf 17114783959) (lf 17114783959))) (node (node (lf 352291) (lf 954849988058832926) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 819749693805658140) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 9298113881832055013440) (lf 8523603999) (lf 8523603999)) (node (lf 3195139) (lf 1130533264412213352) (lf 3195139) (lf 3195139))) (node (node (lf 90673421238057828838834188) (lf 1135006070465912884) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12101460473106039095364) (lf 9371720695450234617886) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7986815079) (lf 114358336749595) (lf 7986815079) (lf 7986815079)) (node (lf 3408183) (lf 828753600028540966) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 1062950676256882744) (lf 1204363)) (node (lf 25841409253391) (lf 107215269199936) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 963857187447832606) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908967) (lf 1130481581190922252) (lf 1908967) (lf 1908967))) (node (node (lf 112159649513604) (lf 3285391) (lf 8707908114877520871436) (lf 112159649513604)) (node (lf 93091568025198314593222676) (lf 1144031961552699459) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726246480931749908) (lf 7527082325669036064814) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1071986469257216176) (lf 1130537656821645332) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 963857191810515078) (lf 89620801110044) (lf 9076680890955053170744) (lf 963857191810515078)) (node (lf 516123) (lf 963870381587218448) (lf 516123) (lf 516123)) (node (lf 778315) (lf 9371900851529957670964) (lf 778315) (lf 778315)) (node (lf 135256306679992) (lf 882806692436803640) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1368103) (lf 918828887084204067) (lf 1368103) (lf 1368103)) (node (lf 12953559217) (lf 918833285130780700) (lf 12953559217) (lf 12953559217)) (node (lf 1013431976714764496) (lf 1144052852273938504) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375385) (lf 747675612596191246) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 972891877848842320) (lf 10000375941)) (node (lf 131404458745999) (lf 1144019866924638272) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854107422429315212) (lf 7527055302971760164908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484331) (lf 1130512367516958732) (lf 16980484331) (lf 16980484331))) (node (node (lf 26939175854093) (lf 3391869) (lf 6494001592850987663380) (lf 26939175854093)) (node (lf 9002857885867424645268) (lf 4832067600) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 9298023799943902789678) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798484) (lf 747687700647411739) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 253979) (lf 13086818332) (lf 8707836094666878156880) (lf 253979)) (node (lf 2056371) (lf 139646433034256) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 963870381587365942) (lf 1728667) (lf 1728667)) (node (lf 68727329366077) (lf 972885277557686299) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825606693) (lf 819750800632234030) (lf 3825606693) (lf 3825606693)) (node (lf 97926681115943859833552900) (lf 1008911876090232860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 9371954913417183887446) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 891794099207192596) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134610055) (lf 3539287) (lf 6789041407241773760524) (lf 10134610055)) (node (lf 35737416605713) (lf 139651063988296) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071978770662473870) (lf 7896026213243641315372) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298226494919463764140) (lf 882790748645785614) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1946329107) (lf 86865915133968) (lf 6494001593950499291158) (lf 1946329107)) (node (lf 105015777091751) (lf 1144001175226662928) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 8265105211006091182126) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664330421) (lf 1130500274633703462) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095695) (lf 139646432993308) (lf 12819095695) (lf 12819095695)) (node (lf 12953559213) (lf 774706000279355420) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 918839882200711232) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443547838) (lf 1130538759688732742) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8633859947400709554314) (lf 864790095440904244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430036103) (lf 1144030862041055260) (lf 14430036103) (lf 14430036103)) (node (lf 16443580645) (lf 91269868093478) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 1062931984559210518) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11476770955) (lf 3228003) (lf 7674638245168773726220) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 1008922871206674499) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 7822338316140471222316) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 828743699054944276) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080563219) (lf 13086818320) (lf 8560036937906308562980) (lf 2080563219)) (node (lf 4362543159) (lf 963865983540641808) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 9298023803242437673012) (lf 6510288983) (lf 6510288983)) (node (lf 16577650871) (lf 1130538757541249062) (lf 16577650871) (lf 16577650871))) (node (node (lf 1400995) (lf 1008893184392585246) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 954857684640038940) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 9371909865326282195008) (lf 15101321375) (lf 15101321375)) (node (lf 3326211) (lf 1130534364192292972) (lf 3326211) (lf 3326211))) (node (node (lf 103915728511141) (lf 1144021519816441908) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679563) (lf 810734799177547806) (lf 1679563) (lf 1679563)) (node (lf 7986798663) (lf 118756383326235) (lf 7986798663) (lf 7986798663)) (node (lf 3522871) (lf 972868788104658982) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 891809492369981488) (lf 90119)) (node (lf 6936768500368374268044) (lf 918834390481076278) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 9371756724247253647390) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 127552476635240) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3309929) (lf 7674728317161321299980) (lf 1155085)) (node (lf 29140480991253) (lf 1144030864524427348) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309182611) (lf 7896161321232462676012) (lf 16309182611) (lf 16309182611)) (node (lf 16040960209) (lf 891797948303196180) (lf 16040960209) (lf 16040960209))) (node (node (lf 3691175943) (lf 117653516083216) (lf 9076626836764408348708) (lf 3691175943)) (node (lf 532537) (lf 98960878764048) (lf 532537) (lf 532537)) (node (lf 6510288969) (lf 1008905279020531764) (lf 6510288969) (lf 6510288969)) (node (lf 16577896681) (lf 936845489918836784) (lf 16577896681) (lf 16577896681))) (node (node (lf 6778429477) (lf 1144001175226966046) (lf 6778429477) (lf 6778429477)) (node (lf 12819292319) (lf 864786790262095900) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 1008918473160097864) (lf 1826975) (lf 1826975)) (node (lf 3178765) (lf 747674513084563468) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 1062957273326649412) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 954868679756505152) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871749) (lf 7896125284738862252062) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 738675560435449868) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3228021) (lf 6493992582353198022670) (lf 1171471)) (node (lf 134702859493557) (lf 1144037461594194016) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510599237781) (lf 7084369475098456277038) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679219) (lf 828747553654112278) (lf 7852679219) (lf 7852679219))) (node (node (lf 3825393685) (lf 95668450738204) (lf 7969930296323065118788) (lf 3825393685)) (node (lf 1564861) (lf 918839882200645648) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 9371954894725486215220) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 1130522266074546232) (lf 2056315) (lf 2056315))) (node (node (lf 819750800901554310) (lf 954870334929666092) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 614467) (lf 864791188308672540) (lf 614467) (lf 614467)) (node (lf 876647) (lf 8265105227498765598796) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 936826796946096142) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 1107999866670202960) (lf 13221798021)) (node (lf 8781505959783715618958) (lf 116561319460936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027382927) (lf 9371729710346070769708) (lf 14027382927) (lf 14027382927)) (node (lf 130307900154029) (lf 1130522263121756172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023080250851340) (lf 3359103) (lf 9076590799171296296980) (lf 1225023080250851340)) (node (lf 65424767508519) (lf 138546786828304) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907479) (lf 1008901980485648430) (lf 65427317907479) (lf 65427317907479)) (node (lf 16980549875) (lf 828752501791981604) (lf 16980549875) (lf 16980549875))) (node (node (lf 10478164980977407000588) (lf 116553870237724) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 1144026463994478608) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 7896125297933001785398) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054572732) (lf 1130533261996294212) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1333122668064800806) (lf 954858789453594670) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 954875284410613892) (lf 117653516124188) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990851) (lf 85221547507724) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 1098959682066612244) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 7674512144379207122956) (lf 13356032135)) (node (lf 12953460909) (lf 963882476215304259) (lf 12953460909) (lf 12953460909)) (node (lf 53331750363153) (lf 7527136367765052981292) (lf 53331750363153) (lf 53331750363153)) (node (lf 1648386740300070958) (lf 1062934733740933134) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 5704687637) (lf 95668450738192) (lf 6789194535126662774806) (lf 5704687637)) (node (lf 135801968320663) (lf 94562832187408) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 7084369478396991160372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 1130512369261789222) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1835166) (lf 819744752982736926) (lf 1835166) (lf 1835166)) (node (lf 1564735) (lf 954849988058529820) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471756) (lf 1144019866924679232) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8523620417) (lf 1130537660848177232) (lf 8523620417) (lf 8523620417))) (node (node (lf 59926672416805) (lf 954862087988478004) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852103) (lf 1144037459110920220) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 138001058431032) (lf 15906676901) (lf 15906676901)) (node (lf 3277107) (lf 882795696045457444) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1062946278210371632) (lf 1204357)) (node (lf 8707709974640019669132) (lf 1008906383028650038) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 7822239229252087496734) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 130852286693486) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 3260781) (lf 7969930265536739541004) (lf 42334217707533)) (node (lf 64325255864341) (lf 1008923970718318659) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 8265105209906579554348) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040730801) (lf 972862741596012564) (lf 16040730801) (lf 16040730801))) (node (node (lf 100615985488019) (lf 123158389325840) (lf 7674674288259443916838) (lf 100615985488019)) (node (lf 12953526453) (lf 1008905279020367888) (lf 12953526453) (lf 12953526453)) (node (lf 15101272277) (lf 7896125296833490157620) (lf 15101272277) (lf 15101272277)) (node (lf 16577798329) (lf 1044931880975925296) (lf 16577798329) (lf 16577798329))) (node (node (lf 125905692565637) (lf 810742501865848876) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325151) (lf 963865983540641820) (lf 17114325151) (lf 17114325151)) (node (lf 6510288977) (lf 1135023662652096584) (lf 6510288977) (lf 6510288977)) (node (lf 3326223) (lf 891789701160681484) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 936857583271673926) (lf 2483200005)) (node (lf 105015240155303) (lf 1008911880586788928) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629957) (lf 8265096195010743402526) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 792718755963994124) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961448981879765196806) (lf 3211639) (lf 6789077440436839301140) (lf 9961448981879765196806)) (node (lf 103915996881045) (lf 1144052852273938499) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 8264961095818015064110) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 936833944711200790) (lf 16577880243) (lf 16577880243))) (node (node (lf 153935386165268) (lf 100066497314844) (lf 9076770969544670511172) (lf 153935386165268)) (node (lf 2056381) (lf 1135012667535654928) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 7822284278442500816950) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 1130537659237564472) (lf 2089211) (lf 2089211))) (node (node (lf 8486322024707295297670) (lf 1135001675037114412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 1008906378532012060) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 9371954907919625748556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 1098956383531728910) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3490133) (lf 1098997065461956696) (lf 4764852231)) (node (lf 35737416622125) (lf 123151745351747) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966907023) (lf 7896017206044386557996) (lf 14966907023) (lf 14966907023)) (node (lf 16980484301) (lf 1130533258238197772) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422740499) (lf 3473791) (lf 9076626827968315326484) (lf 3422740499)) (node (lf 93694038668630720082395158) (lf 819741997224149008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 7896125293534955274286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 1130531060825522212) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 123156241842204) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 1144030862041055248) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 8265096208204882935862) (lf 6241820749) (lf 6241820749)) (node (lf 8523800687) (lf 1130538759554515012) (lf 8523800687) (lf 8523800687))) (node (node (lf 3154468875) (lf 1135002774548742190) (lf 3154468875) (lf 3154468875)) (node (lf 1630279) (lf 954875276826345500) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 85222084378644) (lf 7852597349) (lf 7852597349)) (node (lf 3408169) (lf 792716006916489238) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9195012228) (lf 3408225) (lf 6125057699778824273932) (lf 9195012228)) (node (lf 92487031301390908245950482) (lf 1135019264605519939) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101206733) (lf 9371810775139363586092) (lf 15101206733) (lf 15101206733)) (node (lf 17114718439) (lf 698140415546802196) (lf 17114718439) (lf 17114718439))) (node (node (lf 98966046916740) (lf 100066497314832) (lf 8560117995003019984918) (lf 98966046916740)) (node (lf 9076626847213796245654) (lf 1008900880973791248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 8264961099116549947444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 1044926383417786406) (lf 16577880279) (lf 16577880279))) (node (node (lf 1835200) (lf 918823944785068062) (lf 1835200) (lf 1835200)) (node (lf 8523358271) (lf 1144001175226662940) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 9298077853035035983936) (lf 6510338079) (lf 6510338079)) (node (lf 211114689036352) (lf 1130534362850115672) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 90673421238059478307651620) (lf 1008905279020490804) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 7822194193255813709854) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 138001863737412) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506485) (lf 1044925282631090212) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 936849886690279480) (lf 1204359)) (node (lf 26941189316623) (lf 1144014371850010678) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 9298023791147809767454) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 135250333204598) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835723) (lf 3211631) (lf 9002947933666353479692) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 1135024766928781398) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 9371954890327439704108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 15638077617) (lf 1130533258775068692) (lf 15638077617) (lf 15638077617))) (node (node (lf 118208171532423) (lf 139648916504592) (lf 8707691961886615994416) (lf 118208171532423)) (node (lf 499755) (lf 100060390408208) (lf 499755) (lf 499755)) (node (lf 761931) (lf 7896161325630509187124) (lf 761931) (lf 761931)) (node (lf 16443449529) (lf 1071953478740197424) (lf 16443449529) (lf 16443449529))) (node (node (lf 1026915284114751620) (lf 864785690951942188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575609) (lf 819754091852234780) (lf 12953575609) (lf 12953575609)) (node (lf 15101305049) (lf 1144031961552699464) (lf 15101305049) (lf 15101305049)) (node (lf 3457297) (lf 1062926487001071628) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 1071965572093034566) (lf 10000343173)) (node (lf 131403384971431) (lf 1135012667535679552) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 9298167906335885885470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429720636300764741676) (lf 882782497342185484) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671480967) (lf 3449251) (lf 6789140490831622602772) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 95660598853648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 7822284274044454305838) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415221) (lf 1044920335768289302) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 153937533927444) (lf 107215269134364) (lf 9076734941847163109446) (lf 153937533927444)) (node (lf 2056383) (lf 117653516124176) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 9371810780636921724982) (lf 1826971) (lf 1826971)) (node (lf 8389566573) (lf 1130512371275055172) (lf 8389566573) (lf 8389566573))) (node (node (lf 3825606695) (lf 1144008871808360492) (lf 3825606695) (lf 3825606695)) (node (lf 97926681115943860034904130) (lf 918839882200645660) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 9298167936022699835476) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 792714907404861460) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 1099005861554978920) (lf 10134560903)) (node (lf 35737416622097) (lf 138551552344136) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071971074081079438) (lf 7084369473998944649260) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 139104127590573) (lf 747682759824424974) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 4496523280) (lf 9076770943156391444500) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 963857187447488528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881991) (lf 7896161322331974303790) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547829) (lf 1130537657895387172) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551960982613777399822) (lf 138546787147804) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 1135030259721961488) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 9371909859828724056118) (lf 6241755165) (lf 6241755165)) (node (lf 115457101795695841518534718) (lf 1130533262130511942) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15772000427) (lf 1144009971319988270) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 1144026463994478620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 90170356465700) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 936831194992607254) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006739467) (lf 3539297) (lf 6789149493632830849036) (lf 1006739467)) (node (lf 12282388627) (lf 1144026468625399884) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1008900880974020652) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 1130494775867523092) (lf 17114718383) (lf 17114718383))) (node (node (lf 954862087049461892) (lf 107215269134352) (lf 9076843001849941131286) (lf 954862087049461892)) (node (lf 35737953558581) (lf 95662343831568) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 7822284277342989189172) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783927) (lf 1071947981182058534) (lf 17114783927) (lf 17114783927))) (node (node (lf 417827) (lf 963859941058854942) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 864785690750451740) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 9371900858127027437632) (lf 15101321431) (lf 15101321431)) (node (lf 3219847) (lf 1130534363923857512) (lf 3219847) (lf 3219847))) (node (node (lf 90673421238059478307602444) (lf 1135014320561684532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12101532535098593321028) (lf 783713201413275678) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7047274567) (lf 114359612276816) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 882796795557085222) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 891820487486259268) (lf 1335435)) (node (lf 61026049810471) (lf 918839888039215168) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 1008893184392626206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908965) (lf 666609712476880908) (lf 1908965) (lf 1908965))) (node (node (lf 918828891447050372) (lf 3342703) (lf 6493920524759159963662) (lf 918828891447050372)) (node (lf 101716973740197) (lf 1144031966183538774) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400518164) (lf 7822230230848925761582) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 130857723101360) (lf 738675561106538518) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 963870386419851410) (lf 86865915133980) (lf 8707908139066776682552) (lf 963870386419851410)) (node (lf 1007679) (lf 1008906378532012048) (lf 1007679) (lf 1007679)) (node (lf 1007711) (lf 8265105214304626065460) (lf 1007711) (lf 1007711)) (node (lf 135256306548920) (lf 1130511270958104632) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 3691372583) (lf 918828892922937388) (lf 3691372583) (lf 3691372583)) (node (lf 12953526449) (lf 963869282075574300) (lf 12953526449) (lf 12953526449)) (node (lf 843877) (lf 7896161338824648720460) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 792711608869978126) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 1044949471886901328) (lf 11074117765)) (node (lf 7010555477762724118670) (lf 1144021520621748288) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 7822203208151649861676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 936833944040112140) (lf 15906726093) (lf 15906726093))) (node (node (lf 44531361898509) (lf 3416479) (lf 6789149498030877360148) (lf 44531361898509)) (node (lf 1499191) (lf 112155286536208) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 9371810776238875213870) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101522781798452) (lf 747687708499165220) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1302683) (lf 112161125400604) (lf 8707908152260916215888) (lf 1302683)) (node (lf 1400987) (lf 954875276826345488) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1008906378532159542) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 972885282054144068) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7046832165) (lf 864786796906020910) (lf 7046832165) (lf 7046832165)) (node (lf 125908377247941) (lf 1135012667535654940) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 9372081014206750490710) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 936830095480979476) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 5534689831825006821388) (lf 11208351879)) (node (lf 4362477585) (lf 954875276826345507) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 8264961094718503436332) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1130511268139532302) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 107212987154448) (lf 6789149499130388987926) (lf 29139004465171)) (node (lf 101717107859607) (lf 783720896249823248) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 9298122879135705120814) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298262528114529304756) (lf 828753594659684379) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14966841503) (lf 139651063988252) (lf 14966841503) (lf 14966841503)) (node (lf 16980123837) (lf 819741997224149020) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 954868679756546112) (lf 16980386013) (lf 16980386013)) (node (lf 1148555359906676926) (lf 1130522267685158992) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1417261) (lf 864790088998453300) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 1008923970718318620) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 137999850471462) (lf 15638241477) (lf 15638241477)) (node (lf 3408175) (lf 1107967980832997398) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13624254603) (lf 3342691) (lf 8707655913298387664908) (lf 13624254603)) (node (lf 1482805) (lf 1008922877850550356) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 7896125292435443646508) (lf 16309199059) (lf 16309199059)) (node (lf 17114718439) (lf 828747553519894548) (lf 17114718439) (lf 17114718439))) (node (node (lf 3691175955) (lf 112163272884240) (lf 6789194542823244169252) (lf 3691175955)) (node (lf 466999) (lf 1008901980485435408) (lf 466999) (lf 466999)) (node (lf 5973401673) (lf 9371810779537410097204) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421719) (lf 882802294390292528) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1466531) (lf 1008913529518686238) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 963864884028997660) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 9298167925027583557696) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 639588122027474956) (lf 3350935) (lf 3350935))) (node (node (lf 97318390243469) (lf 864791194952532022) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 7527082316872943042590) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 118757658787928) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 1044926382142717990) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 936845488643768368) (lf 77978150488493595035746308)) (node (lf 8707709976289488486564) (lf 918834384642531382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 7084369466302363254814) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257831) (lf 138004279656552) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559941) (lf 3178861) (lf 7969876222341210996748) (lf 15944059559941)) (node (lf 64324987412517) (lf 1144030862041055299) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 8265096202707324796972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040960177) (lf 1130512368053829652) (lf 16040960177) (lf 16040960177))) (node (node (lf 5838659591) (lf 117660831105040) (lf 6789194543922755797030) (lf 5838659591)) (node (lf 106115288719541) (lf 918833285130780688) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509781) (lf 1135006070465953844) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577896665) (lf 1130517867491098672) (lf 16577896665) (lf 16577896665))) (node (node (lf 88255274414894044026257412) (lf 1144021518340046878) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 95662343831580) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 1135019264605519944) (lf 17114587295) (lf 17114587295)) (node (lf 3244301) (lf 792710509358350348) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1071964472581406788) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 963875884313002048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 9298077834343338311710) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 1130493675819008012) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603766799) (lf 3277173) (lf 6789149494732342476814) (lf 25840603766799)) (node (lf 101716973625493) (lf 1144037459110920259) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 819750794525327406) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 1130504671606538262) (lf 16577896691) (lf 16577896691))) (node (node (lf 5972877333) (lf 98966985670684) (lf 8707800059272789360708) (lf 5972877333)) (node (lf 1548467) (lf 954868679756480528) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 9372080995515052818484) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 1130531062167699512) (lf 1024123) (lf 1024123))) (node (node (lf 1035927981531652258) (lf 1008900885470511148) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 680003) (lf 100060390408220) (lf 680003) (lf 680003)) (node (lf 942183) (lf 9298122895628379537484) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 972855593965125646) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 1044953869933412440) (lf 7231862348606289805445)) (node (lf 8781505959233624260750) (lf 117658683621448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 810742495758942252) (lf 16040730767) (lf 16040730767)) (node (lf 16980484325) (lf 1044920335097200652) (lf 16980484325) (lf 16980484325))) (node (node (lf 10035389090457605750796) (lf 3383707) (lf 7231952420594004721684) (lf 10035389090457605750796)) (node (lf 65424767508503) (lf 139646432673808) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 1135002771931070510) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662549) (lf 1130504672546062372) (lf 16443662549) (lf 16443662549))) (node (node (lf 10478164998020038606868) (lf 116561319460892) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 963886874261880848) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 8265060179407863906358) (lf 6510321741) (lf 6510321741)) (node (lf 1139548160517701820) (lf 1130534361507938372) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1333122668064800804) (lf 1008901984982138926) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 1026932878448541828) (lf 123151745351708) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990819) (lf 137998105640972) (lf 1990819) (lf 1990819)) (node (lf 3260711) (lf 1107966881321369620) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 7969660049559096819724) (lf 7305658333200028598407)) (node (lf 105564995961004) (lf 1008918473160097859) (lf 105564995961004) (lf 105564995961004)) (node (lf 1513254010118275088) (lf 7896071249239915102252) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 17114718443) (lf 1130533258372415502) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004465157) (lf 98966985670672) (lf 9076590800270807924758) (lf 29139004465157)) (node (lf 7010591510958326464662) (lf 918828887084204048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 819754093060210740) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798732086116386390070) (lf 936839992360697894) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 15033958558) (lf 864780749256523806) (lf 15033958558) (lf 15033958558)) (node (lf 4362592311) (lf 963857187447488540) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 7822338327135587500096) (lf 1826911) (lf 1826911)) (node (lf 8389402689) (lf 1130538760359821392) (lf 8389402689) (lf 8389402689))) (node (node (lf 59926672416781) (lf 954862082686738484) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874311) (lf 1144052852273938460) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 107761266884635) (lf 16443547845) (lf 16443547845)) (node (lf 3375413) (lf 891802895300214820) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 1098975075229401136) (lf 1335429)) (node (lf 8707709976289488437388) (lf 1008906378532118582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 864777994706092062) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781959) (lf 138004682309742) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 3309933) (lf 8560226075896518934540) (lf 42334217805837)) (node (lf 33538661720085) (lf 1008923977362178134) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327403610133) (lf 9298122878036193493036) (lf 64327403610133) (lf 64327403610133)) (node (lf 15906709713) (lf 1130522263658627092) (lf 15906709713) (lf 15906709713))) (node (node (lf 118208171532435) (lf 138549404860432) (lf 8560118003799113007142) (lf 118208171532435)) (node (lf 105565532897460) (lf 1135006070465789968) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159866687700) (lf 8265060178308352278580) (lf 123159866687700) (lf 123159866687700)) (node (lf 16577667257) (lf 1130531061630828592) (lf 16577667257) (lf 16577667257))) (node (node (lf 125906229436549) (lf 878300894926897196) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 1008901980485435420) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 1144030862041055304) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375377) (lf 936825697434468364) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 972886380290703430) (lf 4630683653)) (node (lf 97318524477583) (lf 1008911876090257472) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 9298113863140357341214) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792233005) (lf 792710508485935116) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911371) (lf 3228023) (lf 7969669061156398088212) (lf 96217938911371)) (node (lf 134702322458773) (lf 1144052856904466556) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 9371765740242601426990) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16309182643) (lf 1130517865746268182) (lf 16309182643) (lf 16309182643))) (node (node (lf 153937533648916) (lf 100060054863900) (lf 9076843027138708570180) (lf 153937533648916)) (node (lf 1564851) (lf 1144019866924613648) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 7896071254737473241142) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 1107986673805738040) (lf 2056435) (lf 2056435))) (node (node (lf 3288653861) (lf 1135001672419401772) (lf 3288653861) (lf 3288653861)) (node (lf 1728707) (lf 1135007169977434140) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 9372081008709192351820) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 675621317093015572) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3539285) (lf 1108004264716714072) (lf 4764917767)) (node (lf 26941189365777) (lf 123158389325896) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040648847) (lf 8264952087519248678956) (lf 16040648847) (lf 16040648847)) (node (lf 16980484269) (lf 1071941932861472780) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 3244417) (lf 7305793440084505690132) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 86866250678288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 8265060175009817395246) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549845) (lf 1062939682415673380) (lf 16980549845) (lf 16980549845))) (node (node (lf 10551816850382935736334) (lf 123151745310748) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 1008923970718318608) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 9371900852629469298742) (lf 8389369941) (lf 8389369941)) (node (lf 8523800671) (lf 1130517868967493702) (lf 8523800671) (lf 8523800671))) (node (node (lf 7181033515) (lf 1135002771931029550) (lf 7181033515) (lf 7181033515)) (node (lf 56630687899719) (lf 963882476215304220) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258181) (lf 137998642511892) (lf 7047258181) (lf 7047258181)) (node (lf 3457321) (lf 828744803935518742) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9195012228) (lf 3440993) (lf 6493992581253686394892) (lf 9195012228)) (node (lf 12282405043) (lf 1135019269370642508) (lf 12282405043) (lf 12282405043)) (node (lf 1712333) (lf 918828887084433452) (lf 1712333) (lf 1712333)) (node (lf 1958119) (lf 1130485979774369812) (lf 1958119) (lf 1958119))) (node (node (lf 116558232961156) (lf 100060054863888) (lf 8560172038198548529174) (lf 116558232961156)) (node (lf 9076653869361651826838) (lf 1135001672419213328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 9297978767246163886132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 1130531060959739942) (lf 16577880247) (lf 16577880247))) (node (node (lf 303139) (lf 918821190502998046) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 783720896249823260) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 9371864829330008408128) (lf 8523604055) (lf 8523604055)) (node (lf 3162371) (lf 1130537661385048152) (lf 3162371) (lf 3162371))) (node (node (lf 90673421184014633310388236) (lf 1008913530995081268) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333745221) (lf 7895981169550786134046) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 108862054137926) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 1062939681140604964) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 972878683709308984) (lf 1335431)) (node (lf 61026184060967) (lf 1144014369366499382) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 918821190503039006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 138005219180662) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 3244399) (lf 9076734909961325903884) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 1144031961552699427) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 9372080991117006307372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 130857723298000) (lf 1130534358286712852) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 118209782210711) (lf 139646432993296) (lf 9076626843361478115376) (lf 118209782210711)) (node (lf 516147) (lf 918834384642424848) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 8265096207105371308084) (lf 1007709) (lf 1007709)) (node (lf 15638143161) (lf 1130534360165761072) (lf 15638143161) (lf 15638143161))) (node (node (lf 1026919682161262724) (lf 94568939323436) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575601) (lf 864790088797028380) (lf 12953575601) (lf 12953575601)) (node (lf 15101305041) (lf 1135030259721961544) (lf 15101305041) (lf 15101305041)) (node (lf 3490065) (lf 666610819303374862) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 1098987169857306694) (lf 11074084997)) (node (lf 131404458746023) (lf 1135014321366990912) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 6641611587432091074604) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429788191944845393964) (lf 882790748511567884) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 11745353871) (lf 3187075) (lf 7969732111551181389844) (lf 11745353871)) (node (lf 9002839869819446395028) (lf 98959536390160) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 7896071250339426730030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329300533) (lf 1130531059885998102) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1269787) (lf 10939334684) (lf 8707836089169320017990) (lf 1269787)) (node (lf 1466539) (lf 123151745351696) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 918834384642572342) (lf 1728715) (lf 1728715)) (node (lf 8389566557) (lf 936856485035114564) (lf 8389566557) (lf 8389566557))) (node (node (lf 7046832167) (lf 1144021519279570988) (lf 7046832167) (lf 7046832167)) (node (lf 97926681079912863791333380) (lf 954868679756480540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 9371954912317672259668) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 828743704423890964) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3473751) (lf 1108013060809736296) (lf 11208302727)) (node (lf 4362477613) (lf 139648916504648) (lf 4362477613) (lf 4362477613)) (node (lf 1071978771065159822) (lf 819749695013699628) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 130307497500845) (lf 792718756098211854) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 13086457872) (lf 9076843000750429503508) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1008893184392282128) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 8265096203806836424750) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443416757) (lf 1130538757407031332) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671546511) (lf 138551552344092) (lf 10671546511) (lf 10671546511)) (node (lf 8389107741) (lf 1144037459110920208) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 9298167919530025418806) (lf 8389369885) (lf 8389369885)) (node (lf 1148555360443678942) (lf 1130534361642156102) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11745452171) (lf 1144021519413788718) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504384708614) (lf 963886874261880860) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 137999716253732) (lf 6778560549) (lf 6778560549)) (node (lf 3457325) (lf 972859992011636758) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5033287691) (lf 3162467) (lf 7674593209172499939340) (lf 5033287691)) (node (lf 16308953267) (lf 963886874261880899) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 1135001672419442732) (lf 5839167571) (lf 5839167571)) (node (lf 1958063) (lf 792718756500865044) (lf 1958063) (lf 1958063))) (node (node (lf 116560313360516) (lf 10939334672) (lf 6494001601647080685604) (lf 116560313360516)) (node (lf 3825655861) (lf 918829986595848208) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 7896071253637961613364) (lf 5973401685) (lf 5973401685)) (node (lf 16577781975) (lf 1130534359494672422) (lf 16577781975) (lf 16577781975))) (node (node (lf 1351843) (lf 963857187447791646) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 94562832187420) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 8265105220901695832128) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 1130537662458789992) (lf 3227907) (lf 3227907))) (node (node (lf 97318390292645) (lf 1144013272338382900) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 7527055295275178770462) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 114358337101904) (lf 7047274535) (lf 7047274535)) (node (lf 3473719) (lf 891803994811842598) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597579) (lf 3162439) (lf 936856483760046148) (lf 1597579)) (node (lf 61027123585063) (lf 918839882200670272) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939107644646129676) (lf 1134993975838048286) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 698139315498287116) (lf 7449976939) (lf 7449976939))) (node (node (lf 112161729912970) (lf 3482023) (lf 6789068429939049660430) (lf 112161729912970)) (node (lf 99517816152213) (lf 1135030262339436640) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 8264952088618760306734) (lf 119311307530437) (lf 119311307530437)) (node (lf 130857454665904) (lf 747682760361295894) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 963870385950048390) (lf 94568939094044) (lf 7674737355146901635140) (lf 963870385950048390)) (node (lf 417835) (lf 1135007169977434128) (lf 417835) (lf 417835)) (node (lf 680011) (lf 9298122882434240004148) (lf 680011) (lf 680011)) (node (lf 1108019664322756792) (lf 1130512370469748792) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 88859811120685952352403462) (lf 918841537910636588) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 869299194305118384) (lf 1008905279020367900) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 876645) (lf 8265096220299510841420) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 828740405889007630) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3539277) (lf 1062963870396416080) (lf 13221601413)) (node (lf 8781505959783715651750) (lf 112155286896707) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027415751) (lf 7895990184446622285868) (lf 14027415751) (lf 14027415751)) (node (lf 15906726061) (lf 1130517865075179532) (lf 15906726061) (lf 15906726061))) (node (node (lf 44533509398543) (lf 3441021) (lf 9076545763175022510100) (lf 44533509398543)) (node (lf 31339772796967) (lf 116553869918224) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 918829986596061230) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781667380) (lf 1130494776941264932) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1269907) (lf 112155286855708) (lf 9076843033735778336848) (lf 1269907)) (node (lf 2056363) (lf 963882476215304208) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1135007169977581622) (lf 1663131) (lf 1663131)) (node (lf 139104664527037) (lf 1130522266879852612) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7046897701) (lf 864786790463569966) (lf 7046897701) (lf 7046897701)) (node (lf 117111747289221) (lf 1144019866924613660) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 9372081019704308629600) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 972858892500008980) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 6051198665889813790732) (lf 13355835527)) (node (lf 106114751783085) (lf 954875282128011340) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 9297978762848117375020) (lf 53331750395977) (lf 53331750395977)) (node (lf 1648386740300103782) (lf 1130517865209397262) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 46731190509587) (lf 94568939094032) (lf 7231871356900223533078) (lf 46731190509587)) (node (lf 135802102669479) (lf 810742494416699408) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 9371909855430677545006) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 828753601303609382) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140077751713934) (lf 774708756708950046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 864777994168942620) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 963875879145504832) (lf 14832804045) (lf 14832804045)) (node (lf 9408965512754617893054) (lf 1130531063778312272) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 26941055131685) (lf 98966985834548) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453701) (lf 1135024762163740700) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 96767426232368) (lf 15638241445) (lf 15638241445)) (node (lf 3440943) (lf 747687707224096804) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11476787339) (lf 3178857) (lf 7674674273965792755724) (lf 11476787339)) (node (lf 31339638579237) (lf 1135023665269669972) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 8265060173910305767468) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 828743703551475732) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838659603) (lf 116559171977232) (lf 8560081973902582349860) (lf 5838659603)) (node (lf 4362543157) (lf 1135002771930857488) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332425) (lf 918833285130944564) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805995245751) (lf 1130511270421233712) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351717) (lf 1134996726899245086) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 1008900880973791260) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 9372081002112122585152) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 666609719791747084) (lf 3449251) (lf 3449251))) (node (node (lf 130304007577765) (lf 864791188510081078) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 7822230222052832739358) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 138003205914712) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 1062940780652232742) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 1106053) (lf 3375425) (lf 972874285662797872) (lf 1106053)) (node (lf 8707655931444491223180) (lf 954863187500105782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710789) (lf 819741998432305182) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577847527) (lf 129752775065708) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957921293) (lf 3195245) (lf 8707745985290935238668) (lf 24740957921293)) (node (lf 31339638464533) (lf 1144030866671910996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 9298113870836938735660) (lf 1744981) (lf 1744981)) (node (lf 16040927441) (lf 936833944576983060) (lf 16040927441) (lf 16040927441))) (node (node (lf 5838921751) (lf 123156241842192) (lf 8560081975002093977638) (lf 5838921751)) (node (lf 12416639157) (lf 954862082686615568) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 1144013269854912564) (lf 14564384981) (lf 14564384981)) (node (lf 16577896633) (lf 972874286937866288) (lf 16577896633) (lf 16577896633))) (node (node (lf 99517413499013) (lf 783720904101576748) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 918829986595848220) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1144026463994478664) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 828739306377379852) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3375433) (lf 1098986070345678916) (lf 1409392645)) (node (lf 91277957943850287122137102) (lf 963875879145463872) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323589) (lf 9371864810638310735902) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 747682759690207244) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448974183116652550) (lf 3309941) (lf 6124994653782087483412) (lf 9961448974183116652550)) (node (lf 134702591025317) (lf 1144037463741677664) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 7822239238048180518958) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 1130511268676403222) (lf 16443662547) (lf 16443662547))) (node (node (lf 5973155863) (lf 98960543219740) (lf 8707836088069808390212) (lf 5973155863)) (node (lf 1548459) (lf 963875879145439248) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 864791188845625398) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 1130534360702631992) (lf 1040507) (lf 1040507))) (node (node (lf 1035923583015338118) (lf 1008900880973979692) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1614019) (lf 918834384642424860) (lf 1614019) (lf 1614019)) (node (lf 876611) (lf 9371909871923351961676) (lf 876611) (lf 876611)) (node (lf 3440925) (lf 1044913188003184654) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3391829) (lf 1062968268442927192) (lf 1105927)) (node (lf 1450033) (lf 117653516124227) (lf 1450033) (lf 1450033)) (node (lf 16040681671) (lf 7527082324569524437036) (lf 16040681671) (lf 16040681671)) (node (lf 15906676941) (lf 1130531059214909452) (lf 15906676941) (lf 15906676941))) (node (node (lf 1225023082331250702) (lf 3408255) (lf 7969822183543728963604) (lf 1225023082331250702)) (node (lf 30239992635415) (lf 774706000279355408) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 1144009971320029230) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662517) (lf 882795697320525860) (lf 16443662517) (lf 16443662517))) (node (node (lf 10478164998020038606860) (lf 117658683621404) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 1008922871206674448) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 9298077847537477845046) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 1098986071620747332) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400875) (lf 1008901980485607470) (lf 1400875) (lf 1400875)) (node (lf 1026937276495052932) (lf 138546787188764) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8929278100447367282850) (lf 85221681725454) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 738672811387944982) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9195012228) (lf 3318163) (lf 8559955859918876213260) (lf 9195012228)) (node (lf 1466419) (lf 1008918479804039244) (lf 1466419) (lf 1466419)) (node (lf 1513262256791060496) (lf 8265006130714777223212) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1958123) (lf 1071941932995690510) (lf 1958123) (lf 1958123))) (node (node (lf 46732801187861) (lf 98960543219728) (lf 7231952421693516349462) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 954857684640038928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 7527091336166825705524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798700558169410289718) (lf 1130517866820010022) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15033958558) (lf 864777994370547742) (lf 15033958558) (lf 15033958558)) (node (lf 4362592303) (lf 1008893184392282140) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 7896125303430559924288) (lf 6510338135) (lf 6510338135)) (node (lf 211114689265760) (lf 1130531064315183192) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 59926403915789) (lf 963869287243235380) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 774706002158518302) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 107762542510148) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 936838891574001700) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 882806691161735224) (lf 1597573)) (node (lf 1433647) (lf 1008913531129298998) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 7527136360068471586846) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 134150821576820) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 3342701) (lf 8707800028486463782924) (lf 80999653353768227677749252)) (node (lf 64324987297813) (lf 1135024762163740707) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 9371909854331165917228) (lf 64327135043605) (lf 64327135043605)) (node (lf 15906709681) (lf 1044920335634071572) (lf 15906709681) (lf 15906709681))) (node (node (lf 118209782145171) (lf 138546787147792) (lf 7969822198936891752496) (lf 118209782145171)) (node (lf 516157) (lf 1144013269854748688) (lf 516157) (lf 516157)) (node (lf 778333) (lf 9298077846437966217268) (lf 778333) (lf 778333)) (node (lf 16443580633) (lf 1062946279485440048) (lf 16443580633) (lf 16443580633))) (node (node (lf 810742502000967812) (lf 819749701120606252) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362543153) (lf 1135002771930857500) (lf 4362543153) (lf 4362543153)) (node (lf 15101321433) (lf 1008923970718318664) (lf 15101321433) (lf 15101321433)) (node (lf 3408145) (lf 972854494453497868) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 1044943974328762438) (lf 4630814725)) (node (lf 131403519221927) (lf 1008913531800387648) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886822541) (lf 9371900839435329765406) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845590604) (lf 1130500272888872972) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10671480971) (lf 3252619) (lf 9002686729286012026900) (lf 10671480971)) (node (lf 6936804533563976614036) (lf 86863432089616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8117540287063797563540) (lf 864786790799114286) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 972862741730230294) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261056277933637652) (lf 105564055535644) (lf 8560226107782356140102) (lf 1261056277933637652)) (node (lf 1564843) (lf 112155286896656) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 8265006136212335362102) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 1130538758749208632) (lf 2056427) (lf 2056427))) (node (node (lf 3825524773) (lf 1135014320024813612) (lf 3825524773) (lf 3825524773)) (node (lf 1613893) (lf 1144014369366392860) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 9298122900026426048596) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 738671711876317204) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 1062977064535949416) (lf 4765048839)) (node (lf 4362477615) (lf 138549404860488) (lf 4362477615) (lf 4362477615)) (node (lf 1071978771065159878) (lf 9297969755648862617644) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15906480301) (lf 1098963530625744908) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 3277185) (lf 7969876226739257507860) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 918821190502694928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 9298077843139431333934) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549813) (lf 1130533259848810532) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960965571011592206) (lf 123158389325852) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107765) (lf 1135024762163740688) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 8265105215404137693238) (lf 6241820701) (lf 6241820701)) (node (lf 69826975227999) (lf 972886377069330459) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11745468587) (lf 1135014320159031342) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504451858498) (lf 1008918473160097820) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 85222218596374) (lf 7315693637) (lf 7315693637)) (node (lf 3506473) (lf 882787999464062998) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1122438) (lf 3473761) (lf 6789140486433576091660) (lf 1122438)) (node (lf 12148170899) (lf 1144026466477916236) (lf 12148170899) (lf 12148170899)) (node (lf 1843409) (lf 954857684640268332) (lf 1843409) (lf 1843409)) (node (lf 16040911023) (lf 1130493676355878932) (lf 16040911023) (lf 16040911023))) (node (node (lf 116560313360530) (lf 105564055535632) (lf 8560226081394077073430) (lf 116560313360530)) (node (lf 9076653868811560468630) (lf 1144008871808172048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 864790089333997620) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 1062940781927301158) (lf 17114783975) (lf 17114783975))) (node (node (lf 319523) (lf 954852741804097566) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 810742494416699420) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 7896161332227578953792) (lf 6376054815) (lf 6376054815)) (node (lf 3187075) (lf 1130538760896692312) (lf 3187075) (lf 3187075))) (node (node (lf 90673421238059478307651596) (lf 1135006073083625524) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333810761) (lf 8264916051025648255006) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 138001997955142) (lf 7449944167) (lf 7449944167)) (node (lf 3359031) (lf 792724803009511462) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1044936277747367992) (lf 1597575)) (node (lf 61026184060943) (lf 105557948653632) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344237589254090412032012) (lf 954849988058873886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621353597059760200) (lf 698136016963354636) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 94567463469188) (lf 3260783) (lf 8707836057283482812428) (lf 94567463469188)) (node (lf 93091568025196665124454420) (lf 1144031964036055126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974708232082422267924) (lf 7084360467899201519662) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 130857723297968) (lf 1098963531162615828) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 819742003734659206) (lf 139651063988240) (lf 7305793459875714990136) (lf 819742003734659206)) (node (lf 516139) (lf 954863182198259728) (lf 516139) (lf 516139)) (node (lf 778323) (lf 9298113875234985246772) (lf 778323) (lf 778323)) (node (lf 135256306680024) (lf 1130538758212337712) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 8412526040113556504708) (lf 107213927022636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559225) (lf 98960878764060) (lf 12953559225) (lf 12953559225)) (node (lf 15101272273) (lf 1144037459110920264) (lf 15101272273) (lf 15101272273)) (node (lf 3522833) (lf 738668413341433870) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3440973) (lf 1107994369112064070) (lf 13221568645)) (node (lf 131403384938639) (lf 1144019869408149568) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 7084333445201925619756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429788191944442740780) (lf 891797947766325260) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 783713206178758790) (lf 3219847) (lf 9076536755975767752724) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 100059182235664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 8265006131814288850990) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329169461) (lf 1107970730551590934) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 237595) (lf 4832387100) (lf 9076843028238220197958) (lf 237595)) (node (lf 1466523) (lf 138546787188752) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 954863182198407222) (lf 2056403) (lf 2056403)) (node (lf 8389566525) (lf 1130517868833275972) (lf 8389566525) (lf 8389566525))) (node (node (lf 7046897703) (lf 810743601377476654) (lf 7046897703) (lf 7046897703)) (node (lf 97926681115941660810297348) (lf 963875879145439260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 9298167937122211463254) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 882786899952435220) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 1108015259832991852) (lf 13355786375)) (node (lf 3288702993) (lf 139646433034307) (lf 3288702993) (lf 3288702993)) (node (lf 1071978771065127054) (lf 7527091331768779194412) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 139104127393965) (lf 1130504671069667342) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 89620801110032) (lf 6789140491931134230550) (lf 1220629)) (node (lf 101717107957911) (lf 1134993975837704208) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 9371900848231422787630) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 792724804284579878) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12819095703) (lf 139648916504604) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 1144052852273938448) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 9371954895824997842998) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443678910) (lf 1130537660177088582) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15772016811) (lf 819754099167117364) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 1008922871206674460) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 91268592222235) (lf 15906709733) (lf 15906709733)) (node (lf 3506477) (lf 1044917586049695766) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597722763) (lf 3195235) (lf 6789194529629104635916) (lf 9597722763)) (node (lf 16308920467) (lf 963886881576763476) (lf 16308920467) (lf 16308920467)) (node (lf 5704933395) (lf 1144008871808401452) (lf 5704933395) (lf 5704933395)) (node (lf 17114718443) (lf 1130500273425743892) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237015) (lf 4832387088) (lf 6789149506826970382372) (lf 1237015)) (node (lf 3825655861) (lf 954858784151683088) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 8265006135112823734324) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 1130537658029604902) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368227) (lf 1008895937332641822) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 918828887084204060) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 9298122889031309770816) (lf 17114603743) (lf 17114603743)) (node (lf 3318163) (lf 1130538761970434152) (lf 3318163) (lf 3318163))) (node (node (lf 130304007577771) (lf 1144013269854871604) (lf 130304007577771) (lf 130304007577771)) (node (lf 12175328511995280900106) (lf 7822203200455068467230) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449927751) (lf 138002669043792) (lf 7449927751) (lf 7449927751)) (node (lf 3506487) (lf 936839991085629478) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335443) (lf 3211591) (lf 972885280779075652) (lf 1335443)) (node (lf 61026049777679) (lf 918841539252813888) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 1144001175227007006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742795) (lf 666609718919331852) (lf 7315742795) (lf 7315742795))) (node (node (lf 918828891447050372) (lf 3178869) (lf 6124994650483552600078) (lf 918828891447050372)) (node (lf 103916265447589) (lf 1135030259721961539) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530389) (lf 9297969756748374245422) (lf 119311307530389) (lf 119311307530389)) (node (lf 129757943038128) (lf 1130494776001740822) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 963870386419851398) (lf 94562496643100) (lf 7969885260326791331908) (lf 963870386419851398)) (node (lf 417819) (lf 1144014369366392848) (lf 417819) (lf 417819)) (node (lf 614427) (lf 9371909858729212428340) (lf 614427) (lf 614427)) (node (lf 135255501242552) (lf 1130517868027969592) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 100617059360903) (lf 954857689941966892) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 1135006070465789980) (lf 565315) (lf 565315)) (node (lf 942181) (lf 9298113888429124780108) (lf 942181) (lf 942181)) (node (lf 3473689) (lf 882783601417551886) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 1071971069651173456) (lf 11074183301)) (node (lf 8781442908838841073806) (lf 112163272884296) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966988999) (lf 8264925065921484406828) (lf 14966988999) (lf 14966988999)) (node (lf 139104127639757) (lf 972854491231772684) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44533509398541) (lf 3473789) (lf 6789194534027151147028) (lf 44533509398541)) (node (lf 31339772796951) (lf 117653515763728) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254295) (lf 954858784151896110) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724904574675183108148) (lf 792723704772952100) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269899) (lf 112163272884252) (lf 9076843038133824847960) (lf 1269899)) (node (lf 2056347) (lf 1008918473160097808) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 1144014369366540342) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703836) (lf 1044942876092203076) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7046897713) (lf 107214061240366) (lf 7046897713) (lf 7046897713)) (node (lf 125908377182341) (lf 112155286896668) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925315) (lf 10402988155) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 1044916486538067988) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3440987) (lf 6493920523659648335884) (lf 11208417415)) (node (lf 11879702701) (lf 954875276826345539) (lf 11879702701) (lf 11879702701)) (node (lf 44535388905489) (lf 9371765739143089799212) (lf 44535388905489) (lf 44535388905489)) (node (lf 1648378493627318318) (lf 1130522263255973902) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 3557007381) (lf 94562496643088) (lf 7674593214670058078230) (lf 3557007381)) (node (lf 100617327796375) (lf 819749693805658128) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 9298167915131978907694) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260727) (lf 882796796832153638) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15101075615) (lf 783715955963707422) (lf 15101075615) (lf 15101075615)) (node (lf 16980091061) (lf 86866250678300) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 1008911876090298432) (lf 16980353237) (lf 16980353237)) (node (lf 8523849825) (lf 1130533262801600592) (lf 8523849825) (lf 8523849825))) (node (node (lf 24741897609229) (lf 918833290969448500) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964805) (lf 1144031961552699420) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 138000521560112) (lf 16443613413) (lf 16443613413)) (node (lf 3457327) (lf 792723703497883684) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624270987) (lf 3211625) (lf 8707691942095406694412) (lf 13624270987)) (node (lf 31339638579221) (lf 1135023662652096579) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309215443) (lf 9298077842039919706156) (lf 16309215443) (lf 16309215443)) (node (lf 17114718383) (lf 1130504671472320532) (lf 17114718383) (lf 17114718383))) (node (node (lf 3691241495) (lf 116553870237712) (lf 8560118002699601379364) (lf 3691241495)) (node (lf 4362543157) (lf 1144009971319816208) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 954862082686779444) (lf 6510288981) (lf 6510288981)) (node (lf 140204310192311) (lf 891809493645049904) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3557138469) (lf 1134993975838007326) (lf 3557138469) (lf 3557138469)) (node (lf 17114341567) (lf 1135001672419213340) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 954875276826345544) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 675616919046504460) (lf 3514795) (lf 3514795))) (node (node (lf 130304812916909) (lf 100066497462326) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925323) (lf 8264952079822667284510) (lf 1925323) (lf 1925323)) (node (lf 16040927463) (lf 127552476479515) (lf 16040927463) (lf 16040927463)) (node (lf 3440955) (lf 828759097586679856) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p32293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x832930c52708a9496e290832124b6218a908c02d2421497e0758019012d49761d484d705d948ae2f0922aa2b30e048ac47ab8f560c8492dc8711005496602a81a88f8f20143e342d585aa0d0292bc3f9086d49560288068903700dc8e243b7874200b424783b709ab135440d5253823a002c033518182ee0b8c8c052518a6a13b2927c17705ba183c0d2524d8b06492e1fc844e835305dc0d448479176211a908c39f0b9a4842924c14b02cd12a63d2839087a70e841e944a189521282923c39f076d06ae02f817705c606aa1e8c5f307a148760bb921c87a712f41e9516f82ee0b748b7521d85b645ba8d1d21d108d06a630781a88cff19fc8d1520380c2480a24fc49f0a7d112e225853e916f0ea403084e107b5221e1c6816088af22dc443445388a614bc22b52458ba6123c35f4787916a1e1a44ac8af1129490e0f285cf082648ba920c5db078d48fe0aa8118878f129c1e347fb918a1fec190523d86ba0ada91dc5750b313f9e0378fe68b37166c1e8523982ee45ba902d205014d12de37c82ea896712cc29284b6a46f00cc03451d78df213a2410c0a70f12208240ac815116e013c8eb5235806201a2919c53509c548ae1d3803d245548c61fc8454a45f1874319514b8c3a452a901c6030752480a916c64f0d3548ae21783c4885b10b4212853ea45315ec29f519d875218048ce45f78bee197a913c5f707a1489601c8098a4471ba42e34877916e21dc2d544df89be206a454c8b51151197630e865ca3af207c8eb41a985ba06a21e3c3a7078d48863ca87b0878f01041e3521f8c0a467a90ec8bb10d6163290dc1770351486601c875aa42f001c00b85e5094a0f1a90ac4d51045207629784309027207440944d590ce220c30b44d189aa134429f51cb873e174c24483b689d70ea48e544e989d214b4275521388f2139a908c48b076d483e02a806890eb0e9c43a520d87360582905c5f9098a0f4a176c60d00ae0f6a175c2eb065a0bb2904c035240f015c03652058f861e264578788a40713641ed52018016001c08b51ff800e04628fec5c50b6e08b402d81a685731bc4379811a856b0ae419282b4a2df018c8b751fb8b0219c43aa5179871245e28fcc5290a460e143ac411f8062019c008809a8237047c009811a8eaf1bcc3ab51f78be2172c350861710fa22d445486e4a3eb05d401d818ea3e70fe422851f1819a03aa45fc8bf0fab22743ea407f88ae113c03f80b6a3df072411244a1894214fa8f6c077012d47ae045908ea3d3033408c481d916a20741e851e78c4619628f2c077016d478e03b809a8357183c0d5441f86f6107a3f9c8b30fe5478603b8098a3bf04fc04c51dd88f61aba450c8b71141476e0bc81d10045476600a85c6a3af17f41e8c3a107a1229644c88a4a3ab010407651d382ee182c2e340d381a6134424251d18aea11428e7c3e51bdd3a6679582871d3122f645e8849916621228e6c3a7239700dc1e351c98b8e1cb4354853e876b0e7c1da43cf87420f3a8e3c8b51039471602980688d4f1cb435351c3873e17341f583b48d4f1a9c29f51c1839e01f405b51bf8db21d0a3adc0cd01d902862c2838b0eb5027604e8009014146f623080c4a3771cac2be86ff0eb146e609c836f01fe05428dbc37f0e561ba43ac47458e560dfc2bb87590c0e0d6c2ad87450c4646a28dac5772365107e0e7825d0481106620c8513083d46ce395837f0eb546c626591af8efa1eca8d6c5610e8946ae1ff872f0b0219dc3ad832f0c4d46a639487430e8a1a942ef85c681eb098434b40ef81de002c07a407182ea00d42f382a7032901be038800700dd469e029806e8ee701041e14771800a1dcc3b851a590da1e76459879ca3470e243ae51a18bb60f028cfc17705b606a23abc3850ead467626b83daa33705dc30281a6846301f411880b6a33309d41a051978aba10da8cac26d05cd464e0aa80b7003204628c8c0cd02391d76395875ca31f0e9c1e3518d874e05d402180229cd3178421583c09123157429f4777916a224226fc777114d10fe21e843f09be14fa733ce691cce14fa8c5c5e900860f123e0c86710351dee0aa8117003202da115c77b0f81020609f8080845308ac1148340a31315641fc846b0865460e2219182a30f15542a48c90a30b1cac3ad5183888209028c0c60f035145fe0bb81aaa2fb034408b517b816a09028bcc72b0b0219fc3ad517782ee18440d54785915e1e12444c8af111145d6325864f19211fb62ac84328f031e043f648cd915e23328b9c7290e8945c645b8814a2df18440d4516d911222bc40b484f918a213a429c79510d51f4e45d87d28efb1df4429485790ae21c43fb516186b245828b5c7e911661e9a8a5c5ab2296204a3abc72b0ead45a640a88b710fd459e0e7823ca2cb0bbc19a8244a2c705e40bd8340a2c3073c104515f8e520d8432b8746a2a30d948a847a590121e5645d87a48eff1dfc3ca47e791761f9a8aec3ab075a14fa8adc475099545661369157839e0d741a05155826e15540a2515386ce0d94652515184d20b3a43ac5e5078d203e3c0880e8edf1dbc43a85aa8fbf22743ef47d9918a1f628a7c479096122e645d88b8a29b201c3d7c8c50f5d1ede43887b691872314461514b916a21d28a4c77f0f55451e09b8087028e03148a2c7a511761e3a8a1c627067614fa8a0c3ff089d) (ReplayFast.packedGroup 6 0x4d36124934b839207ba9a4c64b08614d163399344901f203c29053478aee4d161c49184a687156c8b9534186f608f299fc60f03494cf635b829481ab120406a533b86b645ca99cc52509cd4cde02d81a2a66b48e42295333916e22bc17353318bc6064a997c35125e21adc3d688c126454cb62f18190a6571bcc3ac53298e4e1c946cc47e18f6e1f82993c19b04414c963eb914902914c8e31685510e750a4e18e81dd05254c863398756a63f1b3c3a1531d8c9218f42e3530d86c24c3298dc6f909cd4c6613682b2a62f14bc21b53158bc2463a989c3612623156c3a1530f8fe61eca986c55b25fd4c2e30581a4a6131eb442653078bc60652982c3d70b8d4c0e0cd82cca603035c15947f58fbe1fd297fc64d22e54bf63ef8222a5f70dd41bb8bf2a5f3037c0a252f7820e0b3a97ac2850ff54bce13487fa83e30a140f852eba5d6105a978c34b0a9602340738148a5df18140d252ed8f3604aa975c8390f514ba62f381908f371e543cd52e7807e063a972c5dd03214b8e0c8818f0b5a001c0d351bd811602941268153237a4b863c987b4a5bf00d40c9525b88ea496a96ec5770eb149b6247926ca5b717a4214423780b608da82bc06f20ad4b663fd87d103dd4b5e2f492c8a58300fc9605159834e456490d52d5807e179c1568194a5a7214426352d1807a0f0a967c3850eb14b3606682a501e14b2e1538194a593010c8c75169a2d20ed2269c43d099f134c267853ea58f165c1cd816aa58b129c3b944ab808212aa214c03d08514b0e41c88308897112422552c18bba198e15281948cc319842d186628bab17541da52bf87f6189a95ec26d05d14aee30881a6a573161c0b5520b817e482a95bc84910b54ad62f38194a567015494952b18a46139a957c5ad03254ab636a91dca55717740c9522988f248a2954c55d24ad4a9e01a91c4a54b486c0d3819522b2064a951c5e903294a861978208a53f015491a529d8bd2064a94dc1fb03254a6601a818ea52f15ec271529580a24a4e01a806688771fc41674435886a149c21d48b5a4be0fe4291844e846f08dc45a44a387060ba224fc4a3093d0f4e02683d2a5231b0c2e3484186f20e722cdc029081a166a41fc7d50fc5166e2328841107e45c48e3859a9043012c913821710414a3e13682aea51b183c0d3528b83ae171a055c52d0a6a1152054c38d2491000e0558003015149d693a8810a513160c0ae520ba1f210349055287a4ea43e2942c58702c9482e9058464a5070e6c837528187f210c293fc14b24fb161c0b1527b8296058293cc55b0e7d49de2e4861685af0b5c08e52758b9a1352939c87f0c2d49c641787a2a4df156421850f9805243e2936c5d3248d49ae9348c1901fe34e2934c1070202301a933c58307060572053c32305dd001600280a6a1ff176c1e250f788aa0fe403dc07b013122ee45d90ff21ee06d487d40058f12001292fc3f90865204e2f98812a4230154117520b9086205a902c7b90a41470e43e8616895712ac43a51bf80ae22728c9c58502b945962bb8598a2a30ff40405147870245922cdc59b0769450e38784b4a1fb18241ed50f9881a470a467c5e107892316296853508a122ee45d90fd036643e245dc1b7037e43d2117c22f116b182c0d348998a462262459c073043e48140ce48b18aea47ca457c61107b5227630183da9133149c228487b86a2451a43cc03924bd1dee02c877a90e301648c948678e5e450a214c3a7085121961d0920a90c71ca48df47458e8a46d20a2c1370289053609c814c82a704e40a9473b8e4a1cea0c2c16d0309051e09b8146829304dc0a44141826e05020a1c13702850ece1cf83b287730e7c1dc484b85e645420a8c13902a1053e09c814e833b05bc0ce47538e4e1d4a1eac3a107a920461f692108ff320443fc47b990221ee23d6c8110f591e5e4088796900721c4401483b90e2212a402c87110751e8643887a08ef320143bc478b900a1e2a411c867104520e644e8838905b227441647cd913a1f323c9c89d0f2520ae459882a8fd322cc3f44801917620023bac8bb0ee920d645d8834905f231441747ef918a1fba135c89904d5218644c88ce90bf22644584843915e210a3ffc8b50ffd1db645a876c8b5721ec2d5485d90f216aa290c8650a41216e42f852090632184290482f90b61482401c8630a41200642e852087ef20c41fb47ff905e0fda190c80306411ff63ff83208fc7200419047758ffa0c82135c7e304d500163ba80048edb1db400247798ef20012913c04b244d0bb61d482eca3bb1cb48ee40d3875a034a8fdc72b23f546b639491ac8ee70e9c3b94e69874e39a28d0c3a72341467e02f919e8463016c11840d5827a0352357c72d0d5d07660bc81d88eab1cac3aa47598e561d620d3c177034d06960bb81a4832f05d40cb419582ea06520c8c1750321064e0ba8192834705dc0d143c3874e0f0a1e4c3a70791189e39786268e871ca43a147418e521d0239fc7290e7d0f6e1d483da84f305ec13c4485875a12120c7c175031d057609d815c8e8f1ca43a343c5874e0f121e0c3a70781460602f91808cff160433f48b78c1a22da90fc05f243d46ee1c291ba81431cac050517780c645da8c5c3a72315457e2b0915e885310a41e25265804616e40d3526388f2138a929c05324a5083602a8177045a069a103c207064e)) (q (ReplayFast.packedGroup 6 0x17440b681e508823cc40dd8f3f011e06140dc828f1e321c447a3408f87421eec3de8785088a396403980b90096023c57380dd0ed9024609a8329067608244c485f71c2e11dc04884131c4e1a1c3c140918bee2624194833b0412385c09a8477088237b46fd81e5004a1ffc7138de70082372c71187bd0f0a38dc03980b901211ffe29e852b075e0f7c21c8c6c8f0706ec70044779bf60794194833b041214f4299852b086e37cc20785990b1631f209ac329067608244c485f71c2e079429e852b110a04d421b8df3081e391209ac329067608244c485f7110a36fc2778e1703ca009429e81350a5604ec22d888d075e0e7c2e78413087226645bb8be90b2e111463e8dc70ad615242c68073017221a404887830f0a110440b8ded077239243b68477105e187c3ff488d86520cec10489890bee221470b81e5004a389c6f3816d0082372c71184411bda0e8472484451b8e01cc05c888c9c93012c71bc4451b8d388e2e881e5030a06e40dd828f1bc238043888e0e911b22346e548859c2e14f42958037087222147138e231c6b04ec71b4e23806e00cc74081e51dde06ec71a8f3e910b14ac29e8037087200cc01a81e50826388c4428e871c8b02fc5724885882614ac29e843906520cdc2208c6d1d060f84747870f056e221271bc59702c5388e01b80350066388c5bb80df01c2311c36a8c789c6b00dc01a80330e1e388e5bb83290a560cdc29c82b7096a311c0738c789c2f14f42958dc3006e00d401984391cce388c0dd8e451c2e1a1c777870f1c3a38d429585391c8212bc2458c789c2f38747118e35065214ac19b85391c9e0adc25a8e4c911b1eec3de876d0f0a036404748858a5614f421c83290a721d1c25a8885188e2ddc63f8c790d6e039c74b48858d0e3bba433c88d0f820ed22fbc33b0662385c11e852b0a6614f429c886713120034007833700de17dc1d78e27037606e47008de10c0a176c0d485c70e221aba2fbc06f1b860794194833b0412385c724861d041e14f429584391bce490c20988850eee2b942fb8e369c9b123c1478c489c9301bc7054e3786760cc46e18ded017e460c6f94e279c4e010c01b8dd29c4f379c01a8ec69c2f392470b8dd31c2e392477581bb034e18147004e179c92385c71181bb035a39148cd8e269c2f14ac29e8989006e10e4194833b0412392473380371c2e38dc7634e17806e06ec0d68e1708263cfc8cd8ede9c9314ac29e813f027a463421c8989006a0ca419d82091b8607946f38e378826385e61c825115c92626194833b04124dec73183290676082409e8533066214ac09f8ec91c2e399c79a8989047a05dc0118e492706393471b8e45230a45cc4da89af0e961ccc72887031c9d3926733892126fa39224c4ce6713123b9429e813d0a6604fc729817700463b361d484589ccf399c9bf8e489c2f3b2473183290676082429e813d066214ac09f8439074e008c0bb823d1dca394c4c48e671c2e3922733c1e103ca3b32729ce53042e084c7794e538a7a14cc29585391ca608547334ee5827e04ec05b4ec99cc60ca419d82090a7a04f4198852b027e04ec7878e2b1e263afc77281e708720e9c0118177047a3b5c4c4821f016e3952731c3290676082429e813d0a5604fc7318f0f1c563b2475f8ee5086e10e41d3802302ee3b5c0d886871e153b9675f81e7027a04fc79a84131df60e9c01185b307893b267158f0f06520cec104853d027a14ac09f8175231a008c21c8efb0826267449f808711f5385e7138e171c46084c0f189889cc70ca419d82091cc64e0429e852b270e4dec7648687086e3b929bdc13d027e4dea9c3ce27035a06d471192ab1c893b9609e813f03ca3cd4777840f231a3b940d68fe6a6f7064c0ba85b100453cd609e813f133626740114eef9dde103c2058e349ddf38ec2098f349dd7374c0d68dd89d933b240dd81b51d753b2676481ad1dd5398e194833b041204f409f8eef004639240ba8ecd03c22474731899b01122372731ce4902ea3b340f0853d0a5610dc22288dd0172398a777c329067608249c08eef26f606b476653818a7a04f4295813f02ee008c1d385b108724e04724938703263b329c3c1e127094e06295853d074e10e49c081e3133a4e1c9c481bb1c894e26295853d074e10e40f1899d270e38d420586871c754e1e1d38413081e3cd40dd86871e7d4e062d8938103ca4e164ce938392424df604488e09c6f0ca419d82091c9238ac71b937ca703064c711537d9c5606d47134989827a04fc4c48987004538de09e813f02ee008c1d38e3526fa38dc9bfc1e31c454df60bb813d027e370c01a802326f716c40c94e37875238dc1f08996a6f304040a748638abe0d7c4315377811a051a9bac63b0c8e171a9b9c57f0df2045427353718fe6202a9b7c54925f103a607486d509654db6086811300454dae2b48727026e1524400536983aa09029b3c3a7075610c236bc6450c72171a364c6c90dae171a9b2c5670ad235e29b1c64b08714d862a4935a8f2f1e5c439535f84ae03220f9c5350a5e139a0f6c1f3062607b2928c57b24a211629aec46d24614d6e1a88087028d4d661ee9010917b153435b873b117a4d5e23a84f509294d2e1a2824b26954d562de86da880b1474202849284871bc42be8758847f090c197823ea6a71bc48fd53518de219fa9a7c05d07b5) (ReplayFast.packedGroup 6 0x398c2378d5e9d03165c38b4e758a121662726ce4d08a9399e32b91ac9cc70e2c1bf92849cb319dc2e34e5588da495a729c089028d39368f2805d089d389e37792229c170e2c2c280a10eb219ac911442b8716464a15ec31d06ca0e4415e822085a7108c215853e85a30b4c18a82d09c0315741fc92289be73e647cd81b51f4d1efe03087be9bbb01442284dd38c9e02624ccc01723b1221607180e1156912fe2228884897b109c8c54005826a12f425f806f000a37747008201133112fe25f820100de0012100c03b040112fe0378dd91bba374c0dc8de1243e01bc0dc8de11b9e14cc198852b0a721c5438584e71bf6384c3ac84bf0d1a1a046f985991c16162c3a58db89bb33bac6ee44bd826a1a3c25e4dcb807e383a636c0431c1d12f609a882500de12f46f08e4d1c0112f60378dd9097a05f4707803f000e08bc7138dcb1c1638046fd85cd102217bc1f684d4897b01bc19483371c6a209472985e31c1e07f401f819105661c3c6ec84bd18d937667008dd9036e3782636c53d1c6a394c70780070a6631b2729c82500de3784726868f1c0139466e98dd9035e3782727ce4f1c011bfe37f82ee89bf137c9224e4f9bb206c46e94e4d837a374a100c5e30402064a71bc1251e4138ae07682b69c1f07f49984e078bce4b2a6e1c715056536fe2f28dbe827f0cec194813f0132027401d820498db08bc22a4c598a7a14ac09f809d012e00f42184bed81461142412c39b033d12f6116805b045e12f240fc57102a517f630683da897b14f4299844f091b018c95d43d590120e4210bcdc71b8602ec6f9419f8276058206cc30b0739001604780071bba00146e3805b042e0ca419d819f042e023c0028dc700ba016c02c8dd91bba0cec19881b31bc20f54705823d042a1c2c06c43d5802a005c2ff8e36842f023c0028dc700b6376410b8ddc81b3373c6ec8ded0a660cc419b85391c260bbc27684c5059232a2002cddd011e00146f680631bb2036410bc1b51c0103666ee808f000a37b4031806106760f546e780070652036410b820287ab31b46ec42178e2a4b046fd81251b95067e10480d9a5563baa013c13b02c500160028dfb0796028c29e85330276058c2cb8450800b0f2c051853d0a66114404780051bb2017c6e784bd09de14cc29c83cb09ca370c6ee808506760ca401382171c161a0c1048e0703ca2ba2013c08f000a376402f8dcf09de14cc29c83cb09ca028c19d8331004e067c1208683097a370c6ee833b065204ec1048e0703ca316407f8bec804f023c02f8dcf097a13bc2998539079613940428af8800b13bc1d08dc300e6028c6ee8085011e011c003833b066214ac29c816f0332084c11d8eeb036a06cc7008de10bba4b040ca8dcb054e009c70784b1091a2e2406c800481f31bc42714085810a01bc07c80b91b8503e60378dc300de0214047804706520cc409d80bf1be6371c02e805b00b237b46ec8dcf0bfa05840b18597073a37ec25e83d5104a1f1c12880f9033a0b2470943d59bb217f41ea40f980de376404281b50e163802042c08f008e0cec1948533066214e409d8e2b1c9a395405d8ddd1e06014c02a80571c6a3a8476b823b1dfe3c1c272816f0bfa12f40b1808516ca021c0448bed184608242139188810b0e8403980a507aa2e2c40f80f9010a1dc2726c0511bb91e162f080370f0939260dd8fe6965f0ea4227408f80de023a45ec0e31179221611e80b68f072cbc55c808d15c504f633a823c811f04f43c1853d0a66113c04788850d02380209ec885027a38023ffc6c30d5d04f609e85330a721ffc90e87150352139c44e4e23827605923ffc7830a6604ec09e8329066214ac91c87ff0b320e740b347ff86620cdc8ce920305d104f66ec87831be6370c7118603011e0ea43ff853d067604f4198852b0a7204fc0d98eeb1bc205d48c692c10e2a10cc6f38dcb095e37ec206848b1c6e08f47058215199138de2eb83370a72188c2e387110e161aba711c8851c011e0e44287831c0131b60d98de0910b023c7118683110a1ffc09e813f18da3922711c885027a04fc7118e37231a39266f983eb1bcd391606f8c989c47388c71bc9990ffd388e44287ff067604f4198813f231a379c1f08ded088609040da92bb1bb1385e0468ada9b7f12941e045bd8b7a1962442c8851bf638d43ff8dbf1bce370c9058df2904301cc05c88209b7f1ffc09e813f18d922163ff813d027e22146f38c6da31a26660dd8dd2931301048f84885910a1ffa446c13d007e03b2442c1bf0b9a370c6f08029037606d46e98dd9110a20448e58dcb25aa383a442c1a91c2617c426a47ff80de37723dfc13d0276136408c47bb8bc21e1621383c48f071a34047476d8d9a1d0a2fbc30902c116d63a58d8681bb16d432c408f9312023c06e8efb006e377206ec08f1c563c3c4c480dd03ce17dc75f40dd811e262406e85f7806a377206ec52b0a7a0ebc21c808f1c563c3c20985cf13120ca419d82091bba3afc5bb8025006639d406f81850f7e1f0406e83b888ef2b8c5ba808918d9023e047813580de381a048c0dd18f1023e4c48329067608242fb8135012214e42958037006612bc29e84391c2e0794047841318da31e406e8e8b0ffe0fa474184411d0d03760708b76811f14e42958037006612bc0f280251c4e3cec740808f1dde31b42808c78811f))) (q (q (ReplayFast.packedGroup 6 0x104c8b454658f460dd43d7938ca8c71ea4043946183921f540f4545fa88605aaa2ec60f0e311b2633b86c88f371e6c09954538a9e514aa2dd1e5000e4782a26d44d201151661b78eeaa8af222444054558a9e0d1ca29c0e1028951460be9410a7b31ca476380a10b0a181c9ec4cb784b6094465b544f86f60e72a26cfdf03623fbaa21c30b2885512e66a8b8d19b251260709356a88f003c01080eca88b48dc019801301d9510e131835d2883058c1be839c8d9319ec364543f8022068aa1ec64d0d2d50ee0448142a8730d54729543783663fcaa1ac35522a950ce30c871ea863193ca17c46d0d3550b623f86eb0d8e4e7aa15d31d272a171aa14c6e3020e3f6a777c4751ddd509e05a8244a84b0f84815542384da0b92a10c7af0dc1507e128819b1fdd4036460873aa0174034399900a9ba7374c101541da74a4a22a0dcddf1bc606fc70254198a46149c22c54179f363e1405d9004a82b3e5c7ce81bd1f4d1e7e3c9879ea8130abc36a80ec9b6b36e45f18db50aaa3c4c0709408a827183c02d81a6a823035c157540f890a14faa06ce97281745140604e598b02398c72c9184a8134c249ab52ed86aa4bb48aa429d853a0d027d5c7ef0f453ea67d587331f51501e0cd82fb1fe15016131839ca807014c028815ca803015490d53ff871a05aa9fec7ef0f314fee3798ec6a7f3140409953f784be073c8bd5157870e455a9fac1cf02d245ee1c3917aa2b713d48ad53a98fb21fbc111874b0599089e113831d0442088c051874b27520572113c2cb059a03dc3a5815d0146089a9f9c6f9022a0ba29f5c0ff059d470e98593ea8dc315c48dc46df8dbe1b843b791c2a49f493c985917703464cdc928c05f24a14fc600381a2a5f3066c97c53ef84ce0aba9f6d33f22ee068c02f84e8a7d745dc99b8452a7d3041c37182d0a79b4f346aa53e78faa1ed29f2cbef271a30fa8bdc67522f54f8e1af93d2883331f46428c730112106231bc64d1d7d18d625481408b3b18dc2ce863486270c4c1c853e1810e04dc9f081e902fa0abc15a82670daa1fec6d987a31dfd4f8609b87d10fae1fec8a482671dfe0acc36a8db2a7bf1b7432d8752a7bb193c1034e0b8142199470553db88be4d7a9ecd15d23514f5e2548e52a7ab19cc0b353d38c9646b29e8c64f04094f3e1a38e52a79b066c66f53cb8c2a070a20cc45f076210629e4c67508da1a729e2c5830cea4f129e3c17d05694f1605a935ca787148c98b53c18e5e074c1a053bf86ba062436982b0a71b15c49c653bd818a1dfe3bf87d6a77730fc9678b8ca74b02cc9d244dda6ba0fe405984dc84370c7410d82cca7430dcc0a940b181624e829bec0a506e64df29dcc087259e4d2e9a593b78faa1ea297bccd925ee32aa9dac6a109bd4ece1c293b18b024ebe3389184a75b017c0d3516da2da18ca9d5c7d90f454ea607b82d0a74f189c2e353a5815e008a945c335064e0cec94553a3866a0c9c15853a1815a008a766c3ab1d994e7e13886ae89bf137c79f539d85620acc9cdc03f03254e664d289a90b8d20363d0880ca72f15442aa8bcea72b0ffc313539386ba455c8b182710b8d316611e938f048114f6295853d18b210da945d16325160d029c8c03b25554e3e02d921aa71b02940a9538b97ae394c6ce52cba5960ada597c3ab165d4e2643e91c7244d45368a68390879300f41e45387803204729c1c0a301ee4a229c0c5810ea94dfe02a81a285370a6c1a0475d8b0a0e2c3ae467d8cfa171a936c62d24d94df62b78152a6f71e547294e87814a3a1a9bcc383068148fe0f78317247d4dde1818390a6c7074c313529b80764a6a9a1c1090ade0542991c53508614be60e0817d056a0ac406b826702660b3427786dd0e394b3e2aa935aa5970cd410552bb8dda1bdc2e3529d85f246f2936c08b03dd48fe1818f02a447035c13382b2a43b199c33685c6894709b4251520b8af611528f8c08b26bd19be334866f0b8d46f612d83909dcb0dcc8de459b87ba166a289c5751dc91016289840485270d2c1494ec98ace3b228ecc5ef24ed22f61a788bca39715bc9bc51b18ac24d8a8cec34d25f1464e02c923e85af034416b426b82e609aa1fbc3a307ed46361a88f309e0f15d47834f478aea3bca75fc35f1d7d3a5e1aa8e969cc716047314e8f8ab23a3a2eac02f0ba93cfe016926c90cb0d4c991404d809a2192721c5831c853cee021929c9e6b0d6c9a148af80c622ba798c55326ed3c862a984a926ed3c668c5922b04053c4e2a680e106aa0512787c6ed0dee4dd2785c577259d3c1e1fc846b08a93c0e1a2825907213bfe2a7935a9ca7154c7294e43870e02d40ae44dd889e14fc30684dd07b519ce33980a09c83390c720853e9df704549334ef38ab211ac2cc4eefa3620542775c15325c2031a772c46f1dbf115429385989daf15bc08081509d9313c48ad4ec78b0a0e2c3ac4ebf8d9e1d02750c67101413a5e2aa81469cc719ec377875489970dfc73184ca9d1f0fe423584369cc70dfc7318d5f071232bc1c58c0d164202941c28d2706c615042ac855b176235646b0808906aa051c3d187af1d0f03fc0a64e8388de1662265c4cb0ce2398c6af85770de21d52265c37f1cc6357c2bb8389195e0e2c6068b21014a0e1469383631aba15bc08481530f661df474191fb0b321b7427784cb08ea142c6ad4e8386fe) (ReplayFast.packedGroup 6 0x43ec0f390769b970abc6e58192a60b4c140b5537f8dc61d4a9bcc1110216008a995c0b51c864b8402f823aa60b020497cc357289d4bde01c803b05694b86120823b0c16486a96cc35f263d1d7691a80310022025a26ec75d0b0a1cac26e408181020c2c0b552a98f3a04ba8f2c45508a60ffc98250a587064fca777c3852655372e15785e70565368e1c182e69a5f0bec69748bf87f211b422a866728dd201613693788f6f1edc9c647db85620d040be81c703d51f5e2b784f51ddd1ede3db83208a3f0ac42f1939c893f1ecc3ce812a89334b840604081810205aa113c1ef25b21f5c28f880508350206040849906be1d04322945f044e1d0c4a7894b093e1a14348868f273a09c436b87190a4e148c306844e893f02041af9440844f05ac040835f0932218c3a0874327a618a4291849f0fb6089ca40868523651f6e1a88087049a07249c58419a76e07ba113c49f093202041af87430a82149c29187410c8a18a49e9886328be26a44d28c8519260dd420c87b127ca0df49ce80e11b46028c1134419a8be20d420c449f893202041af87430a4e148c3a093d310c6517c61f808727161ea43c9816306fa0e74342869108aa028c45f4227865a09c41ce921d0d221152040c08102d507160cc82e6810351e40b181c517c60d5c5f0945f16fa1264040822704da0ac424f82b28f930454a11449f86fa2e341ba83570e4a2df41a981c9049a0e743ed8dcb00de3ea2113cb8d17c60dd43928353039209345d58b8d0fb60bec0cd8f9d26fe4292040c16306fa07141ab945f0932028c944822704da042c15882b3007e03b44a7837d2512042c4a58111007e008c200858302764aac8f28721013a127c19e8080844f058c0e28b8d17c612645d5837d01464a2407b858328be2df412682fb0336089c3cc87c9274e04aa113c3750fb21fbc113515588da4aa20e2c1c502d5355e04387cf839207a228ac507229d07160e283570932517c0b1837d073a091c28a826d05620acc9ce817d01ae186c39084ef0f9e0d4404381c9290605023e7d45f19220d548aa87a70f3a04b407b947d251114561ab81c502c60df41ce82470932517c3e78c9128ea4f346aa835103920db46ab935b0282145406b93e09aaf0bec1b687a30f521e9c3f787cd0f3a4f2c97c47cf826e1c941aa87cf010e072496787a30f521f540f4817d0562099c3fd93b11aad1f3ea2f8c5b05f60db40cd87cf04ce4eec3f782cd0dba3b1c97b8c92a7770d543d187c922aa4e9e0e080d7278d4bde1b687d90fde160c11347cf86aa0ac4159817d01ae07048aa91490f9d47969d2802307fa160c2368efb08a24ccca0e44db807a47b20e2ccdf28be4eec3d3879d0f521f543c987a30fde30fc0438353139227141ab849923ca099c196833504e209b41ce8cab048e058c9af82fb281a116c05184db01ae0ad40be81e9038a0c5c1218ec70dba4bda26dc13325da13bc07b872102ba186c29793a6838b337c9dd87a90f9a519c0e286290c2a1a5439087190c0e1c0426d93ef8afe05728f2d45f06ae126415882b302fa337c9dd87a90faa1e4c61f835302c6009c1be839d048e51ac0f48f3b1b96071c9af834108b614a429d8430893312640b55187a3ca001c8f64edb84ca1a6a24cc6cf0931368e9e9839d18fa091c044940b287522fe1ce8247018121962ae84308fc71e9c3ce812c8933058c1be93b12896058ca2f849917c22df45f1872506a609340e48375117e1f8c3edc37d06ae0554a3e8bab266e066c17d940704423b6c0288067246e1f6c3ba803527dd1f8e358945f16fa09340e487e3179e253c4a58864917f1ac412681c90fc62f3c4a7894b014621962c1935d0da61b1c90e47e386a6219445f926c8933512c0b18357026e126412681c906a2021c6d191871b7a1c9c1ba80c10f261e3c3d487e30fa60504133945103d1461e043824d2819368e36a8da29b6b160c9ae4da3a896028c0b1849906fa1ac46d18db32512153c0708eff01ee1e9c3ce884902564d5c17d91871b6d368ea2580a302c61ac46d183751aae3bec6da4da382c6512c24c8351010e09340e492cf0f521f540f4817d24da1e9c42487a30aaa1c9409b837d06ae1fec13382af288a028c35886d30d8e5214a2380d70b064a2477d875b001a48749ae8da326ae3672a42c0a3288e160c944875b000e00340d1921d26ba501c6a251879df6355224cc37d06ae1ac4a2f8c91230e324ca42839d048e521ca06808918fa020c1ba83551e2603843d187a90f4e1eb43ec87ef0f26212446080c726ae1cec22d8c8b0c5215fc21a83af09361264277847326e6316c0cd82fb044d5216a2f837d0d62028c94480f7290a521e36a8c84a90b3c4c07087a725da212417d935718b63bec645544b82c60df41ab86b128be337c5c68c3f2776021c3d38849073a091ca0680a30daa2e342aa8cd5289603842bf815d01ee045497682fb1955355e1b683751aad4e2e1a88eff2715520e9db81e8a20f06f4883500d8f5a4032a40c37f073951fe043940ca8fb09b4a11947ba8260ba2a3cc37f276151de2ef85d90d2951d6648808717c14e9e34786890c324e9aa39cff11fba06f47fd5471826e1eaaa37c46d08aa19b42e393750bca10c2a36c1c90f5551ae66f8c3f28ce18b466654698a6e14a4257546799be2e3461f93bb010e1ea43ea81eca2d3)) (q (ReplayFast.packedGroup 6 0x5554822556fa01240041f09002aadb16b41ed556b81723e3aab4c32d06460ac2ab3d30b034e0e0c0889288a46748cc22c5565819e03b2ab1c1ad1fed555e0ba9556a3c34bdc8f0554f80b6553aab0c5310a76113aaafd531200d4ab613892ac900b04ec40247478c9a1d1aa9bc8fb08ba23e2a8fd5372a3d557601e918eaab700ec04c5559868e051aaabc179040955561f0902caaa7178c32c55519686117459c554fa66e4a3495e554d8a8a150c59d554ba3160f043b985e5056917662ec85dd0561552605f8f8eaa8f176c8c75545977a35b40448b2caa8713fc27c8d6eaa8313fc27c8daeaa7f15242a2854317954b2e02192caaa7b3e1c7ff80bf202554ee1a882551e4154e67c6903d08264072a8cc5232a3154dea9b81b5037e3fc2a9bcffb0366405aa9ac561086154ce0768dcaa81f09bca0745bd8b5e16f2a07c33904e2503aa98cff9035a3fa20d5c1ab09c5545e1a883552a2d54be0448b58aa5b0f1400685c6aa5716cc2e0865881bb16b406e42ada3160ab2a8dc2a52a3554a62a385490a8a2f42156c4af055a12b2a93c009000e02daa92c7952319548e919844eaa4317841e043c98bc20f2214fc08b010e2d8214dc29f053551cea9095231fc206c4a395523aa4206dca3955219fd6405c0d79472a5970d7401e80412595547e7f79009036e3ffaa8ec3db0b6e1212a86c24d19692b86a868ae0aa37462c15384b2986f118c6c24af1817a40e2570cae1186e095c578550d84b65432885c19b22155466293844eaa2f140c63a551588c6118465e530386da4c0aa86c24f04aa2b6aa5ac4ff166152a6281846307e1131e2b384c6a70f00449c342278392089a570c25104922b82a2fd48924424d0a8d6c37302725432362c6c528bd46ae2af94a88c7f398c2c091ad0c7e46aa8d6d1ad296a0c8c3ac422384920724111551185ea5442a89cf3b265a47d421a54b38a5652cc002551181be127aa87c7af237154363d787ef0ff6053410c82caaa1709a4a6c54db86de536aa82d4cd2a0a171aa84c2430239212e1b2884aaa0f006400980b6aa0b266400e80b6a19342ec86481b12165540e0bd801f002a046417755018ca61b2c3a046ab8d5609e2987c26906de4c3a9f0d3e10f5153fe2af84ac84ff177c36d427d826e09f413f8148a9fb06c481d537f86e24dfaa7dd23528994e361ba938ca97f037ca5f54f9a7060302a7bc57f242553d6974932d0e81127e1b8857101fe127c0a854f386023f82a78c6f9023153be1ad94bd86f252f2a76c26928d553ae1ad876ca9d30d0c14a423b870e08eaa73c1151c85019608983d900c95396375847f09c5538e3588716a9c31bac37a931ca39318348e454df88be0322a6ec0e326ad536e3d987f327d553660e4834b0ee94fae13482f727d5535e1a7873aa9ab0bdc14a54d38fa61dd414281ea838b1ec43da87750fbe099c0e28220a9a30bcc8a6484b85e6212aa67c2190ff551ae1a6946b2911533600d8015016d19061c5872b0276458c3209172a7b30bdc16746418c824f62979c36d25e545ae8b5919ca99709a43d5548f869a037c8afd47523391ab61a6948922d6523a240c6ad090209e232bc3610cae4ad48af54c984ea0b9a930c52324c1120e24186aea98f00640058098a98b006404c54c385ee0a4214bc6b1052d4dfe2b6937e8437086c3a953d784a64f5aa60c69f088a1a5aa5fc0e317ad52e62bf94b89ccf0d847334a2b94562a72a5ec30907391db62af876ca8d7039ca3554bb80620262a5cc507242552de325873ea94b1ebca5254b59c4e19462b08650a96718a499d54b1a2d60502a57c35b0e85194632892918d961cfa8d6c561235a1d0c31f8651252152b630185c6a95715843258e54a9531b3439f483f81463bea13fc28704fe20fc0f4427d869609f2798c2690f563cc23fec7e90ff9529e3d58140a94b201c78152a9a5521e9aa51c3651e0507760ee87fa84fb1e8c3d487fb0faa0c7413e81e884771fbc3fd81c71c8602d407b823b03320b2a072c7a10fd5036e06d80e50ef152860e3917aa93f0c9c8bd549d840a526e01d94998bba0652a4bc2750d8a4772a4ac25728fd524e06f92eca1f705fc1808fff253243ea6abc17f1aad5246327915490974dc4425548f81ce4cf2a46c5d90db550be33a942ea8df51bc85f548b8aaa46729b8d37107211b463688720a9130d342a780e70289521e01980eaa6870dbc9a15485839e4cae1c3932aa547010c95154758f4e1fa4148546fa46e00cc00980eaa61f04242b782cf261e0542a27c261289d518e0bf9462a8d745ac14a54678016004c033545f8da2171a806c55506aa403474b52b584120814360c03b25691af62b881508cfb006c00680988b3f1b042cf86bc8cf319e433e4081810205aaa2ec00701d95146159803f0561512e00e800f012d4c162b8837702a11d1e1af86d90abe1d1a40fc377103d0206040837b260a0d7c13080d8a6031b5498047a58f4a3c0aa05c2f91e0534be1818d2ea7e719d49ae53ef9c221ccc7045305a60a05aa9f2c36507214c16040826126094f863c9935ea797028c9f753c7816a4f2a982d305278e05a4a2f8081278a45ec05a8e430cea075c11f921f233e1a5c2d68658a79719d411f5335a66a08fa9e3c30b26094eee30c945c945728ac3b08aa2a76f05e40bb823ca74f0ffc914538ba226) (ReplayFast.packedGroup 6 0x22926e1c4a51e823c6c0db8deb25663b82452d2b31d3d224e01a8f3d0b9a17e406d85290a6e01c42568f6d0c2e21fc43e9171238e57ac0268e8d259a3ac2331ce090d22377a01fc03f0cc51f1e2098e40894b1a343e384a51c111f1e1e5853b0a621a1c94a8458894b37ac2e784a51c2237ac2ee872f0e5a14a4394853702ea1f1c70a86010e12171c2568dfd27de122454047c79c2237ac06d86a10f8e373401f949904f61cac9f795cf0d0e222e3a58e0c8f8f384479f848f103222949f786b8894b4b543878dcd1bfa1c440948de281b701bc3e3918b11161294449861901b5224e6fb83dd1bd5036e03787c72316036caef84a50bba1c5438781750e5a1cbc2e3832b06661ca4349868d073a377c6f193ef071e28d2445c06f01b637ba3e3c4a50a7614a43e392d710ba222c34892430871222e252806f01b61f1c96b95df10ba165c19583330e2a222a42ec53b0a52224a3e3c53b0a5221743e388938866080421847c780de036c42e95df0f8e129401f92c10bba064c1958597112607eca20816a912701bc06d885d2bbe165c3e384a5007e4b0429d832b066614a421c8e0f11170e740b5485d8f8e129496092d52bba4904300871a8f8f129403780db0a5214dc3e392a32286577a3e3c32b0a520ce429b86d51b8612c2252c4a50edf01bc70244a581b601bc3e384a51bde0f9c2cb8dfc894b036c03787c706560ce46f783e707c237f46f592a325ae1dbc25284a702d60e6c15947c7a39e37da25ec4bd23151dbe96d8f3a81b7482406d465f867a0cac0c781950bc6082225ec53b0a5231b4ae8843688871a4477e40db81b657bc7028deb25464b5c22185cb0daa3842221c0db1bd605d42f4957b1bb64b5c243918b08064a8c13d8f3b03b657bc70284bd0b4e16a42218df707de37f42528e110d7e228c44486330cbd110e25e85a901b637ac0ba85e92af6376c96b8487254609ecaf78e050886222c45281b70d7e378c1538e10897b05d406d8deb0bd255ec6ed816f2bba18247068531075214a4397853b067e472470a85ed25ae010caf78e050ede37dc25e84431c12222430e885d0d42384496a8e071bc612946e681291bf91dbe0b792d7090e57742f692a304f60fbc6fe84a51c221a8435f889f0ede187432fce09036a31b46ef4443abba1824706918b08063cec0ed84bd245e382206dc1750e5a1cbc1d480db0b8e18242f685310a5214ec19f91c92af657cc1f583ed0b9a0e7c9048dfd1bee376c70a8e0d0886372410f87c702de1a44704861d0cbe224c43b86a11c2206dc3898de294b7376c3e3c1b51bbd036eaf983eb07da01249048df68093179c2f185cd073e0ccc19c84430092011c030806300ae37446ed8dfd1c1238446e485f50882383430e821f01b63854386818d85ca578a06dc16f0d420b242d587c7033901262d684430bce178c2e6839f075e14ec294853707b61104afa8035007e00ec0c68dfd1c1238446e48e0d1b9a12d46e284392b32135c2f7861d091e104c0398dd11c2a2f2c6848a5b00921a8406d85aaabeb16b42218531066601b46fe959902ba11bc0b155f3abde57c69048e04abdf05d42ee94acabc71cb4395860d2bc555ee397872d075255ea1e7c4bb079d18ae315800110ed562e96b84a72b1557b601f92ccabd70f8479f52db80860cf419592db0f760822a56c72f0e5a0ea4a5651e3807607ec8f155e987524722af3c413076957962208e0cabc7135c38055e18ec234faaefcdfd1bd60f7c6f755dd8e5e1cb40ba83a70bd2171a7a4c5cd0b963d22aedc00707855766185944eabaf0a948fa51ad86d20d0c1348391235a201aaeac0e12552514a98fc35f0ab64c7aae9c37f0eb122461fc88908d830a9c36055d183f63cea921c1fb2721219e209802910ce490a017c02f0309573e6cc8ebf1a0d5736ae686f90de6364aae6cd390de234faae5c323064a22dc45782e4ab93403c1ef9010ab8f3fd41ef8ff2ab8b3f8c1ef8fe4ab873fdc0d79012ab8314d429384acab7f155c25695bd8a5a1662addc3572ad20e72adcc55d095956de37c9238a8bb004ca2e55b5a08e1ccc82555b3828656c6429858cab5f156440e8598ab5b0d6c3a055ab8a86159c8d19356a29f155c282914ea44350d49108150ab5346749108ed6ab4f192c8d555a586b64f4a32bc1cf04be195aad1c50902c556861a68144885f10bc2295501831e064400385ad243529de2718a76a87b098ca1e543b8aa650ea9cbc3612a014dbe2a3939689070d349b7427784ee120a19dc33b000a18a419482089e430d44790533380c24ccaacfc50309fe356aacec3711945566e37c84e2ab331364abf55238af6548aacbc36b06ce0d946565595a03e0fac8225593856212ac157559186a2051aac7c32305d129de27e8a4909e2290a27ec4f709fa29da932c17724c955762ed955ca86f50dc807558daada463aac5c4a5056556261b48ed6a3d3017c8f45587915e114a9d0c0a527415616a0b80b9017a3e32ac1c5310a761152ac0c57b09c93dee05f8f7aaaff01841ed557d8022001c04b557b8c22171aabcc0bf017a3deaabbc50318ed55d601e83c4aad7401cab58fa4885f482c1ed43c9885e0f22a5ac503296955ce8c084e295e32bc47d25571a01e0f848085389a71247620c4c6d303114b2e96583c2831306242f5542b8b8e074ca155555a03e)))) (q (q (q (ReplayFast.packedGroup 6 0x6d46fb920f1dcd0f3e014804d094a012c7ae85cd0be6036c1e78e3d03f63c140df81b51bee3c7c77392590c163d948cf88931d590f3e014804d00963d741e5833d0a760cac2988333010608242458ee7036e37dc78f8035252a47140ae920c876b173406d853b0a62179c1e78f050c564a6c7af8e3d0826083440b888907a2076c9178f6109163b9c0db83b487a3179c0c980351bed0f3e0df83b59bee01c478f404b8052013402592d508723a22025c04d0052036c42e85dd00961a047b0862b1e0a080471e88211cba1cbc3968175079e181402d921b0b8e003c0ca83071e0a0cac19983b4879f00a40268f6310ba012c3408f610c563c1425280db067a0ccc29485371dce08f410a81b31e3e4b0474484b5091e32fa025c04d07965584014804d1ebe177406d872f067a1cb4195833302ea17fc2e3800f25561a24782820900960ed678f839d071e2862025c029094a013429487290a6e4b043608e89096a3d8c2478733150100a6252804d10ba036c397872d02ea17e401485dd0bfe26642e3800f25561a0419e832b0d120824025840b147d012e91a8e0880531294014840b081a012c7b882011c8d012e02584a50052102c206804d10ba036c3158f711c964a6c8f185e71cca19741e8404b809a11a42fc40298bf2013442e8029076a08043158e4700960f3c70c4469879614ec2988451079f08dc1e792951bb50f3e0da859a876b00a4026885d0d3e012c1da91e3252a37121dace19023e3722025c3cb0a7614c45f640298bf2129402683cb01b614ec29880290916012c7b88eed0b9e2054106404b894a036c3b74029894a012c01485f9009a217406d85e30c561dbc78680bf076a398411b8eec876b1294026885d01b614a4394872b0a6e06cc7028f2500e200fc1e78f75096a3a441da848f102e36846cf88430ebe11a23b7c5f3250d166e94a8dde8097012c05d859a8d7309ec9da44a5894a17e61e5804d2ac112962528f410bba1cb439785ff13324a4c6f544a5809a217406d85f3094a396c1e88823110617e477e862b24ee3d0a315c72f0e52178c0fe86588bf3036c0df8f1b1bd601c47a48616894b4a546f543d180960f42245c23708a1110e2ff956088731c3c3888f5b02523c7a1e7c5cd0ba63dd208fc1fb023d083601495e6809f48d4725404d894a013c702804f1bd6083402684ef009e1cb43948de3079e179c96a83d3854e51a436d43cf809e17cc1068de30b9a036c1e785e31b850f3e027804d09de14dc29484ad01b61ca4708848927de362a106c4a5009a13bc02780db0a7614a417881b7037e506c6f58ddb0cc61a4410685e725aa4a6ca348dcd0872371424584131afd083617884ef024e37448c0871c809f013425280db006a013c2f392d500e2064c221820d0b9a17e473f81b7037e39cc73b8691242207ec7498e951c4247640149168841b036c252804d006a013c03884430be63c6c10681b7037e3b8477e92111e8a476443e91c707a63a9c8c083cf1e9517e606d84a5009a00d40278071088617cc93a44439e4a47140938eb4809f013427784a50a5214dc256804f088617e49538eb48bf3049c79244438c563a4495381251d69013e7a485f3009a036c027921507a5013e959804d09de14dc29484ad006a013c8e28e9f036e3a92027c035009a036c22192a71d3e013c3158e6d10262042221d1c51d4d083678d8f43037e110a026c0db009a17e43b786b91e463dbc0db81bf1bfa3ba4784860f0d2248441068f691ed64e2472f46b980de165c3b786b90bf201342528de30b9617cc06d87290e5606dc0df806f2836376c3318e150e6636646ca86170d161d8c43e8e0d1ac2471c9138261282637223b7c4a50edd1ae602684a50d723d9c7ba87051eed1ae602686b90b9a3d2479e87051e951ae62fc87c710fe45c435c80db1e7a3c8c7b685e725aa3a3401683b50eee06fc78447778a7614c429485370d221dda3e3c5f31c0d1ae635c85f9009a1f1c3828f2e8f8f06dc3e3806f1bb51f1e95987051c291ae679581b71c224acc77b45f9809a17e40378e148bf31c342fc465d9e9217cc90a45f9894a3d9c2f98f671bfa3cf406d85290a6e00d403884ad1eda19742fc8e8c8cbb173435c462b806a17e6152946701e1013632e85f9094a036c3e387130c563d047a4861710fa471c0268ea7254e37aa315c713094a2294953862b090e57b44458e109c0f036c30b488b891e3732315c88b0b9a129445292a70e2617e41d080db0c56370e01f8e111b9a1ae626a8f3e8c57036c2f18e1107671734350861710fe45c4450924707661ae43158e089117129444588a58dba0f2c06d85310e521cac29b84ed114a3ad426285971b22364c3af8d8e914b036c2fc85cd0c2e21f48e3804d00de3742449d21500991f1e2528f670cba224c6fe47779ed24a6c3e3465d8cba1294452868b0eee3dca452cf251e1a506c0d992b31dd91dde252874b0eee222e9538e048eef3c9436e83cb0a620ccc39583390a6e3ad427682e9098a0b146a9465d9b8617e425280db0b9a222c32e861710fa471c0268ea5254e378a32ec5f9094a036c0db81bf0c2e21f48e38777009a2294a0d86630d161974706488b8b9a17e406d8e07036e185c43e91c7009a2294a0d868b1115381e2e685f901b61d2c30b8f2710fa1a2c8e3941b009a4a9c75248a5a54e) (ReplayFast.packedGroup 6 0x56d42478a80809b0ea48168dfd1bf6193c0be81b92a6240540d3915924360b748cf87110cae41347ea84e92b6a1314549404b891e0ee2024c2d905a9010e0bb85c71332003c952403fa08a3fa40dd90068053156ca57400180024a8c01485e900861b548c7403b8dea138a014c001005200ec2f4803f0a5214dc25892c8807700a4390800100de00a4aee80db2bde378c19c83330c02181417385310a6e138c6ed8e151bde37f416184bb1a7100a600092a306560ce4ac5802900024a8c153804b1ec60124aee803b0c1e3d942e586a10bd217b413d80db0c2e21fc45086bf090e47346fb404b81b6000495182a70e5e0e9c39685e90076474caee860f00861eec95987290e56385470693ef0e963662024c0012bba00ec30280291e76012496d8f5c807700a40008f3b00964b6c01d87151eb900ee01480011e76012c96d803a8097000495182a7048e1c54024804b2316100c03780012bba17b479d81db01b6198c70887330b92185ca2b859c809712f4000404980524b1c7ae402988b60004aee85e90a7614c40ba80290092012c7028ddf009a113c305804e809b377c702957b009d012e22d92090002010c29d853124aa1142024c00108b65774af784428053000422d84bc8003000422d885d0052036c0ba80490bba57bc799804b1ea6102cab0872f0e5a17fc51f85c6809700a4af78f330bba000422d885d01b61cbc396872b02ea08043408e391eaa103451f85c70c0216d47ac4049805201246f7803500ce000422d853b0a623772024c00108b621740ba8049009a012c70485e30c5655ec52d404f836a376a025c05700c6047c027806300e2047c7bc85cd000243e48b8887f01b6185c2fa804b1de1047e1d4800108b62174397872d02ea178c315957b0b8e182478a81b51de901c61d4872f0e5a05d47a18f450bc618242e340638002116c42e817500c63d0c2f1862b2af63bf40da8ee080c7036c2f780010b9a185c43f917121f2015c22d885d02ea013c10085e30c5655ec71781b51c51013602483a90002116c42e80db0e5e0cf4396833302ea3dc47a082010bc618ac723957b0b8e3c342068eed0c123dcc11e8215197901269048048809719d4246404980920ea400080db0e5e1cb40ba8e051c1a37ac304840b0b8e179c708804b1b8a013493b887f110245c44218f3f1b9a018c6ed81b51bbe07ec8fa82a5036e378a031c063045e08dc6ef8dc9017a1192026ce050bea17c46ed8e1500c608bc0d4941a8097102c2e490f9102e45c4444887f0c2e168c2fa86331bb60794031822f1bbd012600080db241238146f585ef0096377c0268dc5009243e2026c0010cb6116c42e91e32b05012e000865b0c52116c1238698809345c443f9276800300a40008049009657c47a8404babde37bc34380711ea90126024800100964824af2404b805201bc6f74049800218540268171023e506c00081730bde05c402585c901b649cc6f5804b0b9218a406d9171114208346e281fb253647d42f3804904f6384424493ef0b3d047e0b885ef0096172406d833f10fe45c46ef811f1bd638441068f3f1b8a37340fd95d6823f1cb439485e725aa047a19fc04b0b92381a0b9c171005237ba0b8d20900e300d432d853b0a62495422c404d800201349048deb000201342f7804b0b9218a406d886700e237143608e1109aa0e7c2f780db1e7e373401f804909120ecc70a81b522de376a038c2470c2a506a026c0290096036c2e48f3310ce38e40da8ee3253e37ba025c02901b601347998f530bc61a44780868d1ea237bc01a819504f606fc78e8071054a3d5c0258e84809b57bcaf8804d0d224824704404d867a0ccc02681712412198a0b8c1b52412376a026d18309190006014817510ba3d34af78f5d00023d7c2f1862b2af600ee78281b51dcd000601d8f3700523d34af78f5d0b9a036c0008f1f009a3d848ec887f22e2083471e81fb037e3c12026c0011e3e00a47a695ef076a3d72000c0291e9a57bc7ae804d1ec600ec0ed8f370b9a370406d8723067e3b9c91c806305760b747b286a10be200047b0861710fa22a437384b921f900062f886a10b9a0e7c30e91d923ee21fc43e87510e9e115c8b88877115248bc3188171000205cc373840708221ce492d9246867f00a47a6804d1ec600ec79b833f0316481c6fb433fabde3d742fa816f0b9a0e7c1d480db0e5e14ec396833f0a6214a40ba91c9007e171c7b28e890c121a8479f914b1ec101360148f4d2bde3d74396872902ea179c96a957b009a047e38983d2809b3b9c0db8f1e8077217406d803b1c7a01347af811f07a23d8a08fcf3708261ccc08f43b5837e06dc7828df724223b9a08fc7291b09013639787292aa500ee0148f4d2bde3d7479b80db007647d40c9827b0bce3d8c02682a500963a22026c0291e9a57bc7ae885d023d012e2e68f3f09be45c42d292728053036c1e5804d10ba1294014804b1eba17cc2e683b51ec610e41e784691c7a47d408f82a5076e3a2208fcf1f037e37dc08f8f0488d3013442e84a50052012c7ae83cb076a3d8c21c8f5f0be6036c2e684d5041910e606d82010bc618ac78281bf036a37dc78f8ee7006a496401f865f1eca1ae474443cf83b61294026802900963d742e680db1ebe0f3c7b0861d087238f4209916d041910e6014804d00963d7401d81fb1e0a)) (q (ReplayFast.packedGroup 6 0x1ca4a77839303b1170e12b817f20d9101e2e18a6d155a25544d785692b62463219fc5c90cbe1a2c34383a9002e003c1d3806b0cea55bc16c875f080e244216cc91704a22752036c46d0b920b643198017001e0eac1d3865f005e13bc3318aad12aa15a42a4806d0be6163480e86810e1e21ac432843520821e545408083067d198e2e482d90cbe00bc3198017001e01b42f986810e1e40f439990408cbf294c3af8a588cbb005c2dc917f001e019c2f988f91402507c4df4657814a093485041a983522ab43b28a3a83531d8c0d446338b9218cc3af8a5908c6245a319c45b05b2294c23189108c630004102462b832651ca30ec5690ad6261230bd44b0865183e2a4859c8bf30d5c06c45f581be09a4a4790a9035a429a2f9c3a70be640ec1f0901c8be70ea41d3911d284a44ba2f7d45301c21e6a25ac021001e0e9c1d6855f0d9a12d22f3d52510d5177627f858d10a6514a2e7c38b048517364f0898d231a24a22e4c3a9002e0eac00e85810ce211647509179016d170e2a3854514d907662df85b10042003c2e1801d032a09e41a081d90c9a081a2cec58d10a6120a2cdc1072ba9135617d817f04d2523a228c5490a8a24fa0cbc7af2741013e485804f09aa11441d583a7129e065c1a68a2f0b360bfc2ce88090f2a050472980832362299a25ac86301d612d22dac3610c9a1d022d2c36125fd0b662b082d88b4752242cfd309092916764a78197145e0e44123894f032e28bc26a85bf0b7216c400785c3003a242c1298f0313924e640e78e6706c2193404c820889ab242c26a8a2f04b6013c17e8aa1069211442cd839110161e7409984ef005e29322cdc36706d60da44e48aa70ce625ea27ec39b1fbd13560cb894e89131adc7e141978912008400780eb032e13544e484510b72005c0078309034e283c0cd806b1f6113de3fe8290832f13dc1238197154213544e4848913da0d3422882632b4a242c4d48a671aae021c2a9932489ef065c550835b091227b41a6845109ee193499d85410b36051227bc9a909aa27240e4819715420d6c24489ed069a04dcad29481073a299c553836306f2463439394cb141d065e22884f7286a1e8c3d784fd0646065a2cdc7a30f5e13f6a4094bd073a2a9c507837d0dc225ea27bc263135213dc043890a89ef13544e481c9048e155424489ed069a11440a487a90faa137e0bf81e889ab0dec1308197891227b41a684510b620084007890b09aa0e741ad8359154226a40cb944b0aaa50d404387ad118203ac830905f20ba0a240f1873a89ab11442dc85b1002e003c18484bd00ce065490d8fb11f6606b47d744bd8042003c07544a586fe090a245c0ff2155122613d804e88a311444a74469873a119619686d50565115e3878713202d114606f804e88870c14420441186ae104221cc3a7075a1b642af84b4882309b418282b2880f09444e743d384da0c141e8c37905c90f3e49c8a3f011a265a1dcc0e114c10ed607095b28767028c061433f891e050a16ec955261a248216cc3ab074e4d22021c55b0e520eac1d6804285ab005c00791df011d0a9612e9160845711bc2ba8599005e24e4007801700d223e400e85570ab2290ca238a3f013203840448f7c83f71e544049376808704ec02141a98ebe28d207cc75f1221010e2bc853e805f003c00b806900861cc40d485b10042003c1d380f903f6407c1d9868d0d261a1c75f9047200e41240ca80f30b9e18747f48fbd03c618c4447822b005e06e414790150e22412a0fdc04307520e9c0d485b1001e0a94346869303f63afc0ca87112b8a572416a83df0372400216ac1b920050a961d483a705ba0f7c1f3902083f707ec02180f905b206a42dc85b10752005c00783a7075a1a3475f873f032a148cae284e3054a1c2c90d95c9035e571a07cc6cd067d010e0d481fb00862a8416a8aa701f20ed43388a8d0752008400b83a701421d5c4bd8a0f024204247e883df1f9d0b560fd804315420e9c0d483b905aa0f7c1f390210d1a1a1c81190250e661d2c813870320510ee60fd8043154206a41d9868d0d0e56d41dbd0490e061d2c82642d587520e9c80d83ed205e1a34343903120661ccc3a590350e0640da021c1a900861d7c1db83b905aa2a6c27b83b30d1a1a4cada90070e22245c12b8251136a0a9c4ea42d58352140c1d9868d2b6a1c0c16a43b9a8f20ede3af8765035228ec07c8a2909ee0ed61d9868d2b6a1c0c8fd4043835216fc2dc85b10b86140c1d98693200e0ed4021891104ae26ba1dac1a907661a3482383a7203e29b42098f8f001e007404c42a786b2513a0d4c1a9054d0ece1d483a72aa90cfe1d383ad29fd0b6627e8a8d09e629ea16ac3a9075a4a5a07cc58101f107ee1d383a92bbe0b540d482d907be379c0fd42dda0360fb481742d985aa06a41d383a92bbe37b40fd42d5874e0ea4aef8dfb054e07ee1d583ad03f50a9e1d483a7203e40b41ee9038854b0ea41d6959a842b15649b3420d8aea2cba0fdc5950b2214fa0d4c3a9074e06a480d83e3203906a61f483df205505ce06d943882e319d42c180b51d99047e1ab95d881f30ea41d680f881b70224975407181ae50d2031c7a71092124a027c90b010227b2026d4372001010e00789990c9e37ec6fe9007009a3fa402194991ff218dc02781b32029013e1d3901f054e4b0482584b31f7a) (ReplayFast.packedGroup 6 0x148c295875922c618c22d8c60722e6188c2d847778de63c2a3b7c6230c1216723a8c0c1228a051a3a7c3390e520cac00082af0db51d162b99262801f003ca96473b801e50aa31fc00f0c7d1b1600786c48e73003c9bc4723801e538233cc00f0cf11b2600786c88db3003c45f46d7801e4792360c00f24391afe0078e588d73003ca0e468b801e4e92058c00f016119be00793928cc7003c945465f801e382a318c00f1c4d18ae0078f0e8c3b003c98e4617801e19ba2f9c00f25751736007936c8b93003c36b45c7801e4dd22dfc00f23b516e600787448b63003c8d4459d801e171a011c00f00451596183919489bb00e48f64451806e0f0a21cd28d05d2068a145c00108723b14769828b1cdd10e674c8289051e39fa1d4c00107523b0471781e71e21101e3029400879f00040dd81b51d79015602a85ad034d0ee60dd81ad1dd90ed60008dd503c638221d4c001076a0ea476743b583c6078472543a983ca38921d3c1ad1bb50b7623c85050959050e070814285b319c426e420d8e5252cc1a041d982fe07b20b8c00b23fd03e607c81712116102c8424171881e104c89140f9a272425c2069126809f13fc644400f841a003c0b540438aee1d52017c385230900861bc82dc803b0c148ca401786f609748b3400f802e003c03385b102e20c2c0ca802104c616e41ac94bd008645fc6ec820d009e172400e8393005e1ca4ad2809903b100be1d483a701f2197c01787152ade094416c875f139d05c6010826306b20834a20404380420d64a5e80430b720dec0e78c58804305c446a89210772569449f808b041a013c2e4895b0ad21144010845b29d6251427f83aba6be0cfe3cb858c82e3083402783b92b4a11442e4802108b6010c1d483ab29d61a2c19f85650ad20f3c30e8459122e05c405182d910f50cfe228858d10d61e5419f9385076a268a1e7c20d009e010c2b28569236626d21dcc02108b6083402785c901f20f3c4aa89af0a920ee21e7c20d009e172407c802108b6151c3af895b136a0ee69ad83ad810e4f8219fc351231a051406b83b901be10e42e6432986a2514a16ec30525790b561bb8ed6835322ec0d481b9037606b488641a9880e06bc883419382721c9c1bb87b68043008402183a9001e0e9c00e8097116903e607c8916804308340278663002e003c0d4802100d640f2010c0210b7e16c43478659032600bc1ad804307521c3ca8c87428327003c00e809f0b92010c2d88a59079e41e4848874b212a1c2c83e8193013706e47f340218042005c007801d06520b541308e0f013601ac9328fe70be60f3c16e432983520ea41d39131224a44ec1f08a3f132e003c00e809b23d623e20d4c0430c521a5431480430d3618a4106804f0752003c1d6801d01360ca4ad6933b29d61c3c381852314ee06a2194c00f0b62064c7f3801700420074130926500d6083402785c90cbe00bc38a95c285ab010c34e422b867a18c210ac3e52035083602186b9041901b67f395632009010e036804f0086156423882150c9e0e9c1d58616808716c400b800f008608ac34482630c5508ae1948043067e01b4027822b0b7e16c4007801d01320b542c9858f0b3a457432c833306561a7c38a839c8d73165c1154687835a06ec7fd459d84c6167219fc06d08de013a021c043067e24fc2aa832914d90cfe02185510aa60ca44aa404380da013c007801d0086287c499809911e6022419f845f1431167600b808f22ba0cac19e800104050ca6036804f0456163c2c98017001e0074394930d22ba027c194808f0d0a45ca203d1050362444216ed07503624232021c06d009e003c00e809900860b7419f867114e6256c044891685bb010c16e840714e612d67508160880f117c3388a5885bb19c448b404380da013c115836b080e0b7446a87611222010c284931f11b62414ad488e885bb01b425a859d003a003c04c806d009e08ac00b850b00d2511c1dc876105ba3df22cec347026e1c9c027822b09de117c72987a30f4e2124284850b14921674521440588ea0384202459d81c215b423a8405880a20ba25ac93f08be24e2203c01d001e0264036804f0ec20cfc16e88fb11aa2444046930d11c10b76036804f05ba24fc5368087261a267216ec06d009e022404582dc867f08ac2cb822b1c7638f42c9858f22b901b603692b8835300bc1e7908a80db06a43af86870ad201b42038675067d101e22885c90b0e255425a859d080e510c4f9465d86b20c2ca20433f8d0e0cfc1ad86b90d0a1a04a5e865c8d730d6c19f85872b5a1ae413186be8d730cfc2c386b90d7f5104388869e8d7316c400b800f0d1218ae033822f073618aa25ac68b0a0612d2345c4ef005e13fc521468780da198ea9b846108c628fa25ac5c9096a197a25ed14d2b1106a62e4806d14e6003c00e8917097a022404c81a8897b17244ad41a980da0cfc0d486810b9229cc48b846107520e9c8449083211a0f8452c41a98b9201b4539891708c20cfc007801d0cc606a475f91ab12b602644fc84bd150e022407390628cc717240368a73122e118419f800f003a256c04c80890cc626d4131916105b241e2331c3a7067e17240368a7308c2420c847862d155a4cec2af8a8707622962221c357088518ce27f83b4867f4ae4345868300da161c007801d067e0d6c33a809928824cec2958ebf06b6))) (q (q (ReplayFast.packedGroup 6 0x1af628089348967173c4ab448b803e003407581650ab60d3424586bd11ae15e42cc828d11fa17bc28088f4851b0a34259447388e6124a35ec8d702be0bfc477448b803e0034075816506023d1c24584b38b66003436683c50965122e7a38219069a1ca40bc817b02ea122c043808912d6266c52e813b06c252241a082030f2a057c1b1824710120e4450d448b8432037c006801500d23df21eac5010bdd0a368d586cd084e12ca10cc00d0036025c733867c8423156c77984710c964c5a0efc92f291228820b2c1df04220bc40bb817b04321be417390a502ca258210cc2f113ae056c1ad88a882cb077c10882f106460d8c0b287a30f5e0a340bb8777096e27d407b86bc82cb24940b289e303be0bc4394817902f608641a0945513b20de4146c15b13ad08660ef82f105810596006801f01d605920efc21912c2077c4f38101003e005408c800d051a1b344f180f109ea42b4163c0e11249077e10c800d003e0a340ef86cd01e1077e2ad821b13c6086449280e103be0b1c7338361001a05e40ba801b02c202641cd8202858f24940708729001a006c4c588e502c2025c043839306b638748b1428d8052058210cc55b001a007c10880eb0432278c10dc6cd0a2908660af89d911ca007c00680eb124a0844a2a80e10f2a077c40482191d8e27d41b58f03261a262a10cc7070df24c4c4eb94a3131508464f388e5124a003400a801b1e8e277c04c89dd00d2022427d8f8e83bf431c006816513c614044ee41658ab646ac366850b096612c43dd95bc82b70b0445f815b02ca27640ef91630e561ca410889f483bf077c0ad88bf02ca276449282fb003e0034075838b13ea1c9c1c389b706ca0d1c09b817702ae056410c89e301c2515485d90ab213a1e8c16394ce84331db4108c76113dd077e0b08165917e056c17d801f058205dc0bc801502f605941a0837d06f6045c4b08219136d05960b2872913de1cac46089f482cb005400f811712c203fc752415b85f6007c00688bf01d60b040ad8165125e077c8b1872b0e52255c4a8875f1296057ca2794cd11a2246449180a51cad077e1348177002a007c0ba836306fa0dec1bf81171232248c4ab813901fe1b8439390ab21b6435c3d8828d072a1dd410890e282cb056c17d801f001a22fc07582c102ee05e400a817b02ca0d040ef895707160e2408b89191246086607f819b21b5077e1b2834304d200340ba801b0e4e1d843b1895112964f4c986876d0ab6027c48e89410e86038c3588e792166418414a81df0ff90596395872912ae1d844a8415b82f20b040bd801f001a22fc07582fb01be39fc1a0817721760d3409b8269002a056c0b28219022e42ac07f81070592260446a897284330d8c0bb90bb1cfa0e1c1c5815913a2427410c82130eea0f520b2c16506fa0e2c51b4165802a007c08b90ab01fe26041bf896482b7037c00f800d117e03ac17d8179058205ec73f834106c605dc85d8175216639f41a6813704d216ec2e2874902b6086c0b286ad286a1d7c3d187a70f5e1fec3f486e1052a1ac4245896f12ee142c8a787010e35122e0bb88db2175086e17d801f001a22fc07580df1cfa05d48598177217605e4160817b1cfe0d040ad8363069a04dc134876d09161ac43a185410ab646743d187af11861fbc3fd86e10436236e1be838702b226ec10c909c84370d8c0bb90bb002a007c08b896512ee42ac1bd85690592086c4af448b869a037c134829528d61f9451087af06fa1b844b74165802a007c518837d022e122c4be415b86c60d3406f826902f205d43b0876302b61e8c3f28807233a0504a7483910a82020c358824703c21d0c10189aa82b71d841c68363069a037c09b82690f5e1fec370815b0f4e1e543f4880929d20e44358821111b61d0c2ad8165070e271246dc97d070e272a0adc34d01be4674a4481410a82154c0ef815b0eda45cc52e864f133d056e53e897d153a29a4285815b1de5235637890ca9183057c3af89e891530bdc17c89d8858305dc0068015003e04ec45f80eb1152045c46082c112c203fc7518e9d1cd60b0c0948eb71b9e3abc92e8e350e123aa47558eb307ca2772160c01f002a04ec454811702ee05d41608edd1d863a8c73d82c9051e3cb479487051c6d0b060bb817511aa0a1c74d82c11d75235673882c11cd5230600f8015027622a408b800d117e03ac4b1892b13ae037c73d8e6b024e040474595a3141122a6198813b02ee005400f817b115122fe006801f02f605d4a0482b09177262c06f891c916b15dc9a248a985ca53c417348a593de0bfc51848a184d24f62377c6ef0dd217248d5489985e64c3a449c2f329d9223ea0b95851ef63e8a445c08b01122e02441c05900c22262440cfd31f76048c809487f81022cd243ec241276e02c2008c011000e026243dd2a92869219e2a980e102860ec43d487a71072212428ec4170a3a124a42ec0e310231adc40845b18b621d62429c65b236921062ba84e909ce110429285989047534ca6b4821810e10649b04811a6ae204476b43ab88c2022c1d548178aee574a256c4b1131212b240ac57d0ea9204e2ad85730b3246ac366914f05ba01043dd459f8b3e05122d1c54f01ce168a3ebc1010fad204642487b28cef19ec33b859c858b0b1416091088f8f439416190d88f6f003400a80668f3716048db47978e86) (ReplayFast.packedGroup 6 0x1e8c70f87fa83bb007c00680f303ba25844eb89df124a0234160959083bb1c9c1a581dd12d625bc4b1895f12324bc413481c928e107761a58727027207744a089c3140e29740e48f3083bb04e41a5872702ea07744dc8a0312560724978808d01ce1e8c97a905c83bb04e41a5872702ea09a41da892313825224073808d0f4641740ee905e876b09a409c872729b21ec437043a981b20de41bf837d1362262c4ae898f133e2474a4482c1a8421e8a06cc0d905821ca4395815b075226ac4d8875f13490ea61608015077218a41d49235076a377a1dcc2c101b212bc1dc870b079e1ca4395817511762aa44f7874b097d22ee16080d902b612bc1dc870b079e1cac0ba88bb13ea05fc7608257122522ee0ba875f0e9627a425fc17f1d9e1a0476844af85820cac1ce40d985820cac06c43cf82ee05d478b8ed5035a3be21dcc17702ea0ee47868ec103623b621dcc17702ea0f3c1dc8eca85831edc1604429810e2432160c42905820e5c1ab84bf095e262a25fc00d003622ec04b84be917705d40f381e51fbd12fe0bb81751f0a078c7f081b320d50b060bc817b05820d02214c00522c610a425f46bd836a3faa2fac68728990786880911303c241fa25fc7b706ae2394257c39706ae12bc1808ffe895f05dc0ba84af1fc206cc7ee44af803e0034075817702fe06b445d8fb0885300148b1835708521edc00f800d01d605dc0ba825711763ebc0d68fb088531edc1cb8428891341b483881af20ed10a60bb817507a33ffc7ef81af1fdd0b0600680150036025c047428b86fa0d6c8b1421186b200340bc81750036098c6e9955683bf05dc00a801f02f604646d1811c82cb10fc919415b82ca16cc0068179003e17140bd81df02be03ac0ad86db07a20e6c1cc839505820d04395828b13ea278c4f7892512c20ddc2b88211244203dc07f86bd13ad0f460ad801f001a077c0758177002a05d41e889e3042210a40338fb51f5e06bc7d84429801a00541c9839700ce12221e8c15b003e00340ef80eb02ca00541e88393072e019c21480df091305dc0bc817b02ea37641a08ddf074e39ba214c00d002a019c2d985c50db6007c075894112a2084424443d1803e0034075801500ce10a44a0821107a110a6006801500ce037c1e8c17702ea0c047f090bf035a42ea0adc01f001a077c075815f02ca05dc00a817b0852046425784bf123225f44b9855502b617d44b1830907a117d60bb82f7020e17d20adc39b07321af40ad8962897f007c00a815f0852046428588d111c212fa468c90d120223442aa95a906ee0dbc489877711d512fe0af842911b6142c2ab85751e8e12fc2cc48db86460de447944bf803e005408c817702f2006c46d84bf11d123861cd8399072a1af40ad82c1125623848b180df1d1923ce1b1839302b624ac5088a090aaa56a2474c00d002a01a400d839706b21af404b956b11c203fc17b8fcc91c3282427d89fe91b717042dd85b3001a00542e2801b0132003c047946922c51af60bb817b07a112be00f801508520464285896113ce040400680150d7a2772214c50b0aae15cc23c8599085212ba46bc5571d0510a62d9800d0f7610a474783c491ab1b8c45048a58a163d1a35ec06909f63f52259c76112250b1e2ba8e8283bf077c0b281610af20b1c4528951146229f42ab850b0b3212cc7508aa889670d1c486836b237a20243ca93cf08d629a2258c1611d421d844ab42c782c2077c1638a210a16155c0b085791d050b1e2bc87611d422a0c2ab850b1d05077e0b285b3001a007c2e284870db603c4108816103be12cc9fd86bd11aa12c416348d593de22944a88a91069a22a627a85ee89670594108816103be16cc2e284870db612cc45489ef114a25445088a91069a13d42cd48a9803e005408e800d090e03c42a688a90d6e42bc46a892b020e251a46ad45511261e9c504884926ad22a649289d713ce22a427a810710f512ce0b2821102c2077c25988d506921adc472892513ae515445483650f2a20241c8876104a627d433989b691ab0594108816103be22944a894550f4e1e749fc8a4e896712cc4f7895111262842259c4b30ec2173c4fa44b389661d842e78a128967224c3b084b283bf121c4ec892f1462077c2a786b70f4e21249ab8a250d7a27ec45488c184d21ab235ec17702f60e0c08a86f905dd12c635b800d002a019c7e1448b8aae142c2cc42c78ec227d2108c0e101c624920b2c1650b2e003400a8069042216ec28483db0a1616cc8c7801f01e2122c4ee82c70519122e2cb800d002a01a42dd850907b6142c2d9918f02ea038c1468faf261a05fc4ca428d9f723edc1ee8fba84230594285801f001a03c400a89e300d223f44a0821901be1af47be416582ca003400f80eb0422052c146848b0962037c394817902f6086447e86bd1c3a05841ad834106f20e4c0ad8a068d7b021c044899f1cce2972258c34d02961ca40bc817b01ce514c25887a31d1605843d7835b06820de41c9837b06fe056c4dc8a13271a23aa258c55b0a0213d452285731d050a362ad86cd09620a34ade448b8422052c00f800d01d60594460894101c61af424548c1a9d60582245c72902f205ec745816106b60d041bc839302b624aa108c01f001a03ac0b2855b091624642bc8599051a0864468894101c61af4832930d04221ff648e808b1275)) (q (ReplayFast.packedGroup 6 0x8c07488b70dd61bd422c859d0d8a0efcae040e988f2141c2bd84e307ae1b14357859d0c360efc38e80e9061924d691c95728c470974a4242e18d3a188c34f42df85c20b7c1a0493382ea008c0ea85bf255e069a06ac27301a924ae376827505d11b362af86cd2356191431c87430e2e0c9430c91dd0b3911ee23d88908da3186c368492985f64fe2492c57902c1248e00580070239081e10392a308690b6609d82d8851714bc145474f8e5a1d3a0a1c54f0285012e09d9156805b00b4025492187d65092305c2370c15247605195848753155c1d4421b8abe086a3a2c5050e8900761bc801c85bb155c16e433d865e0cf2115c32b045524660008dd4922f0004712427d86a209f2188c37127510af618882bc85b311b416c46d78af61b5a488d5212595182e30595668e771b0439d490b866e503a425c343109524161a9926c9203022c9ed429b80020a6a331c36f27d5019605980648c830d84320433d867a198a47ec2750d5d16c62d891b291f715ec9f948f9891a0baa479c1772a0508661b0821891d705e40bd872b06fe0d02474c8e9001a005403388e091d305dc006801502ea06cc0dc80671fb923860bb817511b73f840d68ff090830da4a6893428ffb1ac444942198c9a555a10bc21704170d840bc81750c9a0864105428b8a6a111c2714217801a006c04b821682b3005400d8159016d085e39488410f6e1ff41ad828b072a458c295933b0d220984a668216841b0e5410648d18ad63b9243dc34d1ca512260bb81750911210606c87fd8d6605aa3e4c25b04ae26423d2c8d10ff91ad606f90608d674c7c0ad428b82761ca414545ab9fea06c481744b1801e2a72257c0df10f510a635a86b30b550ee60bd817506ba0aba154c35d060e22fa007c4290a12003a121c3830f91003e00784290ae612c400681750036056c45f832306ba090c1dc89ab1de629a404f952b011a0a8c50882f920fe3c840f1906e854705dc0bd86f905cd090e0ad800f117e0d74191842904860a8c3b089b08547056c00788bf06ba0c8c21485730962003400d876104863bcc537809f2a5618b4046830320fd003e0ad8307001e1b7417884290962236c3b0884111c21b541518a83095e1e943d3879d27f22952007c00f085212c4474815b060e1d8442088e10daa0aa438888ea908315cc00a801f0b9e1d5408b884091d705dc0ba8a8301c2435485e81b1216d23a600788da87730da41b5836512fa2aa41dc8a1091b70bc4258834702b60c1c508836511b60e4412d890c91cb4ce42cc48db82b610a42b984b11012202c3ca879d11b611e436a914f09ce035c37fc0f70255003e17884290962056c18386f10e0e23845088365085215cc258800d003e3bcc00786ff01da22ea470c2f10ae6003400f876114263bcc1b2800f14de03b4a9d88bb1361236ea2a8a7c801f17042dd85b30b8a155c00782dc91a3021c044899a917705ec0ba923c88530e3421481608f8f22fc006801f02f605d428587131c550ade15b8713055d10a675084288caf11d42d144298606056c25883470b7605dc00a801f0b8a05ec32b86dd0e020c1c45f832306ba0b9408c857908522aa44d887c71d2e1ea43ca89130faa202412c8f0302aa0c5c1b3926d13a24fcc53747c7810e244a214c01f002a04640ad88bf06ba1d84548856d135612c40ad876106d622fc1ae832302ee00340bc801b0852025c48690731e060554403905911861d4c32d821f048a272a32bc15b003e00540ef811d0962003432b835d0f8e28445488aa900ce50a23e3c15b0ec22a5c509810725da1e960bd817501ae038415b86d51505195e0ad801f002a077c08e84b10cae003400a80670f4a1d84a148a108f4b2aa450989b112260d943d292ce8dff26aca9d8a688caf2a443b08a9683bf05dc18381df05d512fe0d88dda896325441c684b083bb04ec0ee44afa8aa2a0a1e7c76312250ee61c1817702f6045437f43b58ac252da1d4c5730a0a1662162c75f14610b063b2876315510a4e04381408507156c16341dd8e560e2c8b1413d871205dc0bc813c81e703cc0ee87c721c5077616482c5220903ce88a82c521c9036606c80f306460c2c45f40f383ba03641be80f306f6257c4ae896106f20a4c4b140f381e60a0a149c17702ea09240cd817f21e90a0e06c837f06f626c41bc8a1306fa005400f811701fe274400a801b016e195c48940f381e603641bd829301b200541be837b003602dc006828300ce0b040bb81750492066c7cd90f5014a05fc47242c1801a00540338177283e2372141c0d906f6005400d837d016e0de4006801f02ea263c50889d711d6072412694eb069602940c990a301e20a0c84d4293930e0de41bd89b9136e1c9c09c837d002a007c08b80ff05261ec4982429386f20dec4dc82f704d20d2c1b187e70eea0a4c1c990e281e703641bd837906fe0df41b180f303ba26ac55489ef12fa28441da89ca83bb077406c837b06f20dfc1b18725058204e42b583a913ea26c450989d1069e072413487750f6246e21d4c75f03b90b060ee80d906fe0df43af898083bb056c06c837b06f20dfc1be8363134a2a8c4bb8a0b138a0ed44f440f38d62003400d80d906461d0c2b0809f0a82007ca7580f306f60de41bf837d06c60ea40ee89f5142626044e88a6f12ae2a0c1a5826902720724978808d01ce) (q (ReplayFast.packedGroup 6 0x1b3449b47918116096406d8937073e0e8406483f110561e423cfc82b106d1dbe2b78617235e562239dc34705fe12a48ce473992a61b3453f47238d9a25c2377c6dd020e212a36cc55b0b311b5e49285988d9b0e7c1d286c48d930e7c1d288ff0d8b153c070806328a91b0613690a48d7f16ec42884c88d73018c78946b382be246a06dc39f07464f3c2a980da8cef15c41bb8ed709ea19da345ced714c519f696184168cf70ddc2b8867982720e941d185210f72054233bc7b30efa185a0a3c139074a0e8c29087b90f5a054c05d81468cbf15542a8893c8c7f1d844ac4631874a0e8408484c910b21ee49a1462b81c2124a30ec56f0c2e21643dc82d48c2f0e941d0810109911446358802889370c040994497892e144424d45f3816205722e6c08116a51726098879f0191171e61b8da88b8b073c12f92b48b8346747d588a08b770e8c1d28800885711ac458413d8a5a04f422a88c5085619ecabf45b980ba22722d9d569284500e601c94c501d9109e2139520854b193c15245b18116072412693bd12091676326869a874f0dfc1ad8561074d139623591f2891321fc68143cf8aea11ac92543b98772037c0718bc087732e5c0708cfe801b003436643a7801a16c2162c00d0edd0a8e0068676854300343774219801a52b210bc00d0e750846006863e83bf003436241dd801a57a20d6c00d0e7106a6006872282f7003433c4179801a1b220bbc00d0db105d600686d682cf0034360415b801a1afa0acc00d0d7104f6006868a816300340584121801a197a08ec00d0c6103ce006862a81b3003430e409f801a185a035c00d0be5019e00685cc809700342e44023801a171a00fc00d0b71006e006859c802b008c006c7b702b2003410c80d9042e05dc0ba88ef002a0c0ca2684e50d661c5448388f50a060564803401582b20364477825511b90036006815904220362007c1b303723f72006c00f11d2006c035809f0036003c00a801f02b60c1c4fd800d12ca045c07f80f2801b05dc006801502f6019c47787c900960e9c48c40f382ee003400a817500ce3f240d68fc6813f006c2e2806b82b204f41e7401b801e006c12d824f11c5006e4dd800f04a223ba007c01b001e056403583cf0f6e139404f82a306460b12035d353001f003c0ac800d002a006c04f806b09c9027e18182fb13f5006e00d815902ee003400a801f02ea027c91b944d0e2a075c076409f803605640bb801502ea0f3c8fd870b246e5132007c00f002a007c2dd8119013e05640bb8175060e077c0d494230e0655a2007c00f1d420f3a007c0f3003615e40ad800d003e003c16280ed06ba142c779848881e7006c07983cf02b60a842bc800d003e1f1c46b80ec81e7003400f81dd054203aa04fc15b079d006e00a801f01e6006c1e785bb013e0c8ca84409f8b76005400f81dd022d006e079815902ee05e400a801f02ea056c0908307022e04742bc85091de6003c00d88bb06ba1c44a7d8202803705642e085b3001a006c32c809f02ce264433e907a8243056c079815902ee005400f817b02ea06a415782b507720c8c387870305ce003c2448ef30af215cc090448982b2003400d809f02ce1222079c17502ee056407987b7289903ce0ac817702ea1e9438a870f0e120ad417580f302b627ec4208a108f4b05643d287b7200d1e960ac800d002a1e940358fb290831d9450547a582b21edc0928fca8b770e142dd471d9fda413c0d88ffc8cfb28c43168a1a8b8b1acc00745bba3761bcc9fd88f28a670d0c42044b3a7620c8c3b6420d868e12a4a2a41af811a4d2c8c64167932224bc0468a1a82b3056433a81af04c2059c2dd8015079e11bc10684530b8a144a106c15904c206bc1068533146e097c4c888ef0cea12cc4b280a3103e1ec43ca92cf125d171628483da8a6705640d7826102ce003c1e744b382ee05e41c39426896315cc160c5091de50aa618194a4841b05648bc815902ce098451882c1096106be8bc815985524ecc154816702b206bc75084b3041a2432259c1af02ce056415485c10b7616cc0bb8015003e1714a8291fb26a61b7409084b30eca272c4be8a11152202940cd8109213d12ce040897714162a2444c89e8835f05640b3800e82b306bc13189bb13f6066c47782a902ee003400a84b302b20e2c4b280a500ce3e62259d3b1055306bc13181670552243425988ee85530f3c1608177001a0054299871d1376056c1ae892f02c215e415480670f8e27ec779819b143619f40448f828e3b1d842584533879e003c51b43cf858228aa0d7c00d04ca0e641ca839b02ee00540ba81af22c6019c72841af84ca003400d8097072a0e64299839b079e05dc00a8175035e1a3c0339472835f05dc72a87a51c52245c0d78e308a6714a42959162879f059c48683cf11de1d940078906879f059c486839b072a0e641e7891311d614cc9d743cf8ebe241c162c8bf02b508363b28906841711e428284e682cf1acc0b3817902f608340b387291c46458c105816882cf085c1cc836111de0994359890702ce19cc1e7420b870e082c13242c185820b1451b44e591c23ffa22cc4790a0e484cadb84e4807711e4283857b07ae00ea074c50701d2075e2ab82c681d303a40b141138ec62d5a074ce43021a044ca7380b5070e19d423c85070af624d49e3824504c20cd40bc81d503ae) (ReplayFast.packedGroup 6 0xb3c49894eb12a64fec3af8958859f036c9ff42bd94fe1d7c542415182e604f40a842a1857a0b3a0a8c15112860b4449882a10ec62562150c2d112621d944a9891b05423b1a168c91b05a20b644ac858507420e942b384c910b21fe4a7593fb2ba6254c49686dd0e4a0fc418c831f05f60b3a16cd4eb0ebe254a168c54729d6254a0a8c3a1074a159c26488590f7204e43b78151260a0c6c35f85450a8e2564498893d12a616041d3417381b6253209ec0db027a25320a7c7130e8504f609e84870972036c1cf8173029e0b442868f3885a304f40b9814f090e12e406d83a10a1a3d3c16c8df8829f150c2b68727090e12e42d4839f074a16842d3814f07e22114249849101c61d7c3a586bb1146222431782d101b60e842868417226a40b401b9314882f0b64824904721fa001c98a42d980ae55b427542d181b60e7c1d0850d2252447c80f805721f905ce09e817308c2234a0b9c7631262150c2b6858d0a860e7c1d283a110d221ac4278847098e124c24886e301ae038c358892d0822249a09ec959027a3a8448d414783360b4209ec0db074a0e8c09c856f0202185c42c877d0f72054418d885b0a86253206dc147027a036c16c841702e61acc4a4867712b1105e09e8487028e1e94415417385b2036c0af841702e6260a20bc13d0a9e04dc20b839f074a0e8c393882f108a18aa0b9c41705b2051c54c810102e5105e16c8147082e15c42b78a98882f0b6406d815f028e25d42b6898285b351e406d4173827a153c09b80db073e0e941d084c90d7e214439288471556144424840db827a051c06d8a27142e13cc1cf83a5126204dc2a780e10926211442687af0f5a053c51c8f13065205145198993061e156c3208ed712cd053e1d283a30e4e15b4417413d81b6053c2a0896701b6053c4788a230aae05cc51c8a17027a117c16c8a1c827b036c0a78a17028e289c27d88f1027605cc51c85770e56288c2ab839f082e287423583f91122459423e849d027a4624018901c8a83051c06d814f144e15bc0b98a39142e13ec30b88590f723b5c1b991791379053e0b98147074a0e84a3c8a9914ae057c4c189150ade040427d84c910aa216441687b90f92053c9be845f0146274c538857527e50fc61d283a10b7505ce0b980db126205cc35983770a8205cc1f88147020205443d9877d0ca2185a2a0c173028e25221f8c1470ada25220b9c173028e0fc453a8a410f4a18740af897087e353ac285815f07e23d1c32f43f1826e0fc443f8727028e0e941d1857106ee20043d88f470d150fc609b8727074a0e8c1f8856d100214843d887ad05aa25fca1c88d882e71c9c0a380db142e288c513856d114a28740b988f087e31c9c0a38a4712ea1504481417388be0fc20a3c50901b6051c50b8f47143a05cc22f88f082e7051c06d88f1028e036c7a38a1d1262036c2a98173050628ca2a0c45f0ae20fc220bc0db142e0e7c1d189310aa602243e4879f082d0fc62a9867c828f19ec2b983a5074612941f8845b0b320ea42a0855b02be1e4409b814711b2245447f890f0ae21c9c9388f12828f117c4b48a5114ae4ca42b8837706aa051a3c8c791126d0fc6252867b074a0e8c1f8815f11a6236448a81370aa615c41bb8727105e19e43d180ff231a467447688df11ce1c8e131844287e3129433d857302be0fc233ec39f074a0e8c09b80890cf90fc620187230cbe0fc44ac817315550fc6201865f073e0e941d1872707e204dc0448417106620f441787ad0ae23a5c4bf43f18e4e0e7c1d283a107461acc49b81390ae220bc41383f103ae14044a147238ab63a0a0b9c39f074605ca33dc573074a0e8c0af8f47147a24f44b681370cf603fc50288992376149423c8a710b32297c393857108b614042a7872291333d1c0af896d0cf603fc50280f70ae64c6a33dcf4702be25b451e85730cf622642528a7091331c9c2b88377260a19e43da8541105a166422d87c88cf7140452f84a529d629c432f87270cf50fee1fd801a8e7350d42aa92708cbf197c4a9855314d51afe1d283a10d7d082e2b9820a8ca3252427d89368c7f192c32892790d361b0c04f40db81b62264277863f0a16297c366893c8c7f226427788870a1622ec39c8ea10c7e1d84542463f8d9a18fa45dc3f908e2156432594ab2a6a1cfc458c03d10e92266443857901b63bcc51e889914c6173c53888bb0a0222c245dc0db127a1b34458c76114be204c535489981b615e47798a3d127a13ec36681d714bd21fe7a3896c90973c1c418d0fd09c91c8e418882d0f91036e06d93530e4521061e282dc8e47036c39186c8905713d452347a58a0213ec53a46c98aee19c48fd846f1dbe1664a8c860d269d036e23780db0aae1c8c91d40db81b61c8c201839f074a0e8c42086c90a961e94415845f0f9220a441a8847082e1244249808b0d62038c48f8927122201bc80f40db8e460e34420850114ae23dc49b80db08b61b5c2ad876114a1210647f8a411056250a41bc6750a251e4622f88d28e471c8c3c889590f221c8c52b882b12291c8e28484ef0a161c8c53a86cd12911c8e28584ef0ede3a8439145bb8b764b4a391c723123520ae22f80da8f930e7c1d083f08f8f0f0c1e080072ad91ede95b84928f231e4428584ef0d931b2446947918ec2142c27787b701b61e4439c930d123d1ede22f8a410f4b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c5698f350c52569459e808d269a2be413082a282b7039c3b08b2702b62ba41ac8263297a2c6455f8275286a1e8c3d786e102be2b4a13ac0d701be03845848b4504830c2c234415b8ec22c9c55f855504ea2b4c1bb857102b62be4130811f06f62c2406f919d24421e8c07b80ff0f5e230c58c881f061252f40518325064e0ba49ef824084eb057c073415b83920dd455f813706a61d84593872701ce15c40a8846f168a3c4c07087a324421ebc46187fb01ee03fc40f82671632028c184837905ca0ba436e87530cb6561a073c3a5169e0e9c5a88abf01ce056c59384b3023a09d42da8b4516121ff458c415b874e2d441bf83a5169e039c9cb858102b5039e55f83a716a20e945a78ae906a2039c59384b3023a09d45a28b09163252241b282f30f2a20241c8824b27aa2be2073c3a5169e0d6c1d38b510eda2d1455f83512b4a047413a8b3d16122c648c680e704d205fc17a9474874f0e945a78b4d0ec62c9ca758b45157e0e9c574863704c616d458494ef0d620c04a768b18874f2d343b18b27074a2d3c55f95a529d655345a28b3d0ad20234319845d16650e965a6875f0eca2d44a3c8b268747536c8dc43a1801612120adc7590dd2056a1cfc50b1de50c6e18592f8863316e434a42cfa3f619c43748e6301b2085c30d8694857b52245a242a386b652f4a888b188437098ca5e41518a16075a09ec3611cce0f04a9085e50e8104262f283c081b704f408485490546086c0a880db15561c9415e830b13ee467406f87a7082a1e742c4849a857b086c151815102120b3c15e80db15560c6c1be831913660d64a02431b8e4a04f40848549130615ac20a831b01ae037c4fb831f8daa104218cc0db0546245415180db02a22aac084813d073e0e8496787a9105a52a452b40db82a2042415182cf057a086c3af83190f5a04f409b83a3074a04242a487270ad2200c24189f106ae0c2c36a811f139a0dd406d89ad06a207240a292230641036e18c87ad021204f424189f106ae036c16cc26328810b3e09e81090a9204dc1d283a305b21c9c2b4882f108a13fc16742d982a20a8c09e8aab05b221343d68f1285b30a8c0a88aab0e4a04f416c80e108290b66084813d0b120b3a0a8c21b054605443d387ad10920c64a758a8502120c7c16c4319827a04242a48137074a0e8c39385690a41054610d94eb027a04242a481512b4a297c8c689a10c6e46744f24151854604f4a44815113ee3afc96c856114e2463432689b285b304f408482cf81c20b620a8c10909fe04f40848569026e1c9c0a8421b85460b3c09e81090a9204dc1d283a314721c9c2b4875f105e28cc3d1821b083a288c18c83a6883b04f42af95a70b4a28748c68992874f04f4084813702a1086e09e81090a920e8c1d28137105e1e8c10d8a23074e05460708150843704f4084854910c6086c4ed80d72b410e9e1d3810887e30dfc3cd86d102b50a8e15182cf1d424d4ca3c91fb144e259c36e81090ace0e941d083f085474ecc15144178e32186c47e801a85a3077c38c861b292e006a151c2cf28f227f213ac6f31dde14b410891f90eae19ac332804b2522006a108c2750ffd047639492d91d7e0d7c36785250a46191431c8797023a0cb435787550cd6012a0b9c6f50dd6006a084c13d01b60a8c516810914f205cc366410981b60a8c5168109154a084406d82d12b4e2992168c0db054628b40848aa5042204f42a980db073e0e8c16887a9107211f44d3808d082e107223ec3610ed90b4609e855301b646748c682d0882f18a48d54415827a04dc1d283a30e710a8e06d82a314f204f448484150aaa53ac54f441581b60e8c1d28109154a1c9c09e8137082a20bc3d1813d01b6020420b441581b604f404089eb233a1e8c3f780db02122a942b889790ada2a2c04089eb054629e423c850726e6283413482f701d2271c3a693028547036c09e839f074a153c0708909010227aca4487a71092124c0b9c5011495042606d841501b605cc5458ea112f215bc0848a7909ea18c2084c0db021212cc54f417988fe4e7a0b9c6f10afa036c3ac8815065a0c8c1bf8389145a271c0b980db02122a7c3a185250ac21abc5328741027a036c0848a9f0c5206bc4d38653054505ce06d817314f204f4378857d0eb20dfc51691bb141a20540848a9f0d62224c0bc89ea82e7036c378857d0eb20c8c084876d153d042675080db12f204242b781728213036ca3c8a2d06d204f42aa87250cf24ecc506935302122a2a20bd19d13d510569d98a0c80cf15fc033815c827b036c09e894c87e304249a191af099904f609e8503126d0e9e27f8a22863f13fc27c8a85094a29d218dc3a50746260c50a8139240a46e218cca2709e2288a16cc39f074a150c24942d193d61d1c4d342118ec22a7a0b9d353151504f609e8949042224c40b988d28423036c4a6876326a625620b9c0db129a04f44a4821112a605cc49e84610a8a0e7c1d2835b094a25642b494eb12860b6424886b10e860b443a042d981b6468c4a642d18422254c06d894d027a2524252895929d615a43938173127a11842a2839f074a0e8c314864d082a247c04e8833011620bc7348e328423036c4a687650ebe24c4a3c895882e705ccad2893082e7036c4a68763042225620a8c39f074a0e8c2a187b6827b04f40b981510202041c4a1891b125a) (ReplayFast.packedGroup 6 0x2f741288cdb22f236ec275825719190e9e0ad8da501ce0afc61884e519b60dec9d88dbb17ba02242a984eb191a4d6c3d48793074d13ae15380fb06123474a888d5089cb51e46dd938d0f6a1e4c5ee8089074f537c6c843a180de51ca0adc22502b60e849e288868743056c11280e7071a03d43b0917902c2369c27581511b620eb46c942cd8e5a46620adc22501ea056c1d082cd110e0d242bc876119ba2e2c3bb839f198232a466982f907a90b36296888708e2156407387611e8e323c27584ef259e4ee40a887a70c521ccc6d888492502038416643a182b6089407a838d02c23a8409d864f0ab211c492b809501064a042ba87611e8e13ac277850b0aaa55646d888750f4e038442483a700de4fba0c0c3a1231d056e11280e701ea056c28881810f521f54272852d871a12d2272c4e50a5a10a43b08c8e81b7036c43b452181b61dc2288c225071a14440b0415b871a05840ad80e71d4214820e8c1d10359148627285210a5b1d8466e4521a79e1ea43c9808904a6537c3b08d9282b71d840ad8bde8a231d84275cea117bd13963b08da6857b0984259427d81063a3a112c27d01ea0af41308225096711c42ba84b2892316e434e42bd81ea0af4112441f893a224215ec47102be15d41fc81510922107c26682bd1c99133674793152311107e2ba80072a4e212a15ed1872afa20c200bc629000a175c1ac82a7039e107c00b863d0c0a4e3c00d872d0091089607a8225057a098407384c9013a15d423786750d3a1a6c037861b111e19642dc9140899309841bd81cf043611bc33a869d08cb186462c42bd81ce155415e8ccb02be308c05294791b4e207c3d88795233a3c4ca1a81811a16366c06b835906220c2c23242bd81ce50e43d187a90f5e1f540af9479099a0af410d84c9085233040a883ad19a5086e1ac821a857b0af46a98cdd06de3a1a266c15118520eb460c44c9987a4e34647441d81be0384689422581ea089420e44c7823e09841ac864f039e0a94a4e869e844b057c238857528f22f7c1cf849116f6089413084b38cea4fcc34e85b9079d08965b2837701ce2e2c052938d0f6a1e4c3ef81c9049a0894060865b01063c1c0e5ce8f03964622248c575073e11c42ac82630c9e3a3c34f9281012a551a20ecbcd01ce11bc0a88bd502be107408f8b9b01de2f0c03780e308be3eea239c1c9049a07ba20ecb8b28f22f7c0738b650ae22f0c22f82f4857f057c07a427d81ea2edc1aa841d1ace156423886d709de12d46bc850b1ade3c4c07087a30f521e9c2f787d50f3a2124096816101ee2edc073847318ca021c2bc80f705e20d542aa81370e4a4f1465a83a506ea0724a3f81e90ff609f4051817d057e33d478384e51a5a105445785b288e711c42ac86d70a1635bc2778bb70aaa193c2bc813b08e215647479281074e0254199887502b2519c9f74469a28a030a20ec0e7083a2eda214c24d0392241220ec1511ade0eb46ae44158d8e1b4c0b343ad8112117c2808866874f0fe4940853f075e11ca18dc36f01fe0c4e0709220859b0ebc24b41cbaa4e4c5207ac1cb1b6e03d40b18d750ec23a846dc40b184e602c20e6c36719b9072e0e580f5039a058a151c36d1141073675083448397058c07a8d770ec63a846dd41c38626089207ac0f5038636dc0b18bdb0aaa4fdc07380811a36098464581cb01ce322c040839704ae0a8a0e5c261297a13546a741c381ea36dc66c80e717b6020468d8555233a1e9c3f4879d0f521f543e687a30fde037c1aa81cb19160d6413194bd2882353c17882510936066c1349303038613bc14a86dd0c2a538a0e5c355010e09340c1c1c909bd03ee12e831a81eb03ec07a816283034b3ca1c8c7a81eb09849e3917b278a4fdc7218675064e017ca5e944f2436487c06e80f481f751e407d410385f6442a07dc18302c60eb41ac80e7074e0df4131839d297a0bc43af80db0a8e1c9454a8cdd17be347c6a9813706aa120c06f825106da066c13487a30f521e9c976948f0ff61fbc3e687e9020603ec0c081cb039a0b340e182950ef217c421443ad81ce0e9c3af8cdd17be323c68f824d06aa518c96743a7874e118c3af8d92874f0df41d383110ebe323c1d692ce874f1d7c5ef4183a8f2039c0b1818317ba10549fb83a6882b11849e28da4874f3234043811f1a3a4f8424141839b76060c0b1431184c617e20c1c0db19b60dd439380e7151e0df45ee8549074e0d64131839d0bf252f41788d1d1aa2094424180df033609a43d187a90f4e0c44a4787ef0f9a1e740e681832606070c09985030dbd0e9e5ee813719b6039c64681c9049a4d841a880870f461ea43d387fb0f261f543ce826703d205f41d3817f1a390e9e1be835706160ac415786d501ae5504a7c812c874b0964a8643458ebe1d946bc42f5814a0dcc1288eea8597066c16542bda71a1b8465442a39a3643ec6454275804247a400e415b88de0b3a073c0e702b60582073cea101cd056ea3c80e781ce2d440ad8b4f261a2d440ad8b4f15d209d4593836b157e0a8c57c82f501ce4c7c5848345048e0bf4a9d8391167a2024ad3879505790bd6073931f16122ba417e953b167a11c431f42a3957e056c5a780e7164e4c7c584836b04960584073857905fe1cec790854f167a0e7c5a2427596a2056c5a794eb168a039c98f8b09157e52243d487d50696)) (q (ReplayFast.packedGroup 6 0x161c16c8165004e1c4c2da402782ca4ae42c38359004e1c5416c402782ca4ae42c3835904c65104037870d0616086c28384a50af6493c115846d0ac61aecad180270726000495184d3046255bc05c84452982055430986490b4a13b205cc0010af637cc0ae80b909a21acc200955a846303bc1dc86a704a23eca115d2b902ca098c2c3835928820c2c283821b00de493c077869d0d3e19b4314864f01b200142b195210d161cb42d9856107723eea0b2c23125720d6431186ab257201bc18583590c4652f42bd81650c3618643858711042e11fc16684e7066a138c0aa822b095a0cdc34683a7a93a082219bc88f24c2526c340820484570594385857b25720d6431194bd06161c4430c861b042e0b34271847f09ce055419b833529ca1cb49f68587045611b42b1843e845701bc447949b040a193c345806c82cb4ae403783590c4652f49f6830b0b0e059401d828b0316530434b816300ca04320c5c63d0315043609d803b0af6199c341844103be08aca72862b021a0efc272428b8d3e0b840c5c1a903be1c5a0b2d2b900de188c2c381630af60c2c1ac94bd0b0e04ec1be828b08da158c0b281550a8253020b2c37d02760c2c1d3857b02ba062c34b81a901b21cb40b2418b86b252f49f68065027615ec1858683088208aca728167021a062c35d428b874e15ec34e869f0c9e19240d480d90ac61694145872d0a7d1aae2c3944089030d0424086ab09cd1b36a6281168d83570c7f3462384c64ae213cd4e70c4508f68038fff02523eca086c35906fa4a24086827904791afe0b1815529ed1af627f85031b1a1d7c6c541a3a2ee4cdc98581a3267e494235dd44d0d0e1af47ee46b39f2206d47c146a7998e1d7c662468b88c2118ca8a941f1a6919f68028ff7036a40ea29bc6a72919120629b84810681169623f84812782006a271c48109c6139c1ec917c8463169429586370e5216ec118467b84d2037ca6a467999f61d7c67c46779ad61d7c6b6419181c613fc0c8858c8cbf1e7424d465587da40722eec5490bb9194e27f80e30b1a0a443c088728ca32ef46be95451d2d190e6958d290762349a320c69d0d36186406c463f8a4a4c8a31ac6d30c361c82318d2010eb518be1e085e5122118ae01d82168c3b03846d046178b9e2f622f9d18b1fcd17ae23c850726e505ce28394f70a0e1bd40b94095877a025421a45c59ae633eca448bbc874f16dc2d686f50db61c5a16fc3f908da113a118c57b074e16941b093970b6a14943618167042e1bd430c83d70c265064276805f0462541c16f81168b774fdc2bd85a5272e16d429286c3042e059c37a861907ae184c276805f022a068a103c095040d16ce22384ce8b532ae45989489160513960c585ea8127139404980148b4f221455e80df160d168613c85b72435162618386c08b031494958457d8caa190c00d44e589ca00522b5c06f00890a76000829c8ac340ec490901c8a8f0dac1ba959c8a87118c2308d868a8319240d484e708fe036436d86190e2d14f61c385f289d711fc273417388f2077c0b983bb2b7113962df9150891f09cc17242cd88fe1aba0c4c0d9042e186c0c4425f839e097c101423d8b7e0d02089c23d0eca044a11ecb2d0ebe2caa0e9c15302ee161c0b185b50d864e5c31b82630c9a0d6c1be839d256a1c440e9943d0cda006a024c049059a027c11e40f18026001c0784191a34a126a0bbc15302d6156c98681910c961cfc238853d0aea39540bb81fb89b64a020c8c16102d6054c237930d01ce064412381fb278e02d433a9586832305ac0a984b501ce151c0a985750ab611bc2cc930d263e05440c881afa4f21b2c361870f02ce1a520c8c0e7035e056c04e81530c521914a908190835f342c6cd8da71b020dac272419181ce15040778153091e1c1436187130e1e059c0d780b508a606440e6c06f0a8506be0e684eb035e42443a59094891f1d0c1918327091e02d433a95870489123e2b0848f035f117c5e181af1981123e8499083091e418a2b0cbd5035e334a2a0cc8f06d615022a3d30d02b6359c6328bb7231a1ea43c994df1ab9150e45794728a83320c62584e518e114b617f80df0c691446a6c878e89d7347c6d88d9309cb0d0c17f80e3072220349fc44b380260f6a1d3c3610c9a17142da417787f21a9c0bb43a580964a42167c795279d0afe361816682f71ba40bd42bd81c604ba154c301026107ee1d281fa854316e4a8c41fb987a094c63241f988da0b3a0e6c36b039907d60fa81f90681070ea32943882b7056c045808916f5056e63d80871799054e07380f502b6070c0a9825119b6091c259415381ce03d40ad81c303f60a846bb82bd186222d46dd857106d615d49f984b30146097c0a982a919190af60fd93c503850a8607a81fb057a070a0fdc1fb071a05840ad81fb038603d45ee83470af20e7c6d78d9106060f520fdc15b19b6070c07a80e71aee0afc61880a503f636ec9c687b50f2615645ee80c10106021c72a864f191907ee0ad94791aed070e0ad80e7074e35dc12d81fa80870a840a686dd0f6a1ebc02187df100e196c0e142a186d20be407f814d0f6a1ecc3d787df0fe6201c15041fb82b6039c1d38d771b4a07ec5ee8347279e1e5440491791b760dac9bb41fb82b6039c1d38d771b4a336c1b38bdd068e07ec9e743a782b6039c1d382bf1862) (ReplayFast.packedGroup 6 0x21ac99d95ad0b1a157c35885171b42187424a41ab835647c2027c0c5004e04e495c804f05162344045862f0a2253ac1ad809d16d62e840778445031518be02784610bcf46343d4833f8f2647c2145d2b9027203140278ac506b6009c046809d29d6144458785a701de062ea7a865c809f009c577846129d6013c5c085bb03160944064418b8f1e06ac3ca862902864cec2af8c88818b04e40628bd3027203142a18b43004e3204126935b010e062c3d440c58272150c062833f158a022c1268be50c5a0a2c5e4433f804e2e02062d2b9027249fc2a180c5004e16ec2ce87a90f261f542f3833f049a10a4a6f8d98867f0d440e4813716ae2b6458f862d06fa0db419f81f1048e17e458745e78272009c57785e719120eb463b45e7a57249fc013813917e20df42a180c518be32542dd859d0f2a21ac3d387e90f5220e42f3957709c5179e28c841b0e66179c1558c50818b009c0628be517022b145b5883f0b61031601385bb0b3a1ea43c987d5018a0d448f880270b762d5c315c62d269903161848aef17e23bec85280a3064a031412394bc8b3b3a5c8c68c9488b318a4355424189063c4ca1a8d111b42035c120433fa31a023420c41f186a618b4392918d011a1e8c3d4900d0ff61f540f84139a5720cfc09c85110b3a53ac93f845906b6009c1ba872701de53d4013809d0c560df4115862f0da234246738b9909fe0bec1a885ee8da307241a5863304d210bc5e580e3033605fc85846339a822e9c07180870cb918be55d8b0509aa2c52315cbfb181213545b04459a9d6009c62b8c79188e13fc17b845916ed167695c81390a2253ac1ad80270b0e53d40b1809d01de1006037859c8273009c19f83750ebe1c9c95c8b4118fe072409c8d47080230941be862b1a1e0c2c115809d17a20bec0cd808720e518ae0138c7f16820d2c1348bd1085f04dc3d5935a88031d7c19f8b410ad2161c9c687af10d236142e381c58a06163209cc1c906ea1c9c37c8309027230948528bd104ce04dc9ad83510f5504e61bc81c9049a0dd43938139271a02943da81c50fbe0d2c1108d0f0332007219fd2b9080253ac28880ef06b615a4013809d085e49f4a7a806f0b3a137c19f845d08c22ae219fc6d30116093419f8bc103222e5a19fc503067e537a26fcab108c21b42217c02725721004a7585110ad218ac046918d06a21ea43ea842f08ba118426f8b02885f46343ca886b0f521f541a8808d085e163428184df19fd18ae315862f08ba1184571462f869a183c2ee850318dd16761be86f9022a3bec18480d5096e18cc0598045233636fc38c44df8392137a15fc5b5272e0afc2ce45118d9e50b475f830b0a2218ba369cab5156e2af41a5826905ee05fc32946d196f206445b746bd811a19760bf905c8c57311456e83ad18911446025868f0dea1c62200c3750ad21d7c39392b924fa009c04e84010ebe11fc2b487490d7a1634435886f0f2a1e4c2888b7f0c562b0a288d18d15da31d41d68c8688ff11742308b368803009c1be84790a0e4dcc2f38401175a2dfc5618bc7173e0934045850329be09a471f8510880311fc23084008bcf00ec283942d06ae0c2c36a85f90c6a4e74390816700360cd43479394880311fc200860f0b1a179c6274401826e140ca8b865d18ea34f42008d0488ff04dc5768b1d161a072423f918c828f0bec0a346cd86ea1c9ca8546bf8296058a26fc24909bd1acea3c8cd08cf719eca9446ab8d6256b2345d19d188d19eea75953e8cbb545c729463d811654ba319c6f9061223e48eb462f86b61b3c75f86370bf20c2c196851e81ab045406a81588c57022c12680c88c472db430bc143187504fe09f8ab28c27184c044808b16d9184e70b8ab28b77222c562808d15dd150e2a1955085570d3433d429d85560a72112c731044911ee396847a8ac70dc42b145b38e62054a0e9c02703a508463768210805b174c01645a585e646b22bdc4f92b55158e08388d48a830e1c43e44ed8a16204a272c3511041138e2a4858c89a719b437a83d72a45134606f922088ff0d44a654189a85a18bc0c444458c2e038c5d0442f8a8a0234319440184d251b219dc0e119e50a2e28194df035715143c78793106a21bc20d85190b19062e3c980c8827f463456d4027804e161c9fb8162800b001409f833a821b45dc0d5958080cb2ce43af8b36804f161c0b192b904c60d641be839d06164ae410d92b9004e161c131835906fa0e74283840100de019408686bf03521c2ca60410d84c60d641be839d0076141c2bf847902ba043430d87110c5612b4293818b0e16477419a83a683171a04346842e821b00ec28382630516062c0868696804f009c95c82630b0e1972013c587004e058a115d3370455009e95c835904c652f41be839d05e2110401385bb296a11143af8ac3161a2d2422cc34d0bdd11165ab8b1f16962c3c4608ac48463500c1184441a8f24ae2200c57b00761002115cefb287e08aa200d3ad08b106ae8bb81aa877f1cbc9d34337a3163c6410241a5834a4c2c3028696810b0014042813f8c5204fa16ccda11a3221ec5ec42cd8a9218ca12ec523103908c691b9293056908ae77d93f100cd043e23f822a81ab043c06a422b8dfa23f20b2cba11a2202240a18ba08173480400886cc804f4ae41ac8587004e073c12e94bd2656058a013d2b906b2))) (q (q (ReplayFast.packedGroup 6 0x152433d8bb2880b0bfc1a18390825f04bc200c38d25710eae17c859a870b213c8ad413f8f4604fc3d3436181be4aa2097c12f1d42161c0b49479025d0cfe13482ca85b3041c0808c04851709b41c286f30eae0c1c33f86650cd60b44286862e84630924a3041ab84921f3a0b2c1070dc6456a09fc849027d04be0b2927d025e4ae209fc137080904be097835b0b0e013c0f594f5013a53ac2a281ab09f2159c09f85bb046211842c6886b0f2a0a2c16c8191174108c607785a715de197458741eb86fa53ac367830b1d7e17e4347850d0e4104fe2b484f929d60d6c2a280ef29ea04fc0f584df046211842d38ab5156e0bec0bf86e3216642dc38690b4846315a427c85450b1a0cfc36941eb81de08c423085e70b4e1fc442881eb0dc6041c2b18ec9160d07ae56f86bd160104fea7580ef0ad21514a778309048e09841b084df027e11842d38ab502fe0c04859413f8a8a15a426f84f90b1a21bc09f8793039247c427c85450b1a21ac42387d30b4e2af455a847503d60d2c0bf8493082607a21b0c0ef09f208c423085a70b0e0d84046850d20c90d862308add15ce0d7e1a683010bdd08c62b484f90a8a1634307886b0f2a10248c68c48835702741be94eb009e039c230815b03561b3c1858ebf25b217e4291869104623e320d5c0ef083a04e60378f7c825f013c0a9856709f204bc2dd8139023e0d7c2ce8be5018a2e04316846103550d7e2a287a90f2a1f54435858d08c22d5c5778aff06a618aa09cc35f17ca03145c08ba10c5a118409c435f8a8a0a2c3ca886b0a861632097c4f90ace02741be875f025e170408f830b0bf2091c1af80c516fe2eb4230808b020e0bec2e4435f86c2116c23091c315da2c7457e808d05f6066c839412f8ebe1514097844306be091c3af847f06c315142c6886b10de1e543c9918d15da0224064412f8ebe1514097835f818a0eac5bf433f867e21ba097c3090ebe0df42a2813708021e8c3d387950f3a21ac2c6846115da2c341a880df06be03dc180812e86bf1c9c9448e4315fa0dd40e487fb04ce51ec172434586be1b3c75f830704da147a15ed3fd0579061e193839c82cb151402781870b6a11f431b86b102ca4d94aa181d306c216344358795068a17121b0c45d08c22c821a2c545068a2e542048cf2868b211c3ca84830db505962da86b10c6e11f41b085450b0e098c10d82bf03a6510422d856709f21c442c68165287a21a4435865b11861e54423937f068a2e4c2048ce8868b120ca6e8ba8853b1adca6e4187830e013c93e84af068a13e49b2841b0ca2044c3ca846110d6138a0c3c04f24fa12bc1a293650ebe13e420d857b19f22cac23084e310da1e740c386ab1a6107461ae813b07060c1c136931928a20ac49e093bf053a01ac0e8457b89f21bd43074345868a35da257c54504360df40a983110ace13e42e084af018a1c145d744af89f215ec2308b57092a2c3c08384ae8af713e42b385450b1a15ec307886b06aa4dec58745c18a8a1d7c36b846115862c3424a83710dc6041c2e046d789f2159c2c6857b10da1bf45d6457b89f2159c2c6860f10da1bf467641658a8a05942308b0f1696195c56241658ace163443587950dae0b642bd8164857f098c15f470588c2163443686fd8f3a1aaa37ac461022512be17b84ae8de30d7440242a3820e0a8a375cabd231a2b9a36fc10702022b2a20ec41d1736038c5ea42cb86da0b2a36dd4dd17691b5e587848315891b4619a8327056507460e884a285230c74148418787060c1c13693bf06ba04ec9e0806b257a042c08880f7232a04b406b9319055e1b543a7818712662012165c2fb05951aae08386228af7038c2bd468b83364fa22f3c7950a8a463420485e710c62b9a204c8470f2a13e42a2847501c2050c9b584090925194ea4f94bc801b46ac00686450c7201aa317c71f05d20b9c30c93ac8c470bec098461da33a0ca468444e18d162dda027c587009e05aa033c4e109b21c5a027d27d009e390c33a94e7016a009c1c3826122f64f1c9b4832700ce0e7490f8697013a03a408f952101de54042b546138c2631ac3b28c948c271d8c3af8c68857b0bdc15e45e79562467456e4519864a429228bc03b03bd14462f085e52b59076612b81d889ff2c3c3af8b0c892b2c7c3af8b1c88b32abc0468ac6888b2adc0458b7083d70d2c0bf830103d60c74329441b97761d7c5de4401a33a463462742cd8cea4cd2145d19d231a3142111c0ff06de13420e2c36d0336088a062cac50ebe2b0a027d2b9094a013c95c80c519a21d7c6678511004e062e61c8af529d6332464c80e306b62e1c04e80ef010e062a062d2b9038a53ac2a2804f0516335c27f8aff018a2e42145c1c5009e0b34013856925721444a75835b29ea0a2c93e42cd88ba1184579428b81de009c04e8545009e4ae4200813f0b1a13fc5c48c3b194e135464d413f8c2621ac43787950f2604fc8f88622838b013c1458ce11722013c0138c430c5a2bfc04585430a8a50e43d48795107221ac20d8cc70a320712145c04f0ebe2bf423080271882179c5c741398116095c8f8877f03b1013e027867b2571013e95c84a5009d0316230808901c20b340a185190a2e1ea43d388391092106c22c8494809f04e4013804f19022d0c06292b929d6150c6d084ff039209345e9935b09ca1e9c3ca86291092) (ReplayFast.packedGroup 6 0x1c2c0b3918f0e220e9c13b92810b7e220c0ac406da57201b40eed5a5009d01b607a92b9086a0e6c027846d0836544c0ee871500de557c2c5806c83bb1a7c31484ff03ba072412684e5063110d607a804f08da544c20d84ff00de1b042318d070ebe341220dc583091a182c16f431997421d7c5cf41dd989e1d7c62840f59d4203d418c804f27c6013c1be841b061617e421a815309f20774027846d06fa0c2c21a8ac50baa2f2221ac589045617745d7441b809e0df43af830b0bf2106c0ee837d0616106c0a984f9158611b42ea8bc68837162411585dd17590c6602793e3080203d420d410385e21a2a07ac401009e4f8c2b3875f0b0e03d4595837d0616188c3af865515da0df42fc83570616152425c81dd1692038419487a30f4e213c424816526ae167424a40f58ace1d7c1ba87270a92040c0ed835103924d84043824d0c9210bc3d487950c52099c3ea886b03d205f418c85830ad2152409d8587086a03d426d8d612b3e118c2c644358ad213e42c684631ac10c66236835706160ac41578415095636d426e8434820711b43af85870632074c07a86130b120df41858c5d18ea118c1158102863311b43af84b909f2197c3278655063217546b0465f89f212e4236861306fa0c2c2fc81dd18ea17562c3846300de143481c4567a7c6161c2b38b2d06fa0c2c2ea862381ea162411584950bbb01bca0345d596ae0d5c185837d0bf217543d3879d0caa0d5425c84f903ba2d2c23a8b3901c2161c037850d0c6a3ef4494939b0af612520eec46d07f2160c09d855d0ca21b5418c924d0c8e18ec34781dd0e3117562368e97286a3c4c04180d71696157436a915524be31b415a45678b0e159c0e980f50baa4d84043824d0f521e4c2ee8d6308c603222eec58906fa0c2c115806f26be118ca038d3e89b711b41fc8e010ca2455443284db2b051756309858906fa0c2c62f806f0456501a2b3c4030a9212e42b384f90c4617741a881c926c2021c12684e50f521e9c3ca86290faa212443581e90b1a118c18c8d8d01c211d49ab84930e6617543b4886110310c662368583027619446da83192499188e32a92b88bbb13e42b38613192a0c2c1be835706aa0e7412385dd08c631da2cec6b10b39177623685830a9204ec2c685dd10de32243c986510c46031a32ec46d0ca24d7416f85b90d3119561be83108ca319b41fc847b02ce0eee01183bb10c919260e484e48c831bb4a4b46338ec61d94692462b89de1c6a311c0a31b6910ee134836d29b210ea27bc26906da13da1b0c34b0aa60d8418e948e8c3f0d3c39288b9104512f61b484bc87f710d48cb83bb07f51876809901707d6403a2f3c61d1abd17262f385c88c3b365c3b08d94814f0c94053460fa032413c0db8ffc8bcf179c32a903a8bcf0fa41f790208bbf40ec81c83e720551726aca90388b8f01041e245c580c204622e0cbef02fe2ffa2d1c5df26aa1962066c0cd23a9167e303801a8b3b0c14136841128a21d6c07683d30042004c94640eb800e03aa2cdc295076214043f5883b092d05962b68164857b158c08384f5057904be280812e8af7153c136928f0562035c358859e8a8b004c00395328a874bf446543fd886a10dc1de83fd0029147e3f091ee8a3713d4aea44e3900e146ca8744e180de507a23ec61b013d118630c869688ab16e422a445d839207c220ec61b0c921a7a204c6b70b450b3e167880887ef059c32043abaa42468434f423b84d20dc411d4385a71a4f9c2144361811a520c8c6435f84761e8a0adc15b1d42013a15fc2f9049e4dc40a3426b8fba1fcc0a3415b82b64a1212ac1470fea07120f5c30103d5090617b81eb86c246720c8c107020230220c5c18b1732038c5e5418b81be0384684415ba8f2013a097c34d05ee5752065c0d7063d01d69fe8622809f04bc03a804f0a921d8c5e9404f80ea04bc02787630eca369c5e98dad09f20d1c0658d110c6e218c1a28da107563522065c2ff09061e9c42480cb190205fc12a948f062a1cea065c5b508fa1ac4a6e8da080eb04bc204815b0ace49f40978075019619dc6b68bb30c6e218c1a28c631aca34a419481070dc60e143d140cb825e013c2c381eb083a0df42fc824706ae0c2c188811f09f2032c6d68b4319a232041aa8241010e07243d487a70ea21f543ce80a303d21aac944817d1a9203dc13694110259032e2c3875f18fe2d0423080870f521e4c2e3935e80eb056c2c3816b09f2159c09784e129d60d6c077807517a62e6455d8bcb01c60644180849b08b61e6415f87ef013a2ddca7a856302fe18cc18490b280eb53ac27c812f00ea34441af8da080eb13e4097858700ea032c3d3879d09c61aac67340cba9d603bc1ad919d08ba342467382630b6a038437194410e0e1c4c86940758e4e04dca75835b09f2159c09782bb04360c24a77944f048e062c1ba845d0f461ea43d387930faa1e7442484e31a122c14623847501c24d5c1a88087039210bc417812d01824d3406586a304d601d430f83f689c7037c24d44e1883a13e427084df1a21138627c875f1a1e137e24180df095f197c3d3447f962a021c62b446198fe4d6c5a0415ba4fa04bc02785871b4e2f346b3875f1b4a53ac1ad8d9b03a6027407380e118f607aca7a815b1a1603bc32e42418482098c64092cf1685117630e84e0883b2f4c3af8bd08813)) (q (ReplayFast.packedGroup 6 0x13ac06c47b9889a1a72189c56f02020c4a21ac0a506e64d6c9d58434809f013ca5f4489809e12223dbc04f1a5d1eae0278cb68f4b013c9e647a1809e45d23cfc04f1a9d1e6e0278b1a8f33013c57d4797809e30fa3c8c04f19bd1e060278da88eff013c5f04779809e2ca23b8c04f167d1d9e02787668ed7013c3b5476f809e32aa3b6c04f17551da60278cea8ecb013c6a24763809e34ea3afc04f1aa91d5e0278d888e9b013c5a34749809e36723a3c04f18551d060278d4a8e77013c66a4739809e36ca397c04f19151cb60278d8e8e2f013c5ed4707809e36da382c04f18351bf60278b668deb013c5ff46f3809e2b52375c04f1af51b6e0278d688daf013c6af46d3809e3132367c04f1a191b360278b0a8d83013c68a46bd809e346a353c04f19ed1a8e0278d208d33013c6914697809e2baa345c04f18b519fe0278c908cf7013c63e4679809e3212335c04f16f919960278bb88caf013c5f14651809e2f1231dc04f179d18ce0278b9c8c27013c5eb45e7809e2b02233c04f08cd17360278b528b83013c666459d809e2e322c5c04f1865161e0278d948abb013c6d54549809e36f228cc04f16a9145e0278c928a07013c6cb44f9809e360a278c04f1669137e0278d02896f013c6614369809e31ca149c35105250bbe177851480870be407f836904a6029402144ad9c0a06ec6ef40ad815a06b224ac0b502c1120e03b94ba88c71dcc02084cc8893154c044875088830f0c96880371f190efe396872f00350e2618182fb162105ee0bd838925b905ee0bd9346870f013c3b08ea116a9078e19192a083c3091c0f081e303ca41ba179c449099d0bbe1df85168597013c2e04297809e319c12b8b28850b404c05e8f9c8503013c6af8b3504a6330a120c04f0bcd07e69b1801a83bb15d429f415b809e1732040c04f010101961c6806481630e1c0d681a1228e02c41774113a9d62f1a032c1f922f211b4120404f8882013c089844103ba01940ad8632848319c48fd8e631db61ba401141dda8f207740ad947900ca013c93f859d00ca19420f4c17f03b207a4314831d052e56b2113c24d044d08c618494bd0a32058a115c0870b8501962208065009d074e17b8563020e1fdc3d0813080cb01942c393c502c50706179854880cb019495c415984621ea2032c44100ca013a063c72725e50196ad28441018e056493e95a5050a054c06381d300ca1104ad2837d04f6184c180825103be08ac332826906da066c0e0828104821f2a140cdd725323ae2063d27d2b4a0a140a981d300ca031c24187a70fd21e743d487d50f261104140875f1882021c06f849b0b164d7a063c48306fa037c3d3879d0f521e4c1808251093604ac2c580f72796031a142d5a50882137c0ac84412b4a137c27c82cb04360a12165c4df00ca5694165875f088211b413d86132a263f9c2318bc685971104ad2827b0c2611b4a898fe708c62f22142c6790cc90a066708c4301be021c1658298848309043af86cd16fd09065f2866b170105660ac8b8e80cb110402780650227161c062d5a502d50196220827b022619ec93e804f018a120c06f87a70f3a09040a9806502e619fc0ef89290929077e08a8309083612da0b9c13b0aba0efc01d84790a0e05cc0ef84ac84831104089804f018a120c3d180df069a04dc236850304f6090424a8309043618ec33f80ef09e2195c5ab8aed0e4e0dd40e487fb050a0a04a8990b28c771104089804f018a090424a821b061212e406f846d0b0604ec13d86491b6a4934059889d2a26106c1809473246e4322168c63b01e650cc16845038a06019233fcb490ebe2d2a33dcaff0ebe2bf226fc4f909bd10be0e4842e8cf309a4083807485971ccc0ec407580ea0b2a17ec34305fa46f22a4c34327c90a661a5817f06020a62120c549048113c635b84f0848313e412044f189e2195a33bc3252b1d19ae39294d88ccb2ebc3af8bac8ca3300c3af8c008c27184c3af86508677197c19d46338c6619e232fc0df01c62ed2120c1070481102623a84088ca32dfc0bf8b9e8c27184c5c045478a8e32ec1b68d328c9311b432843fd8aba0ff2064c77701910c661b683188c7b153ca24441ba78a106a0fac00103e90a762a6829c81ab0e0c06a40178d02005a1c0c35b289d009e0138c9c80930e040244511ab4a14441e04445888a2e9a31bc1bb20750a4614881e88a3b20d4423851c8c47023456f461382fe2e82305c5bb1685177619e86268b7f16fc3ed429f8c7a0a7c5f445d98dd62cea23fc08908fd056e13d80270b0e056c08f816888330d4420c95908bab05c46e545bf80020ac20adc15b04f616769e280268b1b41347ea84c520590ad638782b48ad317649ce4567a43e1a7227fc5af0b5a1c02272c6c7082a0d1226ec0072661136e1bf85f88873059c1a24435849a47ba200d2bf00350d1634d869d0c32008a18cc1c904924c9a145c46d250105663af8b90804f009c93e40f58c6e0d12064d1bb051501b621c83d2804f3a84013806d0192328402795a50ebe327a064c04f2b4a0df42fc8655048e03d457e8b8f0192310207ad5a506fa17e412386550ebe2e4457f8c430193021c9b087a90f26032423186a680db009c2008c971976013c9f1875f1971009e75080f5257201b41ac837d04c60e74013813b009e193c2c1846d2862197420e82070d3e) (q (ReplayFast.packedGroup 6 0x200c39d43b3a9321a7a13cc27906be060c08a83b301de01bc1dd43b382d6060c08a835f00de0eca1ddc04f1f650ece077804f06020e6c7da4381a65a15aa1afc46d07f215fc09d8e0108f6192416f83d707760efa13cc251025d060e097811503060d7c36793c504f10d7e08a8633025e12241d686c101d209e6128802683070454319812f01aa0d543b4848902561b3c0b986c105f60f52095ce5301121ff206ac0d50efe04ac062863a81ab04ac0c1816b01aa085c3c040d582d6060c131818302d609e41af81150afe04ec73386a301be50c4236864f0836192410380ef01aa1e9485c435f830605ac13c8183025e399c1288790830704ac0978183010e0d7a0c1c12b03060d7e33f80c50cf508ee07086c0830708ec0978115278a03143518791049a4f141a880df02821ea43ea816b2b4a060c3c8423b86a204dc095812f022a1e0436780df02821e8c3d487a70faa1fa411d81e902d508ee750855d0e4e0454367812f048e096412686db0b82539c1c0876505e208ea115c0890116074a095c12f022a04ac31986a31d421a640d193f7070e009c3b48375042e1a9c1a393cf05f2094c25441a3822a18cc09786d306a2068c3b494e71df6009c051845c83470454319812f0da646343ca88091d421a641b881a328161a9a0d1c1150c6604bc24483ad29d61b02095c26b0aa6068c115812b0ebe135433f412b880604bc04e834d1ca61e9c3ce87a90f261e8c2a98089026e3a8409583b329be0d7c063c4b70a060da43b181c9018d0d7e1a6816b04c238b4281835f0ec50ece06f83b286bf0dc41af43b3848e05ac1be835b28820bc437f812f07664a22095c12f08b6117c224812b06d2093425b44499c8605ac1c082610cea159c9e3412b825e0d3472987a70f3a037c0b5837d0892028c94480f7060204aa224c449025d08ae201812f03460274135834d022a539c77d816b0146170c1ad94f50892091c128822b0f2d170e1a687910cfe117612684488347068c1c3c21b02d5068e0b593f7025e098c10b875f0f2201bc0d1941e84d74ffc332877f04d6085e131821684d70d6c201812f022a074c04e808b29ea0c040bf92830b8504be097877904d60e1c2e6412f822a13c42f386cd08ba1e6472194e701d203dc3cd812f0e99117613585cd0bce045436680df286a1e8c34386971d42146409b834f0e4a0dd40e4845d25e61dc40ef879a8d0f045413585cd0bce155436680df069e15fc1ac821b27ee098c3cd87990fd601bc0d1944104d2457c0cd86ad29263fbc3a680f70d0e141c385921284d7045436685e701be4ffc3bc94eb01de1d34ad2851100de1dc427883b11f6d04562e7811484871c9c3928548822b020408a41c584d60c6208ac16b06fa04542fc85890f360c2c3ff806f0836501a08ac16b06fa0c443b8816b06fa071418294e71df6045495e824301664a320e2c16b0bce1a5c8c687a30fde1f6428c879b1022204c40281c490270df407b928901460c62408c11f0f3120366b28089176911863d58779049e1e6210bc64d272e16d4361821702ce11822cdc34f0d6e038c2cd48058e96051a1fbc41d07ed200e17b88c086bf04dc17b826906be4672400c5730ab639d2374c11b24d61f722fec4a707ca41122b0cfe729fa3fda253c5df07de0f8c81740cd894e0332276cfe5037a40ba10ac4ed0ac2248410a44d789ae17f2335cfb71f760fac7df45d5899e54722d2c19101fe308a296c30305f634a2276c56120420f7481744e38ab64cec28483090df20bf4a7744af868e14b21d2c36525390bf6347871e85eb020434b42bd81be12bca1a41d3874a0bd45c082a916b219ac0af8ab116e60dac17f81d30a162dd45bc80e327f21e7440582fc83a70aa45ac866b02be2dcc17a8b81057a13b41d282f51702138c5bd800d16e22dd427d81d289c719ac271850909db0e9433582a916b22de4071827b01de15e47798b7716ea14041d890cf08a23ef2271c4e316fe13b433544e38cd60aa45ac815f09c62dca1d2c66b074a2dcc17a8b8116de4c7c15e44e385ea1d845c043a585522d640af866a85eb0aa47508b5882433b1c37480a10c0e0e9409041c181fe070427185a48553052c0b0866b02a20aa2160c505058d0af63b08b7e85532de41608b7b05520af45b642a985522002160c66b0ae60b04252850916da2e04779857115622ddc17a845f16e90aa6558938d0f661df43ce8377029612e408084f50fae059436e8b7104ea0aa45b7427586f20c241ab826d04ea175495e4801a8f22e0215ecb7905822dec4008b770a9619ac45a8b8106ee098408f8b6f01c60af45b894ef10222dfa400c66b116a2e041bb82c116f62de4ad28b7f0a9a047c42e8b6e858319ac2b9880305822002401c46f0cd5200633583a916f209845bb8ab107562dd41d8845f00de40723ffc26104c61ffc3cb460fa5c64cb497292990c1d1ffe12387990102009c1a5817f0b3a021c06f830102820a463d487a70faa1fa414847cb81be52c43e547fda28a537a0fdc46b0ab207ec74743f18a160fc23fcd57d21fa10aa3fbc5592501147e1b980a50a3e4df23facfd92032048c7e047eb86021b323f0c5970fbb3f347ea81291f591f6e2dd808717a51f3e238869e855f0ce400082ae893f0bdc24f47cd86b2098c9e847cb84d2037ca6147c98bb6178434f44eb8352) (ReplayFast.packedGroup 6 0x47469a815f180e207c98280a311f649aa08ec763265e054469b40b38ec601b42648d26815f057c3b1406d80da34f4af080af1d42301a057c7632bc222d48a9935323f6054469c86dd0fae34da036c763263e33945898ba500da4c3462a406d81be0d0c12c8087028212bc3d4831722a601b43ea81ef02f618a4365927881430ee4a1a8d0480db0d941b58d3e806b020400a402384da0de4036401580461e6c00a81630bce08242aa816b06fa0c4436687eb04d2522ca4786ad0f4600143a687ef0f324c0c19f86dd01ee041ca5c80e6804705ac10d801582d6058c2f3837d002a1b7401180350d9a0c2434b87eb02fe02842e695a529de1dc41238360814315540bf80df2916523c3d382670fd20ba414c80f70d6218ac0f5403586120df408f80f50b1202cc8ca92bd0b9a039ca1a805f034e15543d393bb10921ac436a93570e99008e00a81630d2e028428c879b0dc6085a00ac6970bce00543cc87ff023e1b34011811d0f36155426a4023823e1b3406f8697026e0c24a7787eb0b9a05fc01a8555291e42cc881831d062a21e437b86ed03e207840118770802b1a5c050851906ea07240b1837d04861c9c2f38351026e09240a3879b061200543a98279118e23240cc87950fce1dd43be8267214a0b9407380f722b61d34a7585cd0aaa01c436680df0c3e1ccc14c40158bce04dc0b1869706a2028428c81470f360c24124820f06fa090c32d8583018e039c00a80f506ae09b42e680b3015e03dc1e9954f02b902ce06b80e1063e1d32057d4350f461e9c427879d22b61d3436a85690e4213bc096401582c6031c34b85e70d9a1fac06f817f002a1dc40458553029100562c18db5083611b416f80b3015e544c44e8015216600cca39407180e20c7a0a3c24906ea07241be82430e4e04ec15d82fb0336047413c865b018e039c083814727d2071421d874d0fe2028c36686d50fa61dd46da83570616099c3b8862d0b7d02860b18673014216141c585cf27f61e6432d875901ce1e6c36e810704a909e61ba85430ea509ae236843884bf41bc974860f0e664202102c7910cfe1dfc3c0824902fe0d8200bc0c702a500160e7837b06b2098c0be820504be1f3400b94c7002200149708483095a0d042d085f4848715b410b4209823a05aa0e3c25b052d056e115808b0cf5051e0b2885727d1047635f811d0ebe162c75085cd02b61a8c134877f069a037c09b854904860dc40a38791038e0c848a481412876020c0438781054a19fa0e3c15b0d4617340a387910ffe52820a3c54906e2090c17b82690efe0d3406f81470cfe098c1ac826b038e08240a087a30fde158c0638706841319fc041808904121e843c0426b869a09a4121854906e2051c33f8137064213dc8a4817d028250ec04193dd0f01051e09b80870392529a08ec6bf028e218c040874d0f361bcc08e85e70a32195417a83290f46213c0b28217818e039a0a3c217028d068e8b582aa828f051c0e9876d028e18ccad2808b028e1afc13c95a50dfa02740d181c703921ffc8bd859c83470d2c17b8269034618a4ad6933b0d62157c077804f1c360a5470f87e525e609aa0d1c1d92b4a18ec3e887ef034509ae2ce87fb0ce60dc432b41a3a8f209ac32b85630e2d051e0b18279028e1da4ad2876510f61e9c42487a90faa11fc34580c70f3e068c358863d29d61d020d1d5ad0c5207620a3c2792b4a051c369867b10f61e8c3f79479018e145c2b1872e828f0df4ad2809d04f2022c14886cf231a1e8c3d487ef0f26095c06080a328f2068c2c1815d0d321af407b92530dc6051c3ff8f8485230d44ad2808b02fe1f2a13cd5a50f361dc436685e704d20bdc06f834d0aa656843d387e9052a1ac42da84d50d2d00560d6848f0029079638786948323177c25385fd2059063e2d281911a8500d60ed932d25ca4b9c8fa818f006a41840f290be83c307849c541dd8ab20fe40ee4035a226446c0dd9101006a4062071c0e309ea126a0a4c34b05220522045c08b0ee202342f3408b8116021c31d422783b61f6c30541df83b604343c18087177d060e7be81251efd04be097884082e70cec32f8b94825f0b74020914e82571d845a141158ec22f22086c22b0f0503a63408689074d0396037821481ab137c17f86d6818f00ec2f580c7007605ac097811501aa1b0424483ad03be1b3a06ac3010076031c06f811501de05ac184806f1f69031e063863b01aa0454319834f007605ac1848173214a013c30982670d6e1944180829501ca4fe2063c65101aa04bc01d8efb0146539c2ce845f0b620e1c0e9403b82d60354097857f03060d3c13c936f06be04ac134803b0c2618ec23c8ea10cae0dc428380e9021a19442ce845f07aa1c9411581d30c5a089a01dc0d503060d3c09b8725025609a413c948b0f46031c0b584a50aba0dc43fd81c706be1d24283803b05ee4dbc06f915f02fa15fc07485c10392524c33d80f706b2098c2758204818f060c06a812b025e522c3d1813705ee0d7c1a7816b06fa15fc1dd8ea10eae11e40748507096e031c08683d584c613821ddc08929161ea43c9845f01864e0ca49412b8eda0d7c3a082790eca04bc06a8183069e03a43b1876f04a204aa1afc279025e0d7c3b68765075a1d8a1afc0d5030609e435b826905ee51ac31d859b0ca109e60c180d5278a0d7c13c859d0ede))))) (q (q (q (ReplayFast.packedGroup 6 0xe22025c0ef1f6a18741dc40498e62003410480ad261a034404e80a701624c7c28580ef01ca0e042ad812102be01bc06286190e1e1c24347804b0e8609dc193854115c201240e08ffe81cb1cc400681af04110346062864b028e1a52058c731001a082428580c5016102b6398800d0412029c28580ad0a220582058c3c12a4251dc93c40ad82c21cc40068209014e142c400930d263e3cd401495a5265a1c3c03780ad039a0852056c0ef013a046c93583b90226416a053c731001a0a0c104406b86020bec67140458e260b1a006c19b001a03d407780e50c8a18e40cd80ad0c961934022800d00d603d405385f7013a1c7c284952100de070ca7783950b2e02c410a811307723df2058c48d05d60b9c03080d10231029e02280a704c20582053c045014d02b602280e50d1e029ea778160808b066c006855b01ca191431c806b0c9a192c07a80c50af20e0c077809d008a1a3430c868f2342166402583810e1e1c5413b94c912561d0c9d683270a810116072819b01ea0034077815f0c9a0314996804515c2099434e842700de3ecc1dc956f091a5132024c0ef0b4e077a022c1c503360394325864d013a03d400680ef0c8a18e403580c5008a1a7421383811d02011409d80e50c8a18e403580c50e521b0c39e804b00920754058404581ca03d4326932d0336192c04e800d01de0e0c2bc855b0c8a18e403580c50d2216640a7806f2a42011405382db045a0572053c3270706029c056824483bf027457082652182430c82f874b0c1507160cd80e50c96193407a800d02be191431c806b0e3e14240e1d5210e321c7c077932d00de070c2d38fb51f5e06f47df41c380de070404e83a108ae3e1c457957102250706181830119de2e5467883ad19e5066e072864d0c9603d40b594eb29de0c24347932d002a056c04e80ef009e418482e81bd20cd0396072930d070d039606280e52b4a051c34a847102d50396072819b22e6156c0e0419b818a039434a835b08de05aa072c19b01ca031430d86930c32006c0e1826502d60cf42ad92790c4e1c3c29785988387186c30c819b00360394062933b2b5a09841ca83090a4e1c3c381862f066a189a0cdc6c30422149439f40e5a9de03940b541478c32186c06283b527a61b0c193840081cb0314237869a818b1cc40728209018a1a240a340c58e620394104838701ca066c06281c18e62082407a91ab009e03bc00a809d02b6419c0b595ad06124ba483081bd20b9066e39880e504121a140a3d4ef02d5013e027823b0c6504360b891c481cb156c16380e50d021c3c93c40e58a164c3498f855b028e0ed4014874301de0c8c08680e5077204e6089809d0271043622686092b3215d40ae816081cb142c0a383b524f2548408680e482f711bc104410d821a051e36186cb02cd044e0ef8476821b1a0c057d5ad24f205aa021c0af16be010c5e38651021a2f242bb801f1762044c98682a9268a092c5c241138ca204345e4877700da010c5e3801f176202bc5af931f172e07042998b8526a22f0a086c043178e194498f8b97021a2ec408983b9028e1ecc3ce817b09de126a0bdc10d1762010c0898bc1015e2d7c1bb817b00da066c0578b5f0dba1be43eb8bc28337010c5e386511e6a53bc18482fc82f719440218bc7263e044c1dc80af16be127c5cb414981fe138c0364147815e2d7c0218bc70ca21b8416a806d09c62f0a086c887015f19440218bc7015e2f0c2378800815f010c5e38651263e2e5c0af8bb115724c340e982590ab604845e4836b080a202c3ce88070fde158c036800d01c62f02006c50b0019010e0a48bc9028e2e5c0578bc300862ec4328815f16be0b5408087b10f66211c3f9829d0ac62f04036850b0612086c0868471073e0b4412e93c3077a55f443c8097246a006408c87dc8293051c5cb80af1786010c5d886510aee205c36e815f16be15bc1d18eef00d9051e0218bb1028e052426d8bc88293010c5d88147088601b40578bc30ca21b8c1b8815f02922d7a0a3c0af1786010c5d88651048e051c5e4815f04c2098c5af8b8525f6074c55c851f0e9605263eb81511781051e12380af1786010c5d886510aee205c36e815f16be2ae42b78101028e472c3d9877d22b62f043bb848b00da116ca2c4147814a45e45c2411da502045696b95928167132c9d840af8ca214240598bc90ca215cc0218bb11de602bc5af810d04c6086c03686e10f621f9c237815107ee2f04a168b9707720d3c13482f7267904365df8ab916be074c04e810d070a2e140218bb1023e2e5c13086510e6211bc33a81510d362f041dc80ef0b7a09fc35b90688167010c2528bb0815f1944021815f1761010e08a8ab90ca222d45c2877700da010c7508b5e80db01b46938b130ec602bc69e801f1a7e2e940af8c0701663154ad28d35013a46343d187af08de4e3440f8ca50146098433a891d0d3a101c11f40b38ec602bc9868d3c815f2e940368d2716261d8c2aa80b3194a02bc62a92cf0f461ebc0af8c07271a10d44298d3e815f02cc652876300da349c589811d015e301c9c681c30f6234d43ca864f04fa3a5a08ec06d1a4e02cc6528b130ec634fc40b95cd00de09440af8763102e1b742528c07057249ac1b9856f1f9648843eb839b01ae34dc28586e8816701b46938763116a047c69f8ce529161e8c3d780b318aa) (ReplayFast.packedGroup 6 0x212431e86b1053a33bc0e88c610f521e4c277856d0a9e2c84393813f23e1008e006800100ca00846068b210dae010c6b0802318c214240568d59259e1ea43ea8429195e02d441b402380ca000436b8d610a12008460680431ab6153c05682c708de1494269937300da062467786b703450086000927a803b193c23895ae800300ec0af8001003a008401194eb0b51008e01094eb004200740008043077250ec14981211cce31bca448c4480430074000803b008600840508d050a16008ca1c81188047007458140218002010ca45803b233a154c6c29489114a362a00ec01d263e00ea00ec021003a000402180231d2e020c7898b3128724b3c6bf8c6f0622098c32781e28047000401d8043166e362ca2980e10652050c187943b18ea020c6c280711b32205c8da86dd0c0e1f5c6c886fb004501c60008043065231d4070943b1b0a1c8c036803b0dc21ecc3be816509623642010c35700760084136830510c6110c0388b370162361436a850b0e361c84a2882b10dee1bb470792430d260fea058c0010086032ca1d4071804200040388042804300ec05880430002008406b943510c600ec0598505166e50ec7a38d84816700ec2ab83570daa0c2c28587210e36180438082710d520ac47a382ac8043008401d40b186160fc200ec03b0002010c00e8c1d29162fe4a1a80d71e26008460b40238afa3a3a010c5570daa0c2c18f850b0a2a01bc374401d8002010c00e8bf910c6305c070832917ce399c60a943b159900760008043069a467406f85530282305473380f517cd000601d80b3003a057c5fc803b263e000200ec03b0002156c96c803b0002007c05987a30f5e341c98282d502923402000c03b01661e8c3d7801d097202c4064803b0f461ebc00e84b901621e9c424879d0086057c60e835500420394277850b028e0c2c01d815f0272305c23a804301c20d5c03780c5025a09b4208857b01ee1514446800107a608a401141478076057c60b847506160d5c021813900de03141bc826d082215ec44681f48273110c355806c81cb1e9c424815f0042039207ac08715990396185815f06ae18d403780c504da086c9ce40c5897249a407a402180861ac436a80c4803b00740a98021007602cc064c15f17f1008601d87a90faa057ca168c1d0962047c60a8bf3159a10a45f3826308de0fda00ec0b30f461ebc0a984a5003a01b4370836f01fe2ce4683814d014a047c663401d8076142418486f90e3e0324221801d0042181413093ac81931be4252803b01661e8c3d78d07260a03dc105814681634d0c16a806d0eee02c2062c63d182d02ce0598139019200ec3bb80b101ca1cc40a980e50f4e21243d187af00760a7416a80c4827309ec077803b0772032410d84b102710396064803b04f61e8c3d780e5001a053c6c8815f237630746cc930501ee051e2b983090a121be427381f30b0214e40a3414f819200343d187af00761ddc6cc82d5035d0396006803b0f461ebc0af80e528f23662072cc1d0076155c16a814e81931e8c3f787af007601b4064800d02be039460e86e11b3106be0af8c1c829f0b046c840c9808601b413482f70d5a0322072c15f102e22d425286dd02a6198c1518bf2819351e401d87a30f5e02cc6c686e1018b057c60b40b382a200ee01a84df28f2140c05987a3018a1ebc3f7806d0dc2158c01d40b389e2010c01a84df069a522c05940c5843613c401a84df06d2010c04387a70fd21ea43ea80df069a095c14c81d903d21ccc2c3403b8e5a00ec38240b39ca6161cad284f8815b019425886d68153358c0598065815a02a41c680c90eee01b48a98043068e019417c80e50a1614240bb80c5166232fc9eb8d7e81cb02a406493530d91019603280c9815211bc0a7800d1b320d2405480b10ae614247798d87167202b4663825306ce0e340538043279e1e54404839102c24dcc06440ad808645e40a7800d1b3202a405881af1672142418192cf0f2a20243d487d504b202a40a780b10ae6076c0568317120a03920d7c88727ee053c8bc8c7682f712c40bb414f80860d1c0548761001a06bc60e8579029e0dac12d830302f60e441678d84835f052c443419b8c9e1f3a0bdc14f001a0dac054839f1b16096c106414f801a1d8459b40d588d607ec92b87f91e0d032617c806c81530e3406a80c900da0e3424480a90e0a173c3398ec702ee0a0437740c989120d0c06440d5801a0902064c38d23764fec99080c90e5a1c1425b80d5049e12f20a3c71b0a6e1c7a090ccfd291235fa08ccf4719f902c6058804281cb3bcc6c340b1816200346cc40b19b26140c1aa80b11ac6039468383570616057c60f810100de03d413681131b1a142c36a8721043615a2089c4f501c21f8ca2940f580da046c17d8fcc81cb039428140b19b26140c59c80b11a0e0396a4587a710920a740a88d8c81630d540588d8d28a61e8c3d487a70f2a1ebc3ea88491012562431e8c1f0d621ccc062806d03a231dc12c8087247d03462378e43016a19d4abf8452818b041c17c851a8163054428140ad9e061d8463b40a78a4a56f2025c57311c9012616382a10a25011614f8459159d0036398800d0412156c024804b008a00a2025c0490e620034104931f061901260248731001a05ea024c0d10e620034104931f014e142c03780ad02be02c4024804b0382)) (q (ReplayFast.packedGroup 6 0xe6c04b4145826e09ec0488263028a544c0378137048e13f4a79414588da024209bc0350195029613180912b4a19fc3ff877f010e04da048c26304c2024404e80a5073600d40ac800d0289056611580cb0602097c7c3817f28ce521c35a81d2828b1a8c18082048197005c31940a582be058c1318091045602740528f3b00de3e24130839b1f0e032c34985971f22076c7c740cb9f123e342058f930d1e3e4401181b7091a3e0a052c0a504c60244115809d00de3e02052c263012208ac04e80a508de030603781d71f1902963ff826301020b2c05280910456091c060878d0f1e1ebc3ca938d28f2195c8c685168123032c04880cb04c619ec0ad863b026f0d4400b80df02fe056414940cb84c22e1c13086b304c602741308c39010e1ffc0af8bf501961e8c3d487af0f260b549af8ccb08b60ea4664806f0206568c7c740cb84c6098461c8087026e3a5c6674091a8f2032c0488bd28197057ca3c8263048e02440658c81184e0d4405280c10ea21e342878196812300341ba8263048e057c1cc839b072a02445b081d317a202949c681c906a61ed40c987930fbe099c0608319044211140cc82e70dba054437c8bcb0fae054a048c09118fe309404380a509324e32048c1e90aaa05f414f8087271a1ec43ca814502a202420bec55506ea1c9c2378e970f461ea43d787d5271a2fa4217934d03565034133862902fa05fc0518bfb056210540f28512826f569413081371dfe46341498cc910c6391209bd5a504c6098461c887b186a218c30b4121a55a048415940b18e421c7c058869c81f7046480a401d8616098c2fc832d277e0d6401a801d0a16164c2cb8115009203ec09b869d034a1b1c16281a980de008a0d2c30b06b200d428581150a12165c159871900de5174303813987b6008a09bc70f0e121864159945101b20486ab2939e81f70cb40f1869f00721c3c15940498c9e4a0200ec03504360c2c13185f9065a0cbc32a835900de01240f18151022a0074090404980de193c07d80490daa4b54090820280931c8438d868d0d0206a402440fb8566025c36380fb0235048605c8039012d03ee0d4943301b103ce3348136805f040c2f74005800a03ec0d24005800a30440068c2d01e600143a38c11001a30b41a48577116a1d540178bf70dba302c09c810726a604820d2c671185d03ee0068c2d000a1d8460840f38ec230ba002c0f3184200346168ad1000a086c5b1804517d650e43d4879303ae4d7a002c0f3184200346168c0b000a2fac31681d916c500161318c0b05f62b440068c2d01e630842a8874703ae01bc07d800517ee09442379004800b302c5fe826905f60014a478b6281f72b4418580fb1ffe09445fb40f38e8e2b4423880f30436098c32784c718160694037941f17ed03ce5f580f318162d8c0ec862903dd07665688257001a30b42aa808709aa10645fe81c9023e2fda079cad117d61d1c258800d185a2d8c04392cf0f521f540f7862901e6076413a8bfc83df1d1c258855901a907ae304957e83d30d541a981d283c30a6c95140b18d4a167a000c019000202c441441df99660944592400187e600020edc3ed0001075e22f800083ab0fac00041d189f600020e6c4f3000107161f3800083870f9400041c187c600020d7c3e1000106461ef800082cb0f74000414f879a00020a6c3ef0001052623684e4819716ec0654147ab2e151a0a1c32b055d04fe98f803482730db415f4137877e19ba096c5db0b8d03ae00980ea824f05dca758152824305dc00f815282330fa400041038a02000207ac1772676054a072c00100de117c28090388163152c28e4097812e02c2064c2851ffd02fe11e953d017e04a406440bf9f7602fc7be4097812e1f72065c22719010326aa49038818b1ee401140b39f663eec05e8f9481631f7480a81251f6902b681c8fbb024a3f4a054c6110c0a008a021c043000102862e48000812f048c0938fbc81070004335889d051901e612b867e804f04ec06385830cb9005e0408017001a1a8a00bc16b0102005c369826306b2025c34c8079004e1afc37a80c70d7a020c3d187ef04365104081876881070d540408e97286a394c041804f29221b3a04bd47902d501e603c80810d7e4fdc37a407981021b4c00bc7310002058c0b5807909f6005a03cc0810d46005c1be8087259e1ea43c987a70f3a020425c86ab0ed25254480935f01461b3c22d8583251236d48f9811121f901c600080c10146037c14987a702d6058c3ce837d001a031c944815301ee13ec096406d83a61b4c15e867e80cb037c0708c488087404c9ac900e807706440004023842a000200cc3b10003000403280190151008624e863e8033006403280010dae142c03280010dae075c00cc043000201940068d6106aa00640118d5d0ada1b5c0108c0d0af2356c2a78b210e4e13d4a2987a30f4e213c42481650c7a0a7403686b119de07446308ef3010e356404e813f08de422a00cc00d008600040328d5b0dae008460680e10046164c2cb84ef1aba11d42b6854f16421c9c09b8d6106aa3c4c3d187a90f4e213c41787d5109205941fa863d053a124c03686b119de0ebc0e8830718c2021c01d8d59086610c497b862901e6025c2398719003201e4657868f0d02150201dc00100ca008460680231aba356c0218f130f46213c0b2806d0f4e) (ReplayFast.packedGroup 6 0x1e2049d32d25d24a64805407781b207e2024c59d049a074a017c16b007e00bc12394e7278e0684068403f84b61eac0178ae1035e4c342bc8251197200fc658808928721ea43c9804902ee01dc0a8819880ef0d541c1811301ee01dc0ae40499df6028c0eb80c2807f1eac0bd8ae10f5600bc0d7930d04a232e41aa8579070600fc0ae80770092066203bc35509ea22a420482f128fa325a024c7ab0af22b8425c82470c9e04ec32e403f95c2193c3d58471005e03dc088810b0226066404a83fd035a01dc049402f848e01bc08e8049010a03cc04d803f019200bc6f1953d20264b44807811903aa059480a90172022164c17985b8805f00bc0eb80e4805f0c3409f803f0092047412d8d651ad62ecc1aa802e81cb0c3409f803f00de03cc04d80a30092096c0a480e500321c5480e86370be505266b88bb5101a0d542348e52807f00fc064c1c708c2073c12380c881ab1f24aba403f8aae01bc079809b0092091c042811d0a1600fc186953d202a01dc0e8922505de05da01fc06f01e6026c024811d048e1b5401f91e12a7900fe28580f30092546c01f83a902ed00fe03781d1048e54c401f9239243e1c2c06a40f388de091c23093f5038d0126123804908c2071c0e780c9a65605a2024c06f048e11c404d8049089a12c42484049848e01bc0248ae108e2026c06480f3023a0524a9e922b018a1a041e7414980de026c2db938f048e0c3413886c70292008c79d86ba82931c5438580a70d5d03ce1238049285e2b82024c4710ab2091c32780f3040e066c0b08579073e551c02440f3848e11c4916819b0bfe01bc04d841d04b605240cf80f2829312c40bb81d100de11c404d811d0ef604bc0838251194504be7e687151fa903ce11c80f2823b04bc0d987b705e2064c2858509023903261a2847d019104de357801a823b11c42ac82470aea0fe40a4890b023a2b8409b867527924e8cab48464823b0d74327811c832704bc7a387b6825f06cc0c986d503c20e3c3db824704a2095c17d8c5319460d740e7812f066e56fa0c9c1e10a5a06cc178806f2a96064a0f0c7b703660bc4285954b0a5a075c1c7806f05f6190c237901c825f14b43db81b3027e0e3c0f082f100de18d409783c1032706fc17d8192837f040c0f4412f8c6a1b54097872102ee1a340e895b48367096c03540c9818a1a743e4809e813706cc123809b0d3e091c05e903b111e0804724409b848e00340d980bd111e06fc38a870f019241041c781e10e6640f4100809a83c30bec69841bf848e186c0f0888f03e206fc57881e1048e00340d980bd203a56bc0c8902b03a248e40a981f30752084c16681e483e31a0428941e1848e07c20dfc03d1e8e0f120d9c24703c203240d981bf1f323e9c16692ee83c33e8c123888f03c21a7438a8af10d3604649158f9e83c3096c6e3824703ea37cc7d39239261606ec0118233046a07847cb41f5801a3e8c38a86810e22075c7d486eb1e8e35aa0f9cf99017a3fda0f8c0350f6e0c3406441efa0aa076c81441e98032407a0f2c1990032096c65841e384a2095c3cb41d984ae074a0e5d02902ca40da0e4d03502ca41020d7c251170501ee2ba807b21fa43da03dc57523e601ec8e8415ba4ba056a0d5c1ab038a064489641aba27e06bc895419984b6077a0cbd037209a0644814419384b634aa0bed005023240020bac5b30411056e45782ea81d701bc7ef40d583a21632048c50b262901fe048801504c6098403f855902be03ac34284b101a903ae00a857526ba0544075407f81220054237947904c6098404e807f0d1e1a2479a806f02b602345a18af516822aec1ba81511676040c0ba95b50a12039c1898acf012205620bac70f076d0236037808d02ea4074207902282eb1034209903c811b01bc0468f8d08163e220adc07f012200540a891a0811b01bc7c9407f81220054237857504c60984046869500de00342de80dd02be0e6c03f848d02b60e8499885e32a4e05d203fc07f0046001c467415b891a0f6c26e83a0811b01bc04880150d0a3cd40ad80911682098c57680151586023404e81511692040c00c80e1032d056e1308263012200543428f3502fa0274237947903262d0c5728abb06ea01bc0cc815102b62cec08180e103560ebc79d8463032e079c7d741ab802a028428480e702be0c4c567419984c6024400a846f032601bc55d866d013a054459d810301c241147df850908c6517409c419380de098c048801503261a1404e846f03320696827903b081e3e420ccc263012200540e9809d08de05440ad8ae7020600640708197081e3eec231901c832f3e3c7c492c51ef9064e342862d00de064c0adc6850cb6024400a846f02a2056c0a681c303aa411c81190310a121f1a0c9c62d209d05f604e801508de2bf456d8ab315ea18b40469099211e07548438f9302a211420adc06f207e1a1481e415982be00520a2c571063502460a280a30122029423882630aea48c421586851d1e55f425890fc828b0244052847104c609841fc839b026e05140fd86850d1e0f3c24683a0828b11c41fc81370aea48c434286891d1e1d74a0a41379e7649bc10087ec81d7461c0e540a5828a04dc13d80912b4a098c0bf806d0602029407580ef246e0e6c6f18de103a2380439740a584c6074c09b80a50602524c07b827b0122569403684ef00de))) (q (q (ReplayFast.packedGroup 6 0x4f40e341378e1e186c09b42018f920f120fdc14101fd07e67e98fcf03aa3f5a089d0530226409a0fad519038d05ee92a81ce803f05ec00f817b203e059481641f380de413204fc01b013e177207dd01301f6403a00ac7f700290246048801480f701ec00a40d181a200520f8d26f002907b69888014814f029c00a404b809600520eec1dd002907a6245801483cb1b6400a41e3899200520f0c4cd00290766105801483a70f3c00a41cf885600520a8c151002907261d48014838f0b1c00a41b38e8a0052014c029002906be7838014835b144c00a41a39de600520d0cf470029066e747801483333cd400a416ba61a00520b1c5730029057e282801482b3142c00a41458a1200520a0c575002904f62ab8014827315e400a413382be0052095c46f0029040e235801481ff166400a40e78b2a0052071c5930029037e2c8801481af156c00a40cb8ab20052063c58f0029029605280b1a052410c0ea9054814b0054052846b208641547098e15029a0774826849d0a125632052c01507f211ac2ac800b077a410c82a8e131c2a05340ee85d52099025e00a8575073e1564340828b2aba3a3a049c1c32085021e2cb80148103175c10c406d802a165c384813880ab462400a400f87a2003c46d404f9e76123402780232556001c8cd404f80aa4b7a024c84308cd009e2f080a0802f227400390fe802b0054036800d02a6058c0a580270092005ca4580df06021e9c3ce804e804f082415d800d004d01e698383b280db031c0b1405982ca3f42013c0270b15013e0e88132804f009c3af404588ea13d43624035a096414c0a69040803f070408c901a8003007c00a8075001a01fc01a800102be0c2c00e85f908862b2c04e806d2a960d8c58b8b1d0626040c00c80e70a124212000c035001a007c03a85a700022c5c5808b1d0206006435b8497109a1eb4a454001806a005403f85a70436057c02c800108de1a7a000c09d00ea18548d0807908b6013c00280450206000203cc08d00e9016601a801500fe169ca5e832504360274184837901de003400f95210b460164284859700be1c64ae581a880bf1c2403782e905ce017c041405980fe52f418487210e3601bc340868d0df2572c04b80e7010646040e8804700b204f201ac1510029007e00a8151003e00d40ac800d000a2d2c5a4836f01fe1b842b892210f62169c3ca801d0bb100d600a815f006a038400e830b090e0aec04e82fb00f203fc0229061288a3e1a03cc30b090e01d4aa58019218a18c48734035803e003403a855300f200d40d1407995922c340a28b0e806b1adc56b951116ad007e03c8035002a007c040935301ce00540af8ac901be0bdc08392ec810300540af8ad6806b02049a980e706de01e400a857700ea154cad48b07006a122a040d35301ce0dbc189807926a6039c00a801f28be2c3203cc37f00fe17e203ac01500f22b3c0408b0500ea2c8c55d8087168615dc00f881716820c2c3bb935305722c54073818f06de15bc18992211676035c245806f0fc1021e03c8acf0ae20ddc0408b0500ea2c8c55d8357061604fc5a0807f0bf252f41968b1501fe0c6c9109301167501d60408b05010e01d45a14087827e021a040c08100f22b3c00a809316861ddc9a98b1501ce15bc1118aba812701e456783770ae2024c05280e6812701e4567804f0ae20ddc00a85730a12166455d822309a2024c58a40a58202134455d40878ec22d0203cc01502be2c8c03c8081801a2d0203ccea1025501d6a3c84b480e30b84058406d8c462ada027c46f0d7d00d623794792491009e027816b29d6009c184803500e21a8c00a8075060201e4036407180fe05aa013c16b0436009a036d46f1ffd009e0b58027041e1ffc329402782d601b40138035002a4b3c06587a90f26078c00a808700e101b6027816b29d617ac397803503a201b2027c081009200d402780ef02d650d43d487a70faa1fa4424801500fe0e34184821b04620894065829d0cf20a6404380cb00fe1ccc05281ed051242fa052c0cb04361adc12b8678810300540b58081001a086c33f4081801a05ac052823102d6009c39c808701021a8c1a8804f02821e9c3ce80e30e0d064e70284bf1231064639585850a7d01ae181806a82eb05d481e417f88420104250954680eb01d4024417d887e55fa0bdd01d2056064481c4175a0620594811416997a208346cf414f9f7e070c7dc4149a026403c0ea9016827b40b40a78fa51ff241244598f8e823b1c5415a411383aa4102085c1d5207903ce8279031038a411a075d0472046076c82740e5a062411c0c8902281b3072481340c986060bec5d140c39a2e03845cf406580ca074a051c0a30782179422895210bd2062c2d381d7208240f42208fe70e660224115828f027a2e7a051c04f0b2e013c2ca82c6812b14949b98160812703dc29185250a124c6a045c17d200d01d606f8016809305ac00a81630092083c3ff8081004e08249fb81d30c6607640bf809301d50126013876d010218cc35f86fd0b3a09a402480c702e9012608381d100e9009e04a807f297a0c9c1bc85f90c66086c0e98309002a058c118917b00921c5c04580a3004e0744286910e814700343bf86290c8e22f413586410c2502561bc807f0bf20c04319408b80fe022c04e80948137464c8f9409580de3e1203cc2090436) (ReplayFast.packedGroup 6 0x5140ab8155010e00f40ac80230e1200b43ad945d01de248c2b280a901a2069a016c03d00461c240e5870f01b21a840218009009209ec08e81430da202440518fa3203a491444f88a70f0e1f040168145009e248c9c383890192026404480c0809f1c240a586f10aca4e44072804f041e000a051c709028a186403486f10aca03440274091807a010c0048145010604447dd80698a5a075c1c44049807a010c004814502b20124041811100d501261818172807b05640668087007a11448d0954b0ee6028c034404181223f4201ec0cd007a00dc0bd403d807a010405780cd010e05640778048815f033406980ae80830334043803d008200ac024404181be056402091d52aca09bc075811481a705540e7403d82b20334aa3803d03a61a040cd40cd81be03340ac80d3019a05140ac87c7019622741ed90fd0b6e16b40d78181078e112c3a7871881bf00240cf40d3800e485caa38718819b05140ac87c7115e002445b84d7000e4c54061819f0125030e19c83330319002603f800880cb22047db81d51f7d016602c8fd280bf010c44080c300b10026037805f010e056400480650092008c07784ab25ae56ea032c06f00120514457951e801301bc043814502b2002445785b9113a001caa380650022223c0008075157a013600c804c80cb001caa381af0d02039a004c70f00521c24063806f00be04cc043814502b20194077888100120334aa391a1000e034c06f919b001d037e1bd839d064e19dc97040d3aa4e0fe433a844e819b03bc0a9809f0396010c06181b91f8d030e26281231f710026077949b29324a8c9728009000e027c15380b7010655e42d340658e1e0d5c2fc832d003a15a202fc14500be04cc086405f810e05140ac813302e2046c3ad8379015e03d4011870f082204cc057814502360de40ac81710eb6021c03f94bd04360c949998023013e017c2d3825700c902be0a2817102b2551c05740bba8a20482057c0870055026e26280919fae070c7e9404980d2037c44081231fae070c7e8402b828a037440d815901a603dc0f592d7005640ec7f38561037a0b6c06f402b81ba206c0ac80d301ee07ac96b802b205e3f9427681b101be0b6c7fa402b81ba206c048802101ee07ac0ac80d3019a01a496b81c31fd600ac2e8809b01be0a1c05788b110ea3e440d2800b03ce464c0c28fa70f7a02ec02440af8e320b8c1d0409b81ba206c0ac92d71fd6024401080d3019a03dc0f580690e260c1c05790530e660a3c061409181ba056407b81eb018e5484048800b013503de0ac80dd01ee040c0e983c2820703740ac80f70016464c22940f781ee55fa069c0dd02b2034c0a2892302050466211952081a703740a281592432031c01e918f0b5e034c96884251162081c96b811b02760644099842d09fe0ce419581190e31040e0f083c281ef1f1c2d681af231e002c8c940dda34e008c26c81eb020603740aa81ae81bb008c26c81eb020622bc3df80612afe03dc085800d0d3a1a5403f80dd03ee07f40ff947305ae0d041c1919102330adc18640f780461364457903b1fee03dc0db814881ef008c26c88af1fee07ac81f88b7020655fc2f680b109de0bc438981130d421d2c0a580f702aa04c47d1879d043e202c33088971136217c430878b0dca1dac3b3800306920e92081c02309b2040c2fb811a821738140ea8dea8207008c26c811b0b8a09cc999837902c103d62e2811b04e64cca02cc0591f9d03ce03f869c81d70cac0ee40e58456030206fd0132022070c80b409fa00a40040b290028043037c81e80eb013e05d407290310382411c704813501e600f4aa38021018e10b2079c19b01d7027c06f817501ca40c481e81c1208e05648d040e581be027c818903d0386413a06fc10301be027c04380f301ca411c81891a10e1604f482b81b3097603d206fd019010e411c04f80f301ca382409a81291f82037c0bf812c813f02941d7811901d6021c08c80a50216413a03bc689013e01dc13241258196004208cc12b014a049481e811901c6411a092c125113a07ec90181270fea05360ac945c824f1c540fd4125828a07ea073c0cb0515035e081801507f20504065841f099e024a052c0a5026a408c8278e090bb6035c1e083c5027a001c44e81632452057c07340d78bb6382409a819b03ba00f48c7849d0341029681180a5208e0534095903c814b05147048615026a0294457918b0e390296049849d03b9024e0cd81dd007a463c2d785ad09661212034c14f1f75014e037806900a641340438093206d01a6037905480a713bc0e88127014a04940349137038206ac029913c80d313bc0e281db029a44848998053806e1e14034805309d2054c06b80f4824b40dc0e2905481cf10f407f40a5824e0744037817d03de02940a98177005204cc0cc84ab0f763f140b881251fb5029603780a5024e05f470a8e1301ce04f421f81d881cf384c09381ef1c2a05f41e087730b5a3f1409280e71fb50296093806f014905f6821814d20a9029608183d90149049e277812702fa13bc06581fa82fb13bc081812780de049c0be4197840a46820bed04d20520464095904281cf039c0be4127824e43fc8d0812d000e227409e8e1305dd049e0f981d100de065c8d081b3024d072e0e59042840f04f406592d0822f487c385804a821f09dc0878116840b)) (q (ReplayFast.packedGroup 6 0x5840e491a1006601bc296808b01f6002c186870b0e2205e2007c003097201bc0a880492342011c0078024809302843e3803a808f000c095806f003d01160958003008701bc01d40418266046a01ec32f030d00ce01780748063058418681551df500b60c18f8e805719d4079849524c1002e347861b0c3201dc297800a804b05dc2dc8151034200940d686890d0219d4447808b00ea03e40e681df049e2bda012c1a1038e04f43e3401b8d3a1f2487e8609077e001c0ee83c480273e3c7c681c11f15003e00883db113a16b4aba80a1090600c403d400b8c321a4c03b852701fd002600181e4800b0684001c08700121c4c386871505e20514006800b003622bc03780b10006003c34e824702a600ac0898005004a37d46f88013207d00960ea8de91bca4094009c5f101ba00940fc400f80121c5438980870016051400d806f0006038c06388af001a056487e844703d6004c00381f9001e1a140a98825004207c40838113000a064c0d8853f090a16bc01681d51fc61ccc0ca929b060e02346a3402d828a056400d90fd0026111c005808700121c5403780c7115e000c0f581f90e26003c41280e3032614fc24285af022600340a9868503e2041c01080070ac21ccc0ca929b060e54e46a3402b8b96044a007c005036a19f40ea9000800b3fdc0ea8ff28007002438a800b000601bc81040038016002438680870e2a051400d806f016222bc006871305e2000c1238153000a43f41ed85ed001e07e40898ffb1c0637fc82885d3004b1d2c0b786a10986130416486e5115622b406d8895119a1884330876b0ece087439b8735101e0e42002c00d028a000c0a9800b00121c54043801b00de01840fc802502021c3405888af1ff60b2402e8fa7000e004c412807f018e47ec0158685035e4144002874b043e499c29e8cac8057002438a8087003601bc389800b0226042c0fc800d0042035c399840b000a499c6a3402580121c54043806f2075000e00580090e1a021c38a8145003601bc05888af0e261a7406290fd03d6011c0fc903b02263fec8048fa70d4217ec1648213017a06743e187c50f12217c00181010dcd006e00487150016021c0d4400b82b2002438a808700de4b5c00687130e1a051400d88af0f8e393c0c980c70015006e96b802b00a60104016801b00664b5c6f690351bde3f9481780c70d4205b42f881bb2006054c08380fd020a1b9445588ad119a1d9c399802107924c542f0952105a63e2c01281810a4247f40398fa080374b5c015802d0e9600cc7f2902f206606ec801822f0036576a016c02d0067026c0a9402d8b563f92005c0cb01260b4c98a81190016001c2ea401b846e073a007c08700121c540154009810e00240078145012e0fe40a0845503a50026007803d001205140ac801b0046052401581f902460124032819f03ba5174067951c8037003c00d805700a2073a00dd235007a003c065925e803348d402a400f81c6021c0078045028a00b4457800d00320bac0378045008600240a28177020e00f40ac84ef0292048c181809880330114021802d007a05140ac82ed0c1a01b40a4945d02460192002c159000a00340a28019009e303a007c0450086051401688af0012056438491bf0b72180c44e82eb0282003c22a80ab07fe186c09b801b065a09c494480f1031e22040eb86df02ed003e0168145113a004c0a0803302b2111c02683310a7e1214191832d005a051444e8007115e1c248df870f0d1202eca4c800e809b051401688af008a1c2417585b9237e010c01e800902b24a240c7868902ee0404026800480670514016803d010e00cc87e860900ae0efc30d80488067021c0168045028a22bc061853b0a6200f40ac84550e320124ac1805d07b616b43a7803324a901260858df6808b00b404392030055010e0218087028a00b4457870905d646fc00484ef008a2204034812e808b0514021802d029a2272021c03d008a021c016814500ae43f40ad925d008622bc02490e903aa43aa024d38102b201240ea90e121e643c4161874b1a9a00646a44049a1de06dc86f4043828a00b4457803d21ce437402181b721d9011604381f8808705148df8fce805b00f40168087008601bc02c4043811200240a2805b00be010c0bb8709007a0564080810700c60014024804516d22d6c9d9876116d5010e02f80890e1200b401e81590122018c02184a301dd017e004814502ee017c021c089001200f4043870900de010c0e584c500d240aa02fc10100b60224384870f010e00b401e81590cee07b404184a301de01bc02f4083828a05640028019009d018e03184c5222e048c8664063a232048c868405f80be072a02dc009028a05dc01e802d010e022403180830e1200240a28159001a016a041c03d024601bc021405b820e04e4277809909460e0c17580ef02ba016c03780828133190c6958d291a622e8c23a854b0d71018e04487090e1e00b4004815909de024408082d9000a2d7433b80e103da018c6094091801205140bb4089810e00f40d44063820200145ae8c0f08ea1534789801900c5013e0c78c2527661d84613404982b204fc077402d807a021c02480230e1e1c240a2802d0236013c2ff86750cce21c44628416809f051401e802d0236012404380230e1e1c2406386192282113c29a841680930514086802d80de) (q (ReplayFast.packedGroup 5 0x1bc1328005027204ac00180170756022a003c00d000a04e400b8007000a004401f81390256000c007800903d203fc03781d702ee0254802901309a609940c4806a802304cc002c011000a05841ac807f0256000c00e841d001201c401e80e8800b0044095800302c206b400281f500ba00d2008c141002e0584006806f028204ac04e8003038e14a4295813d002a00440d681f500ba02dc03e805d00fe04ac44e8039000100460e3813d013a01fc006806f02560044009807507560232009c09d00fe04ac4478007089a08ac009401580fe04ac34e869f002304ac8f38681004d00260018015001204ac02140098256050400480cb000603fa004c003002a01bc050800900221f1a004c06f02c6005400181a10256028400480ff03d2001c734820702121dcc0108067015a103c0164015802a01bc3858019000604ac0d0816102a2003c01791a102ee022c025868902aa06b200cc003002a0034037812b00321c44385830b061201fc09990390342054400383ab01de074400f80ad02a60f6408780b907ee039200cc1d70342001a00ac06f0e22000c00c802b002a0c24099804103a2006a00ac003002a008c0e8902c804704ac001889d004a04940e3401b8dbe3f5200cc06f0e220064014800182c6000c0d1861b0002054400383c1037e2af200cc1630e16000c095861b01fe012c0b0852702aa00c4905942d02cd00561e58047003200540a88450803300541e5812b028247cc0289255006e006200ac3cb0256008c01980cb02820b7c1fc91f30d0210dc00a955d00361922019c3cb008e000c0cb8022805705dc014815280470f2c09580030075006e09d800502c1005e00181a2802305040f44005800a04cc0194007801601fc0958023002208041d580d5000e07240ac808f002e029c00d4011825601bc008800301410046005806f00ea008c03f812b0c0600ac1ed85b9002100ae011800b00fe01d4042806f028204ac0e483d90056113434d80810bae000c0998033006a196431280392682047c08b80ef017d00e609980032a0e549c07680bf06120c2c1c983970ef6120201ac13300fe0d640f191c1003a549c03c8202806702740f1945a805704ac0e480230c06002c03a806f00fe223c04e8039016606240c54023801601fc0958141004607a41d540238256002c015867500de01d403f801f0046027c340870f004203643998251199d00ae00181f480230044447400b8256000c007817702c607249a980ff012a002c015814700660ebc22880452a4204241d580a50e4200d4123873305e205a46b54033800604ac005806f0141002e0958003001e05dc0b180ff012a) (ReplayFast.packedGroup 2 0xc0028675028204ac0f2800702c2002400b81e9035a07d4037807f03c603cc08f80ef013a16e405f8000800f001433a80b503590016003812b000a04e40f48011001a05ac0018009002e002c037800f01f606fc1818b24801f002400191a102121c82006c01115c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32293 : (runProg 6 (evenMask 217) (s32293,get4 s32293 0) p32293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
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
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [12] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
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
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h64 h72 h76 h78 h80 h84 h100 h103 h120 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32293 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,(R Z6819 u4 4),(R u1 Z6 1)⟩,⟨Z1140,(R Z4476 u100 100),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5245,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2603 113),(R Z6006 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3795,Z6989,Z244⟩,⟨Z1311,Z4668,Z1311,Z1311⟩,⟨(R u109 Z2122 109),Z5480,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2867 120),Z6194,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4026 u72 72),Z7517,(R u12 Z519 12)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z4826 u72 72),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u12 Z2257 12),(R Z5611 u100 100),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3051,Z6460,Z3051,Z3051⟩⟩,⟨⟨(R u20 Z897 20),Z4250,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u93 Z1590 93),(R Z5101 u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5755 u100 100),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3339,(R Z6717 u4 4),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z6842 u4 4),(R u65 Z32 65)⟩,⟨Z1169,Z4526,Z1169,Z1169⟩,⟨Z1951,Z5278,Z1951,Z1951⟩,⟨(R u49 Z2693 49),Z6036,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3843,Z7056,(R (R Z299 u72 72) u78 78)⟩,⟨Z1345,Z4704,Z1345,Z1345⟩,⟨Z2171,Z5520,Z2171,Z2171⟩,⟨(R u49 Z2895 49),Z6246,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z564,(R Z4132 u78 78),Z7739,Z564⟩,⟨(R u29 Z1483 29),(R (R Z4849 u72 72) u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z5645,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6506,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z980,Z4343,Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5126 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2493 49),Z5801,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3437,(R Z6739 u4 4),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R Z6860 u4 4),(R u65 Z70 65)⟩,⟨Z1198,(R Z4563 u100 100),Z1198,Z1198⟩,⟨(R u103 Z2009 103),Z5429,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2769,Z6074,Z2769,Z2769⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z3879,Z7234,(R (R Z374 u4 4) u16 16)⟩,⟨Z1368,(R (R Z4763 u72 72) u78 78),Z1368,Z1368⟩,⟨Z2205,(R Z5545 u100 100),Z2205,Z2205⟩,⟨(R Z2972 u60 60),Z6356,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4162 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1499 93),(R Z4874 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z5673,Z2329,Z2329⟩,⟨(R Z3206 u128 128),Z6548,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),Z4386,(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨(R Z1759 u100 100),(R (R Z5150 u78 78) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2517 113),Z5922,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,(R Z6759 u4 4),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,Z6906,(R u65 Z129 65)⟩,⟨(R u120 Z1236 120),Z4596,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2045,(R Z5454 u100 100),Z2045,Z2045⟩,⟨(R (R Z2811 u39 39) u56 56),Z6148,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R u12 Z472 12),(R Z3992 u72 72),Z7326,(R u12 Z472 12)⟩,⟨Z1403,(R Z4802 u72 72),Z1403,Z1403⟩,⟨Z2235,Z5586,Z2235,Z2235⟩,⟨Z3017,Z6412,Z3017,Z3017⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4202,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1535 93),(R Z5064 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),(R Z5715 u100 100),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3268 64),Z6616,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z1107,Z4436,Z1107,Z1107⟩,⟨Z1821,(R Z5185 u78 78),Z1821,Z1821⟩,⟨(R u113 Z2554 113),(R Z5986 u4 4),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3542,(R Z6795 u4 4),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R Z6823 u4 4),(R u65 Z20 65)⟩,⟨Z1145,Z4490,Z1145,Z1145⟩,⟨Z1931,Z5249,Z1931,Z1931⟩,⟨(R u113 Z2613 113),(R Z6012 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z262,Z3813,Z7001,Z262⟩,⟨Z1322,Z4674,Z1322,Z1322⟩,⟨Z2150,Z5493,Z2150,Z2150⟩,⟨(R u120 Z2873 120),Z6204,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z531,(R Z4031 u72 72),Z7576,Z531⟩,⟨(R u124 Z1446 124),(R Z4832 u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2274 124),Z5618,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3086 124),Z6468,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z927,Z4316,Z927,Z927⟩,⟨(R u93 Z1594 93),(R Z5108 u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u64 Z2441 64),(R Z5769 u100 100),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3385,(R Z6721 u4 4),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,(R Z6846 u4 4),(R u1 Z42 1)⟩,⟨Z1175,Z4532,Z1175,Z1175⟩,⟨Z1963,Z5292,Z1963,Z1963⟩,⟨Z2734,Z6052,Z2734,Z2734⟩⟩,⟨⟨(R Z324 u39 39),Z3850,Z7176,(R Z324 u39 39)⟩,⟨Z1349,Z4730,Z1349,Z1349⟩,⟨Z2180,Z5526,Z2180,Z2180⟩,⟨(R u113 Z2933 113),Z6258,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4140 u78 78),Z7750,(R u12 Z581 12)⟩,⟨(R u93 Z1487 93),(R Z4854 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z5654,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6522,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z986 u84 84),Z4352,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5131 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2502 49),Z5809,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3455,(R Z6743 u4 4),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,(R Z6865 u4 4),(R u1 Z99 1)⟩,⟨(R u20 Z1202 20),(R Z4568 u100 100),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2016 103),Z5436,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2773 120),Z6082,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z3883,Z7242,(R (R Z379 u4 4) u16 16)⟩,⟨Z1380,(R Z4771 u72 72),Z1380,Z1380⟩,⟨Z2211,Z5552,Z2211,Z2211⟩,⟨Z2979,Z6378,Z2979,Z2979⟩⟩,⟨⟨Z696,(R Z4167 u78 78),Z696,Z696⟩,⟨(R u29 Z1504 29),(R Z4887 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),Z5679,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3211,Z6560,Z3211,Z3211⟩⟩,⟨⟨(R u29 Z1044 29),Z4404,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1763,(R (R Z5156 u78 78) u100 100),Z1763,Z1763⟩,⟨(R u49 Z2523 49),(R Z5960 u4 4),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3508,(R Z6766 u4 4),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3758,Z6914,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u29 Z1255 29),Z4614,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2056 u56 56),Z5462,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2817 120),Z6156,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z505,(R Z4000 u72 72),Z7345,Z505⟩,⟨Z1409,(R Z4807 u72 72),Z1409,Z1409⟩,⟨Z2239,Z5591,Z2239,Z2239⟩,⟨(R u124 Z3026 124),Z6424,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4215 u100 100),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),(R Z5071 u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z5720,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),Z6636,(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩,⟨⟨Z1116,Z4450,Z1116,Z1116⟩,⟨Z1829,Z5213,Z1829,Z1829⟩,⟨(R u113 Z2558 113),(R Z5991 u4 4),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3566,(R Z6799 u4 4),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R Z6830 u4 4),(R u65 Z24 65)⟩,⟨Z1149,Z4506,Z1149,Z1149⟩,⟨Z1941,Z5261,Z1941,Z1941⟩,⟨(R u113 Z2617 113),(R Z6020 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,Z3818,Z7012,Z270⟩,⟨Z1328,Z4686,Z1328,Z1328⟩,⟨Z2157,Z5501,Z2157,Z2157⟩,⟨(R u120 Z2882 120),Z6212,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z555,(R Z4044 u72 72),Z7637,Z555⟩,⟨(R u29 Z1469 29),(R Z4838 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),Z5624,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3093 124),Z6476,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4326,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1627 u16 16),(R Z5114 u78 78),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u80 Z2470 80),(R Z5777 u100 100),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3394,(R Z6725 u4 4),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R Z6851 u4 4),(R u65 Z62 65)⟩,⟨Z1186,Z4546,Z1186,Z1186⟩,⟨Z1971,Z5301,Z1971,Z1971⟩,⟨(R Z2756 u56 56),Z6060,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z343,Z3855,Z7202,Z343⟩,⟨Z1355,(R (R Z4753 u72 72) u78 78),Z1355,Z1355⟩,⟨Z2185,Z5533,Z2185,Z2185⟩,⟨Z2946,Z6268,Z2946,Z2946⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R Z4147 u78 78),Z7771,(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z4861 u72 72) u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z5661,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,Z6534,Z3158,Z3158⟩⟩,⟨⟨(R u20 Z993 20),Z4366,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1723,(R (R Z5138 u78 78) u100 100),Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z5842,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,(R Z6751 u4 4),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R Z6870 u4 4),(R u65 Z115 65)⟩,⟨(R u20 Z1207 20),(R Z4583 u100 100),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2025 103),Z5442,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2777,Z6094,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3978 u72 72) u78 78),Z7255,(R u65 Z446 65)⟩,⟨Z1384,(R Z4777 u72 72),Z1384,Z1384⟩,⟨Z2219,Z5558,Z2219,Z2219⟩,⟨(R u124 Z2986 124),Z6388,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4182 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),(R Z4893 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),Z5696,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3229,Z6580,Z3229,Z3229⟩⟩,⟨⟨(R u93 Z1076 93),Z4418,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1788 u39 39),(R Z5163 u78 78),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2529 49),(R Z5968 u4 4),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3527,(R Z6770 u4 4),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z3763,Z6959,(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1287 93),Z4619,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 Z2070 120),(R Z5467 u100 100),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6182,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4007 u72 72),Z7384,(R Z509 u76 76)⟩,⟨Z1413,(R Z4815 u72 72),Z1413,Z1413⟩,⟨Z2243,Z5599,Z2243,Z2243⟩,⟨(R u124 Z3031 124),Z6432,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4227,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5090 u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z5736,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3319,Z6656,Z3319,Z3319⟩⟩,⟨⟨Z1120,Z4463,Z1120,Z1120⟩,⟨(R Z1840 u4 4),Z5221,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u49 Z2577 49),(R Z5997 u4 4),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3574,(R Z6807 u4 4),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R Z6834 u4 4),(R u65 Z28 65)⟩,⟨Z1160,(R Z4516 u100 100),Z1160,Z1160⟩,⟨Z1947,(R Z5271 u100 100),Z1947,Z1947⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6032,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3823,Z7022,(R (R Z295 u72 72) u78 78)⟩,⟨Z1333,Z4691,Z1333,Z1333⟩,⟨Z2161,Z5512,Z2161,Z2161⟩,⟨(R u120 Z2889 120),Z6224,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4122 u78 78),Z7695,(R Z560 u76 76)⟩,⟨(R u29 Z1475 29),(R Z4843 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),Z5637,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6494,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z936,Z4333,Z936,Z936⟩,⟨(R u80 Z1646 80),(R Z5118 u78 78),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2482 u128 128),(R Z5788 u100 100),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3432,(R Z6735 u4 4),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R Z6856 u4 4),(R u65 Z66 65)⟩,⟨Z1194,Z4551,Z1194,Z1194⟩,⟨Z1975,Z5422,Z1975,Z1975⟩,⟨(R u120 Z2762 120),Z6068,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z356,Z3874,Z7215,Z356⟩,⟨Z1359,(R (R (R Z4758 u72 72) u78 78) u100 100),Z1359,Z1359⟩,⟨Z2189,Z5540,Z2189,Z2189⟩,⟨(R Z2967 u60 60),Z6349,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4152 u78 78) u100 100),Z7798,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),(R (R Z4867 u72 72) u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),(R Z5666 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3176,Z6541,Z3176,Z3176⟩⟩,⟨⟨(R u20 Z1000 20),Z4374,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1737,(R Z5143 u78 78),Z1737,Z1737⟩,⟨(R u113 Z2513 113),Z5856,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,(R Z6755 u4 4),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3724,Z6890,(R u65 Z125 65)⟩,⟨Z1215,(R Z4588 u100 100),Z1215,Z1215⟩,⟨(R u103 Z2029 103),Z5448,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2785,Z6130,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z460 12),(R Z3983 u72 72),Z7320,(R u12 Z460 12)⟩,⟨Z1391,(R Z4783 u72 72),Z1391,Z1391⟩,⟨Z2224,Z5572,Z2224,Z2224⟩,⟨Z2991,Z6404,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z758 80),(R Z4187 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1528 93),(R Z5058 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R Z5708 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3260 u128 128),Z6596,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1091,Z4426,Z1091,Z1091⟩,⟨(R u103 Z1809 103),(R Z5177 u78 78),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2550 113),(R Z5978 u4 4),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3536,(R Z6774 u4 4),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3769,Z6974,(R u65 Z226 65)⟩,⟨Z1304,Z4655,Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z5474,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,Z6189,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4012 u72 72) u100 100),Z7495,(R u12 Z513 12)⟩,⟨(R u12 Z1419 12),(R Z4820 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2249 12),Z5606,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3035 124),Z6444,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4235,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5095 u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z5742,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3327,Z6676,Z3327,Z3327⟩⟩,⟨⟨Z1132,Z4468,Z1132,Z1132⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5237 u100 100),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2589 49),(R Z6001 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3579,(R Z6811 u4 4),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R Z6820 u4 4),(R u1 Z8 1)⟩,⟨Z1142,Z4478,Z1142,Z1142⟩,⟨Z1924,Z5246,Z1924,Z1924⟩,⟨(R u113 Z2604 113),(R Z6007 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3799,Z6993,Z247⟩,⟨Z1315,Z4670,Z1315,Z1315⟩,⟨(R u109 Z2128 109),Z5488,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2869 120),Z6198,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u12 Z520 12),(R Z4027 u72 72),Z7520,(R u12 Z520 12)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R Z4828 u72 72) u100 100),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u12 Z2260 12),(R Z5612 u100 100),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3080 124),Z6462,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u20 Z898 20),Z4251,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1591 93),(R Z5104 u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5756 u100 100),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3372,(R Z6718 u4 4),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R Z6843 u4 4),(R u65 Z34 65)⟩,⟨Z1170,Z4527,Z1170,Z1170⟩,⟨Z1956,Z5279,Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z6046,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z3845,Z7083,Z300⟩,⟨Z1346,Z4706,Z1346,Z1346⟩,⟨Z2175,Z5521,Z2175,Z2175⟩,⟨(R u49 Z2902 49),Z6250,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4134 u78 78),Z7741,(R u12 Z568 12)⟩,⟨(R u93 Z1484 93),(R Z4850 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z5646,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,Z6508,Z3105,Z3105⟩⟩,⟨⟨(R Z983 u84 84),Z4344,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5127 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),Z5802,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3451,(R Z6740 u4 4),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R Z6861 u4 4),(R u65 Z71 65)⟩,⟨Z1199,(R Z4564 u100 100),Z1199,Z1199⟩,⟨(R u103 Z2010 103),Z5430,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2770,Z6076,Z2770,Z2770⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z3880,Z7236,(R (R Z375 u4 4) u16 16)⟩,⟨Z1369,(R (R Z4766 u72 72) u78 78),Z1369,Z1369⟩,⟨Z2208,(R Z5546 u100 100),Z2208,Z2208⟩,⟨(R u124 Z2973 124),Z6358,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4163 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),(R Z4875 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z5674,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3207 u128 128),Z6552,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),Z4394,(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨(R Z1760 u100 100),(R (R Z5151 u78 78) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2518 113),(R Z5954 u4 4),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3501,(R Z6761 u4 4),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,Z6909,(R u65 Z130 65)⟩,⟨(R u120 Z1242 120),Z4599,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2048,Z5455,Z2048,Z2048⟩,⟨(R (R Z2812 u39 39) u56 56),Z6150,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u12 Z475 12),(R Z3994 u72 72),Z7332,(R u12 Z475 12)⟩,⟨Z1406,(R (R Z4803 u72 72) u100 100),Z1406,Z1406⟩,⟨Z2236,Z5587,Z2236,Z2236⟩,⟨Z3018,Z6416,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4206,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨Z1553,(R Z5066 u78 78),Z1553,Z1553⟩,⟨(R Z2381 u78 78),(R Z5716 u100 100),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u64 Z3274 64),Z6620,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z1108,Z4442,Z1108,Z1108⟩,⟨Z1823,(R Z5186 u78 78),Z1823,Z1823⟩,⟨(R u113 Z2555 113),(R Z5988 u4 4),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3559,(R Z6796 u4 4),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z6824 u4 4),(R u65 Z21 65)⟩,⟨Z1146,Z4494,Z1146,Z1146⟩,⟨Z1936,Z5251,Z1936,Z1936⟩,⟨(R u113 Z2614 113),(R Z6014 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,Z3814,Z7009,Z263⟩,⟨Z1323,Z4675,Z1323,Z1323⟩,⟨Z2151,Z5494,Z2151,Z2151⟩,⟨(R u120 Z2876 120),Z6206,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z550,(R Z4032 u72 72),Z7580,Z550⟩,⟨(R u124 Z1452 124),(R Z4833 u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2280 124),Z5619,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3087 124),Z6470,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z928,Z4318,Z928,Z928⟩,⟨(R u93 Z1595 93),(R Z5109 u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u64 Z2452 64),(R Z5772 u100 100),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3390,(R Z6722 u4 4),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R Z6848 u4 4),(R u1 Z43 1)⟩,⟨Z1179,Z4534,Z1179,Z1179⟩,⟨Z1967,Z5293,Z1967,Z1967⟩,⟨Z2742,Z6054,Z2742,Z2742⟩⟩,⟨⟨(R Z325 u39 39),Z3852,Z7177,(R Z325 u39 39)⟩,⟨Z1350,Z4731,Z1350,Z1350⟩,⟨Z2182,Z5527,Z2182,Z2182⟩,⟨(R u113 Z2934 113),Z6262,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4142 u78 78),Z7752,(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1488 93),(R Z4857 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z5656,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6524,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z988,Z4362,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5133 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),Z5810,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3456,(R Z6745 u4 4),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3713,(R Z6866 u4 4),(R u1 Z101 1)⟩,⟨Z1203,(R Z4571 u100 100),Z1203,Z1203⟩,⟨(R u103 Z2021 103),Z5437,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2774 120),Z6084,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u1 Z420 1),Z3884,Z7246,(R u1 Z420 1)⟩,⟨Z1381,(R Z4772 u72 72),Z1381,Z1381⟩,⟨Z2212,Z5553,Z2212,Z2212⟩,⟨(R u124 Z2983 124),Z6380,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z724,(R Z4170 u78 78),Z724,Z724⟩,⟨(R u29 Z1505 29),(R Z4888 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z5688,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3216 64),Z6564,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u29 Z1056 29),Z4414,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1765,(R Z5158 u78 78),Z1765,Z1765⟩,⟨(R u49 Z2524 49),(R Z5962 u4 4),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3509,(R Z6767 u4 4),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3759,Z6946,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1278,Z4615,Z1278,Z1278⟩,⟨(R u103 Z2058 103),Z5463,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u120 Z2818 120),Z6170,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4002 u72 72),Z7347,(R (R Z506 u76 76) u78 78)⟩,⟨Z1410,(R Z4808 u72 72),Z1410,Z1410⟩,⟨Z2240,Z5593,Z2240,Z2240⟩,⟨(R u124 Z3028 124),Z6426,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4218,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1557 29),(R Z5072 u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z5723,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),Z6640,(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨Z1117,Z4451,Z1117,Z1117⟩,⟨Z1830,Z5215,Z1830,Z1830⟩,⟨Z2574,(R Z5992 u4 4),Z2574,Z2574⟩,⟨Z3569,(R Z6800 u4 4),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R Z6831 u4 4),(R u65 Z25 65)⟩,⟨Z1154,Z4510,Z1154,Z1154⟩,⟨Z1943,Z5266,Z1943,Z1943⟩,⟨Z2626,(R Z6022 u4 4),Z2626,Z2626⟩⟩,⟨⟨Z283,Z3820,Z7013,Z283⟩,⟨Z1329,Z4688,Z1329,Z1329⟩,⟨Z2158,Z5502,Z2158,Z2158⟩,⟨(R u120 Z2885 120),Z6216,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z556,(R Z4046 u72 72),Z7638,Z556⟩,⟨(R u29 Z1470 29),(R (R Z4839 u72 72) u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),Z5632,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3094 124),Z6478,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4327,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1638 80),(R Z5115 u78 78),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2474 80),(R Z5778 u100 100),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3395,(R Z6726 u4 4),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R Z6852 u4 4),(R u65 Z63 65)⟩,⟨Z1187,Z4547,Z1187,Z1187⟩,⟨Z1972,Z5305,Z1972,Z1972⟩,⟨(R Z2757 u56 56),Z6061,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u103 Z344 103),Z3861,Z7204,(R u103 Z344 103)⟩,⟨Z1356,(R (R Z4754 u72 72) u78 78),Z1356,Z1356⟩,⟨Z2186,Z5535,Z2186,Z2186⟩,⟨Z2953,Z6270,Z2953,Z2953⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R Z4148 u78 78),Z7774,(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z4862 u72 72) u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z5662,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3169 64),Z6536,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u20 Z994 20),Z4367,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1733,(R Z5139 u78 78),Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z5845,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,(R Z6752 u4 4),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R Z6871 u4 4),(R u65 Z116 65)⟩,⟨Z1209,(R Z4584 u100 100),Z1209,Z1209⟩,⟨(R u103 Z2026 103),Z5443,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2778,Z6118,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3979 u72 72) u78 78),Z7276,(R u65 Z447 65)⟩,⟨Z1385,(R Z4778 u72 72),Z1385,Z1385⟩,⟨Z2220,Z5566,Z2220,Z2220⟩,⟨(R u124 Z2987 124),Z6392,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4183 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),(R Z4896 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),Z5697,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3237,Z6584,Z3237,Z3237⟩⟩,⟨⟨(R u93 Z1077 93),Z4419,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,(R Z5164 u78 78),Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R Z5974 u4 4),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3528,(R Z6771 u4 4),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3764,Z6960,(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),Z4620,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,(R Z5468 u100 100),Z2083,Z2083⟩,⟨(R u120 Z2822 120),Z6184,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4008 u72 72),Z7386,(R Z510 u78 78)⟩,⟨Z1414,(R (R Z4816 u72 72) u100 100),Z1414,Z1414⟩,⟨Z2244,Z5601,Z2244,Z2244⟩,⟨(R u124 Z3032 124),Z6434,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4230,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5091 u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z5737,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3320,Z6660,Z3320,Z3320⟩⟩,⟨⟨Z1121,Z4464,Z1121,Z1121⟩,⟨(R Z1844 u4 4),(R Z5225 u100 100),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u49 Z2578 49),(R Z5998 u4 4),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3575,(R Z6808 u4 4),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,(R Z6839 u4 4),(R u65 Z29 65)⟩,⟨Z1161,Z4518,Z1161,Z1161⟩,⟨Z1948,(R Z5272 u100 100),Z1948,Z1948⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6033,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z296 u72 72),Z3825,Z7041,(R Z296 u72 72)⟩,⟨Z1335,Z4692,Z1335,Z1335⟩,⟨Z2162,Z5514,Z2162,Z2162⟩,⟨(R (R u120 Z2890 120) u128 128),Z6238,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4123 u78 78),Z7718,(R Z561 u76 76)⟩,⟨(R u29 Z1476 29),(R Z4844 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2304 45),Z5638,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6496,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u20 Z941 20),Z4334,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u80 Z1649 80),(R Z5121 u78 78),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2490 49),Z5796,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,(R Z6736 u4 4),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R Z6857 u4 4),(R u65 Z67 65)⟩,⟨Z1195,Z4552,Z1195,Z1195⟩,⟨Z1976,Z5424,Z1976,Z1976⟩,⟨(R u120 Z2763 120),Z6070,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z357,Z3875,Z7216,Z357⟩,⟨Z1360,(R (R Z4759 u72 72) u78 78),Z1360,Z1360⟩,⟨Z2197,Z5541,Z2197,Z2197⟩,⟨(R Z2968 u60 60),Z6350,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4154 u78 78),Z7803,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),(R Z4869 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),(R Z5667 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,Z6542,Z3183,Z3183⟩⟩,⟨⟨(R u20 Z1002 20),Z4378,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1755,(R Z5146 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z5862,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,(R Z6756 u4 4),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,Z6901,(R u65 Z126 65)⟩,⟨(R u20 Z1218 20),Z4593,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2030,Z5449,Z2030,Z2030⟩,⟨Z2787,Z6132,Z2787,Z2787⟩⟩,⟨⟨Z465,(R Z3984 u72 72),Z7321,Z465⟩,⟨Z1394,(R Z4799 u72 72),Z1394,Z1394⟩,⟨Z2225,Z5575,Z2225,Z2225⟩,⟨Z2997,Z6405,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z760 80),(R Z4188 u78 78),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1530 93),(R Z5061 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R Z5710 u100 100),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3261 u128 128),Z6604,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1095,Z4427,Z1095,Z1095⟩,⟨(R Z1815 u100 100),(R Z5178 u78 78),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2551 113),(R Z5980 u4 4),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3538,(R Z6777 u4 4),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3774,Z6977,(R u65 Z227 65)⟩,⟨Z1307,Z4656,Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z5475,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2830 103),Z6190,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4016 u72 72),Z7501,(R u12 Z515 12)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z4821 u72 72),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u12 Z2251 12),Z5607,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3037,Z6454,Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4236,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5096 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5745,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3328,(R Z6713 u4 4),Z3328,Z3328⟩⟩,⟨⟨Z1133,Z4470,Z1133,Z1133⟩,⟨(R u109 Z1905 109),Z5238,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),(R Z6002 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3589,(R Z6812 u4 4),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z6821 u4 4),(R u1 Z18 1)⟩,⟨Z1143,Z4479,Z1143,Z1143⟩,⟨Z1925,Z5247,Z1925,Z1925⟩,⟨(R u113 Z2605 113),(R Z6008 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z258,Z3810,Z6994,Z258⟩,⟨Z1316,Z4671,Z1316,Z1316⟩,⟨Z2133,Z5489,Z2133,Z2133⟩,⟨(R u120 Z2870 120),Z6200,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4028 u72 72),Z7567,(R u12 Z521 12)⟩,⟨Z1440,(R Z4829 u72 72),Z1440,Z1440⟩,⟨Z2269,(R Z5615 u100 100),Z2269,Z2269⟩,⟨(R u124 Z3081 124),Z6464,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z908,Z4252,Z908,Z908⟩,⟨(R u93 Z1592 93),(R (R Z5105 u78 78) u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),(R Z5759 u100 100),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3375,(R Z6719 u4 4),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R Z6844 u4 4),Z35⟩,⟨Z1172,Z4530,Z1172,Z1172⟩,⟨Z1957,Z5283,Z1957,Z1957⟩,⟨(R u113 Z2714 113),Z6048,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z308,Z3847,Z7096,Z308⟩,⟨Z1347,Z4707,Z1347,Z1347⟩,⟨Z2176,(R Z5522 u100 100),Z2176,Z2176⟩,⟨(R u113 Z2921 113),Z6252,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4138 u78 78),Z7743,(R u12 Z569 12)⟩,⟨(R u93 Z1485 93),(R Z4852 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z5652,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6512,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z984 u84 84),Z4350,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5128 u78 78) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z5805,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3452,(R Z6741 u4 4),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z87,Z3707,(R Z6863 u4 4),Z87⟩,⟨Z1200,(R Z4566 u100 100),Z1200,Z1200⟩,⟨(R u103 Z2013 103),(R Z5433 u100 100),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2771 120),Z6078,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z377 u16 16),Z3881,Z7238,(R Z377 u16 16)⟩,⟨Z1370,(R (R Z4767 u72 72) u78 78),Z1370,Z1370⟩,⟨Z2209,(R Z5549 u100 100),Z2209,Z2209⟩,⟨(R u124 Z2975 124),Z6360,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4164 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),(R Z4883 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z5675,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3208 u128 128),Z6556,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),Z4402,(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨(R Z1761 u100 100),(R (R Z5152 u78 78) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2519 113),(R Z5956 u4 4),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3503,(R Z6762 u4 4),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z139,Z3741,Z6910,Z139⟩,⟨(R (R Z1248 u72 72) u84 84),Z4603,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5458,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 Z2815 120),Z6152,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z476,(R Z3998 u72 72),Z7341,Z476⟩,⟨Z1407,(R Z4804 u72 72),Z1407,Z1407⟩,⟨Z2237,(R Z5588 u100 100),Z2237,Z2237⟩,⟨(R Z3021 u60 60),Z6418,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4210,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),(R Z5067 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z5718,Z2382,Z2382⟩,⟨(R u64 Z3280 64),Z6624,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z1111,Z4443,Z1111,Z1111⟩,⟨Z1824,(R Z5192 u78 78),Z1824,Z1824⟩,⟨(R u113 Z2556 113),(R Z5989 u4 4),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3563,(R Z6797 u4 4),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R Z6826 u4 4),(R u65 Z22 65)⟩,⟨Z1147,Z4495,Z1147,Z1147⟩,⟨Z1937,(R Z5258 u100 100),Z1937,Z1937⟩,⟨(R u113 Z2615 113),(R Z6016 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z3816,Z7010,Z267⟩,⟨Z1324,Z4676,Z1324,Z1324⟩,⟨Z2152,Z5497,Z2152,Z2152⟩,⟨(R u120 Z2878 120),Z6208,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z551,(R Z4042 u72 72),Z7582,Z551⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4836 u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5620,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u124 Z3088 124),Z6472,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z929,Z4320,Z929,Z929⟩,⟨Z1606,(R Z5110 u78 78),Z1606,Z1606⟩,⟨(R Z2457 u16 16),(R Z5773 u100 100),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3392,(R Z6723 u4 4),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R Z6849 u4 4),(R u1 Z44 1)⟩,⟨Z1180,Z4535,Z1180,Z1180⟩,⟨Z1968,Z5296,Z1968,Z1968⟩,⟨Z2754,Z6055,Z2754,Z2754⟩⟩,⟨⟨Z340,Z3853,Z7181,Z340⟩,⟨Z1353,Z4732,Z1353,Z1353⟩,⟨Z2183,Z5531,Z2183,Z2183⟩,⟨(R u113 Z2939 113),Z6264,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z4143 u78 78),Z7757,(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u93 Z1489 93),(R Z4858 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z5657,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6526,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u20 Z990 20),Z4363,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5136 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z5816,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3458,(R Z6748 u4 4),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3715,(R Z6867 u4 4),(R u1 Z103 1)⟩,⟨Z1204,(R Z4572 u100 100),Z1204,Z1204⟩,⟨(R u103 Z2022 103),Z5438,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2775 120),Z6086,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3889,Z7248,(R u65 Z434 65)⟩,⟨Z1382,(R (R Z4774 u72 72) u100 100),Z1382,Z1382⟩,⟨Z2215,Z5554,Z2215,Z2215⟩,⟨(R u124 Z2984 124),Z6382,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4171 u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),(R Z4889 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),Z5692,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3217 64),Z6572,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u29 Z1057 29),Z4415,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1773,(R Z5159 u78 78),Z1773,Z1773⟩,⟨(R u49 Z2525 49),(R Z5964 u4 4),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3512,(R Z6768 u4 4),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3760,Z6947,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1281 93),Z4616,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z5464 u100 100),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6172,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4003 u72 72),Z7356,(R (R Z507 u76 76) u78 78)⟩,⟨Z1411,(R Z4811 u72 72),Z1411,Z1411⟩,⟨Z2241,Z5596,Z2241,Z2241⟩,⟨(R u124 Z3029 124),Z6428,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4219,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5088 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z5724,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3317,Z6644,Z3317,Z3317⟩⟩,⟨⟨Z1118,Z4452,Z1118,Z1118⟩,⟨Z1832,Z5216,Z1832,Z1832⟩,⟨Z2575,(R Z5994 u4 4),Z2575,Z2575⟩,⟨Z3570,(R Z6801 u4 4),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R Z6832 u4 4),(R u65 Z26 65)⟩,⟨Z1155,Z4511,Z1155,Z1155⟩,⟨Z1945,(R Z5268 u100 100),Z1945,Z1945⟩,⟨Z2628,(R Z6024 u4 4),Z2628,Z2628⟩⟩,⟨⟨Z292,Z3821,Z7014,Z292⟩,⟨Z1330,Z4689,Z1330,Z1330⟩,⟨Z2159,Z5508,Z2159,Z2159⟩,⟨(R (R u120 Z2887 120) u128 128),Z6220,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z557,(R Z4047 u72 72),Z7641,Z557⟩,⟨(R u29 Z1473 29),(R Z4840 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),Z5633,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3098 124),Z6480,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4330 u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1640 80),(R Z5116 u78 78),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2476 80),(R Z5781 u100 100),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3397,(R Z6731 u4 4),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R Z6853 u4 4),(R u65 Z64 65)⟩,⟨Z1192,Z4548,Z1192,Z1192⟩,⟨Z1973,Z5418,Z1973,Z1973⟩,⟨(R Z2758 u56 56),Z6062,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u103 Z346 103),Z3866,Z7208,(R u103 Z346 103)⟩,⟨Z1357,(R (R Z4755 u72 72) u78 78),Z1357,Z1357⟩,⟨Z2187,Z5536,Z2187,Z2187⟩,⟨Z2964,Z6272,Z2964,Z2964⟩⟩,⟨⟨Z618,(R (R Z4150 u78 78) u100 100),Z7777,Z618⟩,⟨(R u93 Z1493 93),(R (R Z4863 u72 72) u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z5663 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3170 64),Z6538,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u20 Z996 20),Z4368,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1735,(R Z5141 u78 78),Z1735,Z1735⟩,⟨(R u113 Z2511 113),Z5846,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,(R Z6753 u4 4),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R Z6872 u4 4),(R u65 Z117 65)⟩,⟨(R u20 Z1212 20),(R Z4586 u100 100),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2027 103),(R Z5444 u100 100),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2779,Z6122,Z2779,Z2779⟩⟩,⟨⟨Z455,(R (R Z3980 u72 72) u78 78),Z7281,Z455⟩,⟨Z1388,(R Z4779 u72 72),Z1388,Z1388⟩,⟨Z2222,Z5567,Z2222,Z2222⟩,⟨(R u124 Z2988 124),Z6396,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4184 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1510 29),(R Z4897 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),Z5700,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3258 u128 128),Z6588,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),Z4420,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1791 u39 39),(R Z5172 u78 78),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),(R Z5976 u4 4),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3531,(R Z6772 u4 4),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3765,Z6963,(R u1 Z207 1)⟩,⟨(R u93 Z1293 93),Z4651,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),(R Z5471 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6186,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4010 u72 72) u100 100),Z7489,(R (R Z511 u76 76) u78 78)⟩,⟨(R u20 Z1415 20),(R Z4817 u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u12 Z2246 12),Z5602,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 Z3033 124),Z6436,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4231,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z5092 u78 78) u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5738,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3321,Z6664,Z3321,Z3321⟩⟩,⟨⟨Z1122,Z4466,Z1122,Z1122⟩,⟨Z1871,Z5226,Z1871,Z1871⟩,⟨(R u49 Z2579 49),(R Z5999 u4 4),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3577,(R Z6809 u4 4),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3642,(R Z6840 u4 4),(R u65 Z30 65)⟩,⟨Z1166,Z4519,Z1166,Z1166⟩,⟨Z1949,(R Z5275 u100 100),Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z6034,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3830,Z7042,(R (R Z297 u72 72) u78 78)⟩,⟨Z1341,Z4702,Z1341,Z1341⟩,⟨Z2164,Z5516,Z2164,Z2164⟩,⟨(R (R u120 Z2891 120) u128 128),Z6242,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4130 u78 78),Z7733,(R Z562 u76 76)⟩,⟨(R u29 Z1477 29),(R Z4847 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z5641,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3102 124),Z6500,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z962,Z4336,Z962,Z962⟩,⟨(R Z1654 u128 128),(R Z5122 u78 78),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2491 49),Z5797,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3434,(R Z6737 u4 4),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,(R Z6858 u4 4),(R u65 Z68 65)⟩,⟨Z1196,(R Z4555 u100 100),Z1196,Z1196⟩,⟨(R u103 Z2004 103),Z5425,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2764 120),Z6072,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z363,Z3876,Z7225,Z363⟩,⟨Z1362,(R (R Z4761 u72 72) u78 78),Z1362,Z1362⟩,⟨Z2198,(R Z5542 u100 100),Z2198,Z2198⟩,⟨(R Z2969 u60 60),Z6352,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4155 u78 78),Z7806,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R Z4870 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),(R Z5670 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3202,Z6544,Z3202,Z3202⟩⟩,⟨⟨(R u20 Z1004 20),Z4379,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1756,(R Z5147 u78 78),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z5868,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,(R Z6757 u4 4),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,Z6903,(R u65 Z127 65)⟩,⟨Z1229,Z4594,Z1229,Z1229⟩,⟨Z2041,Z5452,Z2041,Z2041⟩,⟨(R (R Z2808 u39 39) u56 56),Z6140,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z466,(R Z3990 u72 72),Z7322,Z466⟩,⟨Z1395,(R Z4800 u72 72),Z1395,Z1395⟩,⟨Z2229,Z5576,Z2229,Z2229⟩,⟨Z2999,Z6406,Z2999,Z2999⟩⟩,⟨⟨Z776,Z4194,Z776,Z776⟩,⟨(R u93 Z1531 93),(R Z5062 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),(R Z5711 u100 100),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3263,Z6608,Z3263,Z3263⟩⟩,⟨⟨Z1096,(R Z4430 u100 100),Z1096,Z1096⟩,⟨Z1819,(R Z5181 u78 78),Z1819,Z1819⟩,⟨(R u113 Z2552 113),(R Z5982 u4 4),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3539,(R Z6793 u4 4),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3793,Z6984,(R u65 Z232 65)⟩,⟨Z1309,Z4666,Z1309,Z1309⟩,⟨(R u109 Z2116 109),Z5476,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2831,Z6191,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z516 12),(R Z4022 u72 72),Z7506,(R u12 Z516 12)⟩,⟨(R u20 Z1424 20),(R Z4824 u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2253,(R Z5608 u100 100),Z2253,Z2253⟩,⟨Z3041,Z6456,Z3041,Z3041⟩⟩,⟨⟨Z883,Z4246,Z883,Z883⟩,⟨(R u93 Z1582 93),(R Z5097 u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),Z5752,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,(R Z6714 u4 4),Z3333,Z3333⟩⟩,⟨⟨Z1134,Z4471,Z1134,Z1134⟩,⟨(R u109 Z1906 109),Z5240,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),(R Z6004 u4 4),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3591,(R Z6813 u4 4),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z6822 u4 4),(R u65 Z19 65)⟩,⟨Z1144,Z4486,Z1144,Z1144⟩,⟨Z1930,(R Z5248 u100 100),Z1930,Z1930⟩,⟨(R u113 Z2612 113),(R Z6010 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z261,Z3811,Z6996,Z261⟩,⟨Z1321,Z4672,Z1321,Z1321⟩,⟨Z2136,Z5492,Z2136,Z2136⟩,⟨(R u120 Z2872 120),Z6202,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4030 u72 72),Z7572,(R u12 Z522 12)⟩,⟨(R u124 Z1443 124),(R Z4831 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2271 124),(R Z5616 u100 100),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3082 124),Z6466,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z926,Z4314,Z926,Z926⟩,⟨(R u93 Z1593 93),(R Z5106 u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,(R Z5760 u100 100),Z2435,Z2435⟩,⟨Z3382,(R Z6720 u4 4),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R Z6845 u4 4),(R u1 Z40 1)⟩,⟨Z1173,Z4531,Z1173,Z1173⟩,⟨Z1962,Z5284,Z1962,Z1962⟩,⟨Z2731,Z6050,Z2731,Z2731⟩⟩,⟨⟨(R Z323 u39 39),Z3848,Z7175,(R Z323 u39 39)⟩,⟨Z1348,Z4708,Z1348,Z1348⟩,⟨Z2177,Z5525,Z2177,Z2177⟩,⟨(R u113 Z2927 113),Z6256,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4139 u78 78),Z7749,(R u12 Z575 12)⟩,⟨(R u93 Z1486 93),(R Z4853 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),(R Z5653 u100 100),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6520,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z985 u84 84),Z4351,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5129 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2500 49),Z5806,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3454,(R Z6742 u4 4),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3708,(R Z6864 u4 4),Z88⟩,⟨Z1201,(R Z4567 u100 100),Z1201,Z1201⟩,⟨(R u103 Z2015 103),Z5434,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 Z2772 120),Z6080,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z3882,Z7241,(R (R Z378 u4 4) u16 16)⟩,⟨Z1374,(R Z4769 u72 72),Z1374,Z1374⟩,⟨Z2210,(R Z5550 u100 100),Z2210,Z2210⟩,⟨(R u124 Z2976 124),Z6362,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4166 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),(R Z4884 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),Z5678,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,Z6558,Z3209,Z3209⟩⟩,⟨⟨Z1042,Z4403,Z1042,Z1042⟩,⟨(R Z1762 u100 100),(R (R Z5155 u78 78) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2521 113),(R Z5958 u4 4),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3506,(R Z6765 u4 4),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3756,Z6911,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1254,Z4604,Z1254,Z1254⟩,⟨(R (R Z2054 u39 39) u56 56),Z5459,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6154,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z478,(R Z3999 u72 72),Z7343,Z478⟩,⟨Z1408,(R Z4806 u72 72),Z1408,Z1408⟩,⟨Z2238,Z5589,Z2238,Z2238⟩,⟨(R Z3023 u60 60),Z6420,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4211,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1555 29),(R Z5068 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z5719,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z6632,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨Z1114,Z4446,Z1114,Z1114⟩,⟨Z1826,(R Z5212 u100 100),Z1826,Z1826⟩,⟨(R u113 Z2557 113),(R Z5990 u4 4),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3564,(R Z6798 u4 4),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R Z6829 u4 4),(R u65 Z23 65)⟩,⟨Z1148,Z4496,Z1148,Z1148⟩,⟨Z1940,Z5259,Z1940,Z1940⟩,⟨(R u113 Z2616 113),(R Z6018 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z268,Z3817,Z7011,Z268⟩,⟨Z1327,Z4685,Z1327,Z1327⟩,⟨Z2156,Z5498,Z2156,Z2156⟩,⟨(R u120 Z2879 120),Z6210,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z554,(R Z4043 u72 72),Z7636,Z554⟩,⟨(R u29 Z1468 29),(R Z4837 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),Z5623,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3092 124),Z6474,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4322,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u64 Z1624 64),(R Z5113 u78 78),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u80 Z2468 80),(R Z5774 u100 100),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3393,(R Z6724 u4 4),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R Z6850 u4 4),(R u1 Z45 1)⟩,⟨Z1181,Z4536,Z1181,Z1181⟩,⟨Z1969,Z5297,Z1969,Z1969⟩,⟨(R Z2755 u56 56),Z6056,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u103 Z341 103),Z3854,Z7185,(R u103 Z341 103)⟩,⟨Z1354,(R (R Z4751 u72 72) u78 78),Z1354,Z1354⟩,⟨Z2184,(R Z5532 u100 100),Z2184,Z2184⟩,⟨Z2942,Z6266,Z2942,Z2942⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4146 u78 78),Z7770,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z4859 u72 72) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z5658,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6528,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u20 Z991 20),Z4364,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1712,(R Z5137 u78 78),Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z5841,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R Z6750 u4 4),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R Z6869 u4 4),(R u1 Z104 1)⟩,⟨(R u20 Z1206 20),(R Z4582 u100 100),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2024 103),Z5441,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 Z2776 120),Z6090,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3890,Z7250,(R u65 Z441 65)⟩,⟨Z1383,(R Z4775 u72 72),Z1383,Z1383⟩,⟨Z2217,Z5557,Z2217,Z2217⟩,⟨(R u124 Z2985 124),Z6384,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4172 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1507 29),(R Z4892 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),Z5693,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3228,Z6573,Z3228,Z3228⟩⟩,⟨⟨(R u93 Z1070 93),Z4416,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1786 u39 39),(R Z5160 u78 78),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),(R Z5966 u4 4),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3514,(R Z6769 u4 4),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z3761,Z6948,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1286 93),Z4618,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 (R u103 Z2064 103) 120),(R Z5466 u100 100),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2820 120),Z6180,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4006 u72 72),Z7371,(R (R Z508 u76 76) u78 78)⟩,⟨Z1412,(R Z4812 u72 72),Z1412,Z1412⟩,⟨Z2242,(R Z5598 u100 100),Z2242,Z2242⟩,⟨(R u124 Z3030 124),Z6430,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4226,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5089 u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z5732,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3318,Z6648,Z3318,Z3318⟩⟩,⟨⟨Z1119,Z4462,Z1119,Z1119⟩,⟨Z1835,Z5217,Z1835,Z1835⟩,⟨(R u49 Z2576 49),(R Z5996 u4 4),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3572,(R Z6806 u4 4),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R Z6833 u4 4),(R u65 Z27 65)⟩,⟨Z1158,(R Z4515 u100 100),Z1158,Z1158⟩,⟨Z1946,(R Z5270 u100 100),Z1946,Z1946⟩,⟨(R (R Z2649 u56 56) u60 60),Z6030,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3822,Z7017,(R (R Z294 u72 72) u78 78)⟩,⟨Z1332,Z4690,Z1332,Z1332⟩,⟨Z2160,Z5510,Z2160,Z2160⟩,⟨(R (R u120 Z2888 120) u128 128),Z6222,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4048 u72 72),Z7688,(R Z559 u76 76)⟩,⟨(R u29 Z1474 29),(R Z4842 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),Z5636,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6488,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z934,(R Z4332 u100 100),Z934,Z934⟩,⟨(R u80 Z1644 80),(R (R Z5117 u78 78) u100 100),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2479 80),(R Z5782 u100 100),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3399,(R Z6734 u4 4),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,(R Z6854 u4 4),(R u65 Z65 65)⟩,⟨Z1193,Z4550,Z1193,Z1193⟩,⟨Z1974,Z5420,Z1974,Z1974⟩,⟨(R Z2760 u56 56),Z6066,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z347 u72 72),Z3868,Z7213,(R Z347 u72 72)⟩,⟨Z1358,(R (R Z4756 u72 72) u78 78),Z1358,Z1358⟩,⟨Z2188,Z5537,Z2188,Z2188⟩,⟨Z2965,Z6286,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4151 u78 78) u100 100),Z7785,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z4866 u72 72) u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),(R Z5665 u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3171 64),Z6540,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u20 Z998 20),Z4370,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1736,(R Z5142 u78 78),Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z5855,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R Z6754 u4 4),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R Z6876 u4 4),(R u65 Z118 65)⟩,⟨(R u20 Z1213 20),(R Z4587 u100 100),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2028 103),Z5445,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2780,Z6128,Z2780,Z2780⟩⟩,⟨⟨Z459,(R Z3982 u72 72),Z7309,Z459⟩,⟨Z1389,(R Z4782 u72 72),Z1389,Z1389⟩,⟨Z2223,Z5571,Z2223,Z2223⟩,⟨Z2990,Z6402,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z756 80),(R Z4186 u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1527 93),(R Z4903 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),Z5701,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3259 u128 128),Z6592,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),Z4422,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),(R Z5173 u78 78),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),(R Z5977 u4 4),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3533,(R Z6773 u4 4),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3767,Z6971,(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),Z4652,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2090 45),(R Z5472 u100 100),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u103 Z2827 103),Z6188,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z512,(R (R Z4011 u72 72) u100 100),Z7490,Z512⟩,⟨(R u12 Z1416 12),(R Z4819 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2247,Z5603,Z2247,Z2247⟩,⟨(R u124 Z3034 124),Z6440,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4234,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),(R Z5093 u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),Z5741,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3326,Z6668,Z3326,Z3326⟩⟩,⟨⟨Z1125,Z4467,Z1125,Z1125⟩,⟨(R Z1894 u39 39),Z5228,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6000 u4 4),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3578,(R Z6810 u4 4),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3644,(R Z6841 u4 4),(R u65 Z31 65)⟩,⟨Z1167,Z4520,Z1167,Z1167⟩,⟨Z1950,(R Z5276 u100 100),Z1950,Z1950⟩,⟨(R u49 Z2687 49),Z6035,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3842,Z7055,(R Z298 u78 78)⟩,⟨Z1344,Z4703,Z1344,Z1344⟩,⟨Z2166,Z5519,Z2166,Z2166⟩,⟨(R (R u120 Z2892 120) u128 128),Z6244,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4131 u78 78),Z7734,(R Z563 u76 76)⟩,⟨(R u29 Z1478 29),(R Z4848 u72 72),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2310 45),Z5642,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6504,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z979,Z4342,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5125 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),Z5800,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3436,(R Z6738 u4 4),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R Z6859 u4 4),(R u65 Z69 65)⟩,⟨Z1197,(R Z4556 u100 100),Z1197,Z1197⟩,⟨(R u103 Z2008 103),Z5426,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2768,Z6073,Z2768,Z2768⟩⟩,⟨⟨Z369,Z3877,Z7227,Z369⟩,⟨Z1363,(R (R Z4762 u72 72) u78 78),Z1363,Z1363⟩,⟨Z2199,(R Z5544 u100 100),Z2199,Z2199⟩,⟨(R Z2970 u60 60),Z6354,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4156 u78 78),Z7821,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),(R Z4871 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),(R Z5671 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3205 u128 128),Z6546,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4384 u100 100),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1758,(R (R Z5148 u78 78) u100 100),Z1758,Z1758⟩,⟨(R u113 Z2516 113),(R Z5875 u4 4),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,(R Z6758 u4 4),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,Z6905,(R u65 Z128 65)⟩,⟨(R u120 Z1231 120),Z4595,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2043,Z5453,Z2043,Z2043⟩,⟨(R (R Z2810 u39 39) u56 56),Z6144,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u12 Z471 12),(R Z3991 u72 72),Z7324,(R u12 Z471 12)⟩,⟨Z1400,(R Z4801 u72 72),Z1400,Z1400⟩,⟨Z2230,Z5579,Z2230,Z2230⟩,⟨Z3012,Z6410,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z813 80),Z4198,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1533 93),(R (R Z5063 u78 78) u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),(R Z5712 u100 100),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3267 64),Z6612,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z1101,Z4434,Z1101,Z1101⟩,⟨Z1820,(R Z5182 u78 78),Z1820,Z1820⟩,⟨(R u113 Z2553 113),(R Z5984 u4 4),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3540,(R Z6794 u4 4),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3794,Z6987,(R u65 Z233 65)⟩,⟨Z1310,Z4667,Z1310,Z1310⟩,⟨(R u109 Z2121 109),Z5479,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2833 103),Z6192,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4023 u72 72),Z7516,(R u12 Z518 12)⟩,⟨(R u12 Z1425 12),(R Z4825 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2255 12),(R Z5610 u100 100),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3044,Z6458,Z3044,Z3044⟩⟩,⟨⟨(R u20 Z894 20),Z4247,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1583 93),(R Z5100 u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),(R Z5754 u100 100),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3337,(R Z6715 u4 4),Z3337,Z3337⟩⟩,⟨⟨Z1136,(R Z4474 u100 100),Z1136,Z1136⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5242,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2602 113),(R Z6005 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3593,(R Z6818 u4 4),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32293 ok32293)
