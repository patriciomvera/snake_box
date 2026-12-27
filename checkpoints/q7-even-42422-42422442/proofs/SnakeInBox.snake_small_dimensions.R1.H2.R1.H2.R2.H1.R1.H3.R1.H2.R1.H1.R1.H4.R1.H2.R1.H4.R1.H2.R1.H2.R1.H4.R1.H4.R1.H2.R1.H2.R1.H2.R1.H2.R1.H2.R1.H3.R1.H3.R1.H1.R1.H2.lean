import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s40375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157563658807279808) (lf 7969822184643240591382) (lf 57349)) (node (lf 12416589991) (lf 819750800632234030) (lf 12416589991) (lf 12416589991)) (node (lf 869299194305118384) (lf 8855355984270085161004) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 1044953871208480856) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370117) (lf 3277113) (lf 9002947946860493013028) (lf 110511187370117)) (node (lf 131403519221903) (lf 123155503644696) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162573) (lf 747682759421771784) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 8781325793804024987656) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626117) (lf 3285391) (lf 8560226095687728234544) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 131953610063926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134155184308434) (lf 137998641971220) (lf 134155184308434) (lf 134155184308434)) (node (lf 62129722695729) (lf 6125057699778824273932) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269787) (lf 878287699444989976) (lf 1071986461069115462) (lf 1269787)) (node (lf 1548459) (lf 900805692213149724) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 1130538757541249062) (lf 2056415) (lf 2056415)) (node (lf 1112522164304265398) (lf 8560226076996030562318) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1597587) (lf 3293449) (lf 8707908120375079010326) (lf 1597587)) (node (lf 828759099600830600) (lf 1008905283517022260) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1468229559387750471) (lf 8264961099116549947444) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 893029) (lf 1108013062084804712) (lf 893029) (lf 893029))) (node (node (lf 95118293049483) (lf 3227973) (lf 1153052357497307172) (lf 95118293049483)) (node (lf 62126769446957) (lf 139648446742556) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472298815628) (lf 1071941932593037320) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 130307900154029) (lf 7969741112153366380552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118207768879251) (lf 3187075) (lf 9076897059339120836656) (lf 118207768879251)) (node (lf 93696104730989123407757334) (lf 117661435084876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 85222218055702) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303419363505) (lf 828739301948194828) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86441664369572064459407374) (lf 89620666892316) (lf 1153049061915164752) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 7527136358968959959068) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 1098975076504469552) (lf 15101305037) (lf 15101305037)) (node (lf 1693418338057388088) (lf 7674584206371291693076) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 1153012775078117412) (lf 11074117765)) (node (lf 26941055131685) (lf 1135014321366990912) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973352521) (lf 7896107283534492270646) (lf 5973352521) (lf 5973352521)) (node (lf 7047274535) (lf 140753998405750) (lf 7047274535) (lf 7047274535))) (node (node (lf 1215988393071165446) (lf 3342673) (lf 1107976775717666854) (lf 1215988393071165446)) (node (lf 1080969475564880044) (lf 105564659515436) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843418185) (lf 85221546967052) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 1044909887320539144) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 48929945346069) (lf 10200834072) (lf 9002983986652628320312) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 7084252369413516525592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 90170355925028) (lf 6510288969) (lf 6510288969)) (node (lf 16443662547) (lf 9076897039547911536652) (lf 16443662547) (lf 16443662547))) (node (node (lf 1368227) (lf 107213926793246) (lf 1153055659521900632) (lf 1368227)) (node (lf 12684992669) (lf 819750793317302302) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 1130534360702631992) (lf 1843423) (lf 1843423)) (node (lf 141304224653501) (lf 140747421040660) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208302727) (lf 3506477) (lf 8781478931584518651940) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 1135030262339436640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127557845983368) (lf 9371954905720602493000) (lf 127557845983368) (lf 127557845983368)) (node (lf 7584161865) (lf 9076437670186895654920) (lf 7584161865) (lf 7584161865))) (node (node (lf 10182728842672787832836) (lf 3195235) (lf 1153055656166457382) (lf 10182728842672787832836)) (node (lf 31339638464533) (lf 138550143057966) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 85221681184782) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718443) (lf 9002983960264349253640) (lf 17114718443) (lf 17114718443))) (node (node (lf 48932092846089) (lf 13423370312) (lf 1062963868517138502) (lf 48932092846089)) (node (lf 101717107974297) (lf 7896026202248525037592) (lf 101717107974297) (lf 101717107974297)) (node (lf 761939) (lf 140754334023716) (lf 761939) (lf 761939)) (node (lf 8523800691) (lf 9076536752677232869390) (lf 8523800691) (lf 8523800691))) (node (node (lf 10846928735012479320070) (lf 139651063988254) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114341567) (lf 7527055302971760164908) (lf 17114341567) (lf 17114341567)) (node (lf 9445746397716005191888) (lf 134150821412934) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445881521099197104318) (lf 9076536757075279380502) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 936831191234428950) (lf 1138821)) (node (lf 15637880999) (lf 918841538044854318) (lf 15637880999) (lf 15637880999)) (node (lf 1153027620231119024) (lf 7084360467899201519662) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990891) (lf 1130533263338471512) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3473723) (lf 8707836070477622345764) (lf 1138699)) (node (lf 131404458746023) (lf 10469228572) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947084) (lf 828747552714588168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930564993069) (lf 6493992579054663139336) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 6641530511650192507012) (lf 3441009) (lf 8560262124484747264048) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 112163071557696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134155184259220) (lf 1130531059751780372) (lf 134155184259220) (lf 134155184259220)) (node (lf 13577312605488510992432) (lf 7969732107153134878732) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1269907) (lf 783715955561054232) (lf 1108016358136594502) (lf 1269907)) (node (lf 1564843) (lf 6420241642551826022428) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 1130504673351368752) (lf 1728667) (lf 1728667)) (node (lf 7986913369) (lf 9076770939857856561166) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1409359877) (lf 3162383) (lf 9076870023447705403414) (lf 1409359877)) (node (lf 1044936280432214152) (lf 1144021519816441908) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1468229559387742214) (lf 9298023803242437673012) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 827429) (lf 1071986464089030764) (lf 827429) (lf 827429))) (node (node (lf 112710479093893) (lf 3162439) (lf 7969786164642314584102) (lf 112710479093893)) (node (lf 1369155863667154990) (lf 12214255646) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14966988943) (lf 1107970729612066824) (lf 14966988943) (lf 14966988943)) (node (lf 139104396091597) (lf 7674638242969750470664) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782145171) (lf 3416479) (lf 972878680487936056) (lf 118209782145171)) (node (lf 135802505339063) (lf 139651667968076) (lf 135802505339063) (lf 135802505339063)) (node (lf 999917878962176150) (lf 1130531059885998102) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 141303419347121) (lf 972854491232124940) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 4362330137) (lf 783715955829489692) (lf 8707908156658962727000) (lf 4362330137)) (node (lf 4094074909) (lf 7527172387765978988572) (lf 4094074909) (lf 4094074909)) (node (lf 2072797) (lf 1130538758212337712) (lf 2072797) (lf 2072797)) (node (lf 1007723) (lf 1153011674492731412) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 7969786163542802956324) (lf 1006706695)) (node (lf 59926672416781) (lf 963880284506996808) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973286921) (lf 9371909859828724056118) (lf 5973286921) (lf 5973286921)) (node (lf 7986798631) (lf 6789032397843495747592) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222791) (lf 3490135) (lf 8707800042780114944038) (lf 11745222791)) (node (lf 12282405043) (lf 123156845821996) (lf 12282405043) (lf 12282405043)) (node (lf 1513262256791060552) (lf 1044920335097200652) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13503584177088541573222) (lf 1107960283043250184) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 31337759301641) (lf 13087506460) (lf 9003056044246666379320) (lf 31337759301641)) (node (lf 31339772813337) (lf 900803493189894168) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272279) (lf 972867689868099620) (lf 15101272279) (lf 15101272279)) (node (lf 2007157) (lf 6789077437138304417806) (lf 2007157) (lf 2007157))) (node (node (lf 10773132750418740527108) (lf 100066497314846) (lf 1153052362060709992) (lf 10773132750418740527108)) (node (lf 4362592311) (lf 864790088797028382) (lf 4362592311) (lf 4362592311)) (node (lf 2089183) (lf 140749837656120) (lf 2089183) (lf 2089183)) (node (lf 9335178535360133824700) (lf 1153049057888632852) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 747680011046158471) (lf 3178801) (lf 936838887815823396) (lf 747680011046158471)) (node (lf 8707709976289488437388) (lf 1144046257687216240) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7181279307) (lf 9372081019704308629600) (lf 7181279307) (lf 7181279307)) (node (lf 15638257865) (lf 6789068426640514777096) (lf 15638257865) (lf 15638257865))) (node (node (lf 86321931657363) (lf 3228009) (lf 8560118009296671146032) (lf 86321931657363)) (node (lf 64324987297813) (lf 109963242962996) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718232147) (lf 1062934733740933134) (lf 7718232147) (lf 7718232147)) (node (lf 140203773452463) (lf 8781695088973470040072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119307280507029) (lf 14362894422) (lf 140751447654470) (lf 119307280507029)) (node (lf 12953526453) (lf 8265006119719660945432) (lf 12953526453) (lf 12953526453)) (node (lf 778267) (lf 91269867552806) (lf 778267) (lf 778267)) (node (lf 7986798679) (lf 7674638246268285353998) (lf 7986798679) (lf 7986798679))) (node (node (lf 88859811120685952352403462) (lf 878300894926897196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909264) (lf 17181139014) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304359002305) (lf 7969741119849947774998) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 140747555258390) (lf 1138823)) (node (lf 15637815461) (lf 1135002774548742190) (lf 15637815461) (lf 15637815461)) (node (lf 5167980549) (lf 9371765740242601426990) (lf 5167980549) (lf 5167980549)) (node (lf 1990819) (lf 1130538760896692312) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3375425) (lf 1153040262869221412) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 100066027552796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960662733) (lf 936833943771676680) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129722466349) (lf 7969732104954111623176) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47830836387863) (lf 3277173) (lf 9076770958549554233392) (lf 47830836387863)) (node (lf 65424767508519) (lf 138551351017536) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 1130538756333289492) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 1153011673955860492) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85837127663780156267462668) (lf 900827138058944536) (lf 8560262142076933308496) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 8264916049926136627228) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 1130517867491098672) (lf 1810525) (lf 1810525)) (node (lf 7986683961) (lf 1153051256509267982) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 106501) (lf 3162391) (lf 6789149506826970382372) (lf 106501)) (node (lf 11745468587) (lf 1008906383028650038) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 9298077846437966217268) (lf 7047028807) (lf 7047028807)) (node (lf 16443613413) (lf 1130538762238869612) (lf 16443613413) (lf 16443613413))) (node (node (lf 918820095354028164) (lf 3293511) (lf 7674674288259443916838) (lf 918820095354028164)) (node (lf 132503030849709) (lf 14362001438) (lf 132503030849709) (lf 132503030849709)) (node (lf 130856783577290) (lf 698136016963354636) (lf 130856783577290) (lf 130856783577290)) (node (lf 139104127590573) (lf 1153018270757289992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870386017198226) (lf 3539325) (lf 7969930289725995352120) (lf 963870386017198226)) (node (lf 135801968418983) (lf 139652339056726) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 1107970730551590934) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132506789224625) (lf 8560262104693537964044) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6509797401) (lf 900827138327379996) (lf 1153049062452035672) (lf 6509797401)) (node (lf 8389107741) (lf 9371846795140289593372) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 138001057890360) (lf 16980353181) (lf 16980353181)) (node (lf 2056427) (lf 1153018271562596372) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543626759) (lf 3227943) (lf 9002803831672416895012) (lf 1543626759)) (node (lf 90673421238057828838834188) (lf 1144024267454660680) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 9371846814931498893376) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 9002641686692668473352) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 3391835) (lf 9002983976757023670310) (lf 10134659219)) (node (lf 16308953267) (lf 98967723868206) (lf 16308953267) (lf 16308953267)) (node (lf 14027432137) (lf 1071941932861472780) (lf 14027432137) (lf 14027432137)) (node (lf 13503584176538450182190) (lf 8707800026287440527368) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3825410069) (lf 13087637548) (lf 9076861034940148318264) (lf 3825410069)) (node (lf 3825655833) (lf 7379472332187444281368) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509721) (lf 1130533259848810532) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104664576181) (lf 6493992582353198022670) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11611185285) (lf 109962102112286) (lf 1153052362329145452) (lf 11611185285)) (node (lf 4228309039) (lf 1144014369366392862) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 118757658394694) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 6125057705276382412822) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1188989884648439812) (lf 3391797) (lf 1071946878650204196) (lf 1188989884648439812)) (node (lf 61026184060967) (lf 94568200896536) (lf 61026184060967) (lf 61026184060967)) (node (lf 1925323) (lf 698136016694919176) (lf 1925323) (lf 1925323)) (node (lf 16175145161) (lf 8707529810309797806088) (lf 16175145161) (lf 16175145161))) (node (node (lf 10537312403) (lf 3391851) (lf 9076626843361478115376) (lf 10537312403)) (node (lf 134702591025331) (lf 131953475846196) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 1130485979774369812) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 1153051256106614792) (lf 1974385) (lf 1974385))) (node (node (lf 101715094446217) (lf 16107462768) (lf 1098997064119550022) (lf 101715094446217)) (node (lf 864792845495992472) (lf 7896107267041817853976) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 1130522264866586662) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421687) (lf 828740401459822606) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12282290311) (lf 918841537910636588) (lf 12282290311) (lf 12282290311)) (node (lf 11806208975238779568176) (lf 7527091331768779194412) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843811) (lf 1062963871671484496) (lf 843811) (lf 843811)) (node (lf 141304224686305) (lf 792716002487304214) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 1153035863883120662) (lf 1204363)) (node (lf 12416589961) (lf 900827139937992756) (lf 12416589961) (lf 12416589961)) (node (lf 178127595175940) (lf 9298059828740921819182) (lf 178127595175940) (lf 178127595175940)) (node (lf 7852597349) (lf 1130533264412213352) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3522881) (lf 1153049058962374692) (lf 1155085)) (node (lf 1450033) (lf 117658213859356) (lf 1450033) (lf 1450033)) (node (lf 1062970472298815690) (lf 1044920334828765192) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057873101) (lf 1153011673687425032) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47832447049751) (lf 3424633) (lf 9076861030542101807152) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 123158724870216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 1130494776001740822) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419363561) (lf 7674638245168773726220) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 990895282651873428) (lf 1134996726496591896) (lf 1153040265822011472) (lf 990895282651873428)) (node (lf 2056347) (lf 7527055294175667142684) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 1130531061630828592) (lf 8389369933) (lf 8389369933)) (node (lf 7047159865) (lf 6125057704176870785044) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 8560036937906308562980) (lf 9463472261)) (node (lf 15772016811) (lf 1144021519950659638) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 7896071254737473241142) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 140754334629998) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707908) (lf 3490125) (lf 972868784883286054) (lf 918828892453707908)) (node (lf 12953460909) (lf 17046683678) (lf 12953460909) (lf 12953460909)) (node (lf 130856783577230) (lf 747682759690207244) (lf 130856783577230) (lf 130856783577230)) (node (lf 9298240007368016167084) (lf 8560117987306438590472) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 3441023) (lf 1153035866164822072) (lf 1253401)) (node (lf 7010591510958326464662) (lf 138554572243056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 1130494776941264932) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445818464106941382832) (lf 9003074034455920082956) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 319523) (lf 1134996726765027356) (lf 1153051261475323992) (lf 319523)) (node (lf 16980123837) (lf 864785690750451742) (lf 16980123837) (lf 16980123837)) (node (lf 8523604055) (lf 1130531062167699512) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675216444) (lf 936830091722801172) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 7674674287159932289060) (lf 4764917767)) (node (lf 130304007577741) (lf 1135019267223158860) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906121) (lf 8265105225299742343240) (lf 128107668906121) (lf 128107668906121)) (node (lf 1108016365787996326) (lf 639585918575034376) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 14161207443) (lf 3408225) (lf 9076861025044543668262) (lf 14161207443)) (node (lf 31339638579237) (lf 112161863598126) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948553) (lf 738675560569667598) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058031) (lf 1153035862943596552) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48932092846101) (lf 12215148598) (lf 1153055657374416952) (lf 48932092846101)) (node (lf 4362543129) (lf 6715425574329711493144) (lf 4362543129) (lf 4362543129)) (node (lf 14564270233) (lf 1130537657895387172) (lf 14564270233) (lf 14564270233)) (node (lf 16980549813) (lf 7969732108252646506510) (lf 16980549813) (lf 16980549813))) (node (node (lf 125906229502117) (lf 131954482479134) (lf 9076897093423981297774) (lf 125906229502117)) (node (lf 8523341871) (lf 1080969471201902622) (lf 8523341871) (lf 8523341871)) (node (lf 123709890961617) (lf 129752774836294) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304358887647) (lf 7674584207470803320854) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10268778631) (lf 3424567) (lf 7969930278730879074340) (lf 10268778631)) (node (lf 91277957943850287122169894) (lf 105563317338136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7315497035) (lf 698140414741495816) (lf 7315497035) (lf 7315497035)) (node (lf 109412288176133265261412394) (lf 675614715594063880) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10537345173) (lf 3309933) (lf 1044931877553094704) (lf 10537345173)) (node (lf 134702591025317) (lf 109963377180726) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443400341) (lf 792718756500865044) (lf 16443400341) (lf 16443400341)) (node (lf 62129856913489) (lf 1153055654153191432) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 972861642219094152) (lf 16913031292) (lf 1071984262045827142) (lf 972861642219094152)) (node (lf 417835) (lf 9298077831044803428376) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1130533259983028262) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 972855590743752718) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11879637157) (lf 1135001675037114412) (lf 11879637157) (lf 11879637157)) (node (lf 106115557171377) (lf 7527172396562072010796) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925349) (lf 1130538760359821392) (lf 1925349) (lf 1925349)) (node (lf 1157564759124345056) (lf 9076590800270807924758) (lf 1157564759124345056) (lf 1157564759124345056)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 8560117995003019984918) (lf 155653)) (node (lf 11879637129) (lf 864786796906020910) (lf 11879637129) (lf 11879637129)) (node (lf 9445602264933595545776) (lf 9371864818334892130348) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990887) (lf 1044953869060997208) (lf 1990887) (lf 1990887))) (node (node (lf 13490004101) (lf 3359035) (lf 9076734923155465437220) (lf 13490004101)) (node (lf 96218744414351) (lf 131951596797976) (lf 96218744414351) (lf 96218744414351)) (node (lf 7315628109) (lf 1130494775062216712) (lf 7315628109) (lf 7315628109)) (node (lf 9224444023324234301610) (lf 9076473698983914684424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537312389) (lf 3342703) (lf 8707800048277673082928) (lf 10537312389)) (node (lf 9002857885867424759956) (lf 138550679928886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 120960776290452) (lf 936833944576983060) (lf 120960776290452) (lf 120960776290452)) (node (lf 62129722499121) (lf 6789140486433576091660) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 237595) (lf 89620398456856) (lf 1099008059235991622) (lf 237595)) (node (lf 1548443) (lf 918820090991067164) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 140754334040102) (lf 1826971) (lf 1826971)) (node (lf 1144050110474928310) (lf 8707800029585975410702) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 9076843001849941131286) (lf 7158066364012550996100)) (node (lf 1044936280432230564) (lf 1080962877555081268) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1468220762355195910) (lf 7379562419573154644020) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7315693605) (lf 1130538761970434152) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 3260741) (lf 1153055656032239652) (lf 112710479093899)) (node (lf 1369129474381430828) (lf 11543085086) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040730827) (lf 1130534357481406472) (lf 16040730827) (lf 16040730827)) (node (lf 139104396091621) (lf 9002758780282980319240) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 100615582834823) (lf 3219847) (lf 1153055656837546032) (lf 100615582834823)) (node (lf 101717107957927) (lf 123158993305676) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 137998776188950) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303419347177) (lf 7969822179145682452492) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080612377) (lf 107212852936732) (lf 9003074071839315427408) (lf 2080612377)) (node (lf 4362575901) (lf 8265006121918684200988) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 1130537658700693552) (lf 16980386013) (lf 16980386013)) (node (lf 1693417238545760312) (lf 7969732111551181389844) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 6789194542823244169252) (lf 11074183301)) (node (lf 24741897609229) (lf 1144021520621748288) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047094345) (lf 8265042165009354391606) (lf 7047094345) (lf 7047094345)) (node (lf 7449927751) (lf 140754334695542) (lf 7449927751) (lf 7449927751))) (node (node (lf 1215997189164187654) (lf 3359063) (lf 140748629000230) (lf 1215997189164187654)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 137998105100300) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1062924286098456584) (lf 1957999) (lf 1957999))) (node (node (lf 1677910025) (lf 10939990040) (lf 9076770962947600744504) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 7379400274593406222360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 137999715713060) (lf 6510288921) (lf 6510288921)) (node (lf 16577880275) (lf 1153056753933271052) (lf 16577880275) (lf 16577880275))) (node (node (lf 1400995) (lf 95668450738206) (lf 1153056759033544792) (lf 1400995)) (node (lf 16980091053) (lf 864786790262095902) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 1130537659237564472) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131228) (lf 8560226080294565445652) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134610055) (lf 3522861) (lf 9002839860469435924516) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 1144037461594194016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044953874766045320) (lf 9372081006510169096264) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 13282160193960349040712) (lf 1152999579059339272) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10182836931263069331474) (lf 3342691) (lf 828759093157494832) (lf 10182836931263069331474)) (node (lf 64325255864357) (lf 139649654702126) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353737) (lf 936833944174329870) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485231) (lf 9076770936559321677832) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84628054252196339615170568) (lf 13691543628) (lf 1071971067906097222) (lf 84628054252196339615170568)) (node (lf 12953526455) (lf 9371765728147973521432) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 792724804284579878) (lf 761883) (lf 761883)) (node (lf 7986896983) (lf 1153011674090078222) (lf 7986896983) (lf 7986896983))) (node (node (lf 10847144912193109418018) (lf 783720904101576748) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819292335) (lf 8264925065921484406828) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714764496) (lf 138005084799046) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 9408965512754617893054) (lf 1153011674626949142) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 972859988790263830) (lf 1204357)) (node (lf 15637733513) (lf 1008901984982138926) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620096901296) (lf 7084369475098456277038) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925315) (lf 1130534362850115672) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3506491) (lf 8781623046772594769956) (lf 1006739467)) (node (lf 131403384938639) (lf 94568469331996) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 1130504670667014152) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722662989) (lf 6789140484234552836104) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1237015) (lf 3457393) (lf 8707836077074692112432) (lf 1237015)) (node (lf 1499191) (lf 117660629778496) (lf 1499191) (lf 1499191)) (node (lf 134155184308372) (lf 1062934734143586324) (lf 134155184308372) (lf 134155184308372)) (node (lf 13577312605488510795824) (lf 8781388846397831544844) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269899) (lf 810737553325326360) (lf 140753461166150) (lf 1269899)) (node (lf 1564827) (lf 7084324429206577840156) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 96767425691696) (lf 2056395) (lf 2056395)) (node (lf 7986913337) (lf 1153040261392826382) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483101701) (lf 3244303) (lf 1153052356557783062) (lf 2483101701)) (node (lf 1400875) (lf 878307492667850806) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9371810779537410097204) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 1130534364192292972) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835717) (lf 3211591) (lf 9002803832771928522790) (lf 112711552835717)) (node (lf 1369155863667154988) (lf 12885426206) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16040730767) (lf 1130538755527983112) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091565) (lf 7969786148149640167432) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782145159) (lf 3441021) (lf 1044936275599605816) (lf 118209782145159)) (node (lf 101717107859607) (lf 123159664394326) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 1062934734277804054) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507057660081) (lf 1044912086343794700) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6509813785) (lf 878297595318222876) (lf 8781695132953935151192) (lf 6509813785)) (node (lf 8389107765) (lf 8265042150715703230492) (lf 8389107765) (lf 8389107765)) (node (lf 1810589) (lf 140749300785200) (lf 1810589) (lf 1810589)) (node (lf 2072827) (lf 792714902975676436) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 8560081973902582349860) (lf 1543577607)) (node (lf 59926403915789) (lf 1008916280780783688) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028745) (lf 9298167919530025418806) (lf 7047028745) (lf 7047028745)) (node (lf 6912794663) (lf 7674476113383164837896) (lf 6912794663) (lf 6912794663))) (node (node (lf 95667109314694) (lf 3539287) (lf 8560262118987189125158) (lf 95667109314694)) (node (lf 12148170899) (lf 131952938975276) (lf 12148170899) (lf 12148170899)) (node (lf 1513271052884082760) (lf 1130531059214909452) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 110621361578709332567834670) (lf 140746615734280) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 48929945346057) (lf 1335326) (lf 9076843020541638803512) (lf 48929945346057)) (node (lf 3825655861) (lf 1008889885857398808) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 1044925283906158628) (lf 14564384969) (lf 14564384969)) (node (lf 8389566517) (lf 675618014128947214) (lf 8389566517) (lf 8389566517))) (node (node (lf 10773348923200854310916) (lf 107214597963806) (lf 9076897090125446414440) (lf 10773348923200854310916)) (node (lf 4362592303) (lf 918833285130780702) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 140754334187576) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 9076861015148939018260) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3211569) (lf 972867685371658276) (lf 1122313)) (node (lf 1433647) (lf 1144052854756982908) (lf 1433647) (lf 1433647)) (node (lf 1679563) (lf 9372081028500401651824) (lf 1679563) (lf 1679563)) (node (lf 132506789388489) (lf 666607516339306504) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 99516071190675) (lf 3309929) (lf 8707691961886615994416) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 112162266251316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761491) (lf 1071941932995690510) (lf 1761491) (lf 1761491)) (node (lf 16040911023) (lf 1153049057083326472) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715094462601) (lf 15033720928) (lf 1044953867785797702) (lf 101715094462601)) (node (lf 106115288703129) (lf 9298023787849274884120) (lf 106115288703129) (lf 106115288703129)) (node (lf 680011) (lf 137999849930790) (lf 680011) (lf 680011)) (node (lf 7986667575) (lf 7969786151448175050766) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282355879) (lf 819749701120606252) (lf 12282355879) (lf 12282355879)) (node (lf 4362592313) (lf 7527082324569524437036) (lf 4362592313) (lf 4362592313)) (node (lf 1153045214430691536) (lf 17181925446) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 141304358904033) (lf 9076545764274534137878) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 8560226081394077073430) (lf 1204359)) (node (lf 12416491657) (lf 1144009973803499566) (lf 12416491657) (lf 12416491657)) (node (lf 178127595208776) (lf 7379562416274619760686) (lf 178127595208776) (lf 178127595208776)) (node (lf 8929278100447367282850) (lf 140751984590875) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3408193) (lf 8707908128071660404772) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 105563585773596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301325) (lf 1130517864806744072) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792233005) (lf 8707601867903835865096) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447000599) (lf 3252619) (lf 1153040263674527792) (lf 47832447000599)) (node (lf 65424767508503) (lf 139650862661696) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 140754333892628) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419363565) (lf 6789149493632830849036) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 121506572181645) (lf 918841536568459288) (lf 8707836094666878156880) (lf 121506572181645)) (node (lf 2056371) (lf 6641611578635998052380) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 972874286937866288) (lf 6510321741) (lf 6510321741)) (node (lf 7852597337) (lf 1153052356020912142) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 747687702794911780) (lf 2483200005)) (node (lf 11611234443) (lf 1080963977066709046) (lf 11611234443) (lf 11611234443)) (node (lf 4899528713) (lf 9298167918430513791028) (lf 4899528713) (lf 4899528713)) (node (lf 15906676901) (lf 140754334613612) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891447050372) (lf 3342663) (lf 7969822193439333613606) (lf 918828891447050372)) (node (lf 12953460911) (lf 15033171998) (lf 12953460911) (lf 12953460911)) (node (lf 122059750981774) (lf 698139315498287116) (lf 122059750981774) (lf 122059750981774)) (node (lf 130307497500845) (lf 828737102924939272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7896026202252887867526) (lf 3359103) (lf 8560226100085774745656) (lf 7896026202252887867526)) (node (lf 135801968418967) (lf 131956428636256) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777753) (lf 1130538756467507222) (lf 1777753) (lf 1777753)) (node (lf 141303419117745) (lf 8707836057283482812428) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6510092317) (lf 918841536836894748) (lf 8781713147352444665944) (lf 6510092317)) (node (lf 12953559221) (lf 9298167905236374257692) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 936849887965347896) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 7674674278363839266836) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 9076590807967389319204) (lf 2617368583)) (node (lf 130303739125901) (lf 1144024269602144328) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668971721) (lf 9298239982621621616704) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 5460875831733246869512) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 3490139) (lf 9076770953051996094502) (lf 12013707411)) (node (lf 16308920467) (lf 100067235512366) (lf 16308920467) (lf 16308920467)) (node (lf 15101206733) (lf 1130538755796418572) (lf 15101206733) (lf 15101206733)) (node (lf 16175194347) (lf 8781587002582412951560) (lf 16175194347) (lf 16175194347))) (node (node (lf 5972893717) (lf 11678277678) (lf 1153051259327840312) (lf 5972893717)) (node (lf 35737953542169) (lf 7527046284777389129752) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441666201) (lf 1071946881670430756) (lf 119311441666201) (lf 119311441666201)) (node (lf 16443662517) (lf 6789140487533087719438) (lf 16443662517) (lf 16443662517))) (node (node (lf 15369347237) (lf 112163272884254) (lf 9076897092324469669996) (lf 15369347237)) (node (lf 4228309023) (lf 900825483422728222) (lf 4228309023) (lf 4228309023)) (node (lf 123710025179345) (lf 138003205521478) (lf 123710025179345) (lf 123710025179345)) (node (lf 14093884496544365527102) (lf 6493992586751244533782) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9740205143286557491204) (lf 3424565) (lf 1098968476817080356) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 95667712540696) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663115) (lf 1130481580922486792) (lf 1663115) (lf 1663115)) (node (lf 1080992019110461640) (lf 8781316786604770230280) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12147925139) (lf 3457387) (lf 1153022671488221232) (lf 12147925139)) (node (lf 99517816152213) (lf 138550545711156) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309182611) (lf 738675560972320788) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946281) (lf 9003083039456151584776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119307280490633) (lf 16107724912) (lf 1108004263508508742) (lf 119307280490633)) (node (lf 499763) (lf 8265042148516679974936) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 1044926383417786406) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 7969822180245194080270) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100617059360903) (lf 1008900885470511148) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115691389105) (lf 7379562415175108132908) (lf 106115691389105) (lf 106115691389105)) (node (lf 942187) (lf 1130533262801600592) (lf 942187) (lf 942187)) (node (lf 141304224686273) (lf 7674638250666331865110) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1335435) (lf 3211529) (lf 8560262110191096102934) (lf 1335435)) (node (lf 15637881009) (lf 918833290969448500) (lf 15637881009) (lf 15637881009)) (node (lf 178127595208708) (lf 9371846805035894243374) (lf 178127595208708) (lf 178127595208708)) (node (lf 860261) (lf 1071984265065775208) (lf 860261) (lf 860261))) (node (node (lf 24740957888523) (lf 3547567) (lf 9003074047650059616292) (lf 24740957888523)) (node (lf 35737416622125) (lf 123155772080156) (lf 35737416622125) (lf 35737416622125)) (node (lf 990906280989769868) (lf 1130531058946473992) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507057873069) (lf 6789149491433807593480) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 1153051258790969392) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855654) (lf 131954818023496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 792718756635082774) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192074449) (lf 7969786150348663422988) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 990895282651873420) (lf 1135014318682636312) (lf 8707908152260916215888) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 7379508363183486566428) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 1062946279485440048) (lf 6241755165) (lf 6241755165)) (node (lf 1693418338862825560) (lf 6493992585651732906004) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 8781397866791225835556) (lf 10000343173)) (node (lf 15771984011) (lf 900827140743299136) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745223) (lf 8265006136212335362102) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 1130538762775740532) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3178833) (lf 1044926379994955814) (lf 1171471)) (node (lf 16174686381) (lf 95669054717996) (lf 16174686381) (lf 16174686381)) (node (lf 130856783528078) (lf 792718755963994124) (lf 130856783528078) (lf 130856783528078)) (node (lf 8855504637150434525356) (lf 1153022668803866632) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910037) (lf 3473791) (lf 8560262128882793775160) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 139654083887216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 792723704772952100) (lf 5973401673) (lf 5973401673)) (node (lf 9445818463007429755056) (lf 9076861010750892507148) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 352291) (lf 1135014318951071772) (lf 9076870059731589120088) (lf 352291)) (node (lf 12685058221) (lf 918828887084204062) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 1062950677531951160) (lf 6376054815) (lf 6376054815)) (node (lf 14020088513050138345532) (lf 972858889278636052) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 7969822192339821985828) (lf 4765048839)) (node (lf 103915460010125) (lf 1135019269370642508) (lf 103915460010125) (lf 103915460010125)) (node (lf 127557846040777) (lf 8855401035659521736776) (lf 127557846040777) (lf 127557846040777)) (node (lf 1908841) (lf 7969633025762309292040) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 1153051258119880742) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 117659421818926) (lf 64325255864371) (lf 64325255864371)) (node (lf 16175079633) (lf 747682759824424974) (lf 16175079633) (lf 16175079633)) (node (lf 17114734831) (lf 8560262102494514708488) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410057) (lf 12886237248) (lf 1153056756886061112) (lf 3825410057)) (node (lf 11511056563710617616408) (lf 7084360455804573614104) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 123709622395033) (lf 1107975678689460260) (lf 123709622395033) (lf 123709622395033)) (node (lf 16443547829) (lf 8560027918612425900046) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412526040113556504708) (lf 138549404860446) (lf 1153056760509939822) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 1135012667535654942) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474265) (lf 138004547862598) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358887615) (lf 7969732112650693017622) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 110511187370119) (lf 3473719) (lf 8560226089090658467876) (lf 110511187370119)) (node (lf 91277957943850287122169870) (lf 109961363914776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167996941) (lf 1130485978969063432) (lf 5167996941) (lf 5167996941)) (node (lf 16040960235) (lf 7674521149379438624776) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 3162479) (lf 1107982273275805744) (lf 99516071190661)) (node (lf 134702591025301) (lf 112162400469046) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443482329) (lf 1130500273425743892) (lf 16443482329) (lf 16443482329)) (node (lf 62129856913457) (lf 1153056753664835592) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972878684850667668) (lf 17046986878) (lf 1099005860212703302) (lf 972878684850667668)) (node (lf 94905178124558540946620442) (lf 9371909843336049639448) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 1071947981182058534) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365782) (lf 1044913185855422478) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12416508069) (lf 1135014320024813612) (lf 12416508069) (lf 12416508069)) (node (lf 141300197728441) (lf 7896107278036934131756) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 140751448268880) (lf 1990885) (lf 1990885)) (node (lf 1157564759124345024) (lf 1153018271696814102) (lf 1157564759124345024) (lf 1157564759124345024)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3187075) (lf 9076626829067826954262) (lf 9518673074317735018500)) (node (lf 15637815463) (lf 900827139535339566) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620231151800) (lf 9372026947921477763116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1130531064315183192) (lf 1892547) (lf 1892547))) (node (node (lf 13490135177) (lf 3391803) (lf 1153035864822644772) (lf 13490135177)) (node (lf 131403384971407) (lf 138548666662936) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241755149) (lf 792718755695558664) (lf 6241755149) (lf 6241755149)) (node (lf 1941613) (lf 1153003977105915912) (lf 1941613) (lf 1941613))) (node (node (lf 12147990677) (lf 3375473) (lf 9002947953457562779696) (lf 12147990677)) (node (lf 9002839869819446395028) (lf 139650191573046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269854691476) (lf 1130522263658627092) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 62129454063665) (lf 738667309400621068) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 253979) (lf 107212584501272) (lf 1108015258624950342) (lf 253979)) (node (lf 2056381) (lf 1008892084880654364) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 828759098861748272) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 8560262105793049591822) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1089541) (lf 3178765) (lf 1153049058022850582) (lf 1089541)) (node (lf 1044931881714614408) (lf 1135006073083625524) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1468229558448218118) (lf 7527136372163099492404) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 958565) (lf 140753058881640) (lf 958565) (lf 958565))) (node (node (lf 112711552835723) (lf 3293509) (lf 6789194543922755797030) (lf 112711552835723)) (node (lf 11216124835161333678124) (lf 11677319198) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027415695) (lf 1098963530357309448) (lf 14027415695) (lf 14027415695)) (node (lf 132507057823949) (lf 1153012773199069192) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118207768879239) (lf 3375485) (lf 1153056756349190192) (lf 118207768879239)) (node (lf 135802102669491) (lf 131955086458956) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415255) (lf 972862741730230294) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856721) (lf 8707691942095406694412) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 4362330141) (lf 774708756574732316) (lf 9076861048134287851600) (lf 4362330141)) (node (lf 8389140541) (lf 8855301932278463594524) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 1107982273275625499) (lf 15101304989) (lf 15101304989)) (node (lf 1024123) (lf 8560027921910960783380) (lf 1024123) (lf 1024123)))) (node (node (node (lf 738671712145571973) (lf 3227941) (lf 792723699068698660) (lf 738671712145571973)) (node (lf 26941055082509) (lf 918844286085726280) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416009) (lf 9371846809433940754486) (lf 5436416009) (lf 5436416009)) (node (lf 7449927719) (lf 6051162634893771505672) (lf 7449927719) (lf 7449927719))) (node (node (lf 1215997190170861574) (lf 3408215) (lf 7969930279830390702118) (lf 1215997190170861574)) (node (lf 3691421747) (lf 112161729380396) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 936833944040112140) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929839) (lf 1071931485487415304) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3825410071) (lf 13087473688) (lf 1153040264211398712) (lf 3825410071)) (node (lf 1515577) (lf 8264843990133075312664) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 936838892849070116) (lf 5973286937) (lf 5973286937)) (node (lf 16577880243) (lf 6051198666989325418510) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466531) (lf 107214061027358) (lf 9076861061328427384936) (lf 1466531)) (node (lf 16980091037) (lf 1008901980485435422) (lf 16980091037) (lf 16980091037)) (node (lf 1827031) (lf 1107986671322202139) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345000124) (lf 8781587009179482718228) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 9076626836764408348708) (lf 11208351879)) (node (lf 8707655931444491223180) (lf 1135039058432458864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044953874766045320) (lf 9372026965513663807564) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 132506789404873) (lf 6051198663690790535176) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10182836929063844724740) (lf 3178857) (lf 7674674293757002055728) (lf 10182836929063844724740)) (node (lf 64325255864341) (lf 100067638165556) (lf 64325255864341) (lf 64325255864341)) (node (lf 1080987069898653896) (lf 1044920335231418382) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040943791) (lf 1153040260990173192) (lf 16040943791) (lf 16040943791))) (node (node (lf 84122774184073) (lf 13691805772) (lf 1098992666072973382) (lf 84122774184073)) (node (lf 106115288719513) (lf 7379562404179991855128) (lf 106115288719513) (lf 106115288719513)) (node (lf 778323) (lf 1130500274633703462) (lf 778323) (lf 778323)) (node (lf 8523800663) (lf 747675608167006222) (lf 8523800663) (lf 8523800663))) (node (node (lf 10847144907794593103878) (lf 878297596391964716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325175) (lf 9371729710346070769708) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942040) (lf 135250333057094) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304359002353) (lf 6494001593950499291158) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1044917583901933590) (lf 1335429)) (node (lf 12416589989) (lf 1080959579020197934) (lf 12416589989) (lf 12416589989)) (node (lf 1663171) (lf 7896026214343152943150) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1130537661385048152) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3522875) (lf 9002983975657512042532) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 95667980976156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 85221278531592) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 738665110377365512) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47830433718291) (lf 3482023) (lf 8781623053369664536624) (lf 47830433718291)) (node (lf 31339772796967) (lf 123158187999296) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1071941933398343700) (lf 1761367) (lf 1761367)) (node (lf 13577312605488242360368) (lf 9002749775282748817420) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1286173) (lf 819744752580083736) (lf 140753863868486) (lf 1286173)) (node (lf 2056383) (lf 7379472334386467536924) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 138000521019440) (lf 1663131) (lf 1663131)) (node (lf 7986815065) (lf 8707908115977032499214) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 73733) (lf 3195157) (lf 1153056754604359702) (lf 73733)) (node (lf 3154485291) (lf 900827140072210486) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 8265042163909842763828) (lf 5436416071) (lf 5436416071)) (node (lf 16443580645) (lf 1130537662727225452) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552966797) (lf 3227975) (lf 9076590809066900946982) (lf 112711552966797)) (node (lf 11879702701) (lf 13422362654) (lf 11879702701) (lf 11879702701)) (node (lf 16040681615) (lf 140747891343368) (lf 16040681615) (lf 16040681615)) (node (lf 132507057627309) (lf 8560081958509419560968) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 819738705199775878) (lf 3473789) (lf 1107986671322316856) (lf 819738705199775878)) (node (lf 135802102669479) (lf 131955757547606) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108004270019068054) (lf 1130534358420930582) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141303419314385) (lf 8560226075896518934540) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6510092319) (lf 819744752848519196) (lf 9003056061838852423768) (lf 6510092319)) (node (lf 4094009373) (lf 8855337961075482624028) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 140754334122032) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 7969786154746709934100) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 8707655926492527198244) (lf 2617319431)) (node (lf 90673421238059478307651620) (lf 1080973874818842696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333810761) (lf 7527172407557188288576) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 7969624018563054534664) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 3277145) (lf 8707836071577133973542) (lf 1204243)) (node (lf 16308936883) (lf 138550008840236) (lf 16308936883) (lf 16308936883)) (node (lf 1513271053890756680) (lf 1062934733606715404) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13503521126143666995246) (lf 7969930263337716285448) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 48932092846103) (lf 1597470) (lf 1153049060304551992) (lf 48932092846103)) (node (lf 35737953558553) (lf 6420241640352802766872) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564384921) (lf 1130531060825522212) (lf 14564384921) (lf 14564384921)) (node (lf 13724936101522781798452) (lf 9076473702282449567758) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10773348927598900822020) (lf 105564055535646) (lf 1153056760107286632) (lf 10773348927598900822020)) (node (lf 4362592287) (lf 1135006070465789982) (lf 4362592287) (lf 4362592287)) (node (lf 6510321745) (lf 114359611818054) (lf 6510321745) (lf 6510321745)) (node (lf 14093884496544902529118) (lf 1153052356423565332) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1188963496369373188) (lf 3244337) (lf 1044925280483328036) (lf 1188963496369373188)) (node (lf 26941189349415) (lf 85772107743256) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772262603) (lf 129752774959212) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 7674512142180183867400) (lf 16175145189) (lf 16175145189))) (node (node (lf 10268876947) (lf 3342697) (lf 8781478938181588418608) (lf 10268876947)) (node (lf 93091568025198314593337364) (lf 117659824472116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1990867) (lf 1130534357884059662) (lf 1990867) (lf 1990867)) (node (lf 17114718383) (lf 9003074032256896827400) (lf 17114718383) (lf 17114718383))) (node (node (lf 119307280507017) (lf 15033983072) (lf 1062968266563715142) (lf 119307280507017)) (node (lf 12416622745) (lf 9371810764144247308312) (lf 12416622745) (lf 12416622745)) (node (lf 1007691) (lf 936839992360697894) (lf 1007691) (lf 1007691)) (node (lf 69826975031351) (lf 9076590795872761413646) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11745419399) (lf 878307491996762156) (lf 11745419399) (lf 11745419399)) (node (lf 4362575921) (lf 8855247897879028072492) (lf 4362575921) (lf 4362575921)) (node (lf 843877) (lf 1044949473161969744) (lf 843877) (lf 843877)) (node (lf 141304358904001) (lf 1153012774138593302) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 8707800033984021921814) (lf 1335431)) (node (lf 15637880997) (lf 819754099167117364) (lf 15637880997) (lf 15637880997)) (node (lf 178125984563204) (lf 7896071250339426730030) (lf 178125984563204) (lf 178125984563204)) (node (lf 1876069) (lf 140754334449752) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3440961) (lf 9003056033251550101540) (lf 13624500363)) (node (lf 8781505959783715618958) (lf 109961632350236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 972862740790706184) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016382146554406048989228) (lf 8781388844198808289288) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47830836371475) (lf 3375481) (lf 1153049059767681072) (lf 47830836371475)) (node (lf 65424633258023) (lf 112163608428616) (lf 65424633258023) (lf 65424633258023)) (node (lf 47834326425623) (lf 738675561106538518) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192107217) (lf 7969741114352389636108) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 846763051944411276) (lf 1008913529116033048) (lf 8781623070961850581072) (lf 846763051944411276)) (node (lf 1400987) (lf 7084333436405832597532) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 1130522265537675312) (lf 8389402717) (lf 8389402717)) (node (lf 7852597305) (lf 1153056754067488782) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 172037) (lf 3490073) (lf 7674593222366639472676) (lf 172037)) (node (lf 15772000427) (lf 1135007172595253302) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 9298239976024551850036) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 1130537662861443182) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828892453707914) (lf 3391821) (lf 1153022670817132582) (lf 918828892453707914)) (node (lf 16174686383) (lf 16107044894) (lf 16174686383) (lf 16174686383)) (node (lf 130855844003982) (lf 698140415009931276) (lf 130855844003982) (lf 130855844003982)) (node (lf 139104127393965) (lf 7674674271766769500168) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386017198214) (lf 3383707) (lf 8707800052675719594040) (lf 963870386017198214)) (node (lf 135802505322663) (lf 138553498501216) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 140754333909014) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445818464107210014896) (lf 9002983962463372509196) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6510092313) (lf 1008913529384468508) (lf 9003074076237361938520) (lf 6510092313)) (node (lf 12953559213) (lf 783720896249823262) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 1130517868027969592) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347548) (lf 7969822183543728963604) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 1153018272636338212) (lf 4764852231)) (node (lf 97318390243469) (lf 1080976071694614604) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013001) (lf 7896125307828606435400) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 5534662808028219293704) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 3318163) (lf 1153040263003439142) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 105564793733166) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174948557) (lf 140747891376140) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090799) (lf 9002947931467330224136) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759285257) (lf 13087653934) (lf 1153052358839484472) (lf 31337759285257)) (node (lf 4362543157) (lf 9297933715856727310360) (lf 4362543157) (lf 4362543157)) (node (lf 15101272265) (lf 1130534359360454692) (lf 15101272265) (lf 15101272265)) (node (lf 16980549861) (lf 738668408912248846) (lf 16980549861) (lf 16980549861))) (node (node (lf 12148056197) (lf 123156241842206) (lf 1153055660864077932) (lf 12148056197)) (node (lf 8523341879) (lf 918839882200645662) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490649) (lf 127553751547974) (lf 141302345490649) (lf 141302345490649)) (node (lf 115457101795695841518534718) (lf 6789140491931134230550) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1188989885655097350) (lf 3359031) (lf 1107975676206039076) (lf 1188989885655097350)) (node (lf 25841409253391) (lf 98966247473176) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772246155) (lf 698139315229851656) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 6124994647185017716744) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657349) (lf 3195245) (lf 936845484885590064) (lf 86321931657349)) (node (lf 103916265447573) (lf 139650057355316) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449555) (lf 747682760227078164) (lf 16443449555) (lf 16443449555)) (node (lf 62129856946257) (lf 9076870015751124008968) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119309428007061) (lf 16912449571) (lf 140751984590918) (lf 119309428007061)) (node (lf 516147) (lf 8855337958876459368472) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 1130531060959739942) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 1153022669206519822) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 127005875364007) (lf 1080958479508570156) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197744825) (lf 8265006130714777223212) (lf 141300197744825) (lf 141300197744825)) (node (lf 13060808272824844976162) (lf 1130534362313244752) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 141304224555201) (lf 7969786155846221561878) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1597579) (lf 3227913) (lf 9076770944255903072278) (lf 1597579)) (node (lf 15637815433) (lf 963869287243235380) (lf 15637815433) (lf 15637815433)) (node (lf 56630687899719) (lf 9372026949020989390894) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258149) (lf 1130534363923857512) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3178821) (lf 9076861023945032040484) (lf 42334217805837)) (node (lf 62125695688749) (lf 131951865233436) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132620) (lf 1062934733338279944) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 747672309632122888) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84023517546404981246148614) (lf 3506553) (lf 9076870037741356564528) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 138551887888456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1130500273559961622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 9002803818478277361676) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8117414155484147122316) (lf 1144003925751349272) (lf 9003056057440805912656) (lf 8117414155484147122316)) (node (lf 1548349) (lf 7379517370382741323804) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 1071953478740197424) (lf 8389369885) (lf 8389369885)) (node (lf 1693418338862825528) (lf 6789140490831622602772) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 9002758795676143108132) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 918841539252813888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 9298023804341949300790) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 140753864188020) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603750411) (lf 3211601) (lf 1062940778772873254) (lf 25840603750411)) (node (lf 132504104607917) (lf 98967589650476) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 828747552983023628) (lf 1712209) (lf 1712209)) (node (lf 9298240007368015970476) (lf 936823494653034504) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13745439023113) (lf 3506559) (lf 8707836081472738623544) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 139654889193596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 828752501791981604) (lf 48934106505241) (lf 48934106505241)) (node (lf 1990771) (lf 1153051256375050252) (lf 1990771) (lf 1990771))) (node (node (lf 417827) (lf 1144021518205829148) (lf 1153052360986968152) (lf 417827)) (node (lf 12685058205) (lf 1008900880973791262) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 1130533261190987832) (lf 8523603999) (lf 8523603999)) (node (lf 114852565098911132447113276) (lf 1044916484390305812) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9597689991) (lf 3440941) (lf 8560118002699601379364) (lf 9597689991)) (node (lf 130303739076749) (lf 1008923977362178134) (lf 130303739076749) (lf 130303739076749)) (node (lf 118761216090248) (lf 8855446071655795523656) (lf 118761216090248) (lf 118761216090248)) (node (lf 7584161895) (lf 8781289765007005958152) (lf 7584161895) (lf 7584161895))) (node (node (lf 1220629) (lf 3514795) (lf 1153052357631524902) (lf 1220629)) (node (lf 29140480991253) (lf 123156980039726) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 792718756098211854) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735727) (lf 8707836055084459556872) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5972893705) (lf 13087801408) (lf 972891874627551302) (lf 5972893705)) (node (lf 106115288719541) (lf 7084369463003828371480) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905540248) (lf 1130538757407031332) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1135041812513980596) (lf 8781388847497343172622) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1368103) (lf 138551552344094) (lf 1153056760912593012) (lf 1368103)) (node (lf 12953575607) (lf 1144037459110920222) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474257) (lf 130852286480454) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881521099734106334) (lf 8560027923010472411158) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13490004103) (lf 3506487) (lf 8707800041680603316260) (lf 13490004103)) (node (lf 131403519221931) (lf 112160387203096) (lf 131403519221931) (lf 131403519221931)) (node (lf 7315529805) (lf 738675560167014408) (lf 7315529805) (lf 7315529805)) (node (lf 15906726091) (lf 7969669054559328321544) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268876933) (lf 3211631) (lf 140749300088880) (lf 10268876933)) (node (lf 134702322458773) (lf 117659958689846) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832836757) (lf 1130504671472320532) (lf 14832836757) (lf 14832836757)) (node (lf 62129856716849) (lf 9002677717688710758412) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972878684850667656) (lf 17047249022) (lf 1108013059601662022) (lf 972878684850667656)) (node (lf 1564861) (lf 774704900767727644) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 1130534359494672422) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365750) (lf 1062927584633339918) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 11208532105) (lf 1144008874291871788) (lf 11208532105) (lf 11208532105)) (node (lf 141300197728433) (lf 8265042159511796252716) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876163) (lf 140754334384208) (lf 1876163) (lf 1876163)) (node (lf 1157564759124213952) (lf 828744799506333718) (lf 1157564759124213952) (lf 1157564759124213952)))))) (node (node (node (node (node (lf 1106053) (lf 3195139) (lf 1153022669743390742) (lf 1106053)) (node (lf 12416508041) (lf 918829992434565166) (lf 12416508041) (lf 12416508041)) (node (lf 1153027620231151792) (lf 9372080991117006307372) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 1062968269717995608) (lf 1892515) (lf 1892515))) (node (node (lf 900803497552822404) (lf 3440955) (lf 8560262117887677497380) (lf 900803497552822404)) (node (lf 105015105872015) (lf 139648178307096) (lf 105015105872015) (lf 105015105872015)) (node (lf 7315496973) (lf 1130500272620437512) (lf 7315496973) (lf 7315496973)) (node (lf 62129722712141) (lf 6125057697579801018376) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12147925125) (lf 3408241) (lf 9076734929752535203888) (lf 12147925125)) (node (lf 9002857884217955877012) (lf 109964048269376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134154915823764) (lf 1044920335634071572) (lf 134154915823764) (lf 134154915823764)) (node (lf 13577312605488510992464) (lf 7674584201973245181964) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1286299) (lf 774708756306296856) (lf 140753326932038) (lf 1286299)) (node (lf 1564851) (lf 1134992876326076444) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 828759096714264624) (lf 2056403) (lf 2056403)) (node (lf 7986913385) (lf 9002983963562884136974) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 872488965) (lf 3244301) (lf 9076861016248450646038) (lf 872488965)) (node (lf 1044936280432230536) (lf 1144013272338382900) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12027736550504451858438) (lf 8265006135112823734324) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7852564517) (lf 140754334580840) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3342661) (lf 7674638259462424887334) (lf 95118293049477)) (node (lf 1369155862660497452) (lf 12080021534) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16040845521) (lf 1130537656016338952) (lf 16040845521) (lf 16040845521)) (node (lf 132507057823917) (lf 792708305905909768) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782161559) (lf 3391869) (lf 936849882932101176) (lf 118209782161559)) (node (lf 105015777091751) (lf 138552156323916) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568621101266) (lf 1044920335768289302) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 141303419347153) (lf 936825693676290060) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6509813789) (lf 878296495806578716) (lf 9076870055333542608976) (lf 6509813789)) (node (lf 4094074925) (lf 9298023790048298139676) (lf 4094074925) (lf 4094074925)) (node (lf 1810637) (lf 1107982275759226928) (lf 1810637) (lf 1810637)) (node (lf 1040507) (lf 9002749779680795328532) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3260709) (lf 7674638258362913259556) (lf 1105927)) (node (lf 59926672416805) (lf 918844288233209928) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047159881) (lf 8855401025763917086774) (lf 7047159881) (lf 7047159881)) (node (lf 7986798663) (lf 6493884492663606050824) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222795) (lf 3424599) (lf 8560226090190170095654) (lf 11745222795)) (node (lf 7717969971) (lf 117659287601196) (lf 7717969971) (lf 7717969971)) (node (lf 12396716473473078755400) (lf 972862741059141644) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574767) (lf 1098953083654291464) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5972893719) (lf 10940022812) (lf 8781695115361749106744) (lf 5972893719)) (node (lf 35737953558581) (lf 864774695634059288) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438467608) (lf 1130517866685792292) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9224480056519836713138) (lf 6051207674188580175886) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351717) (lf 98966985670686) (lf 1153051262549065832) (lf 1351717)) (node (lf 1564735) (lf 1144009971319816222) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 1130538758749208632) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513899808129212) (lf 8560262109091584475156) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 1153022670682914852) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 1135039060579942512) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 9372081008709192351820) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 6124985639985762959368) (lf 16175145191) (lf 16175145191))) (node (node (lf 10182836931263069331460) (lf 3211625) (lf 7969822198936891752496) (lf 10182836931263069331460)) (node (lf 64325524299813) (lf 105565196386356) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728595) (lf 1130531059349127182) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 8707908112678497615880) (lf 17114718439) (lf 17114718439))) (node (node (lf 101715094462613) (lf 14362632278) (lf 1107999865461932102) (lf 101715094462613)) (node (lf 12416639129) (lf 7527136356769936703512) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 1130504672680280102) (lf 778315) (lf 778315)) (node (lf 8523800631) (lf 1153012773601722382) (lf 8523800631) (lf 8523800631))) (node (node (lf 10847144912192639614982) (lf 810742501865848876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325167) (lf 7084360466799689891884) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942032) (lf 138005219033158) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304359002337) (lf 747680006213517334) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1107967979624644630) (lf 1597573)) (node (lf 11879620745) (lf 1080971124630487086) (lf 11879620745) (lf 11879620745)) (node (lf 1728707) (lf 8855256906177794457646) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1108004265991782488) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3350935) (lf 9076770951952484466724) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 98966515908636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871693) (lf 137997836664840) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930605) (lf 7674584199774221926408) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 30238650343447) (lf 3178869) (lf 9002983982254581809200) (lf 30238650343447)) (node (lf 31339772698647) (lf 131954281152576) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 1098963531162615828) (lf 65426915254343) (lf 65426915254343)) (node (lf 13577312604388730732592) (lf 9076536751577721241612) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1946329101) (lf 878307490654584856) (lf 140753998102598) (lf 1946329101)) (node (lf 1466539) (lf 7527046286976412385308) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 936845489918836784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7986815033) (lf 9076861011850404134926) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 6494001601647080685604) (lf 2483134469)) (node (lf 7181033515) (lf 963877534855512118) (lf 7181033515) (lf 7181033515)) (node (lf 5973286983) (lf 8855355988668131672116) (lf 5973286983) (lf 5973286983)) (node (lf 15638241445) (lf 1108015261108060268) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907278172292) (lf 3260743) (lf 1153018272770555942) (lf 774704907278172292)) (node (lf 106114751783085) (lf 13690830878) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845455) (lf 140754333794312) (lf 16040845455) (lf 16040845455)) (node (lf 139104127590605) (lf 9002803816279254106120) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963853893275631750) (lf 3506557) (lf 140749836959800) (lf 963853893275631750)) (node (lf 135802102669463) (lf 138552827412566) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568621101206) (lf 1130537656955863062) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 141303419314353) (lf 8707800028486463782924) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 4362313753) (lf 878307490923020316) (lf 9076843038133824847960) (lf 4362313753)) (node (lf 8389107757) (lf 9298059818845317169180) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 101165472202808) (lf 14832738461) (lf 14832738461)) (node (lf 2056435) (lf 9002803822876323872788) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 8781442902787499622436) (lf 4764803079)) (node (lf 90673421238059478307651596) (lf 1135017070347386952) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 9298059838636526469184) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 8707493781512778776584) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 3359067) (lf 8781623047872106397734) (lf 1543675923)) (node (lf 12282388627) (lf 139649520484396) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078755400) (lf 1062926486128656396) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13503584177088541540398) (lf 8560226073697495678984) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1677893641) (lf 11544059948) (lf 9003074058645175894072) (lf 1677893641)) (node (lf 4362543159) (lf 7084324427007554584600) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509769) (lf 1062939682415673380) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549875) (lf 6125057700878335901710) (lf 16980549875) (lf 16980549875))) (node (node (lf 12148121765) (lf 107215269134366) (lf 9076870070726705397868) (lf 12148121765)) (node (lf 8523358271) (lf 1144013269854748702) (lf 8523358271) (lf 8523358271)) (node (lf 6510288977) (lf 138002668585030) (lf 6510288977) (lf 6510288977)) (node (lf 14093884496544902529086) (lf 1153055654958497812) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 9740205143286557491204) (lf 3375413) (lf 1062939679261245476) (lf 9740205143286557491204)) (node (lf 26941189316623) (lf 10200793112) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 698134917183275016) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 7969660047360073564168) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626131) (lf 3359083) (lf 9002839867066505691184) (lf 99516339626131)) (node (lf 101716973740181) (lf 123157382692916) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728659) (lf 698140415546802196) (lf 1728659) (lf 1728659)) (node (lf 9372026984762366017710) (lf 9076861008551869251592) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 119309428007063) (lf 16107044899) (lf 1071975465952673862) (lf 119309428007063)) (node (lf 12953526425) (lf 7527172385566955733016) (lf 12953526425) (lf 12953526425)) (node (lf 614427) (lf 1130517866820010022) (lf 614427) (lf 614427)) (node (lf 140204310421719) (lf 1153018271159943182) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15503581351) (lf 918828892922937388) (lf 15503581351) (lf 15503581351)) (node (lf 4362543153) (lf 9297969755648862617644) (lf 4362543153) (lf 4362543153)) (node (lf 876645) (lf 1130531063778312272) (lf 876645) (lf 876645)) (node (lf 141304358772929) (lf 6789194535126662774806) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 9076734915458884042774) (lf 1597575)) (node (lf 15637717129) (lf 878307492533633076) (lf 15637717129) (lf 15637717129)) (node (lf 1459221259950292996) (lf 8265042160611307880494) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7315726437) (lf 1062977065811017832) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3473729) (lf 9076843009546522525732) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 112160655638556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 1130522262853320712) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091627) (lf 9002749773083725561864) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 30238650327047) (lf 3408249) (lf 9003074054247129382960) (lf 30238650327047)) (node (lf 65424633159703) (lf 117661166649416) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 747682760361295894) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192107185) (lf 6789194529629104635916) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 990878240020267148) (lf 1080953530968047640) (lf 9076770976141740277840) (lf 990878240020267148)) (node (lf 2056363) (lf 7379481341585722294300) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 1044931880975925296) (lf 6510321693) (lf 6510321693)) (node (lf 7852466233) (lf 8707538824106122330132) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 303109) (lf 3391773) (lf 7969741127546529169444) (lf 303109)) (node (lf 11745452171) (lf 1144014371850010678) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 7379562420672666271798) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099008067021611172) (lf 1130538762373087342) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 7527046286980775231620) (lf 3457357) (lf 936839987327451174) (lf 7527046286980775231620)) (node (lf 132504104607919) (lf 16912449566) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071978771065159822) (lf 738675560435449868) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9298240007368016167116) (lf 7969822176946659196936) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963870385950048390) (lf 3408255) (lf 9076734934150581715000) (lf 963870385950048390)) (node (lf 135801968320663) (lf 139653010145376) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 747687708499165220) (lf 6510288983) (lf 6510288983)) (node (lf 8892402629997261095088) (lf 9076770938758344933388) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 303139) (lf 1080971123422527516) (lf 9076861052532334362712) (lf 303139)) (node (lf 12953559197) (lf 810742494416699422) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 1130522266074546232) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050675347516) (lf 1153022669609173012) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 828752496087728164) (lf 2617434119)) (node (lf 130304007577765) (lf 1080976073842098252) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 8855355999663247949896) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 6051171642093026263048) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3375457) (lf 9076843010646034153510) (lf 12013723795)) (node (lf 1482805) (lf 109962840309806) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 698140415144149006) (lf 15101206729) (lf 15101206729)) (node (lf 16175194343) (lf 9076734907762302648328) (lf 16175194343) (lf 16175194343))) (node (node (lf 48929945329673) (lf 12080930868) (lf 9076897063737167347768) (lf 48929945329673)) (node (lf 3825639449) (lf 7379481339386699038744) (lf 3825639449) (lf 3825639449)) (node (lf 15101272217) (lf 1098968479434702884) (lf 15101272217) (lf 15101272217)) (node (lf 139104664461493) (lf 7674584203072756809742) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15369412773) (lf 123158389325854) (lf 1153056760375722092) (lf 15369412773)) (node (lf 4228243487) (lf 1008911876090232862) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 138004279394374) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358953199) (lf 738672806958759958) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1188989885655097348) (lf 3408183) (lf 140748494782500) (lf 1188989885655097348)) (node (lf 61026049777679) (lf 100065759117336) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 1130484879457419272) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 6789077433839769534472) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339658901) (lf 3244397) (lf 972874282441424944) (lf 99516339658901)) (node (lf 101716973625493) (lf 105565330604086) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564352149) (lf 1130494775867523092) (lf 14564352149) (lf 14564352149)) (node (lf 62129856946225) (lf 1153052355618258952) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 119309428007049) (lf 16912769148) (lf 1062977062656868422) (lf 119309428007049)) (node (lf 516139) (lf 9298059816646293913624) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 1062940781927301158) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 936826793187917838) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8486322024707295297670) (lf 1080971124496269356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744817) (lf 8855301941074556616748) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892581) (lf 1130537660848177232) (lf 1892581) (lf 1892581)) (node (lf 141303419248833) (lf 9002803823975835500566) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1335443) (lf 3260681) (lf 1153040261929697302) (lf 1335443)) (node (lf 15637880969) (lf 963877534721294388) (lf 15637880969) (lf 15637880969)) (node (lf 47833655336967) (lf 7084369478396991160372) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852630117) (lf 1130537662458789992) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797121270128132100) (lf 3195205) (lf 1153051257985663012) (lf 9887797121270128132100)) (node (lf 62126769446959) (lf 138548935098396) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062970472097464460) (lf 1130533257969762312) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639725) (lf 7674593206973476683784) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615582834835) (lf 3539321) (lf 1153052358302613552) (lf 100615582834835)) (node (lf 93696104703966975552176150) (lf 139651399532616) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511405016791359471638) (lf 1130504671606538262) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303419363537) (lf 1153018271025725452) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2080563215) (lf 1144021517937393688) (lf 9076843033735778336848) (lf 2080563215)) (node (lf 4362575925) (lf 7379562406379015110684) (lf 4362575925) (lf 4362575925)) (node (lf 1843421) (lf 1130534360165761072) (lf 1843421) (lf 1843421)) (node (lf 1693418338862694456) (lf 738671707447132180) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 9076545771971115532324) (lf 10000375941)) (node (lf 1417261) (lf 1008913531800387648) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 9371810780636921724982) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 140754334679156) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448981879698046982) (lf 3244369) (lf 1071947978161831974) (lf 9961448981879698046982)) (node (lf 16174817457) (lf 100067101294636) (lf 16174817457) (lf 16174817457)) (node (lf 53331750395977) (lf 1130504670935449612) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 972852292208869384) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31337759301653) (lf 3539327) (lf 8781623057767711047736) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 6420169582758764707864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 1130504672546062372) (lf 5973401625) (lf 5973401625)) (node (lf 16577896691) (lf 1153052355886694412) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351843) (lf 94568939094046) (lf 9076897081329353392216) (lf 1351843)) (node (lf 16980091061) (lf 810743593928343582) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 1071957876786708536) (lf 15101321431) (lf 15101321431)) (node (lf 141304224719085) (lf 1062930883168223252) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 8707691955289546227748) (lf 10134560903)) (node (lf 130304812884109) (lf 1135024764781297750) (lf 130304812884109) (lf 130304812884109)) (node (lf 127557309112456) (lf 9298167929425630068808) (lf 127557309112456) (lf 127557309112456)) (node (lf 7584161893) (lf 9002650693891923230728) (lf 7584161893) (lf 7584161893))) (node (node (lf 29139004497941) (lf 3162467) (lf 9076897053841562697766) (lf 29139004497941)) (node (lf 64324987412517) (lf 131953073193006) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178579145) (lf 1130504671069667342) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 8781623031379431981064) (lf 16175194287) (lf 16175194287))) (node (node (lf 5973155865) (lf 13423108168) (lf 1044949469739221062) (lf 5973155865)) (node (lf 12416639157) (lf 7379517368183718068248) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 140748495478820) (lf 778333) (lf 778333)) (node (lf 2023543) (lf 9002749776382260445198) (lf 2023543) (lf 2023543))) (node (node (lf 56628540203047) (lf 139648916504606) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575599) (lf 7084333445201925619756) (lf 12953575599) (lf 12953575599)) (node (lf 141302345441489) (lf 138004682096710) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445881521099733975230) (lf 8781388851895389683734) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10268778629) (lf 3522871) (lf 8781587017975575740452) (lf 10268778629)) (node (lf 97318524477583) (lf 117657945423896) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448781) (lf 1130493675550572552) (lf 5436448781) (lf 5436448781)) (node (lf 15906726059) (lf 8707538817509052563464) (lf 15906726059) (lf 15906726059))) (node (node (lf 12147957909) (lf 3244399) (lf 7969930285327948841008) (lf 12147957909)) (node (lf 6936804533563976614036) (lf 123157516910646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443449493) (lf 85222083837972) (lf 16443449493) (lf 16443449493)) (node (lf 62129722695761) (lf 9076473701182937939980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972878684850651272) (lf 734172511369134104) (lf 140753058463814) (lf 972878684850651272)) (node (lf 1548467) (lf 783712100156686364) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1130537658029604902) (lf 1827019) (lf 1827019)) (node (lf 1144050111280234678) (lf 140747018387470) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 15637733541) (lf 810743601377476654) (lf 15637733541) (lf 15637733541)) (node (lf 141300197695665) (lf 8855337969871575646252) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876131) (lf 1044953867785797659) (lf 1876131) (lf 1876131)) (node (lf 1157564758318907584) (lf 7674674279463350894614) (lf 1157564758318907584) (lf 1157564758318907584)))))))
set_option maxRecDepth 524288 in
private def p40375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24464808910a5fb0b241cd52fb8f161e2489d52f987060e5413052f78382195430952f58372050c18b806d25e7079c978d20710314b6e21c92daa5df170425952ed80e2210e4218923103521b6489886ca5d7334c0c78d10a5d3198c0f292e7a40e2392972c92110d14b6e96792db00e14b8e5c088baa5c3109496fc07125bb22a496dc92110314b662278437191d4b5e118828ca5ab1bb406584b2a5a72c3c54e81a515694b460cf8aaca59f06e442688a903ce1dac21352cd953a069c55a52bf86a20d6461b41c98c621c4c3df86b703924afa965c3cb07e14b2649589198f3e20464088918a58f16543da4b81924222a2407c57b0b1a126a3dbc1b703951d065cf8b8103522d0a247c7a50f6d0bc602f808684bf29bc0d28a7883931d043ec87ad05e218c438987bf0d6e1ae48f3823f08ee1a1412c80ab04ba123c052849704be072427ac4f50b1d07260c481c90c1e18444078022a4270174259480f8fb61f5c3ec9213101e01e4110822506da0dbc922855b10011ed63d287b4924f29fc53b811914dd203e3a9880f0446088422c9244901f16241c8880f044a017c49383430fde0dc2909c0650965249e02f807d0a621572407c34509fe062429987490cb6491410f87a30aaa152c48b8801101e0d8c493813124264ae45428cef99de31e409d8c7499df053c0a18ceea5731e941d587b6a42729d455381ab15dd07261c887d70eba13fc16b82ff25720da41af88010a9215540e48d078c9a19ca0e4c189026207247108d071a4e04ec53f876b14ed07269098d451a06186c01a81b703924b1692b841aa4274b1467c8d1b088604ec9098b64a58b1c145418b0f258706a455a52b98aae0dac400474185e21c4c31887bf0d721adc3fd87f90baa176c3a0818903160e2c2c6849b04b202ac95c91ef0eb94ae6301860f0c221bbc01192b5819212ca3a0c7bf0e261fe42ed85d50ff64a043188259091e1d043ae84f50b1e0e348f747418f5e4ad2178c7130c621efc35b82f10ff2168495c42f18c621c4c3df86b70d72479c3ec87db05e206241c1857b0b1216342f1849b1002096405584010e82140c960c36f02111d061c184010b1215ec17d850285e31f6c3ec87ad0e2618c43df86b90d6e4b0412c848f092e094c12f85e30b1e0e6c400874108020bc43ae52c18c621c4c3df86b7257f169c95d52bd8c36110c20b52bb88d6126a95cc7f9256f17042f152b58e82163a959c2e10c3a00cc0e652b18462024c06540b98eb21f1205ac0b5001202e2957c5a709354ab63d685c70eee1f7a955c7550e9e184a954c7a70eca1f32953c3af0d261eea3e3c7ad07c2170c3f787df0ca60ee42d187c70cf6102a951c5c325454a9611882af05254a8e3d687ef25430f843f0529f8b5a1f1a205c7ab0f8a1f1c39f86310c251026205837d081120260028809100d4a76048848d01654a6e8f988d6a4770abc91d529987ce1f8a94bc61d03954a56275852aa5270cdc941428381260a0c065529185a20e6a86bd29121961e4486b52918f321e3c869528f85920cea946c89f08314a2e06881328fc71eb43f1488192022202944c4eb0b1d4a1e2d3858e99db239447dc92111f533ae6768ceb0b1d229646a88a4a50b248c42152838e7e1e02425c0d307352036406884a812f062c04b48cd92022332940c5a108d6134c24d527f83a2008a93ec579073549ee0e081f6a4f30344096527789ba178a41cc5a5107149d61e08198a4e7040c0788022a4e303b407e8022a4df18243ae526d84620a4a0ccc5ab033149ae2d38502a4d30dbc933c3b50572100292dc18724b549963d685c90dda1f82931c8a1104f244c41352618772101a92cc18724b120be480882e91ef244c47b525f8f561f1a92ec923113d230e49a88c290b724a442d48c991ba2322463c811118d494e0c39252a4b716bc92cc3b70335495e45288d51091479e2d791e6a4a716c49295255913e248c4735253878a066a928c74b07561ee2927c67b0d7148e61599238a49b24cc385524b84620a3a924c64f0ce5491e11886b303a6098a922c62d0eba180c33952438bee1df2920c6530ef924ce49989351209242e90e868f125a1c2c409c813121548761d6921ca47f47cc492523d926e47dc917523b876a1002917c3a9245d48e61b78400a3db0dac8f65237871e0a5a91ac1c3038a0e6a919c23104cd486e90d8b1aa4631eac1e186b50f9148363d2920ca45f1e942ce874b0f7148b61e49210906f24a441b522ba42e0fc2914c3bb04620ab40e79227092a098a913c1cf07760982912c89310e324a44385223881a103c2c7495f92c2257c0115221858a0bb290fc68f049d48762ce868f0f75486e1508ac2a4331e941aa874b07e21edc90bd1f7112548561de80f723c5484e53d81af15294846162831ca41f0d9c0be520d8b3a1ee2905c0ff02fd482642092079242213244cc93f07e2205e40b889891bf201446f85f4a40b0d9c901c079024605f2900c27b1276219e4868866a3ff0f9c1ef87fa90cb24d443251fd81a2008a8fdc4eb0a0947e648391f79252249a41dc935107547d649e883f91ba20fa8f9c935126547c61bf833aa3df0da48f6c3b3080147ae1dd8262a3d324cc49a8890a3cf061c05688398782066a40ac815107147961e285b10333061c07c8198a3c7061c0cc51e1810a05fa8efc4710961) (ReplayFast.packedGroup 6 0x882441c93511060deaa04d07b04164f42250c5a709414f465ab84331d1d14be067852ea76706e4137807525e207825abd3d120f62d5c10f93b2a78b0f843f68406a76741ec9e88b571d1e502481a90690c964ecc9e280631eae011c9e693a6a85741fc33b907ca74f06e49d353b39d1e3f640a18e8f005a011c0398823111e22cc9d954298e7e1dea9d9c04720d250249d95425a10641fc9d7877ea81308245abd42500f2018482c805f1fb20174a049079029a01f45ab540980f2018402e805f1fb2416422c814516af40d482c8fd9061e3d5c5af821d208e09bca048b56a84b41a47479059008e50940339035005a056c9cd5425a0b23f640a4802d008e509403754278c5619ec38886baa84b011c40d88231246223c44f88b30832508e2f68424a8430c3c9da541fa5a23d5aa0ec173283700ec04354198f020c2c9ccc05b27324ed2285c14516bd141e28385750a154fde02d93f6a7334e6442b53ff876a09829e8d3d11d1e41ec10f93fea82f04ec7d05415884e502e2868130a7ff4ffc82c940b08b2057c83c540ba0b204e4043835106b20d5c01d940b15f1504e2129411818620ac456540f8b0a15fc293540d952a2c1c1db8194a8172ba458382c907660bfaa04d34707c60e3c1465407884e4a3445553ffa7fe41a29ecc89f1246016c9ec54038f16420a9ffc20b27fe500c7ec540583ca0aa4972d2e51099500e81a864b00b606e482c821d208e500c22c90790f221e5c841908521021cfca0293b503ca0c2c138932b20fd5016325805b26fd500e10e904720b20fbc53d816d20f22c1c3c887970812420c840864f0c5a1cfc33987ed0efa049c3bd540187020a329ffd0350c96016c82c830f276a215c44788b3084e144483c8459206a4164187810b043a411c1f78b0715f24ff61ee833906fe10029d4d3a920fd4fee18781e6a7f3161429353e989fe4fa217ac525065e04c2177c2f505de0e6a9fbd397271a4c4a9cdd39b00e54c4e0dc9312a7eb19dc34a53f38a1a1dfa9f8c6050c0e008a9f7c31726ea4ed49c6d38d11614fb6325830b065e4ed47ec88570a22223c4598426a77f4efc03953eb8c8610929efc1eb0efd4f469ef93d0a7d3189484053e7a5ba01d29f2c04f08494f8e0279396866b17243f1433186620cd41cd53e18bda4c5a9efd0690bda4eea368c15d00e917ce2f986d0a7bb248c47085f4a51b248c94653db829e3e829ecc8ab26054f5e0dc804d2627192498940778cf61aea03ac075000201da9eac16725154f4e11f86baa7a34f1c83453cf8c964c5a9e6c84d2757248440c93aaa78f013c9e353cba77e01c29e4c04d278f4efc9d553c58436411a9e1c02d27014f0603a93bf9036248c44f93bd805a1062364c6f70d914eee0169316a7730fbc1ad53b78c8e4c5a9dac1b90c96079a9d9d30320694ec683f93af8fae42129d6c50d08454eae0168070a5e706e40a4830f25e601d29d4c71921094e9e13781e4a74b06e432581e7084e4e8e18593a18a1a1e029cfc7d70c9606e4995877f0c121434377842704d64e76458938d03c94e6e4119399911e22cc98153978c8e143c213538ba6fe4e2a9cad28321014e4e92e88aaa723086482c537fa6fe215a9c7c77f0f02194c951538d91aa2152402c80511394e2e0dc81e726f20794185908304d6194c3eb9389a6564e1e30486eea70b2e04472538384e207929c0c62508314dfe44788b3084914be17280e48a5b14b42be852ea6fb153494a537780b210c428c937526ee04729bdc04b023a000c0395379862e4d9a9bbc309115d2dc60a5851116e14dd63238519084d4dce475882180e60d0646a8820867f0cfc1c38340a6e300e499d52b3836e4aca9b3c1b926cd02fe0dc826f03ca02fc9b7c8511057244c415536d8016001c096536b800e04ba9b4c1b903ca4bc403953678c82015c0f349018372033c09f830f03ce20ce08e885306132404419430586120dfc18253658b8a149a9b1c59f26c316fc2f1535f81f216ac282535d89b64d6e2e085e6a6b31374360526587ce499209ac3a5073e0e845f74131826a004c098535788d612ca360c59f0aaa178a35ec6c10bf21af29aac92d10bf243442f48639262487c44d8862a6a70cdc1978222a6a316ac0cb534f8cf61bba9a6c08d015d0ca639f875c864b0ca4192839aa697167c2f153498d8612c29a3c3e306714d1630880228337061c0cd5343911e23b29a0c80511c9072e0db802f0496072a0cdc5ab03353e0e39f932a9ed33da47c187011f014cfe04680caa67b17142c7533b811a02ca99cc7ad0f561ff23c1d23507361d1416a477f8efe180c3c1533781e24c9a0fbc65703ed4a961ef92a4a66b15cc2bb84b0a667167c95b45eb8572101a2f4c5eb0ae617a2998c93f111b0dec44d888ca65f0c74996c93910f3246c43c4b638ed61d945b1532b8ca61f5c3be532989e616ac0788504a64f16ac8f153258efa1dec19b8528a6470cbc2945321830e066a3edc7db263f0f7c377531d811a02c2119c1c30466008a98dca6f14da069c5405319830e062c0585317809e4b82960d1ef25814c5604880b0a6270c440f3531184de2b52987c3df08014c36027802b25c14c2e40c8805900a4c264548424a60f13b43a35305802a184a981c64b084946fe8df87950f26450a8dfd1570f3246fa980c05b084d4bfe026805b1d8d)) (q (ReplayFast.packedGroup 6 0x4fc834863f01123f646a2903503721e3c841937f03ce0c2c29281571eaf05b40984d4581123f6482c813f100f4d0c0ab8203027e196c29293530cae4e52044d0591f42055c403903500c241a46a280891eae248e0cf8a6e8113055c7d09059100e40d410190470382033c09f863f0111227e9c28662900f04fc9fd884f1246227c0fbc61b006a1062044c61b006a0224403908303ee0a2c83f86fb1d1f198c4a0d28d11cd201e1899376811304fc31f81eb0196022421288ab1246201c4a080049a8b416409f90690c7e055c6a28203206a4dfc9fd4d4582ae021482c813f20d2196c823822307de3514a0f854d1d1d3c1e2c285309d1f055c0428e8f267e07bc9ca9083062614646204e8f83d64cfa6a2cfa11a8a3c1c0c7940c906311ac25841579d1e04fc22580e182ae143407090791d1e04fc418906882af50fc07090791d1e04fc3c6879321064204842873f288240d4320804d28863f64197932b20fe41a49ce8f5700c64f540ab5443827e1e3484187932102510481a804d0296502409f9441206a1904411888f11664f0483454418cae0cb4941543f81c24a2e9459078a87b4e1c3bd54338c364ef2a15c1b903cd4fee0dc864127f54f9e18582f5a6fe4ed2070d06927ce0bd48418e8f009e04fc31f80e1208e1e1c8408201206a4b3c49088192866053c27f8fa085eb41a4a1582f527cd4e760dc93eb04ee4e72a15d0691fb23a3c0a1942aa86701d4747542b9d1e013c5b8888f10465022a0ac7d70ef550260168072a7cf4164747804f16e2223c41193db82b601d29e8c7cb0efd4ebe03381c1066e07da9cac13f0f2a4e525b8c8b3027e059e31f842481c33a3c07081670a1a2dc483453ab8bde198a945d3ab027d2dc609f8451106318fc027842702ba20c25abc0c70045059e09f8e8f01c214cc14c865b20d2118c9d78225009e04fc31f845102ce055e7d0815716ad059e09f845102ce2dc47ec806706564a2a0b3c04f027e18fc228813902ce20c47ec93c18a22109a9d7c13f01c24eae3cc9058a70706e49c153a98c824e9a9a1c78f210541ee30d863b0df6198a070c0e120f122a633e858e81c30a6409f865b045203847ec82251d1e22a48344b5790621092454c04f027e10fc31f832b00ce2d5c83d850d084e4eac454507b82de04cc06893da96af013c09f843f0c7e0cac0b7883128290386747814301c1046e318867b0f7e1ada070c0e108563a3c0258299027e196c114822520d218fc4189375084e420c2868657065a046a30cc8232686198a070ce8f053204fc32d8229044a0384185861920d123b69a1882291c71bb494c4619809604fc31f843f10624dd421390830a1a195c08dd2830efe420430c811b1f4200a40398823111e421447687d70cc61bec83f4831827e10fc9f3482d8e02198a08dc13f087e4fa49e040e1a0d22d5c7d080cf0052012c09f843f11c601cc1b783671036206461b8923124220b4418811b034a03825abc17511c641a2480c4ff2101238e025813f087e2d7c196908327ce4dd22fac8570bea223c47144f789ee163a470c057120119d62d38504827f41eca048e8f043e41a409f94091d1e018481a864b00be3f64023907b20b2508442b888f116619d432794328ceb238433a904691c35024747821d20f519d609f94091d1e018481a805f1fb24164834864b008e508442b888f116650cc09f804720d25024747805f1fb2018481a942110ae223c48188b300ba3d5c137864b20f619d4315907d11c241fc9d785fb28721dea470c6770dee1b3233ac13f28123a3c023906900be3f6403090352842215c4478903109e248c470805d1eae09bc32581b9002a005c5ab842b20f619cc33a873d0e7e420431285f5210a1c64391942a8ceb1bc430986750d9a4ea247ac92311e912e6235858e896b12d42bf84b8827f41a49e8813ea877030c414c921105123fe48988fea7a341ec10f93d0a86f0924310848727e950b697282a685eb05bc17a4833862e146441993b4827f41a409f8b57085e41e2a02c1b9280904fe834907b027e502410e8e8ea81341a42198b56a8071b3442b888f120521364268921103201b209fd409285a3a3c5ab842b283a41eca1b862d210204fca04942d1d1e41645ab842b280605b4292855d0b3e1424277812ea86f5024a168e8f16ae10aca0e9409285a3a3c09f816d206a416402d8b57085641eca1b90832626215c44788b3010e002c325805b025e50e62868428a86f05b432785250ce615742cf94370e7e1d0c28454378ef650d63f58d478b86179a09fd409285a3a3c81a905900b62d5c215907b1fb250844278923105a351c09f941d1f4114be0cf80c4827f18b4840813f006a14ba6a3d409206a016c82c8fd92842215c44788b30c96351ca19d083286314642144d47a81240d402d9059208e3f64a10884d124221a45ab842b20f6193c3398d471eae09bc37883ef0551351e7ec9059281250b47478b57085641ec81a904700b65084426892110d2193c339941d1f4204fc06786f1109e248c41688070372351c01a80090072001478380cb01c209ac04d82a69a8f41ec3279409206a016c82c8fd92842213c491882d100e192c0dc8fa1120200d4067850d000a02247ec80cf20b204fc6a38d4501ca0b94840873f09f61e043bd83e5067207141678023285f1724911542d80d6) (q (ReplayFast.packedGroup 6 0x3d16044844d27163d147d1c5cf02a63e8a94fc16b253d4dbe05e85770112113410c929fa53e416a062c05304de07949b780c4a73b41943c6905ca72b4e3483e539188fe4af29c5c8071eb241249839036a6ff015498352fba5f64162974c63f0e0a4ba29b4c7910f32425a9b1c57d0b0a12ca7ccc3e306753d164038f9b1e8a4c1c7cc53518fee1022992c5a5032d4c26061936f03c91136226906b086e421a983d0590c964c0e13792fb9166507c0f252f5888210b483540bd80be02f404352e9884a22b445f92db899a172c2ae52cfa08a1c1483652ad8aba4aa62cf935aa52f17049ab4b69a8562d2e1858130968b2da45a581a516893e8e29980890aee11345b940bd868a02240b680bd1f463d6482483ef252e082c84384b520d61c1421b80550c7e2c6c2128b07170210244728713105a422294bd049206e09bc029906b0c96079442a88b1085a109205ec0bd02da017c044821d04064a5c7ac9087206e014c32092a928560c2c09b52a98c82014c42a88b120d610dc21252978112173c94b52a78ae6140a05ec16d068a017c044811f017a3e8c82483ef254e082c84384b520d61c1432a843716361b7c93d52a7a0923d640448223206e09bc02984b520d6193432594050de21c0c84492a18c5619ca94bc57716321136226843520d93e8e04485cf0aee2cac29d8b18817b03340b2816d0112087410180bd1f463e942e78443252d02f604492a1210e40dc7ac81b900a619042218035155a41ac82c937f1156079405e8808a54302242e792a1086a4a5a950c79920d94a7e2e78b18a52f2c642bbd2b70b8215da928c653273d491e02d93a4a477192496d52318cae4c92916c04b25e902fe02980bea43f01349b4490b8f4a242a90ec64125d120b630b882ca10b194ca1e49358c864e72419c05b1065072633d81c892530ebc90f49218dee50da48dc04d274d244e02d93ee921b016ca1048f38f0e4bea478c1b7252d23be3d292a681731eac05c47c78f8e4a8a46ec5b925511ef63d287bc839b06dc0e641918306064246dc347245906860c281a083d306e40f441e1837207820f2c1b903c9078e0dc81e28f9f1e9c3e747d58f4e1f523e8c7a70fa11f363d387cc91ab0ab492348d38f4a487244dc7a524a11ee63d287b88f771e943dd47d38f4e1f4a43fc89b10fd222e46e888a9173237446d488f91ba22e241ac8dd1069208e44788229017235440548b191aa22c2468c90d11a122de48688b690e7246c43948cf9252233a444c9291111200e4948802916b24a445a4679926a19e22b8c9350ae121d649a8874917f244c45f40059242001233cc8ef0cf123464798678919f23c433c4571919e15c2445c8d30ae12226468857086f7222c1bd4887910e0dea442c88906f5200e442837a800b200c002480b90160012841c18726a1420602a93eaa0ff15249b1507d80b64ed283cc43d27c541a63d793068397188c0e5505980b64c0a823c7ab253d40d61ef923a9fb31eb4950428380ca0a0a41cc1871071036e0c480da8e8f1ebc3a3423d838608f23eec7ad0fb91f7e3d687de8fc31eb43f04195830e06520cbc187032d06760c3819c83b706fc0ed46838f621a0a3e2c7ab0f891f0e3d587c285ab071416a47c98f561f227d0c3b12419238e2e488e29a8b0f9495649018b5a48c2403c05500b63d3a17ac38f07120cea0abcaa10ece2a42044d0690112016c81a82f502ae081c403485789d6149a403c80720b117be005812e85eb3f64044805920d109a6239858e84cb09941c08268827f022c0614089827e41a4218885720d2055c09f808920b20bd483c878d0f26420c8409085040e0cbc39f85ef20690bd6044905902ae4e5442b808920b250347d08d45027e41a431f82f521061e1c8429081006a240481a92e9259e41fc490889d11ca105c416866308ee41f4378811a96e319ec35b490181124c2217acd450112416442b813f20d218fc0ab82070a4a0cbc81a877f25d24ec2044c857011204fc834863f06a2201c17a9034900f04fc3cc880720f1215e0448fd9282e215c8238b71120241e25b8c157027e1e649c8490190ae411c0ab89012721215e834813f08623f6409f93d1206a186c834813f011218fc5b8888f10ae4ed4089842711622354475938b21094f460ab93d1027e1e644809078a6134c2482c53778ae615de2bb84b29a8b186c09f4089a0d2055c09f808920f210ec3cc878d0f2641648419081210a081c39f903527da17ba044d069027e10c404493e902ae41a49bb903512024164a068fd9210a351449088e5272a4e2e09f863f25d2198c83f86f12715507e4478856a82b1f5c3bf540d82ae04fc02f84ff21021e1c841832f0a4a4f529bbc15726ee4f461039058a6ef0224480c13f0f2a2402481c30b0a1a04ca365c323073517be0ab813f265641fc9ca81b90c7e1bec13892e903ca17bc42b888f1166240c21393770d950226834813f086202229cac219208d4dde28693d0a6870174043408981124d0c81a937720d14e163299414a5d306e49745377a6ee3e82974c2710df64ba29bbc13f0c7e186c01a940702ae086482381b9027e18fc2869377276a0794185876b04e250928efc67b23bd4dde09f863f26fd4d0e0449309840e055a945c63f26810226044928a9a8b04fc31f930883cf194c33d8612811304fc834843120b2) (ReplayFast.packedGroup 6 0x168c3e14f0f80ae4fea403c2fb0a0107de05e842b03ee116410e8669043e201c81890370f2e1e4481e903f1fa24102403c8071ea63d647aa87970f223d7c7b0873f2831201e029880720d64c1c8244807900e4dfc82b87970f2241cc7eb8f0e900f411482193f70f2e3e7478741f7817a10ac0fb88071eb640e4825937f20d93d3e2cf8502900f07dc05e842b0112201c81d8f4f1ea2015c32087051eaa244c7b0861b26de48744728f5d240e4d9c18594151ec540ee04480bd03ee201c2158051207640bc8198fdf8e0a3f7a81dc0bd085602243208f0b00a210ac8228913126a4e64787904f0616505482a4fd7a0ee3f467ed84b4900f07dc05e842b01123f447a78f511eaa190438288071fad3f4604480bd03ee10aca1f8fd1205e40cc7f1c70500aa3f7e31f8fd7884a3e7e5c08f9e9fab150c29b8a7e9fa30224042805316961904215942b2732481c9678f9f91ca4dba7cec053208a414482a89351e233f6c8274f0f80a641d498390529e174ea438292e696d31be4382904f20a641447ed905483ef02f4215821903ee2da481c905d28ba41b25b4c1f7043202f42158b691e9e3d4c18793991ea92da60fb80bd01122da4785863f20653c2e10c90310c360144215878f0f2a40fc81e90410e7e40cc9c2903b1e0b109437c889e96d3014410c842b16d2415c489893527324194830830b0efe1f5c8334b698c82014421593fb10aa481c45888e520b24dbc3c786f920ea1e5496d907083ef02f4042842b03ee3d1c7a7938b1ea923fe9ec9390915b23942f7cb8120b107de10c80bd085602240fb8fdd1fa23f5402986411fae41649cc88ff17020c2c9f688e526de1bc49288fe283ef086405e807d010a020c21585ef08b622b404481f7206640c402a863f084a2e04472936f0df21e3c3ca903b208240fc7ed903c83ef0224a1081f720ae416430d939911562e04185925d11ca04cc9b7801901a21bfc7ce905f006a096478241f780a62da4099830b285621540fb88b120b21e5427f907296d3014c06881f716d13c1620b8f0188ee02ca0fbc84f10aa4974458905903ee3e7a2f7c219017a01f4042842b011222b47ef8f010bde511c81945ef837217ba780cf051e02015431f9059126a4e645c08f0b0f1e0c2c4728f0f26de1bc49288f108bdf022c0299421006217ba7efd057271640c2456d39f20d917be9c8889d240e0014a1580cd061604ca05ed2d1253e082c04480bd27de17bc94f88ad040e080ca06808900a24ed47ef939d028a4ba482e53b5a76a410aa06d3b520ad4e460189390a5b741cc83b8fdb8e7e4e12456cfdd1fae18fc02a8425115a22fc10382031fb63f4c38292daa76b067c0a28b48a53f4a7c96853aba8564e3421352d1817a17bc9f78fa31e8d4a7e2f793ef017a4a7c7d1943ea53f17bc9f780bd25a24a7a9cec0890aee05149ce529f84323f5c7e88fd527320d4453d4fdf833e2d227d1ca7b162e044455648ff9fba3f447ef805304ee1be40f28851240e23fc47293ab0d9917be7d185ef01113e8e7d1820b276a02227d1c089017a3e8c9f7944d043e248ca2b4fa38112505c05e9423253e08647d1940d28431904325906ca82f40cc21b9038a53f022405e93ef253e508c491c14512454c261379308a81b067c06253efa81a05dc9f78f53017a505c044942104163d6c1018f5107de1c14583878f163610243f68f610cae1dec3ca873f1ebd50867a38f4f1eaa05dca2e8f52a7df5034a0b80bd27de082c9689443043a50829f7c17702e64fbc10192d101123f547ee8fd326ee0fbc3828aad160e2c6ca31935116314fbe0b981772886516c9f78aaca8b701540448fd120b212d49bb88ad27322ab445f830b28b6518c58c84cd0b82179c3789250a8c7069c0d68a95160e51861db91e2a8874b447eb540da81a3d5405e8f471eb21444a0b9442a8bf00d49c0542180aa50847e84fdb9fb63f543cc8fdca81b02f4a0b940ca87f3f440298fd728434c1c7e9540da87e02229f7d3ef281a0c3ca10940d0c82014ca158855116241640cf8fd6a8bb0c3c9cc545ba7de4fb4a06545995f2046458b5457885a415aa0bc089276a082c04480bd25ea05cc0bb8089276a12d49b19377289a17bc0cf94170a11515638c8672a82f193431686730db6505ca29c64f2851514658081191659513e2d78196a89b10b47eb544b8a06161424d54498afe178aa23c63f00aa00c44029390a88b0c3c57c54438112173c2bb8c58a87f15dc58c8aad033e173c7ed539d9faa415c82d85cf0a2231629b4d369273950f60d38a94a86f11bc04b54259a82350c2c754239fba10dc7eb5421833e3f72a0bc33f15622aa455c876d20ca4fb481f540d833e3f429f7c19f1fa94fb618783111fc1105692e8414a7d711fc20b53e9a846105a9f1c05f025d17be2168f54817b4f8c02f85ef01794f8e05e803b02da4ddc9b18502a7a349549b752e7a5ce4dba9dac42d088641b2226d36f0c3600d44a040bd889a02f4044821d0416087c8188f532086415c029842d260d4ec623984b6889b017c226816d010d4ea602993a8a74b19040f2539fa0724e2e5a59398a6df186c331529fa0ba10dc82b4fa3a08a10dc825444d817a4dbc2264f458c7e1c1421292e3099911362bb8089089a017c94f812f01a202249c58f45040e416c7d18f9ca71702248358fa31f3d)))) (q (q (ReplayFast.packedGroup 6 0x4b9c22c8fa5095650748c291cf1f96016c13881e510a6215444088b1085214342ae813902da409c1f7830f06b60b8410b909ca607082c973c0511c6238bc8e2879523a6475c97391a508aa177c8c284312606016402a90271f1e05b42ae84fb094a426244fc89f08494c0e98190d900c247148eb805125ce46942ef84550c363e94a0e8fcb006a113437884e5230a11dc2129393082d4cf620b92550cc54c0e8e292e7234a186c2859119230a10c402d921d239e12ac9838f8ea5d3014c93152e78a1644647d2870508864dbc472918520624b6e2f790d8a063110c28591190e0a13dc79d936f11ca2e04212805520623e3a7d2cfa5238a18fc8c24fa59f4a192c8c252d1805e09143db52cf806a0b840e6529f80b6017c028816d0a1644640438025007a00e484e8f3b048a1edc4209207170241f4185943902614a4e02b830f2855498e0459308a06340c40fe909ca4a303fc8fd51b7a50a239c331509989d64cf284bc59f0a06415e2be85e2a07f229c40681cc9ec3087c8e24051a36e461421780509207063c5454051a36e01448c2903f213a18a47b091c5213a240c06880371f961064453880d039a0b8482b4fdf80b6192c9c1490380be418c42788ab006e3d6c453880d039a3f7c10590d900b6192c83e8903084d3f7e0b2816b1fbd418e92e8f5a9fbf45441708fca9ec342747b0843b0c7e142c88c820721b2016c7ef48ad915a198a7efc0370c3a3f7c20c889d24ba481c47381e5053a198a81fd063236d3f7e223905c9e0310ac82e40cd80a609bc320940480a3461481380cd1f1e46dc7ef80510a16446432593030a2210bc2134b6189de036a066cf011e76409c8db80cd16c23f7e86c8207041640fa5b0c0850856461402b81dd20c6427428591190c962d842f7821f11ca471430e921d0cc6473c7ef909589564692066d1b7204e3c0479d80cd22a2087c8e291850a5a10ec83ac511162d033602e8039010e04e404690270f321e5c8e291d323ae082c31690d900ae0c3c83a885310aa0c244589093239e191406686730e5a46948c2811d8a2210d421340cd8c0a181c0119185019a144408e50938c9a515283ad07d23093e9610590d89e0346dc7808fa520c7084c10b903e9f4b02642859119213a09941228fa515850396423882f01c9418601e8264a0bb18a481c87b69e0346dc042842b204e142c88c905d21b241848a88213043e42748e2802f048a3c044785061868a0534187833f14ed417604c850b2232081c0fe9151213a09940a6824514e1415e10f915096e70ed4200838904cd2d0e99887ce91ff2d0c9928b728a1708648a888ff0a163f2c10e820f238a4274959861d006640e642488a5083123fe10e90392389142e8c29057236e05cc10190d911fe507410c805f043a454419f9027238a10c4187850a91ff415c8db8459238a23fc7c780550c7e10ac21288ab1166507c942861b0432083c8a8907d213a0d2c01b81cc96c314cc085852d0a2243648a8833f029a0c3c5b05057843a086481fcf6123893f8e00480ca9f4b10bc8c248ff843a471481c820f213a08748e2821922a2080c86c88ff00763f2c9598f01908217bc8c248ff91fe08748e248ff9fc63c0479d8fa5236e05dc0b69151204e080c86c833f11fe51127f1c05d010e087410191c521b23c0479d8fe311ff11548d288ff230940f62ef91d69e033c048d28fdf0406083c86c909d0c82110c818503b81ee0ef42d791e29e0312ac8e7863b041e3c0484e9031207310c48c25031806e187433188e724ba4a1420b87b708ee08fc9b84fe39f4a46da780c20321b2083c84e821922a23f8c2158f009fc700e402e8087230a10c42f7945d1082409c95981651f953f7e382911900ba3f7a780c08d0072186c7f191a508aa46148db85ef0f32210444e91510426427401b87b7082e08fc7804fe38c361c1488c8219041e454484e8037230a4e642f7834b108207327efc6f9239e0a0499f4fa584323d863cc91509eb700dc20c4f0b8c823c2a7a8c87706393d1e325805b04e24bea474c573096113de9e89390855313f427b41f780b24f020e4c657252502f60e481f7017a02247aa82a91e8e0164215820b04063d6c7ef8f50855307247aa81f7017a10ac044820b040e080c7ad8f531ea218fc38283ef26de23a443682a904d64ebc3c78f6099db0d94200467f84a619fc67648bb87ba100a265c03108fe132c45e88bb24ba2e049f44f9f80aa4204139941096d30b2417f492385a241a211cc2390c25133606d8022839307dc1038089099a01540fb80bd0856082c101808508b62da47f1905d124640c484b86470f16109484a88ab24ba426427f8fa5006a106431084b50392424a5b4d04b208618fc3c78795084a2da47cf4fdd8b061634259492392463f72818c33702611b3e30086b6899b07dc05e842b011240e4266903b0c36081c38290570f1e1e5483a907320ee195c39f8fdb0ef61b3c8384ced811e08f2367c7cb0c7609cc3678ced0cc513360fb84cd041641b2266c089207207dc05e9031099914be028852e899b1c1432d842b040e3f5426688bf11d21e643c9936920ce418c9b78fdb0c76418281dd06d08b241aa81cc1f704064112818c08501793f5e3cc90429fa322b49b74f9d8c42022c0188249013e498c20b4f5f8afa140a7aec47d25793d662888ab08f87) (q (ReplayFast.packedGroup 6 0x52743a0836f0fee2c6c81a85bd07b6527c3e986c715ad529e07f83870605527e3fa8b1d126e47dca4f8a95076216743dd86850d1a2c542cf855709a65126a24849ca93f0ae4a4f54a38aae178aa4fc099126e47dc41b83b508020e1ca518a951f4248bc2ce81910e92527c57454a58aa24adaa51c3b11529528607f8302a93f0374181549d8e82526e1da8198a933019401154978d8e49328a8c5fb22a152562e085e4a927167c2f3549184da0c6a3a0c74114f5523e2d28bd2a91b1aac92f5487925e22e42e854858ece0c723a0c1a9160e0ae43a0524da49a1f4a3a0c1a3152a06ac58c8839014204e43a085a523c600fc0d48b070b8251c458f8bd31636521436186c715ae4a94064933712bd5216a388b1f0b7a0f6c2d291e323ce2c54a4285e70bca101c20484bd07be0f741a28ad715f2043ca438b1d291713fc3e254898ece40b2a43c5bd07b6166434687d3126e24e449d893d23ee21e4409883f0f761c2c0d0837304de0c62a42c5a50fea1f4c58e89370b3247dc44d9483a8de2ba2a40c8b509112f4e3fb935c96932ab40d48a7a8e830ed41e0874117a606bc0d28b4897a72d940d18bd2a8ff4d54126547d90ce09e2a3dc93728f347dc44d5477860e51d61c78262a8e710041c48262a8e30f843f78406a8df04148f151db8ece476aa36d23f0f7151ae3cf9469902224e2a33d23f289951961ef8406a8c70374a2dc5a528c1515e3b687d0a8ab044c18e544d87aa511e3b387d0a88b15f42805443858a220aa1fc5bf0a921792a1dc81112554fee464893ca5bb24ac92cc8110f4547f67c2819f2035471649688b70911469613082350d6d4616318875d22a3182435b511987b606843e8810b21b31d7c19e509d83d60a32813c6931e793f9e2d29258975b068c5d64fcb87ba0d942024f3b9e763f2c02d80591ce93f2e79d8e9d00ae39e279dc04b009a013c7f34eef809a10f4325807325ba109a718c62925a1142e024806c83270554967884300e9035603191fc80a30144777802d01aa409c285918500a23bbc25591a508724fec03840d5a04e142c8c280511dde12ac8d28439095a12bc9fd91c51c6238bc40d881924ba4a145c09059084a43642f681c100ca08140ff8209223242748a892d100561edc0e68f3b047e0b840468fcb007e105c23b80b70326488c2c780d50045508e32581e4a82f4bb496853fb80a24fec77751c580a23bbc9fd91c523094e2e06982d4a38b0144777802d00a23bbc8e2843f0c7e4e2a9d5c61d0056206c40c9285240e23c40e693a5074e08b49d553cb80564bb4a0853ab8c8201349d2942b058a0f44442c27b10ce2212456c6f11159474e286830b27553e3e43782ec8a170144777850b1f1e012401680711036497420c850b00a23bbc7c78049005a01c440c920723a643642f686290c364e9c84e91c5042244629cdc88310b2093a986c42b0831475e42a842b068201c28e9d3cb238a4c349e591c500a23bbca0b909d00563e3c024939b10364a149cf91d30c5a49748eb90270caa19cca10c42b283318a47ad5417a79607fc8e253cba30a18fc0288eef087e4eea8ebc0511dde3e3c02493cb23ad504630e92d0a7970144777844b005a186c9e551d7a04e471438c91d68d031a0411e540d804e012403853fb809e46128e7c0270c761be430cc61900e1409e81391c500a23bbc22591ce81cb03940e653ef868201d29f6c477082d473e8e79184a7d716bc24c53d98df601c41a088eb26dd4f0609e8072a39f473c0288eef009e409c8e2863b084a0144777804f1166208c0388051005a3bba9dac63b262d3c1631d8f04a04f014477791850866409a986c20922a1409e8e79185204e44649868f4721b14c368e791850c86014477781ff261a42729c1c64527054e7e1719368a73b18b4339539b80a23bbc03884332309142e2859184a72718a420b538b80a24b8477753698c4e0732973c62927d54b6e321928d804e4c5a84ac46d0d0540f6164833ca04f086c8a89027040a43640288eef009a084484e802b230a142c9cd50318bde2062813c05102b63bba7d2c07125e207927b0d43b103114be946881a8a1701442198eee80a34614297915100a218fc7b040518a5e45447b0843100a2142c88c861b1f4a018486c805d1f1e4ea490388e5253e469422a88551162011c297915102ee109c286903d0ab93e967d2803900a214bc8a88177010e186c028850b223210ac22a91a5253e40c496d88e49f4b14bc8a8820721b2142c88c8fa5204e015c10f91c50c82084c84e8f3b005e09144788841240e4e9c7c781e504e2473c94288e70c36461484a929f8e0a10dc3314fa59e7614bc8a8850b2232084c10f8207213a471486c861d0c824b4494288e71f4a46943828663086e46127d2c05108aa4a7c8c2452f80a2142c88c92e708b214bc8d28fa51e76085c84e8265048a2b0c21691849f4b0144973845900724c0c7d29026a60705b41784fa5a5ce085c84e80370c52014410590d91f4a0d14085830f25260cfc4279285259e07347e5835702e629da415c3dd23dd14be2859119260643647d2936900be01748138f8f252609bc428882b0a5d4da6028903d0a16446498190d900a24b9c22c8fa526d23e3c029826f274e214442a882b11624e2c2ae850d085246129c5c05102da14bc81353698a16446498190d900a2) (ReplayFast.packedGroup 6 0x544c2048c5f0fda31841ed85bd182e0dfc1be83b7175652e491794b7124a47cc3e8875f0eca0cf40938c58982f0e9c91c8ced182e310c1169546a8cf2dd45569467299d48e61ef9238a99f554c9c4546796ea0b9c56194670fde4a8ca6786c30e822c74a9a868f152a234c496885f06de102414c82b312162b5c25e95091a8e02742d08b148e831fbc1dc85a30f8a534caae85510e81519e58f8b752aa62dd41738ac328ce557c1b28aad0b7a0f6c54a88d3124a47ccaa587d10d8e1d7c3b28ad7162e049cab1c1eb067d557e58e955d87721fd47e5546795f22ab42de82e715865574aaf946711a5557e1738aad15861a3caaf83af155a16f45ba944d126e47dc3dd85992aa62ea42e085572ac3134c2f1555f875e16f42c894670f755576aae85a31639557658e87f516ea556e2e095598aae1792aabc3b924bd555649b954aaaa70edc0cc54cf8b4a0edc8f183e10fde170ca678404aaa30ecc1b58404a0430a741168691013a093a7c6d021033e3e32aa7c6c72a955536093833caa970f6c2de87d2aa7b170c2f24c2d87c21fa42024b9b9736069c616553788e6025aa9ac3af075a2ebaa7ac0f70329520e3468bfd898649325c6cbfd034e2e325d8cbb1034e31825bacaad05ce2dd4a9a8a7b03562c64a7a9482aa471fd492f54f58b4a0edc561868f2a6e1fd458e5483aa6a0b9c5568b7514f606ac58c8fe7076e16948f195230b7a0f6c561953d29ea2c741d784d3290624948f987d10eca4adc2a48b16a907123c3a59482a9eb1fd43e2925f092a53d2a9ecac3007e026458a933b0166023caa5953d1639552e2de83db075e16643dd8925125a47cc42f87d3289a54243618af915ae0f741598292a70f180c9c355498b321eea9cdc22d2735551e3d38767058a4cc43e85523876e061c58c85a51fce478c01f8b1f0f5a1fbc2e195231a8d54fe3a5949aa92f0a74a4b553d8fea1f1427f9494a7171d149c55535aa6a2ab25d6c3b308092dd6556953f2a7a2eb45ba553d955a54f42cf8aad17a654f2aa2c7652a874b247d055418f3e51a43e851f5a3ea0682a9fcaad2a7a16945e98b1a9a8f1fbc6a3553d963206ac53d553b87ba5392a9cc88310b20932a9bc6850d1e497c58e553594f6068c54a55338f4e1e946315531857e4d4216ec2dd032154be2d2935caa5b167c9ae552b89c21684a1a55298fee50fe2cf943eaa4f0edc99355258912159c2e855238bca548694e82a8aa3f1b1c3e7551d83d60a3aa8dc2c507aa1d2c1a5876705d61e7418d81c70cb60774111551987020df41bf81eb051e1f5c19d5517858a0d2c1755515876e1012a89c7f32a230afc204550f8c6a18cc3e4550d87be0acc203550b87be0adc20354478b6a511aa84c22d053a093aa83c5a90f89541634985990f79540e1e2925eaa03166447754f788d6126242ec3a129ee224c1f8837706ea093c176887310b953de42d887129ed53fe1bc824105d553f61d082a112520ddc90c54fb86ea0bb2a7cc5bf0bcd53de127837905d953d627f85e8a9e71fc49ae54f183e64d1a34dc6a70d36184aa77c3cf293b16e4a4e54ed879e1f42676c3dd19d953ae3a594cca9d3155c2f4508586720cec093908485cf0b9c55654e7a7f61472a72c3630801538e162834b293553862da944ca9bf0af49e254bf8b460f0c2e187e707ca497c3ef87e10d3e52faa46c3c3291953763288672a9b71b1c3e954d9a4561ee2a6bc5bd2899535634683f1242e1eeaa68c5a529a1534e2e187e70bc9534641c91e3007e02840748022a99f05d42f254cd858a526aa65c1dd0635526e1d5949a907b0f4c2dd81190ed6068418e8879107953262df8551295952362d1948ca98f16948f154c38ece1f44a34879c85cf0b9ca618b06a98b170426d85e2a98706945a49275152953061d2868d243152fe329840aa97b1b7c14754bb859e2d82a46c7f1291952763b287d0a87b0664a5b5283830a1e942ca83ab1106249444d4741a5460f842e187df0ca64a0a173c741287a0ed417382b928e10b9e1738b1ea9370bb4439892b0f7150f61da819927113da61f083b50fd23da42035389a87a2c627b4d2530b62096492f42e7876a52eca4e949b206a0ae420083dd07120e1c37887cb08121fe42de83db0e822be43b387d1127221e48a38ae906960b14173831d0636196c0cf81dd0446089c03c8b19034e2a548f39253162a139412e933f09863da28a3c1cf1ea643a63df826285cf0ed4a4d94bb206a0ae420486f10f9610041c483dd15f22b5c36385bd07b61d9c3e8893b102643a449c881110f224dc1c387a70e821e843ce85330e923d4c57482e72296451c32993889ea7073c18042e7830a0b1418e831b0216067c136817d1006085c03c82e704c24cfc7a950e98e121a1413181cf03a62ba41a590ed212643a2a5dc36f0e8152c61da82af28c952b62758528a9371d04a4d94ad293d526ea58949d0e820ed4a4d836506d60664a5b94b918be069c5d754b18fe62c6aa4dc7cb076a1fe4a4d8c5f034e06645d7549b857a52c41da840107ba526ca5b94b98b7a513449b91f729722eac9178c2ca973069c2ca889b173552de62181a7173952c61da8401070e52c2a5acfa1296703fc3a48302a96303fca57c1cf05fd52b615e8b1aa93b1d04a4e94a986de52a2a55c5bf0aa21792a54c2b90811527e1b78408a93b))) (q (ReplayFast.packedGroup 6 0x21244528cd1004a121c20d48f9941e0e0c1ca82670b1a061c2bd8043093e23e46688d0d090e09240c78b8e91f3283c0128e8f090e188449088f9114a106a747c6f70cee00f46378e8f197207fc664863b299d3a3e1388645009a500c0f24a0f87060e5413381890716062ca7a955f037e071ca9180232ada4f641248e8f19a2330465c921d051e1bdc1388cc9141e085c3388c6f086628129ecc57b0b1a127c1ca8187071633347148dd927b20a3c6bb8271141202744d553d98c8600c40fe81ff193a385c219804f27b155b61c1839504ce557c0c58189037e008c2fe81db030e0e2c4e089a723de06944f6555fa9ea0e0c1ca826703120e2c0c5955f2ad60a3c0e0802329e62542ab5d5672ad316342c184baa9e755a4a798cccaad309141248d4e99d733ac139826f1af533ae2c685830af6162466d827119d5559e0c580caaabf0e0c1ca82670b1a15ec6cd955f197553d61c1839504ce16342bd94f51b3632eca91955f893e34ec125955eaa4732ec6cd858d031215ec0c581bf0046127c2438964a9eb0e0c1ca82670b1a15eca7a95232ace55a424f956b197232c46608053260e10c42198cc9042e31baab5c2492abd55a61c58383072a099ca7a9567051a548c2c6857b2ad2092424f955f890e557aab4ccb9196232dc137824713c9559ea918383072a099c2c6857b095612742559567049255a2ab3c4ab198a1c0cab38cb7048e55a6aa6955eaacf12ac0c4818b037e008caa68a570dbe032aab2d2f100e1557e0c4818b13de27c4011554d88fa121c662552387060e5413381890316548c0118ccd037e353ca9ac245129d548e1c1839504ce53d46bb8ccd0b1a15ec24f8dd90062192c02d95231a9e091431489f10f6e11fc4208df1240e4e9c2558ce8aa4735dc6ec864b0062548c70b8217193a54ce2199316aa4735dc6ec805b0c9610c4a9188b10849548e02d864b031621549d481e519d209ac0655503a4ba4e02a7ac1890316070401194f5199a376401895031a9e07f40ff8c9d1c2e546e22595058c7e4c5aa81c24512a153d62bd858d093e3a3c123862313e2121c660803729ea3324380863f086246de8db88f0a9eb15ec2c6849f048e27c4243847d198a00dc66086230caa0e0c38d89f70d1a27ec3e48209273a32f4105842b08a61edc6378cc71092013c0b088209d1f3a3c12489509d1f330465b862103fa07fc6378cc9005a112c380863f1d1d48766688ccd0c2e32ec65c8cc100b610c490e49e58312062c4f289e3004553ce1238cb6a7cb18ec660843103fa4f9463754cf807a010c6378cb30896113205cc5a9077e02e2352c1eb06ce089a34cc6990d4a184aa5cc6310a0152de43c8894a96b494c01f8c36a8cf06cc0da8a6ca88f13ac2a58502a3d30bf48f44757881a12623a8c7510eae184aa1ec66508b54f162a6895e96eb2a4c0d38aaa96933b3c219915e80ef1c5403b4b07885a11147594135960e04d45a44b0796ea2c1a9c4c3c50f894a0e291858ea38b16648e29504a3eb0f6c8fa413596ea2ab409a8b07035a2c6290dc5b12a0530de2d88c36982f0e8414d8c16a3d318d40ed4c238b62308a631c36703e2088214ac6ed05230a541c4829098c3026462ec0f9210531661de94f491df164ca4388ee982f08b41274b8d8d52126209acb75026a2c1a58fc4db0ff52c763f5885d8dba3162173c75f067504d61738aad16ea2e3462a85a5079a04d442e8ae915862c7c1cf8c4d286a2c7490d8c171635310e3bb954c95f31d7c3ef485d826a2ab41e68c550b4a0b9c5748ac3163e0d541cf84d309b6486c6219219163a0f149298c370fce1f1404c80dd0e9221724afc0f90a050bd60f582f5051d04d62ab82e7155a2dd409a83cd18ba0e7c1aa87cb18aa1694561819901f20df41c083c502fe05ec0cb8b1d0072017c62f895f0146023458a8af90d26486414c829b213a2b5a62fc4ef0a05317662a8ae898b7196c3cd4c5987ce1f8209ac36d026931562d29214984703dc61b413596ea2ab46118134989f2fec62d869118a931362d185c30fce179a621cb1b0d222c5261bc3c523c5308e8f28b8c9833168ca79413586ce04d25f9c3f123d21f4209acb75155a0b9c5f98b07079a04d460c921b15d22b0c60b8b1c98330b9c5568b7517e62c6a60bc68f24312fce5c685a517e613842ab92b697e70d145c685a515f21fac9ae4af9830a54cc5f983cd026a2ba45618af9163a2c541628bff8e961a4ca829219124a24ac441887329fd2fce5f98c23189e30dc6288c4d075e1d2c2de944d247e54125c6ca95034a2c1a5bac2e7155a2dd4a338b8c97630f843f79550975f21d44374b9d8b46548a5cdc59511352e361b78b9b17fe54c4aa98b8c97370dbc60b8c1916360afca8984090fda2e741db83b317352e761b78ced08020e1c1e38baf03322e745d894b7034e16f43b38c5f0fa224dc8fb94b4975f06645cd4b9d83322eaca9a8baf17622e742db8595289a306e49b91f729661ee260bcc17183330643fb8b1a98330dbc20482bf1635305e60b8c4306de306458d82bf18360f1c2004c1ba4720dbc15f9513278a33b46318c1b18b2311260ccc1718862c6c91c836f057e544c6768c1898b308b4162928298330f6c2db83a7030a50f4a239547126e24e4116887110f22044a8d8c1898870edc9c44c1785ae0dbc0c28c5d057e) (q (ReplayFast.packedGroup 6 0x324424d870508fe2c92ab8c031191a18fca098ca90c7e1c4c33d861b095631c43c38055194a109431887bf11561adc92e93eca8271c4c33d86530fae12ac3778c7104d6022c02a941297531c4c6564805809a01c2368c67b25ed133e3688d97099e20143cc8d84900f061c4c08985034a263a402c4cf0da2365c4028447026a02143688d97099e111c09a853308c1201626788050a6615ec2c485030312061c2bd8589100e0422402c4cf0da2365c0ea85330af616243c68da70f2636846d586310e7e1efc3ae81070a05133e3688d972ae21b446cb84cf0c3600946c98cbb0b1a061c2bd8805007a00ec9a28d3b19f2363c24d939108fe229c40681cd256636140bb957901be020c5d4557981062dba402c6d11b2e133c30d8025190a2014038881b24ba009420c4805809e362a267cd931b16133c3688d9708624d14642804f0c7e186c65d8031100a1062ab8c4311b154d1622a8134920706240c5860f2689133e3688d9703aa0e540c483830316133c01181bf038217fc30682611ac619046c78cbb0b1a15ec24d844309ee1bc435d44cf9b1e1b446cb8cbb03aa16341ca8383030e15ec2fe860b0936110c23f89b313a6291c22f84cf0de21aec35b8dab04c21efc6d082130f2a3612267d391114222fc23f8443034e133a368ccbb0b1a06242bd818b0da2240c01195711b1e126cabbc47f12c955d63df8500aae332ec0c581890da2240c01180311b16182c30793f103aa18ac1ca83830e4a55b46c9842f2ae2098469d86bb0c5211dc20b889d114e481c5c088232aea321483c94f51b4e361410492471ac555d622b8134a9eb013ca7a55719b16364c21780310c1e19cc22b8c85009e08540ff8d851ac653d49fb88191b4e481c5c09246a9eb058403949038da24fc40ea94f51b2655b41c18395037e098430681d50c5616342bd849b12061aeaa7accbb037e34ec0178383072a098430686d127e2075431594f50ce21aec23b842b037e34ec6c586292ae2227420b54f58c5653d2ab8c1c11ac6016c3258189240e2e040fb84271a36143409b955f861641f29f8c18903164fc2a91c42d02694e5e30086be96a7013c224881b103249745c093c3272e368439f8da68da3557c6c98b53190a11240129523008634ec314852f0da2364aa91d55f2a452d4e5a9955f804a32ec1ca838b2abe18e432686511b3a358c1478d8b2a66321401d8cf9030e559c66e818f04ee2a32aafc1d519760e541c1955f0076010c64282612aea55c46ce556f885655baabac62b0b1a15ec388867b29e61aec229849aaabf00940ea8cbb2abe53cc215845308b2362c6c78c852ae7013c23f841580e2105440d555f83aa32ec6ce955f007a3214ab8d56d1b1e1114ab7d2db1b1555b6315872508a619caaafc1d50c56011422c8673008a075465d87251b1e203c23f8d3b19f20e0c1c8821f1b0a0bfc1708aeaa9eb240c33954f38c561c443394b8fa0fa283e42a88b10851240e3918daa8c33210c03641d58c3232ec6cd8a0f0c42121c0ea824b1a7600f464280251f3a105c44e88a7240e208c0218cf9007a321403a8139027a055468d8d8526da07ec1858d6320fa362a0eac57b0b1a127c30c8cbb1b36121c5078383072a099c481803d008632145c781d517d52e3e67c8b8f17f23e762198d8a9207186465d8d9b141e009469d84870c42106c453880d039518665078383072a099c30c8ccd1f3a327401e94f30076342c0c389029f3b18645078025199a3e7470b844b29ea4c5c6ec54f58c7e37627cecf9d299f10cc6ec4f9d9f3a353ca6788191702376482c81ff1aed533e038804f1bb13e76718884906823764027843300e12d4e2c4857b11f300ec281409f8116027a30cc383072a099c50788f90c322d4a6dfc5df080d2d4e6df80250b1a0e0c2bd839118de00f401d849f29e632dca678cc91f3a53d4aa6807f043e2d4c65e82ff06ae2faaa91c57b0b12140aa7ac64d08ae1c6c9ce54cf8c421c04478928511ce3304218863f0cc51866a678cc1299e23e45079523196210cc01286191992013c038881b10324a1490394f503fe32e432593a6a9eb32dc31194f4aa47009430c8cc90956331421c804f00e24c5c40d85ed0c964a1465c81ff29eb53cc3db8cb6a99f0e0c1ca82671b7d186602787010c2e10fc31f86189b7f09242c6857b1b7d4f96243844b082d4f662278dd4a43b11246e84b8f830e2e3c2bd858901be2d4c2ac85029f3b15ec2c4850897e3121c7ce48f9872a23e41358a0f0706099c5f88025243a1bdca678c6f007a53cc65b8621054e1edc435d28510d548762c6857b19a209246dfc49f090e2b125f8c8f904d6283c0128bf129e64f6431187b7108a21b415386f719a237740278433282d2fc61ca838b11f20a3c507838304ce16342bd849f04d60094a7a8bf10dee36fc90e8433198136fe37b8071103220745c0886d054e09249f281ff19912fc66688249090e07540f581fb17d62fc41a58dbea9eb013c6608ddd299f1bdc90ec24924394f66a798cb71aa61bdc90ec2a710d6343647a892091db23b40384be1809a4e0a47cca0f11f23434a798be1196e188c37b80250f6e211443695671d1e32c25f0c57b0b1a283c24f8383072a099c47c8d0d29e62f840e5884511ee2482747c273054d2f860c5848717c209cc0658cd89a1b354c3118cd10396) (ReplayFast.packedGroup 6 0x16342c184b32ae60e0c1ca89d304c218ec02284cf03aa3f44ab89577085a54d4041813495872c5454a809d158554d60c4818b004654d40c58d4b0e0a032c36f8970aaef07541c1839513a609849f44fd19972203c325842d1e8e3344a138cc90e0a3f42ab9cfdd0c160e0c1ca89d304c207542fe858d0af6126c35d838b297a559a4e9c58d0b0612cc31d818b031216342bd849b037e011401e80231326274c65c842d2ae526564ca89b50346275aab9c64b00b6062c065826b25f5274e0c58189037e00f4abb8022932701141c181870716330423f89b313a6063c0d181a519fe264c51e8171080118ee31d8dcca5bf061c4df89a50346261a671c2610d75331e21881348c7735b4022818b0c76032c1358cc70c96016c0f28855042e22c46f6843120b1331e325805b198a133c66380888c7735b46628045099e0e540c483830716062c1468ce304de25544a98023007a098408a8088808b011496f8c911b9a013c01684cf198a18ecab9858d0b0612c4ac693cf1ada07fcacd8088ab1b011431d957303aa561e215959ca5bf075431d80452ae618ac2c683950706160c96f84772b1a00b42588711284e0984ac381ff08fe33049e78cb8ab1b4b7c23f8c6ea5bf075431d80452ae618ac2c6857b25be31bc646959f18fa126c018842d2ae219ec38886b7195a1efc6528625082e22745c090592b19567e022858d0b0612c41c18395038e09840ea863b008a4fa4ab9559d8c56341a96fc1d50c760114ab9862b25be10ac21c959d1bba341e3888d06ab3b16342c19348a5bf4b7c660804f005a4f86038881b24ba4f8420b52df899e009ca9980450c7655cc0ea858d072a0e0c2c1857b0b124b7c130942525b6354c9f4c80f284d4b7e01380450c7655cc96f81ff1ad2013420a52df804e013c96f804f004e01c440d925d27d155ce6648c991bda375401384392ae5566e9f09416aa671114a99559984c21af2acac2e11579564e3918cacab1f01c49789382909b01344269382aa6738c492b92e6822b091455d40458c76011466481151c3637543218c99004e54caab5c189030e010c17b817502110116022958e99b732e46bd8d691f3e336a962d3f10ce501161c18395008a098408a838b2ace07fc1474045822a075402284d10e4a18ac1ca838b258a53741474bf597ea2e2c0d38bb89b930fbc6e452c5822a55aa69ecd3d258a2b0414e8b0ea58b0a6c14f8aca9a7b2aec69e8adea4df49bc35c4d3d85422b52022c57b008a162496284530a0101160c5818903aa1c9431586bb0c16183401180250d7a011408a84cf072a0e2c3df92c50856114cac79567051e07fc1048d3d2b32564caca55999aa63504acbc643262d56560388075009e05846e8559399aa206c9428e309a7b32f46d78d3d009e18a4a0b558f8b0604542c684baa58b07543928b898c561aec3008672808b04546508c6f099e0e541c5804519020a3c322956725d231c2022c4cf022a0754315872518de2e2435e86b903160624306860b00464b140c5818903aa18ac35c860d0c16008c30481ff008a041c3ae52c5ab1e11dc0ff8ca50c4a00c463e92c525a1563e652862519420e541c5857b0b123204147956718e2014cac98c8118fa4b449049382971332841ca838b171207fc14781ff190209c465687bf037e15ec2c4958f2b27010c284558f8312062cac4c95500452e266508b892b1208246568c890f7e3294ab6879719292e2663e824519420e540c3838b19020a3c1388e31176a2e24422886d034a0a8aac4cc7d0c7219446408c8d04e2016c663ce312412079208ac1d50e2a0454ac48cc6a43b10cc90e558b8056009c65b55898c5601dc32684d10ce5331e0ea81150c76133c6648c99004e331c6a58629275e505c0278dd4a75f10cc6ea4cc78e2a18ccac48633198e01da8f4c04323d1331e2688134822b075431d84cf072a0e0c130958b198e332411f87150c66562408a84610269383e02792df20f104566ea8027022a4edc71041159baa1c5408a83e91c4a1f5c2ef87fe822b013c0138071022a207413585f190da0a8a08ac027009e01c440c88291702206c2558ce5262e108c82c808b018217c46b98809275e04546934cc7ab1618ec0ea871507060e5413086332b12564cac7864d03aa55b46638dd11c1e009c9db559383aa0e0c1ca82612b1e162429985830c9a18cc38a867b071615ec33981ff09a21adcac895750fbd56461ca838b0dde12ac146558f8c9a133c0ea867b0e2a0e0c1ca8261031606240df838b042a07fc0e8802309560a344b986ef12aa1f5c14f840312b9562e31d81d50e2a0e0c1ca82610c6656246378c992b1656360ff8c80ab173234325958b192a085464493f7282732a4a098cacab171934ab655898856561c6838c98ab0f10ac2198d071ba918ee31d9585889656062188c8caaf3027455d463b899e18ecac080272af2541401395839bba41ecabfc61b128155e631d957f2b02009cabc861b09563384297940ca7a711dc9e955798c7655e4ac0c02d2a0a3302abfc65b2afb117c09a409b903649749c8400581360012abdc6090d7d55e60139504aae316342c184b08c77133c6379571194232347cf8c71194218ec32d8189031641ec4728b81084a108402c850d18f204bc09b86a501953e7e0458f9eaae30754656871318de133c2c6857b2ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x303a41ec725096118ee0418045005e31c40318c7900ca32046468c85008e160c2c484cb19421c4417b8c950a52144459642f781065674215845305ed132e138942d27050bde6488045191a31bc02384ca810701140178c71191a0194640864b18de321464c808319221c1421b84f6810701140178c7100ca32046428c6f010609c42558ca0810731c40328c851932020c11342a398f23204646858307160e442c48ca9068614c428c83171819020e63880651902011c646864b03ca21444368083193a213c942941118fa18cc0318c79000e061c151823f03b60db417b8c75031e04ec53642a398e201946408047191a192c0f2885110da018c63c8187054e0a8c38283e9192232b456181cf0c762a240d981af156629bca6485df1562144464a463b868a06940d481ad14da2a6c1b38a8f29922a44162883d153100be0178c8c8107092438082a6805f02ec2c685830966020c6428ce304e6328431d8c9518de00bc0fd81ff1912326431f958117e232743c79412805f19546378c850b1a0e541c1857b0722098463e8245005e352464482290e36114c9ce959d194a0c0464e849f05c6121c5f54d4984123264ac0905c99c7011404181ed008a020c0338c79140b067c552463b808a18ec03380838106320231dc5330b06162463c84b78a52067c7ac4083808a32143258c6f0116011c9844045808a12dc04280830312061c0c5863b0046252c4a389ab8346250a31dc045096e02140c389451292068c4a644b783aa01141ca8383071618ec25b826103a6074435081bf04264fc448186130802133a25bc1d5008a06240c584b7037e18cc01e81db00460e2c8f784cf830e25244a681a512b912de02284b7099e0e0c0c3838b135628141228ce3007601fc679818f151229b40d581a902a62a6c5498dbf1a91338e09a84cf048a338c6af804499c7011425b84cf072a0e2cab384ab051e3c2c1058ce29abf04d42c685830af6162466c8d5f1a9210bca124d5f830e50749818cf31a2a063c0cf8a88940b06240c3818b129e2a8c54589510046068c03f8a70935704d44d58045072a0e2c6af8a05051d357e02284b7072a0e2c255828d140b082c50249ab83aa011425b84cf07060e2cab38cb1135609cc1378cd119721c541038d03880234f24d5c189030e062c4aa8a8d154a254c0d1802300fe29ca31dc1d5008a12dc26783950706061c31d803d007601fc13089ab00ee340cab38d5f19a232c41398a73151a068c5524d5f830e357c1228aa3140e29c26afc1871aa633646798273031e2a32681c135096e07541c18395008a18ec01e8261135601dc267838b051e082c1038a0508022b0c1228f0b19c710c46a54ac3830e2b0455181a5151526ae25b81d513561c543938045099e2b0c1c1838b030e101c2c683950b0612ecab3828f040e372465bcb7516192b0e26d84b694132a8c503c1a3151528166648431198126ae0ea86310c560e0c1ca80450c7600f413084b70af61af427287c50bbe26aa4f2c447026926ae09a8941928210c42238dd0928325046ea463b8312062c31d85fd0bfe008a31dc1d5008a12dc1ca81890706062c50380230c1618ec392821719c518ee561818b0312281c011860b03aa011425b84cf07060e2c31d80770d761c9c4d5820703fa100c4f282451abd27966e489ec93570e540c3838b051e559c67589ab13ca0274504463b9586062c0c48a070046075402284b7099e0e541c1823f04c207f41098a051ae63754325805b0c7612ac9318ce48c7716341ca8583071618ea502c395071632dc147956719d628142188d6919c237749d486fb25ca3a3a65bc39507161c54255828d196e10c46b48ce10c824ba265bc38307162934502829f080228ea561c18b0312281c011860b03aa011425b83950706330465b8261042e2b0a65bc6bb0e4a2b0e6638cc8940f075425b84cf072a0e0c0c3838b037e070430682610d7601dc393828f2ace33ac4f289a9140e027466a4941885e380231dc28f2ace12ea25bc045096e250431d820b1bd918ee02284b70382250430d8cc503aa55c433d858d0af6126c267839503120e0c0c5820703fa098431d808925a24a144738ac3004617f46e686bb086218fc58ac6f126dd2b0e0448db307060e4401d8d0305fe56524a0c045096e133c4a0820b03fa2b0c6a58dd508fe00c412286290f6e10b492b8416958716342c1857b0b121c14221939109ee229c31f880d282250924a0c045096e133c10581fd199232dc01b861b0886330431f8941253d274e2188dcc8c7733141228088896f0e541c5818b096e18ec14780ca8c77133c31d89d3162a55dc5614f0b8b1a160c2bd858919820914a124ac38b1a160c2bd8589198250947e88dd4896f0e0c1ca89d304c218ec26781d51e1612dc67593e913262b0c7e8d411109222949c84ac399ca09bc6b949939a6e09bc66c44b79e160e2c1ca828d0706274c1308187096e278c4d4809d101e281a25bc63b099e3c2c1c58395051a0e0c4e9826103aa16342bd849b132612dc55d82450886352a25bc58d0b0612da4c9c63b1e160e5458a838313a60984022858d0312061c2bd818b0936264c5618022896f509c25b4ac381062b0a785c3950706274c130863b099e07542c685830af632e465884b709363f44a138f0b19913f462c6857b0936509c2218cc8962b) (q (ReplayFast.packedGroup 6 0x35cc013864b1f490016022804700d6061c38a8cb3274a358c65c8d1727961c140138d3712de2a7458d8071044e118c40c881d2ad621b467a82a7019e0012659c045008e21541a0807100ea009c6a74715998a35b401395652749195665b8ded087e3732060c0830e261c54022806900c60194023806b1bd2030401380292b16332465a8cb9196610fc31f92f3197a55ac231813481830114034806501061c4c6f4951b08664f3c6b94069808a011c00b80830b1a160c70b863300d237546c58ce11982022c225940d1032481c41493a91ad2019c69080c1018609ac1398ddd0cf6195497b81f11d1e19ec023858d0b0616249c384b31bb238bc35b853109a251626ecc67b002a005c1c1857b19630e44714840a8723160c1c583910b121d1c3df87de80d301140238069087e18fc7108067251a18fc21f8cb126163762710c43f008a011ca8d8027197632c49838cb8827f186c20b4069808a011c6cb8cc919ca009c21980711032481c0348d2700ce35cc325891a80d3020c6cb8ce5199201142198f9f1c3619ec023802700e220644148b810116385c3198015002e01ac2c683830b0615ec085937500d2388432a92f7027e09ac714840b1c5e3a3e38a84b29c5f19ec2c685830dde1adc25984d10ee21dbca2c80c09c5319ec3eb87130ddd04fe2198047004e01c440c8829027d385e02280472b16381c038881b250a385c6ea8d8b1e1623c46a04e17ab16381ca828045008e562c703807110364a146cb8d4b1c623322703c4330896375266cccd92102354a5f8cbf11b16365c9da8d9c9be319149c181e504ee33726ecc075281a353a6e4c4d10965336e66d8d629b7f0ffc3fd4dbb8f7e32b26a7c1431969327664e8dec9a57049c0bd49b59a5606940d689b49a5726bc0d38a3e93af273c4d181b313ad342e24a9318993b10b46ea425f84be29b2297c187263509fe1c1857b0d7a1aec31887c483ef16342c19212813716342c192130089020e04d80831be209fc64e8dd908ae385c31f84551c0e10ac0c4852f113a2e040fb878d1a5638bc3cc805f1b760cbc0b5812c8a5f026c68594211a9d09fe6ec804f1a16353c01b809b085601c404d80831be214bc70384531c2e376431f804f04fd14be6ec804f1a16353c01b809b085614bc0ae80728a5f342c6a7809b0c5200dc215852e84ff09fc40c4d77885601c2685c09b0856020c6f88d0b1c2e115c2298c9d1c0e3764016804f042a36ec0ff816100e640c46bb4d0b8136020c6f88dbf193a115470382131a1536fe6ec863f009e00b404d8d9b88564b8213fcb8104fd342e3cc8dba81cb189c17480e4813704d404d94cf193933a6324922c999b4bc40f0409b8136001c02e806100be33a46bb8dd90c9610c42178e171c0e085c6958d77072a0e0c0c3818b1a163334057821d04c5342e0cf81890706061c1c8808b1b7e342c0b9810909fe0c0410d80bf1b3536fe0cf8187031e2a226d9cabd013a2baa6afc44b0269026e6ec809b198e385a6a4c3950706061c0c580b1016a01041314d25a72611dc05a427f8866109204dcdd9026a026c2198c9c830310cc09a409b872a0e0c0c3818b042e08740228263007202ba041c4bd0af6163424c827f19d2026c6a78083199a060498c823f00723274222804919c718a401b92ed0f6d09fe13f8d9b097a31b40328d771bb212f413f8d9b18da017464e84390136353c01593ce98db16342c1818b01960a04258427f8136020c66684bd072a0e0c14c81d584c606062c681870af6126405a409b8106333402084bd0af6163424c9318810702646928ce90302026c0418d7700ca07e40ea409b84fe111464e4083830209fc64e8d2519d212f404c809b1c2e020c10881d4810701340ee8063042a020a04dc27f193a009c026809b00e1060613f8c9d004e349463681811a9e338c70b844f0c3a35246bb804d239e01c49e593aa9a9309fc64e8ce31c2e113c6928ce9013201940ea82011b76056c04d807499c7353c13f8c9d004e1114a9992e71b36229c1028823100a35da13fcd2519d2026402e8ce303aa0a0413f8e291aee352432286f909ef110c27b4d49843a385a692c0bb097a3f72671c18b00ba032a65bc43927b131be0d38bd48903061c2408187196d303e2ce83b10f752fc66cb843f1b152b0e2188ce08c7714f40888d24893b10dc7a2448189022a240d68a9a890306cc0d28ab2854721ac15340839aee34ac6ec8dbb1be2192c21c92f2805f0114642802f18e201940418383072a0a8c1338047193a31bc124863b158612ac6378c9d049216342bd8c91093a1c0c2408c0095871c64656463b9902321465082f78dee132a151c083008a00bc6388c8d00ca3204325806318f232140238395071618ac17b86f10c76328414782710dfa0a8c648864f0ce655b42158c9527064e340fb463b8cf6020c32682f70de218ac022802f18e2018c63c80651902323400a8017072a0e0c2bd8ac3042a098435c86730856244c654863b08152b0e0318c7900ca32046468c89061e561c9cc4751802e005433d8613000e0e0c2bd83910b121ae40ed87510f8a1d1c31dc7d701921bba17bc083008a00bc6388c8d00ca32040318c7918de32142c1838b0722162431d824518fa08546448339061e2b0c38882f7192a14a42888c469587320464283950716328414782712b26) (ReplayFast.packedGroup 6 0x17425d419381061c442c68583107904fe6468c91194232042168f4681c3061c0c580af00cf1ab40584005810616342c18005027e019c32880e1107a020c09f800500ce194421592a081c310aca7940678106001409f842b2b3a04fc90e80e1027e064c03380050312061c01684331ad201349c1884d109e04e4942814f02b633fc6d784ff021208546f082d726d235020c9c4331bb904fe0708193005a1c54033813f008a011c0388819240e0a9c0328d69270612ac6ee42a78b061c542bd858d0b12020c00280e1032604fc6608067005a0114023807110364a1471894251032481c40e8ddd1be207fc6b441938e2a00141c8841503fe350403380e1038201ac0c483830716062c31482a7008e012c0118d21041210046d7813507de056c0c9845d131e05a467f44158e2a0e440708083030e062c6b4804d082a1c546b4804d072203841538d40882b097405b8477005a10521c8c0670e2a01144078047002a005c04180050c56330401380711032481c7ee80651ad24e0c6ee867b0e22193435b86130722120240ec81d2b391c56016871496a7061c0c58b1b84ba02ba38ac0e101061c54685957101060014315867b0e222c6c35b847716a532ce0c5828b00ca032a5a9c04f27c12c6e07087150106061c0c580b10d6a02ba4b7c01726091c5604180050c56011400b8015026a1c5433d87110c9a184c40e806512de0e44ac88480872319ec1c1857b07221f5c205496f8106001409a8715103a18ac33d87110d6e12ac407481d808a0054315864d002e19ec30987110b1a0e542c1838b103a0a3437784b309a2376435b481d8b1a160c0ff92f91b92509a38ac04f00e220645c0920700ce001438a881d262e17b43218cd1282e07fc66c4715808a019438a481d99b633aca114715a79e32d2240c58d0b064ad4377406780ce1202060c083030e062c05880af08ee08fc12e8d3b0c52240a033cd8b0866001401680670c9e25ba033c81d000a00b40338d8b086616342c18b1b018212c400a8017010618ac1c1857b0cf61c4438a861308161cfc35b86b91b4211dc11f825d0c4a34ec481c41724ae1eda060cb1b005a019c0708d8b0866013c2c68583120601c440c92071702491c6b184b30106362c2198b531b3a190c0604b53851638a46d54b1b9b1610cc016896fa76e369a40ec005005a019c6c780831b1610cc027862b0b1a0e541c1857b008a32ec24d8017002a01c4ab7847f103620646ce925d240e19ec3269427082e184c1308625042a07fc6d08d851ac61cfc9898da68e2b16342c192b51c51019e04180e11b1610cc002848108a6342c6c9802d1b16013c2c18589008a01c4707881916a6369c9038b810c9e491c6b181f100ce14a43c044818302362a070c0e11f3a03846c58007008a00fc0708cf9008234ec0128083000a013c2408d850412358c40e864d0e2a20861358cb8903b358c6ce896f126a3372240c65502aa208442440e181c2020c0028cb3103a16342c184b107060e2c09a84d709020824200481d8ca24874ab68b1a81c300146598651000e0114041858d0b061c5414584b3196e48740418005196619442c1858d000e011438a828b001e18ac259849500ee207411f86c3008200940708ce31a8132de22994f281c3020c0389317103617b4323925d250a1edc0704cb39966001c0228041004a061c69b8d69009e10cc0388ce3103608fc92e8d24996b565c6bd4cb3800e001404181dd009a32cc90e8cb5196e25bc6758cbd1032481c9c181e50c96377265ec02500e132de3928007008a19ec32695910dda1c5265accb3243a020c002862b00d632d422e8d06996701340ee8007008a00940418005196632d4326871504d632dc65c8de50c923e9265cc64b25f532de041800503ba32cc65a864d001a18ac007867b0c26009439f804d00e24f3c40d95031bc132d6012804d00e220649038b81270641646ee4cb1800e16342c18cb09967001c2c68583163632c6ab6864d17e325bc25d4b1b886611146e6496f872a0e2c14795668e2b0034007862b070615ec33d87110c261bbc65886b701561ae232ac629259d0016002844b275e0012034c1bf0082008a002c069000a01ac04181870316375432a8d4b04ba010405b84952af9195631493c6854f18a40168187031601c4671881b047e49749f680b6827f342c04140e1a702354c6ad8d570cf61cfc31892f680d30014153802d00d6020c0c3818b0e2a01a40588d0b015e04fc11f825d114e1954070413f88ee04fa034c4bd00d11c560038b1b0e2a11dc4b7925d027d2c6e02080070b1a160c2bd8589047e25bc94288f12a0a50924b7c81d103601c240ec18b009e01340248d6919c20a2c0654715830e02d232ac80d11e1118e2c685831a1612c2153c2a7005a5414ac142a7805a2fc2060d3bb1b1501a6035957c800b01140348065000a381c0608cb91ad24b6c6bd40c1808a01a403280051c0e03040168641008a011c0388819240e4e941538271262e362a153c641262e3772060c045008e365c6648d731c36009cac7400580d212ac022806900ca19540028dd5199235cc01393ce800b19540228047279a1954002863f2775001603480c10caa0014041804500c601946b48d2126f237943298e291bd10016022806300ca011c13580051baa35a465993a4800b011402380051992))) (q (ReplayFast.packedGroup 6 0x184a3eec5c90fb934de2ac85069a4f04140ce46e98dd2184a692c7710c2534860f58085044d345e3098d0b89da1402683c08508c9340e11a909492bf15644af4cff89a24aba67ac3c1015a099a675c85f182d32c61de8cb099cb161424c4ce38d1a552236cc2b50daa1cd2369c6d30dae184a36ac6d50db2184a670c3d9292d33761ea94c299b71a3ca7e432188620c8266cc43d29e9335e21e8e0e99a30e9ca7f4cc9886e3c12662c63f253d330602693b2993b0f64a6d407d8c4e01f20c9c1931939310e1f28c4298c701e46314cbd89d64f1265dc3bb1ea51ea602993a68cf31ea433c48d18f522342467c7a9119d32161568c8497e316f45f84b1b87aa2c6a65cc037272532de3298e28996b016ca114c2d877230b2659c449278532c62d5946e9953168ca6941c98a4a0722652c05926e932661d29218992b48ac95c4c918dee190c13986770d9932368df87870f1e1e348a044538c66114a5cec3b9173932262d8938883cf0f847ec81e70fbd32161f386e903de492a63cd321296a02ca63ac1f100ba0892081c10303392fc61ed87d097530efc07f875906052d4e0f59346963716e4a2b4ac38b860f943ef49d3878253424c9c7ed1fb124d64009264862b47cc3e987cf0ad20c544414903877a066241ec29f259520863f99260903b0f8c84e480f879e1b1c14f924c900f15842af83cf0eca539c3e84751871e0dfc0e782628e2b0a3c149808d29311ace1dd9475060118ee35a904688a7010412e81da864300b430d93bf0c7e00b430d853f280d0c7e1908375063d0a9e02693a483ef169c2359098823b017c0688165026501a60c4818b00d103863df80c18bbe1fe204dc1a303562a6a03ec2e9039901962689356804b018c09b4005804a00147ee402f888e1132002c00500fa00bc04180c1000e342c002807d0182323404d8c9500c631e40328c810c96011c6428083192210d47a3811d122632844598ca9283e194ca11826b1c5232b2060c09b000a01f464a802f267e09ac0128c9101823204646843508c5030640e80258136001403e8c95005e020c0c384951a1602d40128041191a08fc63e842f20b902fe1b7822080fb201c041807d008a342c05f820b01c102fe403818b030e01f402280af047e020c98c847716a602fc21580c1267e09ac1c88714818301f4022880701062d4c05f842b0182062c1ca818907160a340fb899312a656220fbc0bf0856201c03e81f7008901f603e80bf8136160c2c480bf008a017c29482a708a6362c68d8d93128241d2229c09b017e01141c58061072a01741468453054e160c2c4805f0a52250431d80791f4518ee68b826f19ad114e2c1858900be14a456b8adb154a01e431d8a72854f02fc02280832b3a0a9a05fc8070136020c2c185891a162d4c05f93f100ba017c29480bd03ee2504326956883ef062c0c380af047e4c6423b8390817f020c4038d0b017e07dc070d3190106062c0c380af047e11dc5a980e10136250406087511a960e46314845283ef201c0418d0b03ed02fe40393190106062c0c380af0d6602fa09fc443026902fe07086728137001404d813f017e560409a40bf827e026c05f81350327110c4e940bf900e04fc04d80831a1601140c980bf1b1610c49a240bf80be01846638d691982348432080be832701745618134827f04fc00280831b2e32646ea88070326342c0228cc900c2017402f8d7319ca349c32580bf8116067c05f4193827e026c64e8134813704fc2c685830856064c1c88455100e026c6cb8dd5101e35cc259881d8b1a160c65984b0901f203c0c5805b26fe339441080ca901f018402e8d7326fe3392403c0070072011204dc8070106061c0c58b1b0135201e04d842b0b1a160c06092130ea3061c0c580b108ee02bc11f81890ea2008c30d845301121c144b9475183823f7499f826b0e2a187422947158b1a160c2bd8589284a34dc231c05b1971114e01b8902818334ec01b80c0882b016c49a4391827e117c002802f0856020c24a81871a1602d40128041047e417463e4193832600141c88c81191a321421580831e8e2ea46504391872201f402243918722020a0c9c083032601840228391807203820c9c6f1085604fc0028083030e00bc6468c990c7e117c24a80e1016a01049b7823f18fa239c9428480827f020c2c685830326114c09f8711096104fe002819308b2323464284530856020c3158391190204fc33d8fdd082a085463e80370bde210444e848127a64e4a20ac64d010619ec0028459190a00bc215862b03120e0c0c3838b031632242318415037e09740208751004610041f789cf135e26d40d1855b100d118e017862b044209746dd86b8872300140c9845908a610ac2c6858303fe08241c8841509621cfc656854b270910566448c7d006e18a46529039273d0e461048459000a07fc63e842b19120e44a0c88a7101a195427f8c7487233224654878b1949064e041862b03265374041959d032600141ca838b051e0e4420a8007008e1c5402e8ceb08c6203c1ca83831576085c130480f87060e2c11f821f1a05118e0418415000e118a38ac0050106061c0c5802f194232049c1813f109e125494280b7047e097463e8481806e18a43db4415800a020c1c88045082a00e4658813e882b020c0c9862b25890e462c68583190a2fc4153c58d0b06) (q (ReplayFast.packedGroup 6 0x3f8e1b1836905a925bea82896f0c253d4e02e8fe3010d1e0e0ed863309310096acf802481270f843d6959f0b923f643ef80930f0506560e88f5281eb029c07a819486670cbc1b840d78666035aacfc0190026032a3a1d2230e86163a4b7c96f003a032aacec4ab08b5566e1118221010a19caacbc2e305c23eba06bc0d70e8a0b52acac0c90521564e0c181851709309e6139500ab0f16bc07a9586a847047ca11559191322c6a90bd217259555a6a3487a0a8330464a0c4bad86d22eb2a09d4132a92454a056c3c10159505e1e09568820716ac1e080a70205090e1d3824305c60b64a0b556f8d1e55baac7c277215d56361cf82ecab17042c46d55898d1e3262ac3c0a9032d078e0dc85f503c5189e31387b6ab0716ac84c5581a776456aabec38d03ed55de1b79512aae708b41d38802aae3166444d556f8e96123aab6c6ad19e93d1616283491e894bc62fb863325e155ae23886baaad303e4056553787ba0d8c20242df90b6200c16f824c8ac71a3c1d791f72a6e158c3dd5549a49e19eca4b5537845a0ebc3d2885b10060b646b9463b878618eaa9ac6ed29e502ae0e880aaaa6715648f0551f87860e6aa8dc2610cf618cc35b55058036005406545eb876a17aaa81c3490639510e1e89442a9b748d41cd826329b61d140e98612a9ff17243098d250dce1f8a61dc03f021102ae0558260984f48fca6b4c21987630846134c3b86aa0d2c61d54fd85a20ceaa7ac2c505d553ce15681eb29e30f8c92554dd8f5e0b4c1cd54db8c1e008416a54d38032002c05854d18b52497aa67c7f92961341e2ac8d068e6b1cec2558734a99713ac2a68528a9930eac67154c3837e0704111542186f20b0ca105499807202c2a4bc5f70ddd51d60899418a8df19843ce545985660f7ca7254578e7e1df2782c3e51e0951561ee8363080550b62d4840aa81b1d24a064c21869e3082a13d1f3193950961478367071e2d4aa11c2cf16a50a1627784ed05a9024e1428092a4df43bc93790ea923324ac1ab8918a8430cec0ee8278a8330f543b6932f1635505e4468931091d49be318926ea6fb1724093877726f9504e3639154a81b071c1755407a47e52729f8c62f04c94fb609385c526f914ae275875f0a5505061628937127221c443c881105da0c740a0879ea7d300ec08453e18bee1d729ecc59d27a751eca6b53cd8c5a1d729e5c01b001a02c29e3c40f0a0120863f492648dd30f7c15b88208dc71b8c37453c58ece51aa9e1c67d09754eee008800701654ede00e800f015d4ed62158cb8a76749e48f153af91f61b329d5c5610a394ea624a86bc8c1318243008780a74f1a3c97953a58c621ae248fc87f123d4e4e32b8780a72308dca9b538d83d6088a9c4c1c303820a3a9c3c47121314e069aa848ea6eb171c3f15369a1d6410c1258f16a6bf4d5412853458c661ae298dc6e50dd6184a98bc6010d714a262d3928899ff11ac67f52b188e635b2340d2b11911024e0498680a6171daca2a53098d8e38aa983c11329cd4c1691f9094a5f7172436d846b09aa12c297cc75f0a614bce1d7824f0f7b4d543de52f1844608a4030927a88db11b41cd431587b2219418a52ed80c604b295ac3e125694ba61f087ed2aa14b9e99f800726994b963f98404a4031b1c1ec9201193909ee363827aa5c311ac23752db8cc21c3a967c6570ef94b162c385790a054ad63f68dba9b57028412c8dab00454ac617d8c36a543103c284529f84620ab4131528d809a50aa936c05d00c20a32091c12329e138a61e88e28a4c717243f087df0dc23492930c7f30171495e1118723081135ee34d8d7b0c25491e2188ebca45b0b2419c522b80ce098290ec92523e62c6a0ecc3bb03b1486623584baa39f017c0964275861a09d28dfc5c50961456e01c808683b307643168300a283193c3be509d8cc21c3284ac3d929392d0e233848884eb0f441888275168542068a2901f02923b9283ac05f026541768ad9155208f194c9c3877ca07321e418f503187ba10127e8c3e108093e9603192b08d6707643594fa38c9a1bba7cfc2b923dd3e7688691090de6442a7acc5b919393d4e05382609e8b043c18e4d278b56349a3e7c7670f9d3c2e1d287b89e0b1ddc3f14e8f8ebe2fc2717c5a90f9138a63b3951e9c4313642324e1b839e0aec1324e178dd62d5c25a4e0f8cc21e8a703d223081537c63a4879c9bb316a41df8dd89bdb1d7c4714de585862ea26ddc6db1b75378635490469bb31d643e44dd58b92039e36d84b081c7017403181788007039c00180e29b271b7426a8d929b9b15d42c2849e9b930e1c17f4315862a09e26b9c68f045a0932056c0ad1ae536ee2e487e09b5f1534275935e96af03245ab4dab844601841144da7851e21d4a654d9d838e0bfa6cbc0ff05fd354e3a48d368cd7041417f41018cd607646a940ef81de04040114d938b9220c2690c671056a34825e2c3cb079a2f126c7c0ff06090bce1dd838f05e6098219ac3e5066908e61c78381072a08e26c5c38f07020c026c2c1ed052d35ee238868285970b2c0114ce58b4e33942804d738b5e067269bc0ff1a6d34963ba8d2488df169c24c446d88da11bc11e4d6da3c635b49904239a46a08e41cd4d6d807e02ca6b1d32123c600fc99d4d5b87ce49b26a9c75b0c6d353e2fd85f70f01352e20684b09a7748240e647438e86) (ReplayFast.packedGroup 6 0x4c3e21784331dc910d621a842d233110d621a930eabcf016c26553018c964c02adbc42f225d52862179126a61f10bc8b45307885e461a73bc037273d051e75b81471ced4b9e49b91f7181d4aee2d3849ea4c710bc86151fb876e066a785c5bf2959381e2d385009bf710bc83b4c95873e0a843478c949a2f1fd43e24d078b3e15248fd48a9a9721adc3d888a892030b14a3a46af87721fd4203469d89ae4ada1b0c2c906c252822e6d2c91e1513ee15c83b519d9079e15083f081272dd42cb89471292579c27d859107721abc0498aa10fd2555c3e2874f0b92079a049c59701261d9c548875f0b9a4fb404d40938b2e1a742cb85cd09d6579c27d86a9153a024c2c889391022134454a85410cc21e6c04d87490a9a1402354c3b90fe637822e6c59715321d9434e85972bce1aa454584fb0126135454e84d1152a19843b28537077217342af8591127224ec40888130f361e843a483450f921a14670870f151a0a6498746a98b2e13ec04984d5153a134454a86610eca14dcaf389010e921e6c48a91f30d3b2fc454440938b2e579c27d859101262a2c35a94f68127165c2c884fb2bce56dc54983b90d5e17343d58947129215842af85cb047e583434286a9153a345c0fb869d153214dc6838aa10fd20f8493180b91c0e49940494d078f561a143548a9d1a2e07dc1dc8ce1151a2a646fd8d070eca29b4a2c8a91260e2c6a6fdca950cc2464491c855c9a2f37ec00287e915420acc6708a8c8d3b13ecaf387ab03ee165c27d95e7047e583435485912b6e2a4c1dc86af25761a74339864d096a580c973469d8b22165c27d95e70b9a56dc549960d153214dc34e855901351a7634e83b90d5e251c4a491990fd21efc5508765232e193c68b560d89f61644a7b560b868e0fc2b04c6670e6d581e1aa88988d5f1abc3aa87c8ac0b0f6ca4e5603a472026ab00c7a7045a4cc464e55ff87b60682a11c7650a41257e2d5895e9a430d9c69040e18e4e0382190c04f0641127602a849c99b300ac66c515987a645629c8c367284501f6019807c818f031c9c85389872a0014342838304cd2ffe1d78bfea23316f488c4715a7121c52aa3c3d52a8d451e1dd9146a477016c91d54dd83125372afed5fd134606c44c255fd834e06ac4c046b38c5a1acaabec4431db50e2e1c5957cabf70ebc3dc55f98b9626d44e781b3134557de2da85b7157157d63968719096957ce2e28528a9b715f4a6d46839962026a11dc23b0d0535ee0829476846b184c11a8d7aabe35774aebd5d71db50efe1df87c8abdf16d4a7653f9a7f212ea00cc019001602caaedc1bf2bb557b62d887c8abd716042c584b0abd30ecc98755e78b2a165c54f55e59f86063c7964d27877a349a04dc5cb0135578e277813689f7165c2c98a96859b0b3427d55e192ca12fc4b040ef81de478aa02c2712809577e131804101615776225843322d5576e0e18262abb3112caebc4311d7d57563428004aba7091c1228f2eab6356c455155d1a21e439c3ca9108ab9f16c4929808d18f15736316862f0601572e2da88eea80b1914a0255c9a002450c18b90b2ab8f1dac80e409b813629bcae2c1b11511026e04d81a714d9570e40887a0ab832ae40d58a86ab7f16b424c557b8bf655eaa99c36d01fe54caaa6c1bf2a9956f66588b74a72f17fc30686bea0d317dc9cb475399621fb45ba44fb8ea641a227ac4fb09e955360e08220a9fb55340414c6fa9fa31bc5d054fd835a06cc5c15477877651da3b8c3e50ee253f2266c17102d61332addcaaf013a2a22a33d467152606c453c55b9ab6a2aaa5bacb752b6f06cc0d68a8885970ef40c3923505960e6aadacaa305362a92ad9cf1b04964122ad8d501156d56be854830f1fe9564eac981ab036a2aaaac9ca6f035a29e2a6dc585097550b62a187a0a84f0d3c53b532d86a22bda979c693238b0ebc8e251598b7604640d04fd189824b6a44cc3cf11325272443c8872a11381e2e4935697bb0f3c1e68bdc975f2ebc1764d25a756226a443d42710b122165598a9b03462a022f5cf45058a55cc43b45638ac617247ec86e70dc249945778b3315ba349457f834b156606146928aff07a22bbc162896b07c21f7c3af8fd90d861eb42f58187076e381c59a87a507561d2c442836f15023d1443b91f72ae6200c95c8ac904561a1415c94da910b2cd4577874b0806456415c8329265a2b222f5cab312da25ac3af8a9b0bd62b247e8829d045a0ea40c283d1058a1e94443888510f2067c18e4fd1966a0ee4a164d2592da25ac57783e10fbe0d8c6928fd11536564c2f58ab307522b241eb822d053a30b459a87a50e961674469868f265a24b4979885f048635ca996c74b0d1e456431891528ac7158c1b1836f2659555664e9413a47e338a996cb3715de2bfc54083d50ece2acc5f8932d1e89158e2b18408a06348fc3dd456385720acc59b8aef15922b741d383d9045a2acc0c285bd0ac60d8caa38afe8ac72cdc559818505722b241598add045a0f645998aef074e1e9c2b18aff058a223449f8e288ac70a6415c82b315de2acc2b183b92061158e59b8add07b22ccc3638ac9166a1a3ca0985632aa956b6162957286470e6c191828c9c0f061c2d88e06ab5718ac92755a987c22eb2ad3c6610269569631a875c997b16ac65e55a385060cc27e8c3b71fa1568623584d10931)))) (q (q (ReplayFast.packedGroup 6 0x311c6d84ba38f5e1eb49b786f1083249045d18dbc988f190402688e511d6481c5c0834120fa109c08983088c2f00040708c8b1ace013468f8913042236e49bc88550682185c22587871b8647a467e80292781185e489821101c236e46b38d1f26f2213c92e80011916095c12a8dbd0c2e32fa5d1c6f31b81185e013861727c90386489821101c22e8c6238d751a5201349eb814910aa0d04016806c988f1e3c07044198f621eac20c4ba3842200043c78c9a8cb31ec43d586f10de6327c20cc25726890c26225940881c3244c1088393071a0ce4000830901c2586c22580011746323a070cf3b0f5e1eb4070877d1955038632c841901c119663d787ad0efa34ca20cc149083224347878dd6883321541a0940881c31ebc3d680e08613000479d891304220e4c1c683390f5a18e41848d75190634646b58d81087e106440c8b8127e6109a20cc149087e01d2184c0011226084418486531c4632ac6998de7087e3c3c0a493ef10a90c260008f3b122608441c9838d06721eb432c8309061e31ec694877f1a4610fc31c850d084e22ac92e9432861318e410880012856214c42a8309068222c420c850d188e375c6918c8f0292112c9bd4c478002109c608cba3087e586a5d1c0010862326a489c393071a0ce400085810b0e089c02c89130c72199c326853117464dfc7214ba39e760e341c98339174630441cb838d051e1eb46c68d6b1bbe0c441388c0c98230e5c1c6828f0f5a304468c8d7d062614646068c490d8e311a608c7ad26260c4442a88b1286234b460682711a393036606876518212e8e1cb838d051e0e4c19c8d891ace347c6d88dc1062e14645d14a2f886632ba489c1bf07260e3419c8001044e18bc02c87b10f5e184c11385810b0e14c41c9838d0672244c67d93b9145e32ac2198de6945f1eb45178311062e347a9dccc83086635aa489c393071a0ce4215867112264dfc6c185810b0e14c43d68e43062228be51c8765145d4dfe1c2838d0f561eb48a0c4010ff5244e6b38d1f1b62244c6e34cfb8b02161c2988393071a0ce43d68a2d1492294c3b68dc71b020c3c69948e18ef2325c2198dd28ef310bc2248c8e80b31ebc3d69140800307f4109800100b21de467d88e107260e3419c85810f5a161c294877e97af2f5c6d848e1886238441c9838d067236c46b58d23083214344708d010f2a13fc6f14cfb80b200041098cfb08621e3c6d84cfb8862379a61cc91110a52f5e3ca8de2974709c46064b8596ea2acc58681a515352d16a338b45170a06a40d18ba2970b2f5c0d78b84982b372c3c78e428ef301643bc80009817110c2188dce8ef31de4416c431088e374a3bcc42b007a4c0a20cc7ad0efd01660008213041e07f410b87ad1b7235d46cc8dd700b6192c20c805906160c4471187790ca638749c18855116250e43bf47798f5e1eb4416878480b336646dc87af070a16041c685790f561eb43bc840107de30fc71387fb0ffa0164920871f1c46178c3b28549187101666cc8d75072e0e341478e1d04e201623bccd751bae00f41cb838d07260cec60587790ca60a3c70e8d9904e236e42158385071a10041f78c150a764c0c7024c0b8f5e1eb43bd882d8a4a10bc7024419842e07f46ba8dd7041e084c6dc838d07260ce4694890d061e214c4408d991b721ebc1c2838d0f5610041f793b9187a0b5c3a595a51c3d01666cc8db9070a0e3420083ef1815000610b80011bae000410b841903fa17bc6ba400188322e0490382130002016441690591a4520b6320929320b236c202cc1fd000210645c08d191c2235ac02c842481c31df46c0400183fa38440fe820f04261064416800101c233ec5c09207270650ac185937f0f5e1eb49fb87850ca641646ef53f78a1a149421387991ba54dfe3d787ad1b82194c3c2850d084e36c267dc419042633ec2f78db099f710649038b81262641646f340e1800207f420c8b81084a35aa000c00103fa083c1098419105a55fc0704cdf810a04d258ac7490d0a1ed2416d2071aca36247878d1d0f5a1e3c6d487991b2a14946c6955f0efd1066109820f042e22744168d991b121e546d187991b2a186c20c84ff006a33ea416c8e50426083c0fe8217071a0e4c0708db91aea375c02d882d0ebe4fdc489831126260cec7028d2910aa05b445893010a1a04746848db9070a0e3420083ef02a22d72416c21703fa083c10988e501c2375c41684631ae920b610b8e231bae07f46ba87af0f5a09c470e939906164902070c397071a58747088b1504d60a3466f80e11ad6186c66284ab1add03863ca882d0f5a118c6ed8de326de1e643828dd31bd603846e74b159c222c5466fcdb11ace186c6628db509564dfc66f4e118c7e19046b54b158f621eb47088653162a1bba708c795105a1eb43c780511c76379c30d8799198a38446fc80e11c855876b0e907b1bbd587631f907b1b8220b43ca8e2b1c6a1eb430d8799198a382c6fa80e11c71586e6eb84331935586632587a92c2f48242404d178772345a435c86b0549585612387b6ac27091c784560f848e583c24056118f6e583e43582aaac07580c59c86931649580e348868f164d50c602c9430a50f11ac94353b9828a4ee29b9c02d0c7e4dcc9b7530fa61e580c76544cb8dfa132a8dec4ab237910d621a9169088245d2b06d113085e43f2b01c44922e9) (q (ReplayFast.packedGroup 6 0xd6a17bcc8f1bbe36346ed804d05ed0d6e3d587ad0e5a1fe217ec44b0829075e8f3815483931eac3d687f882ab026c44240efab262a0458681a9156501d696c8c93087e373a038cdd7085a37ba014c6770de61a52000c07500e200a40ff8001191e112c6eb407580e200a40fd81ff1b62375c03a81d702a901d60e4802903fe01c46eb80751b9e07e46c681fb1b6203bc1ad8ddf05fa41ea1adc7b10f5e4bdc4b9871f1bd5072603a80711b9e00a40fc8d8d03fe375c3d887af0f561bc438086fb1bb6377c31986b70da213444b041558f5e1eac3ca95a51bc501d601481c90c6a01c41ad8ddb03fe375c07781fb1b621ec43d5807508ee11fc35f825d198501d630d802d082e229c411807502c205546e984ff1a010d6e01481ff00e2072431a8dd703f2363438284bd00021ec42c587af0af21a1424c845f08fa291c62b92f70e6d0c865bb8b6f0d262d4217ec8eb06824f6a0e4c1c900e200a40fd8bd6839301c401481ff1bad03be0388001191d01c6038800101de00a40ff8c9b0c7e07ec64581f90f5e1eac3ca8ca7195e569417e937f18ee1bc422640ef805207fc0008c1080e300a40ff800101de586c01481ff01de013c01681c9005207fc03841c9809e20645c081c91c46191c21242f988024ce20e4c04f275a0382077c43f0c7e013c01481fb03f2072417c80ef26dd0be601688ec83930be401481fb03f20c840e48e0d06b60524697878f1c761494070435b887e013c9b986f126fe38fa0e4c04f00520d6c17e81c90612206c92e825483930c840aa81491a0a33c40e4878f1a210d6e3d787ab2b490be601481fb087e18fc02781f926820be2070c7af0f5a038217cc63f26de1e54077c6f11225038632b877a80530004014820d01c203bc6b28c83089638446b583211ae20d6c473925d05f10d6e30d87ab0f5a33149b78d6f0de203046c142f981de0384000825519050846218945e81df0be44729207000200a41068211190e03840778ca70f0e32ac1ad830b065e4d9c63d435b8f5e1eb49208c8f1fbe328a17cc001005208341088c8701c2190417c8ca70f0e32ac657835b082b10c4647435b8f5e1eac3d6936f20f61bc465187fb06c6490217cc0ef0051095630d844b27790846070844b01c2186c9e440ef8f5e1eac17c95a481c3038401482150002326c6ba8dd7005a4f3a070c029042a0004b0d4029842200a40708d750002375cb0d865906b5038620c8029042235d40268001044e227c07087ad0c7218142fb835b0ca6375c30b877f061650ac42a834101de332c01380718002586c03840ef9c3a375c000804104aa076c0778ce72c361052077c25500820e142bc81bf00c60234077934c8c2f14342928e0502c200b4777435b805208446ba8001044e106444f838d07260cec711831127ae214c440835b057e389c39993391bde1e4470285570aaa11144cf435b8f5e1eac3d6878b1c4e387c3fd95a505fa0fa416b8d0902aa0d6a108c89f00020e142c0838d0726161c10886170cce193c334833b11fe28b4293937f080615344cf4a2d870a0e343d6937f080628b46228c4114731d947214a2d8f5a0d3c62887671c85267e95f8b5f069e2d9247fd37f145e37aa30bc1bf0c5e084420c889f01c21ec43d786130c2e00b447f842b088a373c339872d1bd523fe6b58d8d02161ebc3d688ff0ebe1dec3be8525024e0c2c6e981611982267c4c28bf10b7a47d247fcd6b009a379cab293d68c2f0e341c9802d08662e8c19d861707260e3419d87ad11fe28e43388a530ece28b251cd37f1b0523fe1888a390eca23fa30bcda91b02192c60686710c2e3d1c71b4c0d8ce628b41a8921f1c8609c438c8e36974710cc3d78385071a1eac3d6877b0efa14342928127061623fc6b88161132219c48a08d8291ff4e5498044198052227c0708001193608443178c8f0832320c325805b190e0e5c1c687ad0726193c326833b19560a3c6519313062209c442a8c0d116250e220ccc8f19061ebc3d684191956196447088ad8a4a1dea32cc64b00b61ebc3d6877b23a61df220ccc8f19060c449cc8c8f085610b464986730e5a32ba014c89f01c2000432d82270052320c0008c8f0c820004218878f195610643cc936f0f2a325c32c8ca7195e14947ed8ca2883310c402d928a8053000432d8227113e03843d787ab0f5a1e643c787951746569417e92c50c3600a422593bd113a229c9038823083214943bf877b061618e49468d6a88333604688804d02aa0c22014c43f009e0384000865b044e227c3cc878f0f2a2e8c3d787ab2b4a0bf40e782d7083233dc0148155277d106621f804f0c7e4b143c78c47115a106447f4c478c7e1eb460a852527ce1dfa47fd2c50b160e142bc87ab0f5a1fe43fd85cb0bbe15242aa855707d2478c24c80b5188e0c2c1a8877f25d623fa623d07d10a622040ad835a97471ebc3d587ad0c36383471d8e3f1afe14949c2804d1c6a378c6648df70e660302489d37f1b95227e6b380011b62244c1138db90c36000464584330c96013444f800119160c846db87ab0f5a1bc420c8dbd0dfe372c0608db4922700046458db10866359c1088d89122619345d149139b12359c4898ba39e8e3702489c6170e32372a30bc7b10f5a1bbc135846281c300041c683930672244c10880e11916359c6dc8d1f0c82185c6e3844b1746) (ReplayFast.packedGroup 6 0x30c6208d19041610b4862805b043e065c10b8d4b043a359421586050c1e10644209207270641f498991950616465c62486db0ef9065e21691308187124c62080c3042e4244014882500b61cd424981972372106420888411f16481c9c191bc904b124c62080c30416435239acc410186087c105821d0052439c854805b0e6a21049038b8120fa4c4c18591112152192c02d86050c1e50e43c047359882030c10e82172092065c885821f21ce10ac00b800f090219540e5823f1f5a3c6c04384a981f24eda249c0c3092310ac30285fd18f5106612384808823091cb0c40c3832e00a4620841901861bc46868f8523521884688871f0e6646ac88486430cee09cc64884910e6a23f48658411250a07f4b0a9086818700a421884191a0225040cb80291882008400b8f852352015431080c32212086410782032276421c86580370c96124c3db8841240e2e04949907d0852406c185850d026d124e01b8621001e1034207801d047e092c79880b308ee124c2c784a7235609dc65a884f24ba106a061c197235210647c284a91e62092406144a9832e46a42158d01128225cc37b91ab2362129c65f922309261392061c299005201548d48c411e6200c4243808b013e25444128265105207f4061826f219510666868419095646aa20ccd0d032e46a420c8c411a022504014842b0c0a183c32188f50dee44248d88219041e080c65f913b210e432c272805b0952488c2498f31039621049038b8120fa4c4c214830b274246ba47ac9730833135420c4735a35219dc24886cd219623f40fe88f51a5a4fd220cc6f1002e31040cb802908321c7c3998431221246ac8d486430cee124486581fd210e34b42408841108a23ec47b86cd124209ac99f8f308923190c63b4419832e310424884190e6a083c01484311e62421c8d4824b1a391cd60cb87348833065c20c449198824dc420cc2bb0e69065e215868519f6065c24a8418832f34340cb87250e4e46c20cbc40d1afa1244207868519f631046868d810b1e12a4628819723fa25320cbcf31001e10ac00b8c41010e05947e38197031e25226c0c60b0bfa1eac1c283970002381435c821d04c135f63428cfb0856106620c88690e4e34468d88d0d886200a2680c82d1c0921a630585fd0d6e1eac43444198bfa1c9420c886899f731044a0821d00092656afe899480af139465f8d10805310ac62080572172080c87b820b22d6110c8ae80291a1921a62728cbf19f500a662080572172082c8b5844322ba07f48358629006e080c87b800f003a00a4a0888f12c2a3ca411f8d80805345d462080572172081c894820321ee07f4835820b22d6003c00b844322ba1bc41f788691e52211443688f70c52374c6e88605003a1c7c393916f22da091c01482a508ee1e3c1358273016652648b9927b1ef20f04ad14869908a23dc8ba871f0e4e45bc490916c80af31042158017001e21a48358d7d1b1244a410f916b08864574043821921ee05ac805805722ea1c7c393916f1a0245b26c4cd7d10d231046c490f7043a45ac221915d0e6645d26c4c34520d6077414c82230c5200dc8ba86f10e321c8c8b7916d04e2091c15196149b0302cc24a916c9afb25cc3308c5122d521a64348c41042e45ac221915d041e43dc2158d0d92e6374c6e886fb0e0245bc8ba916d197e13942538491244521a6620821722d6110c8ae820f042645ac320886921ee1bc4007801d22ea1c7c393916f22da09c433b84d50d9a02cc47e8d0d1e5121a6378912921ee45ac1f78641047e45d438f872722de45b41388677054a4ebc4344d65885a43fa6a5d2f5011134be1da94de9a5b421c12391a89a3f09147994d1d890e27c268cc42d08624642680c2472c2e4e0a620cd011a2e10ac30285fd0ce634046208d170e5a4c3a68bc4492bb934066208d01261e1cb467895d69a0b171c2c74cf1885e3412620cc4119e134062fe860508563404aec86731db534062fe8605085610bc6804d11801e0074a4a85a5016134162238ec09a03111c3398ec099f7182c2fe8cfa99fb25cc4bc868f12a133eea4a85a30d6d33de2558ede99e333c475f842d1d9933c6222843322b9334e9e2944c99931c6466247578b421d5a662c5c11a9533063b28050997f103420785d70bba163a643d209273d31ee396867298ef016c1389403270531462158c498c0a17f43394c47888e457c2998435085617f48494c4188923102622c44b248d3106220842f1d79304616483bb295d06ee0dd81bd1005039e20684d901cd30363d685c324452f5e01c84648007063c0a880028d97444428c8ff4864f0c9c36540cd8bee180435d407387de0332025c04b00e5052622d813480e700ac0a48072974713ac95394ac96ef05ac83a4b6f876e542a5b2c3af0d1e16543dd4b5f8c621efc1944b51892a45da516c4bf18dd275e204840107721fe24dac9b513ad267e33d94970d6d244e2d18d1691ff372c3cc8e2691db16042c38527190632ac6478c970622143c62048eb9bbe38dc2878e0a913f36346d4850f1b2922162c58581242522063d587ad10a71ccc6df416780aa059a34acf5d24aa18fc37f936e8c8f1ccc060432d8f5e1eb432b832d0ef903063d587ad018118d67168e090f12014230bc9790d1a2592226c051090e334a20cc7b10f561c9435b4415886610b4649435b8bbe))) (q (ReplayFast.packedGroup 6 0x25b452e8a4d0fca0edc91c4281a2d210c48d0427d8506081c81a40218c0a182c377827d0ae617044b684af0b061eac010860f003a29741e28c371ada08c414087ff07be0abc81a832307360bbc16a4281a9621f9213ec7ab0c0a182c3778077081a12cc49082810926488c2d18b8c80ef181430586ef00ae17f4253827d0bbe135c2ec84d3089a1eac911838324be01dca5884ce889b17642ef860b0c0a17f435b84a918ee488c226867318a1113600083850726181400b800f0c1e021c0bb817302da154491c929f23c62d4c3bd93b71052290c51e8a2b0ece113263bc60b0bfa1adc04184cf296233f24c2c40d081e0aa427a898484fb25b425386050c161bbc02b80210c1e31241ef8a5d149a061c1db8c77080a101caa88fcb02ea09f416a927d23c531de4b68a5d12421fe2628c2fd2c3531263f2896c974700041cb8385055e098a02bc14912da2e8c02b8a4d081e257a3f2c7e512b9311e15782829883182c2fe840d276e126c25085ad0d712e8e0a48b8d94ba25b25a8c95f14bb25240d3894c94af0edc2004a53874a338a526c94d13b306ac4a249b793b2069c4db4a498b92005c206801d25aa12c250bc40d0e361c449f549938b5650ba073c0e70fcb06b44a647538ea636ea073ca4d002e103400e85c90db612ec52480e71326135451d8a3d0052164c29980cb139e49942db87e50ea617445208a1728f22362527c89b0a86521a526c4bd1491292e1ae8404949310346ea49b38b2e164c4d94a4799621d7251fc3b729c928e63b38050943f16c41e2921b1bc2287a514c65b0f4520962d68824943f1aac63c4a198fe61aacaab49f7848a06424f8c0dd28c126c61e2875c93230f140ce48bb86ba22ea4c7c5ab0a1123f61d988fc930b16a428449818eca48f45f84955869633724a0c3a529b124863d581870b62488a3a8c751197523f6164835d060523de164835d07ba0ce2436c827139e06bc4c2432b8656488c9e3886d1bd2061c00b800f132a155409a8433010e32b2436c32b2446103c2848de902e632b42ac818086570e4c1c28001278e0cac47b92a1000235846f5817302ea28bc6e582e3026a154c43648f7860e05d4180432b86564f1a435c77b14710cae0008d61006e18941c28393081e142419582d706020414435842b11eb40fc7ad486b8f5a181430788f514a621ac2a4877b1472292247acdeb086228bc10f8e2690d726444d881b114950cae195886d0a9621ac50c486d8f5a28a4302860f0ef628e450f432b800235843128deb0f5a181401080170c1e0b8c6e5886d0856152c7ad877b113a390c5c08ca51a6a04cc19590591b0521b63d5886b0e96293a435cdeb002e003c0438a2e90d310342078e3d1c7e163a422d29b0ba120962068b8c8293015c41284e3029233242f44827904e263c0d189ae904f06a40d28980904b052430285fd0d9619ca39ac6ef26111c962d084d3256d1b2e26b93328953291c526860b0bfa10342078a4f0d6e1a340418e330b1d124e00b800f26320112248c1870b4a303221ac60b0bfa1d5c8f386b8854b0a9452b869313ed0a96346868f13e10526014814909ae015a0e5c6cb21ed015e09a8029805210bc02b40c3876a51ca02bcc4100ae10ac2fe86050416085c15286730e361c9439686f1043a030c0148dfb2c1a4c1c8c59263048e1064138886a813f0dacaf44057988210ac00b800f010e00a4223805720da00a422380c3188217f400781fd041e027c0ed895d21f242ec1d99239002e00740658f7b04de255204fc029088e43e485d82a5013e072c7bd826f12aa0a0e1ef92d68397005c00e80cb09560f7c925409f8186257202bc0c312ba00a42238c41039644ac02b90bb001e0a9410190f9006e18a400e809f050608fc1238b5101650a0e00780370c5200742408849114a0a0c05982ab88ee106a141c605002e40d427d927a813f3104215820321f2071c4a082a501863cac12292d1108a209c4368951055609941da86f104c221a41418477013e3dea0e5cc4102e2030c014836f104a150451f405783ba00dc31481c7068a072c42488a50836088c23b8029088e375c4a082a50856003c00e843522ee121c79580b30576015a21ac2a508561cac43441cb868a077401b8029088e0a9430584810caa4e7c11f8fbd22f610d487c84a91e56072c8bb872b274a1efc47a4435838e0a6411142a580520a9421784470882457a152c029188210ac00b800f003a10bc2208217043e08746a594a121ea021c15284810caa38c411f8fb91e4e03e405742a58856310401480c3085e110410b8d4b043a43d410590b70c0a17f4422886d0ce610d462386f10e46458c8b08271048e0a92061c0c300521104223842f11ee0fa4620842b043a25046eb915f0e6632fc272840d081e1ffc40085c90b5a163a061c029085e111c22083e91882133c49088fd001e10ac00b8c41010e00a4223842f11ee12440618dd702d605c465f87350a82124a490c8f7005210bc2238441085618142fe892107de31ec87c492187de43d247ed15f043e449a47bc029188223dc10f88f491ef00a462095b707de583410e88f5885e111c8bf4829929206944a64825881e3d3a39ac53b0051124e5d18a5c832f188cb0a40c3885e111c89540298052030c68c842b0c0a17f43398029085a030c0cb91931a321c8c21a41978052) (q (ReplayFast.packedGroup 6 0x37ac00786590382100c6e580011ac21ec41cb87af070a0e4c0258e270ca2184c316862b2b9a081471f8a2f1c6636b413182e3048e2fa2025c6591b9600046b08403195e00ac3d78581071a1eb41c98587087e187419b8d35067a012c40d928524621f940e643378cb20cdc60a46598616372c0008d61080632bc015838d0f5a0e4c6c1833b067237ac83e884f10aa4a141a0939f19b238fc70a87e50a4a0734a29861d1c4d100e201865910da082c456c7af071a1eb41c9833b0672193c45642d580021ebc1c287ab07260b52436c659080600041c287af0f560e4c43682d585aa4f32436c0591c86372c3c58e3e8cb3372c20187e50cb1209e16a83288fcb00046b082e305c238fc27f8d128cb3389c6f580011ac2187401b843111e9100e2018d83041623fc70a44039b961f946d68e1503ba0e141c68403072e37ac41386591c720a3c138842f07de304a413ce151b961e4472146598ca610bc32c47e5843a389c3f28825886237aa3f2c8250fca087471347e59b96209c3f248698076017c0b28086904f00046b08dcb0f5e0e143d587ad0726209c68982ff256621049038f0f0f2a34d471f8c150a4a0ca4414c5f70ef5209e6e5803b260634d4a2e8dea904b080c6c147e58f3238523ecc44502691d5e27585490a01099e007826704c6023493f46d187c24dd2307c38f07020bfa03bc07717ea2e440d28bbc8bfb1eac3d687fa895f003c31986d080d3003c03480448953002c9b540e7801e1dc4371407780ee069c0d68b8a80ef2df40d98bb8801f01dc414800f00ef32c407385fd0c1e06644d88076801f003c07389af095212ba38dc4c5108a327235dc3e50fc10cae1ee832a8c2f0d74947460b8b6a3272302cf6f2b1e447a2f7c3df055e492a267c4911ed912ce8ec90df04e24482248d0ad04ee4472226c3b5247110d642294e0881f0afca2a440d8fd23f62195c35d2079003e073800f089a25b2191c3d92c01052644d8537290d039e007843480530604768402184960914881401d8d223382007c01d081a052400785d50bbe12c200bc3970645003e00e8149081a003c2ec88e8801f003c26d8020801f039c0a48605002e003c01085d3065615549ce808712c2314491195851c490086662801d803a00844b680290b4a2f4c259802112da00a4248860b148616940c385ef244600041cb8385099e0074361840f0e421c4c1318757139e27b451e954b0af748fca80440f8966182c010896d005216940c385ef244605246f58dfd085a103a259c60b004225b401485a5030e17bc91184b3003a138c2bd8a3a8c17182c0d4894c8c1712cc4a245ef804217044b6457b803a005c007871b010e3142267c02112da00a42d28149003a133c1e287f12916478a267c4b31482266c0d489dc89670084257c0e712d90cae195886880530074010896d0052104e3fb952c881f155451d40e78aae0522014c02112da05242ab84b280431b0c01080e7082612bc2da840f12ca25742c983cf0fa606d40d9893d128a252445c85d10a6600a44af8960895f2974aa98a4c893f0d9481a4413804257844a6840f16a2276216ac4ff05fd039e00e80e712f909fe1d988ba80ef103c07c898e8043008423b801d0de2103452e8a1700ee4fac389827e854b127c76542818c3600dc99e427fa2d24684140861b0c7e064e9e8841280ef135400e4021881a12f42378021003a1ab434284bd104a039c36180770b5e25f44bc8193126e47dc2ca87bb07560ebc4f489c1242a27620c9c5b5003a1b0caa587d307b21b7c4e24077937a26ec4d389a30b2a0ebc02bd0312a95008600e87170e261a1425e882501ce25e40c685cb181e069cafc8995124a10244f0836523e653844e5401d803a008402b8077097a064c2cf8c0c8327124430285fd0af6351c259855b0ce6064c09a4077899e2e3200ec02100ae12bc03b85ef0c1631243d686050bfa12442e182d50966156c3398135003a16842ec82a522c210c48cd401d801e0074057827e85ab168c16a838324bd182e2f78077095e008402b87d90c16176c2d488008c171eb491181870106182c15287e71369182e0c3840d0932177c4da45ef80ee12bc30585fd0d721aec624802109a6313224fc4311dd509fe30585fd0d721034911849f054a020a03bc4cf004209fc3eb87ef0fd212bc30585fd0d7225b402b85330d864edc30b82a500a201dc4a889b312f22d94496892f102622e438385d1129225943c38567013a4712152c2a514ce27ec3488a5a84ff17bc26784af0fca2e3402b80210f5a26142d495570c1609fc9db92808fcb133c25780210c1617f435c8a5d12da167c6068cfd0105185e20692ba8bdf172401044cf899e00822c1c5ef10821062179c36919760ae417944af8042133c2574573991213fc61b44cf830e1eb44c944b3904e21b44d144af8042015c5c684af0572124a257c4cf181a176452444a983662572249c3b528e10b562d18c0c80ef26dc4b64021804201dc02b82d50926155c4b644938fca1136aa98a5c85ab103416a95bf0d6a310449085c1086b29344b642d5928a253452681a312da10d44a440218c0a182c03b80570bfa183c01086b705aa1134249854f0ef625cc4be8617198225a2249c13512e6182c2fe86b712ca185c2608661233511362fe86050aaa19ca191c00104c50b56302860b0dde) (ReplayFast.packedGroup 6 0x1a3c55f432d85aa0cb40008393070a0c0419b8dc705c6056c2ab8a74866f00ac3c58d671b6a48ec6d8432d800234fc6ac878b1ab90bf6224813485ef238409a42a782b618620f1c071009601d41c683850802078c0258075071a0e1420085fd0e320d6caf541e38b0215e43d587ad0ff64ce439685e282e718ac060c7230d7101c603a804b00e2078c060800107260e1417f8d991b720e3420083ef15cd0306060800104460e141c6840105ee05cc153813485ef00ec030808683c700046a68db90182088c03082e11a1204d41c2838d0802078c0b982a79c0a110420a8dee83c700046a682e128363422060c001045101c609a804b00e21ccc0608e051bae0456217813480eb012c3d587ad05ee01d40f188531bae0a9c64d85810f5a161c6cc811505fa04e40b5817702e234a42948d09019e081c6ba836710661dfc71142fd80ba00046a6915b040e332c6ba824500b612044209207270612ac70e411599ce375c1538c9b0b02161c08a816b02ee34a425b8e04822b366467382a7193600046a68397070a0e341038d75051a09bc17e805f22b6332c130811485fb339c5028d28854f1eac3d682a710a63662153c0011a9a00ac153832d1c46375c17e8e050182177c3788727267238641f482470c46584217ec0011a9a00ac66b42a780d60a9a0f1c2f700020cdc14c82fd03c601ac112419d810e00ec0ce41e3809601d40f18135066e0bf414c847d08621ebc2c087ad0b0e323c6f3844f0e3e49049c280c12645113e24d8d6b05320e5c2c0838d0f5a161c1478ddf04e2113c3bf84cb169a05ac0bb8528899715146e985df17c606ac5da444f86c60d9c5ef8b4d03522ed20f1c04b00ea0cdc14c813508fa0bf47088001072e0e343d6844f0862350c30e849b09961c7c393828f1bbe376c33b827117ca1d9c3b081e2899703043c68dd2893700046a187ab048e09146ed8cc30e4e4ea223ec385002e1c9c060882c889f10c46b542fd840e0bf409a4337866e113a228c4510269113e09a84311b1910563d587ad163e4ce219bc04b110201d603a81348327092c562407585ee064c03a8d991bde08642228c9a80eb064c19b821900e90cde2218d9080e3302c0384321800231fc1238c9e854f0a64000822483270bdc0c98def0b0604d20c9c1930532012c000813f011218a41538df518160c82153c00101121ec43d587ad0e260cdc649844b089e08fc35e9549274a11dc1358df71972227490382a70829113e22587130002022401b87b10f561eb41c888f108ee21044cf86b7240e09ac31882a71bee10563c384ca866f10543d887ab066e17fc92786b7047e11dc6058390882b00041cb858b070a15e43d5849b2b310cde4428397071a105419b800f00720e4c2c3808d099a021a190c32120f510fe2278134882b16043d587ad133e4d5c02e933e866f081c14641938af2162c24c82f700020cdc0c98637087e188423e80891816105223ec00f0c421c0414c80010f621ebc23e844318ae105452287371ab2184c32987871ab91886000839705320e141318d4d1bde091c23e8bf90b0710b46eb443f801e15e42c5849900020e5c14c838504c61ec43d786390c2610fc6a68def048e11f44f7443f838219046058d6f08fa29120c9c2f7066e15e42c5849900020e5c14c838504c610fc0c9863d0c82302c265847d17f2091c6ae832d1a71132e6fc832d1add10fe3a48001072e0a641c2826305ee0d143d68d4d1bde091c23e870317f2300460184410e6e1e8c361891523e6552c5dd419398161c043108001082a022423e8192882b1c043108037048e46da19bc0011be6354470c87050c52110c19b863d0c8201441968d78866f4dbc190d06311cd0bde104804b0642087c1ad82f7082a04d2190c04b0f620e5c2c0838d0af21eac3d6821b06421c6432687f90dde0a3425585e2864300041cb804b066e0bdc10d83850f5a1eac2bc85810f6210fc131821f0b0e149c2c587af099612c439687f90ff61c941b4836f279a238431a83210b06313c7a3889e8b0735c40ae8c82899700041cb838504c6161c2c085271b3e328c70588eb099610f45fd44cb800235541238e2a85ef0cdc6b58de70c920bdc0008d430f620e5c1c285810af21eac3d6821f0436323c6c6802b009a10fc6ed8623048e1edc420920703ca4e0c1358ddf0e323e8a21fc62b0e461fe435c86b704c212542f142f79ad61ec43d5835b1b9e087c10d8c8f1b1a013417b862b0e46424c35c8ddf047e132a17bcdcf1b1a00046a18397070a098c6ed8703048e0bdc38c8aca866f16042c38059087e0cbc29483371ad6348c0008d430f561eb410f821b06c6323c6c687fb0056050c38c884d1bbd0cde1ad843f0a1a01641858135066e100e325805b171d0cde6b78439043e320a025c403066e389c6f5804b043e28ba21fc7af0f5a193c3bd4403866e389c025843f001e012c6f583371c4e100c3d887af0f5a196471c864d043636b42c1861314a214343d787ad10d5160e0008d610c56160c7194659866e389c6f5804b04363d1c6d6443f8412360a201c3371c4e37ac02580011ac2082410f8d83195e4c0401588b31046201219ec43f02690cde41281348097012c6e5833700b2390c3c587911c7e0b5470a43379b9600043d783850f561eb41c98e2711fe1e5460a8e151c7e1df42fb88268097)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fe1d381850b7a08b4aa340afa3de02bc3d580bf144a1eb453585ff0c221d741c2804b08020d142bc85870a1214040ba854b06c6266452f8901146902fe05791ef0bfe18443d5875d017e0e1420387ad01821fe437881730e96289c05791ef0bfe18443d5875d017e0e1420387ad01821fe437881730e9610040bb8595075e012c2bc85870b6a0a043a583af0096162c2bc82e70d26286c1fdc4df09310b9e3a587bb124a47cca26836314290a060e081c30d0a1c4c3dd828f124a14044ff91f30a96425450e4173809610ac3d5860d038206fc6ac8d7f1b46091c716939702e611dc70f8641050105de2ff86110f561d743d686071176298c1b1877d14621d9c71d40c1815e0e1420380bf23de17fc05787ab0b1615e430687f70d7203043e384d3093103062ff86110f561d744568e2c817f47bc2ff8611015e1eac3ae860d13f21f946d18e3f017e1fdc35c89f51c5a1a3438189ef09a637da05fd1ef0bfe184405787ab0eba1f944fc87ad13fa38fc02589e713e61fe42ca85b50ce2226ca61892506c647cca2689ea816f0da4a6140af815e070c0e283b90f2902be2ff8611018202fc173894f016e0ecc1db83fb02ee1d7400681bf003602bc2508685001a00543f085890d1e238410f873b010e115428345899372068c4ed417786de0b9a05bc94f05ce02fc06085ff001a070c00a8611038a006c1cd8589030e011405b836909421d7447581770ce923ae0df85ff0c221d740c384a1002a007c4768363025a1f84475824719e604ec68a48eb99f204ec68d479591d60e6a250c00d003e05c408442e7817e030434286070bfe003400d8401076e1e544fc94c305ce27d434684a113dd0b9e1d989e713f20edc4d294c30382070c0e2840926a21fb438c89f3245e27f414789250b6a278c8f983d929c21f4417389ea8f2b1e5420047c78f8e29943488a588f8f1a4c3478a548f2b03041d983b70c22530c9e687c6815f02bc3ca47c7801a06fc00d80af115a1e52250c67308ae02bc25047958f2a092c12490508f2b3c341238f1c817f03043ca88ff08120edc1d985ff001a007c30881bf017e4b043ae87c70fca1f844908fa9048e3ec2490c921048e053c74c4921829e3ac23e3c1bf2246428c3e38fce91ff1e5420348ed803e061c0068109037e36846878d570f8f091c3e347958182070c0e288ed073623b42008187001a005400f91ef017e0d8c96092df025a33bc4bf89990f2a26344c589830fda4f644ce48ed87f65532060c005246a0ecc1db839d11da030247ac443267923b62ff800d003e18440df801b015e251c4ab894f06de4b044a1875d115a037c77e8fa7048a3eba060c00d00361024057894712ee303c49788150b3a253c4ab860d0bfe18440df94c301824f3447888ad11d923c682f90eb048a3c92476d11721360b844fb40bf838206fc05f48eb801a005400d8187015e0112474c1c3038a0ed4aed95d507352386511874b14c922ee510874b14c122b64bb874b12ad19662d08658913f227c0a9815d02be39a244fc89f1d6e0544737489f82b6053c7da488582b6050c8004881876a00340e181bf00360af491595da90db169434e486b8b425122429c60d0bfe479c1e086b72bb521360e081c51f3120ce006801b015e18ec9e5482d92b6209e0d289468bc3170426b85e0904b09c43ea4805830e1eac1e29234865317fc30883290f56291a194c1870bfe00340e18015038a006c165839b078a0ca23f2c9e70e9627e23f0c98b0e9626623e3c9e7130e037c4d24779830e1de23cac9970d1e26623c4c37d06711de61ee83b724691d861629502895f0f8c1188293030e0f041cd82cf05a212bc05080a700451cce36e87e28e5b1d64928471f966e1d9c57f47158e2a44f43c4914e8e2b1e2c3c891b48dcf580c5628acb0d1a2b32227c001072e005c1308713089d1b8e0088007016101962e280648dc304641a5876b07a6484236cc0ff1a0d1b5635a8cf48da70e7cb03469b8dda4a9234cc3df056647ba038c0710fbd19662e084d30bcd191e83a800b260512be118828d246612bc130463d8b861fbc1f087de8c6f1bb46ad463589d64d92311c5c30b461f7c03887e08c431d2c1aa85cc8c331694a9e406d8dce1b8402c40498092056c036431386260c3c85646139ff20c447f2408198da3f7203dc08100f6008a2fec08d007e003a038c65324be19ec03840d58b7e215a007c00f01a908d600782348597003c1654583801e53fa2c0c00f2635133600786e28997003c36944b7801e36aa24dc00f16ad11f60078e168473003c11c444f801e1c52218c00f13a51056007869a8817003c36a438d801e1b621adc00f24e10cde0078698865b003c93942f9801e52fa119c00f04650bde00792aa80eb003c3e34071801e102a02cc00f0c25008e00780228097012c02c8071026a302c323804b00e2177c03a8385071a0be20f1d41d0a1101c602c882d0269016603881e3043a016216ac2d505ee2fac3468bec85ef1a4c3478c2e85ab30c45f7869118690166038804b03c601d417b8059192e322c397838d0726081416a8ca7273a193c19d877911d90b5664b87971915016664582d5040a329c45680590f1632aa17bc0710096078c39780750f621eac3d6820505ee0d6c2fe88ad05aa1fe415c805902e60cb46e18d7f1c7638b41888b011606) (q (ReplayFast.packedGroup 6 0xa84ac4458387ca160a3f0c62b25e11e561a8930a88fb181c23e46b3875e35ca311c62b0d650e5e1e98f4484730e5c11c45898b8e01c61dc83e100e1113e275840d8a9657ca038c7e900e21032141c2312ad909ee167811f268d05ce3f3862280cf0a644a78067016f05cc05f4067816e253c0e081c305320a0c033837d076a0f04a5e827a80cf003400f829900ce254c22794b080cf019c2b4c95b128606a44a54067853249d40e181bf04c2003400d80672bb5113e1ef844f0ad10a0e05b894f0532214c0b4895310a60a0a13dc2df140502de05b894e82e70f0c2c440b7816e256c05b879502e61f8413d896b036649d44a347e1aa5e0b7a3cac79512b505ce05b829902e602fc429816882e702dc25081c1037e0a640b483c10b4a576c8f1872312b6252c0d494c3044a05c44a14169905a0b7c4e640b7838606fc14c83b52bb609840b486ab0d5a0a6434280050f8e09ac0e0800d003602c43f0897712f6258c4ac85990fca54144a587db02e61c44aa5893723ee02dc45687b48fcb1fdc4b594e1126e47dc658889b12ad1f8614c953a82d30ed414c95db0d0a00143e380bf10a625dc4a38c0f124a47cca9d897102d225ea3edc29902e63e4c13790dc8f8f070c0e287ad07c20e6a3cac29f12e11de63d5951e850709ac0e0800d038606fc2b483b50506012c130931d085611dc0e081bf0ef2118c1c88d388ef30e446a1473b87ce0e6a17fc36d05fd19d6306860707c24c7a320c2c5283105a67148958817f02fc4ad864105bd02fe3208947129602fc0d3896a817f19043fa8833017e2e74342894b0772251c3d58607038618440e2867512f61cec4a1955d12b21df43b38e4107360f7ca82816912a51cee0d1894a8ceb252c3a089aa82d30f5c13589710c1a181c3e585bd0d8e1bbc79f924d1f26063c25e81a3033e3f342f4894302d240aa320c9710f5618343038611100a19043bc83e107be25644bd89530dde1b1c33a896b0fea1df48ed4675929647940d589428c83256c4a583c5035206644a14613a3ce258a2f5c347058a56322c4c6ab2bb515a61ef82af11d1133e2a7869c817f070c0df8299099e02fc1e18260899f070c0df83b904c202ba259cc370b46322427f85e48943252c4b581ad12b512661e392348923136c83f4455813a409a203c55726950dee26081348627155c39242ff838a06fc6cb42df85be06944a542e78b862c7216fc82713410a069a5859f288909ee4a181b512d509ce29f876b0f3d09063f38c888343117410f845a82ef181c2ff81c1001a00540df80870ce6089208bc5b1132102fe4ad894f054225c2057c0af07c202fc4bd40cb86d6365a05fc0bf06d2032a06fc0df022e184c7f74117862e0c4c85240dfa1e20c4c7fc40cb837e02bc1be80bf038a0bfc180874901be0f1c05b865b022e041407f80cb0ce205dc4ed8983134227443b383510a8a550a0bbc5bd0ece1f4449b893923ee20443ce83511332261c4bf83af2419032e05780bf0bfe553405b83df07c2183430380150036032a08bd54d017e02dc05783df07c2183430385ff002a006ca8980cb8dde19cc22b80cb0969037e05f80af07ba0df40e281bf13920da417f810501fe26b40d1898c817f02bc1ee895901be1ecc05f80af07be0f741f086070bfe18443be875d02ee045c4ff834b0ece455c1fa91dc822f05dc2ff861101be1ecc08b875d017e02bc30883e107ba181c3be81c10ece477425983f50e32530a08bc11701be1ecc05f80af07be0f741f0860d0c0e17fc30886ef0efa1d740d089fd14260a7453441a18c1a17fc3d986b90342278c506868f147106860e087670965045e06f87b3017e02bc1ee83e10c0e17fc308877d0eba44840e090ab002a007c18b83111fee43bc1b7812c81bf02fc05783df07ba0f841e38015003e045c4df89db138e277c4e489c3045a0b141d381a1025a260c1a482410ece09cc43782ed01ba037c61b89a084e71e9c8f9887511060c6c2b4882484830f744e4834907c2277c3d382c5078e181c308877d0ece36947fc888302763e3a08bc11702ef02bc1f0897a822f02fc05783df022e09044f181771421090608b80af07ba0f1c4ac87a7030a255c4a789430ece17aa08bc0af07ba256430880af07c20f74303877d030a16f412083df002a006c06587a7078e0fa40e08957129e1d9c1a582c52ae624dc43b8e290faa0c7418d86c3022e50142674241815e0f7c50881a18c0e17fc0e081bf06de544cacd417787ba0f7c50089ff058a0f1c4c4810f069205dc43b948482ef0f741ef8a0106920b141d3887105da037406f8c37135105ce361860504e609c47b340bf8e9202bc1ee83e1078e0df430385ff038206fc4568913017e27f44f389bf13d627cc3b394e1127216a443c87c51e8a1fcc1fa959b130d02fe3a488ad015e0df471788ad0c2202bc1f083dd0c0e1df4342874906fa541c1f083dd07be1d2448980bf078e183430381c10fe60fd43ed8173144e28dc53489df14260e9c162834b053a06142db822d21e242948768d8706f609dc18b883f034105ce3d385b502e628cc50a89c914020a7464e83a7030a08b416f893682e716d40df876729c224ec4338177069637140b94177838227fc511822d053a124413d41738ece0e9c1a5954721e2090483240bf94c627545188a0b017e2882060c5550bc1) (ReplayFast.packedGroup 6 0xdfc1c0935122322cb405d954f05262b6a4ccca9914fe068c5584369986e0da4929498d965626344cc4991992a2cb2266c2cb09992636595898d2aa626424c6c98d1531266658581ad1561265e8f28a98932b0f7451f49938b6228624c8ca7f03562ac24c7d23f29c126360d38ab093170edca384989898a42724c3d1f7100926163f79264930708c415686d492ff1fdc5b7497b820a516a4bbc725164125c6a07909892df1d241b045038a9a169c28147df8b921f7a4b5c07f272201e4011496789a211ba4b1d2250bd50196275806508d649ac1b492ae8153028c054802289bf18b43158900803f137c00f495f81321f4e2d583f681c702340bc80e30072008a2ffc7d10fa61d7c36185fe92b702648fd49598ece22b61cb887911590fee0fb846b09aa1ebc02583fb037e152ca1e49578a964d924a9c5b1001920061ab94ea8fbf1f7c3f186db1001253ea80829b242d00362e4800c92671d94499494b8b5200324a4c1772105251e2e985a528c2061c3d692a31287128c154493386ae1e7a456c93917e122062e087c690a719843cd484d8a7604d2418c5a109c2178a3e3c5a30fea17923a1c5a12ac11cd63f880b88a0711ac84c84eb0316140c09294ac8a07070428146b98096163a33dc7eb2a5d19d63428749120119ae3b5913682e70f9c0b9454f8a9e25a42f486138b461fea308c5a5078220e41b491e28c1b1d243dd868519c9181e2aa85e48bff503c8df45fd8b4249da2c4c68d181d160e2cf85688b031fbc2f245698aaa1a722b0c07b118e24e4b02451b87664bf2266c23106fe0b3c13189490082008a265c44b086645fa25bc5ab02ee1422257c4d3252d0bd61f182f480f715842af87650a35007e2ac85a701f2257c00f944b09de13b40df80a300f6199423244a18e1a24ccaa5449b869e0d441a58b5a8933168c3e44021aba6008224bca2d02691256156881c83cf0e840f344318b2a51eca704415878a573a205c5130a1e3ff21fcc023021202840cd43f787824c821fac387246d0fce2e084d310610fae7fe90050a1e40021dec67b27850e4601c805d263a02dc8ad438d84de014c0f040718c6219f402c400d801a01c21c2c00d0b110da600685fc80f7003403d406d801a01b20b9c00d02e50d6e00684ae84cf003413340e7801a039a007c00d001d08d60068234866f00343a1432d801a160a194c00d0b010bfe00684cc85f3003426542f7801a12da16fc00d09350b2e0068414838b003420541c3801a0e320e0c00d06b506fe006833682ef00341964169801a0be205bc00d086102be00682f680eb003403a4059801a0162011c00d0045019e5848a97034a2aba00fc3fb0b0a49aa00ac4e30bd10036006801f001a47942ff861105fe1d7400a84a10aae03e4283401f8ad200562ff8015015e02dc3088853003e0da43ae823f00ce05a4456912282d317fc308875d002a02bc1fa81c5115a368a00fc015015e0ed4aed81c1037e495a006c2df001a005405b80af12b5003600a85ff001a007c3088169015e22040e1836f06d205dc084875d0a0e15540aa41c382d2005405783b5037e070c13182cb2796125423b8497047e220430686070bfe07043088223044240d44b783290ce610ac4b4839101790ca64b5894b034e251a165c015038606fc9ff80ae84eb0ebca80869328fd07160c383c1246902fea3696048037156c34e4015877a005400d895b07e60fe433a401b877a02fc14c801b079a252a00dc97107d205a4658801a802b0ef44b880bf053209d400a81c5037e05a43358169030e256c2ff861112ae1d74456801b06aa370c24c401b92ae25dc4bf87e50b32184c4a74015877a25c405f897704ea256c14c860d0bfe00340e1801500360df41c283f70d72253c160868f02d20b2c4ab832912b20f2464c432992ae256c4bb884d19320fac19488ad229d0fde13a83c102d109d61de827507fa0fdc33ac971017e25dc30686070bfe0acc15c89530d72253c34780830f8e48d439a897a84eb0ef44b880bf12ee1e9430686070bfe070430889430766101433a83dd07c20f7c4ac897b129625bc4a986c7030a43747c9915504ea0ebc15c894e92870ef44b880bf12ee18342ff82b90d72253c34785ff0c221d7445691d4877b0afc1de82b512a50ef605f816912b60f2c4bb83a5053217fc308894b094206a42d28943242a255c3ae897f06aa16649658963112236bca9591f312ce58144bd42ff877a0bfa4bfc97712ae22b44bec355128102fe05f8c19017e0afc250497983a64a7a4b9c1ed2b2925b62d687c892d3153c9b049658eca527429f95688c8f05b432342a3832e091c15149618b824a1a4aec55709c925462769286929b30dc12084ff195125261589232928b16543a592c9113524861ab874b25ba2012480c3c52bd923fe0058007026523b606e81908043008478c48eb8b72508a1fdc5a707f5214e05b88528e5b153439648e9806a106a221c443188923861a489008d670a7435948bb8b3e53e2060c59f01811d5e38895aa81ab152406a473387ce1cca30bc3dd0c2d10de2cf875682cf10dc0b348338b7a57fa11cc3890471005e1c280168d431a84681482d800231fa121c24b048505061a5814084eb09dc13a44b7814e12da413c7a517fd0dd61ba9420862b1e9c18a48258b8a532a11ac4cb046920161d3956e8fcb))) (q (ReplayFast.packedGroup 6 0xdac8f68749294d0c9e361875f0da10bbe3f994a881a7061c1e091e7116e08c493a959307be52c481a834513620bbc0d583270ede034c542476f8b26564c0c385cb0f661fe43d685ab19620e6ca3089af058626a2193c2ef035649d48f389b10b2622dcac9903507be08c41e081870ede264c65895c1150a26bc218889b14ee24944a391f32a961b0c2f7832703ea0b2c5d142efa4ea479c4d888b72b2640d41ef82310782061c17789a70986034c4af8cb1154d0bbe93a91e71362164c45b9593206a08c41e081870ede264c65895f72b822adc4d789b30ee612f436f95eb064e17ba069c7ab186e52d43bc80d305de0fe40f680c9188d26a606e953e8ee72a9c2188aa88edf171c399876f0ee60b2c4bc82348243048401148b7996226ac4db91e7136226a44d789b5116e130c4d3cab503562a0a45bd1e71362164c45b8c3724a63da405095f72b820f644d381ab1506182c2e2893d117217442998177295a042c0958a77058a0d2c4d249a7956a29bc3058543108922de8f389b10b26061c4d395c10f5a171c4af81ab150a2a0c44d868d125a22dc27585ab07ee163c04c8b4292bf164c55b8ab51366226c3468567125a22dc4af8488934f26e40d58a85134e2a0a4dccab7134e2ad24dbcaa5035629ca4dac9ab135234bcae095f7132626bc8f389b10b260f044db84bd097e04d41ec89b903562a1427585ab266e040c4da83f928c126e655b854b113648fc2ff49b7935234bcafb8993135626bc8f389b10b260f044d981ab150a13ac2d59337020651841fc8a87136b164c44d892523e610c42e28a7702564be45f849b3956e293c53749b194fa06ac55749af94ea26b60d58aa69357554c4d4c3c10332564a4d3c3ab2826182a4d2c767265e5382307c60f21d20c124d1c0a700451a7e358869f00b10cc619887452725268681c893893331b7c4cc499d8b42175c26e86b89337017c09b43158d8e08b418a89248bfb156c2fe4999816e0ab44b949978b4a26462e084db294526361a7883c931719b415a896b0d4903d61e080f492fb4d54494485d8fda217204fc2af013d1d4e1f3875292ef138c36049478f5e4a4249fc5450e8319843d04717a8b6061c38b804b0b8211ac15487248e5711ac9a447178b824d62306c2b913290f961f287eb1b7502ce5eb80b326764ec2141c2b1050511561ab8944852718343dc41418e9625f2087cab1021e0a4c49f814105720a4c087871716561d04aae87f516622bf43bf84550ece196454c8ac7164202d404e8f428e2f0a4c0878ab1034e265a22ac10f23ca0a4e0878ab102820a64597845516620a4c38b8b0b035a06941e68b2b1532315433d91e715da2cb4a608b208e2f0a4c15c814085272cbc22a8b31021e2ac45638293161606b40d283cd16562a6462a867b128e2bb2149cb2f021e554c56384551662043c55881411532069c2ce8b2b17624a8c3f78aed0d86226c49688130e562cb4a95871705251cae0a082990d1e242c38484bd0cc217a42ad8b1688ab043c22a92750e562b1a4a3c7e516591cae087845515621cac58581ad1656315457683db02820a6464c869306262c82395c4552aa6043a270c6c7290511565588141153206945858455165a138457e94d7126e47dc469898a89c31154596810f15622a640d28b0b02820d9427083fd0e562b1c81a8adb2a9e24dc8fb922f1f4225bc576472b95622a640d28b0b028213841fe810f08aa2cb4469892523e6553c91c8ada89c32ac454c81a516160f7422a8b2d021e0504aa88aed245e24948f982b32a9e2b6a22ac10f15622a640d28b0b034e2cac0a087f7057a53a45638a9902821cac2708293964202d422a410f956229fc0d481a303562c2c54c8b2b10d62cc41498b2f0fea251c0878afc928f1fd42bf486b8b4a1fbc6a389470c310a4e5588a7f05262cb42de81ab165606a458581a315323f9c04c814110d62bb44bb898b85722b1a4bbc3ab02821a3c44382b315b521ae5588a7f034621aa2bfc3b72a6d0a4e0d58b2b03462a640d4948f16150506558857f0526050449fcb0b034a265a435ccb1153115fe149898b24ea26345978293131615fc5988141161619ec5968ab1079a315457687e5158d1e0e2cc85cc8aff2ac45978293131a262c62a8aed0e9605045858355079e1e0c563857f13211e0e1499275131515fe2de8185165e0a4c4c6898b18aa2bb43a5814116160d541e783a5158e15fc57e94d72a8e24dc49f8871102e33441f8457f958e2cbc149898d13163154576814116160f3c4cc857f19321a4c4bb457f958e26640c2814116162cbc149898d131631545768355079e0a6c56d836707c64e440f5857f1642209ca8082c3124a0cec8f98e8e8aff0d9c62a85a52b0e138441885e90afe1e0c1118c630e4602a443549998526155c4c6498b82822c2c54c81a515610a4e0a08b0b14fe06a45584141931a05043f7840906de26340a0898b133105061499553131a050459787f50d5e0f7457e8b31156229fc087c131021e1dfca4441418526554c5988293156216f41ed8a7f13362bb41d5874b132a2bf4a2687670281266e6588293931a2a6414987f508122ac40d1836f14fd0a4e54c8b31165e16741d8899905262bb41d9882b23da0dac57e83871562306ca6b429395622634917892523e620ec9ec954b15fa1b0c1ee8ced06ca) (q (ReplayFast.packedGroup 6 0x1d944a2437791ae47cc58d8aa911b247dc46b91f313d642544748aa4849f0e9c3b2949d11ba0d5ca1683770df6093a22ac76508a90e1658d83848a5f044c088876517a10e1684a8bc083b726c406fc0df10ba29ba06fc5cb03b6037cac9838502a9037e06f81db131e172c49a81db10ba172c069852f01360edc27585ab23f635b404889dc83b7564c0ed885d0b960ee4069852f13e6026a0edc98f10ba034c53889fd1506570454281db16ca24948f98bf10ebe14cc31a498f90ba037c069959301360adc3748a17150a57044ca898e90bb034c06f89f50b8e06acac9809b154621741c29603136a2ad4ad884c3140927d650c89a70356034c55184c30136061cafb89b511de27d455b4a198136034c06f81ab2b261ba4afb89b515462adc1db88ef097a1b7c25a93351ac50fe6544809d15450b4642583f88003000416841f383e605da50bc5c710b923a61ae88e8942b130c47740df81be26c2508c74b29c5256e96e889a81bf564c06f809b070a034c4db8a1114e22a1411683af0d264ad44d3829d16ca24b442f895b049d28460d58aa3136a2adc1d78693256a28444d34a139fa204d2508c95b0986223c4309508940b24bc4ad888e81bf26c44db80df2b8124a6116829d12522d9206fc5b5140a037c0698a7113de269a502ca052b81223e2c988b9111e5492494c92d10be256c4944a058b6a06ac06f80d3134e2a8c4f7c4c30039037e4db959301be1fcc2e58a05013614bc50f89ef24a52816ac980df0fe606ac04d95c1136a32243a4840f15520d449e294e0881f1fcc1dc840e81bf037c04d80d3150a57045379593076e29c4a80892523e62fc43af85c509d6281429340df8356034cae089b52bee2adc55195b107b2037a4c7ca77131e29c206fc8ef124a12fc8f980de8f9b16d442287cc81bf037c09a49e38d2631aa4efc3d90f4e56b204ac5a913be278c04a466585f219921c2c5b10709283615f899494172cf4a808ace940b061c2e285ab0a96478c6b6804b08e60aa239cc68d0d222d52332c6650e71037e26c80de93e716c44f94a03aaf22a32500caa1013a2b3a4ffc5a9288d27f62618a82812f08cc04b457d8afa48624d2c3d5134901962a5806487230e449b849c587822712080c6a70201146e1ee851a92a31ebc4a8401b8b4a006a24ac231092923a615795e88c4b189447448f58b8a4fe213ec2af04f9090e3d28242904f0d5441342f78c3623d2139c25d05ed03961a88272806700cc0724695885a1a524fdc7012c1d27e61e186ab0f9108f61e583cf079a2f1a04ac095047927de0698ac4931f263ca8049f58b620f144f9d2531ada27be04889de929f02745604475874a253a21ac5b5086908ee602868d180d076e5428a8714e2572c53e411788ea08ea020c1db0086010408b49ed830e560a168c23105a1133600284cd271127ae5538b9b156d27a664691ac93cf0f7452549e38f624e1a4abc2b9076a54ea3edcb39156e553c59e460589d6255a2a9c7db0c090486090855293a319b402c43078c620c1a46ac64b08510bfe1ee8946815708c446a80ab03de274416f42d183e60b44034839a814b08c4055823111aa07b417f94dd01490d6e1578c4703e60d6a266c6851a910b4616881f5099927860e0817e93bf1eac2d4909893bb1eb468249db8c564fc24ecc5c71e0927562fd924293a7373470349c5a66e1dca47cc4eb11f2021c02f94ac8a071714281460f839e183a113c227138a08824e8d4dd00b11b3e2fb86ce9097062442549cfa34a09924e6c5950b262de24e5c58b237d025e0118773012d154e2a995f28e5b16a439649c9839e4a7a4e3c5c70e652716317867293470e941d18a9e814b268c05280228e771eb4118873a9387509c53c49c186b24cb24dfc4c3161126ee031927893730f048f1449b9372126c4dd4129825604a401149bd839e0aec8f549bb86b20d545ac49b989362d741ab8c1e936b150c53743f78ee60fda4d9c4eb2be5268e4d18022935708c4156826093530be425a44cb88862d220a5d145200e052c75d42a589960a924d1c233286d065611882ad0329257e05381d104c906561e081948ef3536caf94121824a04823b9c0a1134517fe36f94f286370b3c3bc40df8a9617fa069c5cb01a605545c280df04db0f8493440df8b96034c5c283b502aa48e406980df034e172c0aa8b850ee62a7c18d8a8f06d609b218dc0df034e034c3b98a9f15420f6c2db85cb170a055427d82b906de544c5488a9d29c21d9c162834b127221e418d81dd12be337432d8661044e021454a495f8e9213ac2a685a90a011dce06f81a701a62a842e58b850ee62a3c15c85cb170a05541b58093076a33b48f68a91070e0e24a70893723ee073c65d8b1523d51dce06f81a701a62a3455080930b9605545c28773153a51ecaa74773876a0af4676876f88622a4206fc5cb01a62e140aa836f0b96034c5c280df07c2499a06fc5cb01a62e140aa83b52472172c0698155170a0dbc2e580d3170a0554544876f156e037c553826d857247bca5483870712451a06fcab90ee62ad4552860b127221e436383d92bee060c1d484fb05722aa43b39547058a0d2c18e831b0216077413680df116f411c876476f9572172c5c2815515120ed415c876e8ee70ed469782bd15721dbc1778ab68edf33b455494e1126e47dc3b986d19f42) (ReplayFast.packedGroup 6 0x2ff20dfc6d708d625440df846e85d714dc087422985d60bb40e380dd045227ac0bf47bd8a9a278216ec59d0f4a0e9c04e87bd2a0224944978883102a0b721e8c2c507a255cc7a8480f8e961e7c48a8917118647dc69247bd8d2602749af95008eab1534695424d8f7a0932121c22d0d1e1e943aa82d90486203a3aac7a52a720b6c9c0824c888f1d54220844708911d56abe8ecc8d57001c08442358d5616a448089f90eaa08d2480c5a90e9e27e211ac23505f25822115c5a90455237e46f890f0e991e261bf878881db0b3c0768b60916f30e43a64857916e43c2429c1850b7a551a41ec3ad2041203e14e939a8e8351f449d435b8a761d02037c42b00dd01061e285b12a1e0102115c871100608ac1ad48078eca51ac84a47c58ebe4fb239cc3cf2b210d1e162834728311b161ba88828cf30d1ca7a4491813231621adc3c306b5104e1aa81e681f70d5441e40eb81d603ec011422f8a9a215a095c4690d8a1a1c1178678819b2a04066812a86d3135c1b440cd819a54a453e80cd08262a0c248943f0fea2a145378a6d0b1224948f98bf10d3f1d7c06a449188262a0c54380750d3d104e53e80cd20fe50fc3fa945b1fce00fc43585a5099e012c4f684a5253a128c9528a8309222a1a066c41314fa2a0c0668739100e2a140878a6f14da1f14b024807819a1ce4542810f196216645378a750f931d2c1d580be8e731ce434fc59f150e2a1495183e10b8618f43f7868d0d8617943af85330aaa1a7c09a83b50cc213042028909068a570a39cc86b150d1a7e35e80b5128a3cf2248ca6f123a2a12066ca7d019a1fd403a8a87150602e4489874901820ae435783dd12a9033625989130e9e2e743fa80cd016a25140388cd50b82244c3d584f50f8d11f62d187f50bcd0da699a896882572a04095836909222d9c23e8b6d0d3e043ca468b6b0b32097c5a383db293a24dc8fb889b19622d6a34fc10f08fa2db45b38b4f18322dac5a3857b87b610ba23ec7eb2a5e097a217c57b29390da60958a8114fa097c2d284db18325314a1a8a850a661664543907f1962043c3b2862114e90906349950119d624b20b4c3cb028104ae540873914f229f453783cd02562a0c542825f074a338c2e0892523e616940b48a870ff652744da85e482d32a0c346825f10720e94671892d10260f040538583026a13047e886c30532252c99b82df1ab504ae2e08a8302d22a1c12f83c10b4a04ac342925f09321d2412084d70bbe04d43308467021e0da423e88f91a2e10ba23ec8f92be10da62e084df2492424c293852d06d2536a233d6050eca14ec49c881110a5090612f85a50782478c27f92b682572a0c0b48a8704be20e412084d7026a119c0878cb1138a152421b84eb2be61d24095895488cf1984b0287650a7624e449d881110261e841f78fd0848317045418169150e16f43d5825f0b4a0f048f18839014e02640c392b70a661b044b8880f14e608c483f810f04824cdc27f880708fa240449387c90d3d09060879605055224dc233948082d3097c1e08a8302e6252c3f3921b0d0a09043a48ca90a6605a453b8c4d09ae27d409a44c18982198438349f58cc23f441a7925912111ce64fa8a8314fa29e4537898f0f661ce412f83cd193223a250cc6c700ad27d653e8a8113ea2a145418a791432263c1e7825f24a616941e28d6d01221eac53886911436135c09a8fd1120a47cca4e8a1d93da043a50dc25f030e16943d59253078a35b404885c1186e0aa495b4a1984be0f145398173150d285e27f8900940b155409a49f594fa097c542925313ea02645378a790b7a2a0c53886910742221a4fac25f129a2a1a4f9c4f50eaa55aa4decf9f071226f21d4c76706960ea4162949093d714cc51449dd86c654c2282c59f0a0926d62a4810e935f0e0411b8d6c87530ea4aa3495594de29d453d8a770b7a19844aa44b38fea1704259498f854229c23e4c3e3128d1ac61e186b10c5a1f22224d19108923b3a4b8c4c114f50c6e11883e3063510be2178ec0929729cc14f8a78928b29b404e8a70923b16f45399555075623a66588a7491b31eb43bb8970860f273c1c7830691af12540ca82de8207040c0bb94bb00451f1691f85888d4752dc46d4019803226c231ad23f16c914e658d81130c69115629c84548d2f0ae4a2a4665a73209e21a6c1130ed61d82057c3b90b52555c3e286a30d2e1d3c33280ae863f0d3418f440f853e2ce21bbc35f24590d6e131940d0f910066ac9840f00320ddc4a981db0032043c2d9853903564ad41ad486182260444554485d8b92252a207ccb106ef06acae2435b8b26269c4d78ab70986521ca64424f86ae2b9a00cc1b5003206ac5554019ab82026c1bb81db021e06ac29c835b03b6043c0d5801924a616c41db8d6d011e02643d58539030e2ad455184c30d22223c49e891d10c22c6c554851b049e26ba00cd25300324eec61b81db021e1fcc64484ff0fe614e4097840f203e044c554435b8f56076c0878993296a30dc1db85b50b262ad426185d111ae47cc58d860b15522a941ee823106b6212c16f46358eda539a1bbc1db021e06ac29c85b5156e0ddcad88aa3124a23bc8f984c316362ad45548635135e20ac15b9095136d18d615f863486ef164c0d58ab70a7216d41bb85d109862ad415e8635196226ba31ac53911c22aa41ee8a57068a)))) (q (q (ReplayFast.packedGroup 6 0x8a611495b30492584a114d0891a3e442a0b4caa7034e2a3a074c661098a1e6c1938706817f0d2c1628228816703a45608b75016632f417540b3817e03a45848945162254044958811125e1a4c5ba801d0b9605a409a80f90332420c2ac837d0132223c25e84c315ce2c3c3a580b30ffa46e48e0957b0c621d72059c5c90db61f7c059875f18b505a6a80892f0d2612fc4be40e981d206b44b88169003a2a9c1aa8945156e56c423a8925125624c455291f310ea21cc40b89a50b9e2aa42c8875f0eee57bc55c45cf86aa11d4552874b0b260e841e482c50862135433c87e5104e2ae41228ab50ade171c39992f30ebe173c31049a58216049c55483c90862236c3f28ab90ebe271c55a49a1824e483a4becc61111d258e4b184d482d3043c0d6894512e2164c5ba80f902d200748418099156e2a9c120874b0a6e0d545528ded0b9925c605f81ad155d13561e4960a82d3043c5ba80bf035a2ae48f28aaf079e10bc55b40f78d1e319a05fc0bf158203a60d68aa2817f2dd400e80f701d211ac26a816915ce0e9c8f28b110b2a06fc087874b017e37545894169955603a607b8b75003a06b455391e5156e165407495b502d22a92074c1ad0dbe0ad44b980e901524e446c98aa908622ae2074d587289e031c074802281ef2dd44b88b0f128a2c4407b897d15a903de4b889c5161e25145888b65124a47cc3478595003a2b9c1d38b752b0e16bc0c389cb134a06640fb837d0702043c4d080f727222c4c58d8af69343268405449cb8d861bb402b8b12938b25c455549a5ab0e16bca279321018e03a41be83810046268616f8d8492fb31844a84971835a2ad400e8aa716ea251455b8b65125a217c62e809919b525168f28b7481db03b4011491fa336121c79640ed823e03b240ac6e1123e2052481d5c3121123be5508a9d15162a5c4f78a8c91db2804594481586961dac1ad4803803a2a3a3b7d135048e439229ac53512cd1d4e9828b9a85bb08b40c182dc8c6b0d2c16289a48b230d9cab145038ede2a7a00ec683003a164490a8092892f12fc557401d996200745ba41b3954206cc589407793422c6a00ec683196201dc551849705ae140c9748ab50d3200742d9897c8a0701dc24b85032bee0dac1d982bf2a7647b41c38aa91572513449b80ff23ee2054181450380ee0b5c24b8699003a14dcafb8ab512e22a8a24bccb1092e01dc55b926100ee2ad41b58c2d2bee2ea41618a8915721a640c183ad0646240a24bcaa300ef069c0d581ad138a18d465889c5100623b42e580770a06069c0d68ba70b6e0b5c3a9801d0a6e54cc97d8c6f092e23ba281c1ad034e2e9c5d28b65125e22e42db89450ba254cc28149c58d06200c4768cb125d2069c54e8a9f15161a642db82d7003a25f629b8971aa66259c09a480399622dd46588683076623b40d382d706d61a64481801d07ae06145508a9f15161e9ca4e83af045a24dc40180bf058652ca476ccb111da25c45ba40f7831213bc07b4971985a0dac34148ed99622dd434188ed1846069c2db8aa10a6e581449e88b90ba2498454e8945898a54cc09a48ed8e5a043a227c58d089d08ee11d8c02902b1d247d095fb16f91d4e2e5875312691d560268d3b03c11b5eaf88d1719e119a67718e7d0a323afa2e2d1cd22fe1464812458b8cd219bc02c44b993fa29f2248cf9d09221bdc37d91a8892346cc38091aa88db1d7caa1438b8232571a13ac5fb0bee1e12128c3b313cd03de3d685c90971037e1078b68803b043cade89450716007412883b308ee037c1b592e9034e034c13a80f72aa603fc3aa8a9f1516309c54840f787ae06145508acf01ee316411680990b1509d623b80df06d6544a128c47701be4ba41b5859307662514069926109222adc55c87a507b22a240c183b1154656c4116809d04a224ba00ec01d034e0f5c23b80df01a609d4aa98a9d15161b5c550427581a60f5c0c2847701be0dac1d983e1185a47b414c849108da2a2c54f8925045a1e941d7888304ea0b0c0e38d9684a320544768250803b11dc06f836b01a6124455a801d185a2adc5448589125a2a8c42f883c803b2ad426195f71546007455c425184a254022c5cb3d14161e94128c3af0d260942248c4772aa6037a1c5d5bd128a0e2c34181a7092206fcaa98a968923069c2e2858b152e308c248458ba076069c069872d0b1517160d3836b185a25c4248cb25164e2a5c4fb849112a1162e2c58aa0871756f42e28aaf037e0dac1d985cb12e21cb43fc838b080917162e2809a92a308b414e897d16c917164a881da84a32494496888310be0b0c6ce82508a0715045cf4399813233fa0dfc5c5037e0e6428149b78b2a165c5c349b58d1e0ebc50c49718f5a140a4a2c9b712062efc0d681a71812554c5c94903936e25144814969897e10d24b3c59516ca1314a434945aaa62552481c9b7128a06b40d9890316fd25165e181a71289255655281a715192116422960492a3061c0fb4697876a1a5a4a2ccb11729247630193e0921f11ac4b3460f843a102212bc0b901fe0eec1b682570c1d1476089876b0a391b5e14e86d692031dac58242578eb2376412b8d8e8c6b32c45a0458b953a2a7c54586350c1511b654e8a9f16ca2a2a227c58b08d907de0fb804b00cb1344032844e837f13540fb81bf13951f3629b87650f991b5e2da86c70d22) (q (ReplayFast.packedGroup 6 0x1a141d592c71aa605a216cca8901562a8403280d3021e16542e7410180ca0ed4069810f0b2a02ac5508a8905b233b45488b1b126e24f48fb883f22b202ec3bf83270b9e0e3c16684bd09862a5454e810113510b661ec80d3021e16cc14c82bd09c24b3212bc14916e903a625c80e904ae2a7c25c80e904ae0b6435487f3003229b4a54806485b312e40748a9304af095c18d8b1104af1e9c61b853513261aa437487f3003a01940208019015e32245398a7514e2043c3a484ff1faa0f641d3822d100e4244709909505b24cc2090c933122a245c8f9887129f61f42074c4b901d22a7c25c80e90242026c1e28a9100ca034c0878a89023218d412b8168878b13ec032412189722a4c074c0e902420c6eaa984d91509048658880e98a6a03a4087818707e903a6aa9850d0242479c00e80e9063606ac53a8a77124e18d218dcaa714de238455440e9878a516428695531faa0c2c09091e7003a269c92980990b6216d418d84c5026a03a40d58aa7154a11d455140e9934e131409a801d0b6a03a453a8a7308eb0e9c44386852b410c6e00e85b506362a9c5528a6f154611d433a8ce0863706ac1ed85cf0ac258140748a73127608b414e86c710ce204c4c48664824300640908a7d063629ba29ac1492b2512e60558aa11626554cae044358d6a243a0fac3632719000611883e3128e0714158823107c6251c25c81f500020b2c13143fb87f6043a1fac1f7015d0e6600c80ab150d076e1e194d083630b7c47186ed07e9052693a8064817f263c54140af83b6034c03240ab8156564c057927501562dd2057c0652b2602ae05f814901a60abc1da88e30dda02ac2f784cd015e1cea05fc0bf036200744d641b180ca007453a40bf829220840a480bf027200640d5809b0b5e2adc1db91e30b2a0374159899510022aa2074c06514e102fe0a492b5036210d40ed8a8501d2048405f810e8363052495a80ab00ca269c04d8a85076e16bc8f180dd075601945388b650e9624ac159899510e629dc0d8922084db0acc1b195192a7506c61a58a7681570ed41f0869b0dda17bc35080aa829321740d8814902721a0c4d641b184da052400c81b10356479c544426d829214d495a826d0032150c1ab8b9b0e9624ac40887a3035619845518aa5155a0e644a84535829213660d58ab684db04e44d3414989b214d4069810f04da1a0c95a8a8523ce04842ca85b3029229d229ac09b04db09b426cc065256a1364539851d80ca2a145388929134d1366032809a87eb02bc1fa44d58ca20cfa25fc5b30b6a2dea25cc2b12495125e3b2876b187d11d61ab8806886b1134032438f897e164c2a0843486630e94a6a431b8b26173a03bc76d00ed0a2e0158754846b14fc28e41bf857608d2070c5b90a7102561ca8094815f03840574189873e1352090c4b9019903ee1cf80fa81fb062418d40e9939a033200cc139003102ae15680aa814b0a2c05240b38b56511a057c38f0661019603280b32aa602ba05fc5b3029102be3108aa280cb02fc0d38064812713b43ae406581d202fc059801d00ca024c95a85950f661564aa981691542140c3e48365021e049c042817c812702ccaa982eb01d2019405987f309b20afc05740658166554c96680fd00ca024c1d7859501d2156405f85b7030a02ccaa9801d16ca24ac5478a9710e620443a58a150a6e0dbc042847523c2043c54680dd26fa0f5c14e8243299a2a4207ec0e900ca024c3d98559010a1724268846b121e11943ab84b080cb024c3d980e90ab202fc0599553003a172c3fc80650d7a2a8496687b30d1e2d948dc8925151e140c8f9836517e21e448a940658166554c05f80930b2a03a4032810f10061f2455040938166554c049873305d5024e059955305d602ccaa992cd0166554c05f80e9037e2a8405a85b701262a5c47784c3018e173c08784eb024203f44ff41bf816603a405f9553003a33fc48780990d0a2a8496683b92aa616dc54783a7110e48e454640e9817e069c0df80e9017e02cc00e836f057e16543d9955302d2102419387ed124a2a848f987c90a062fc43e2810e864f226c54741bf8166554c54a80e90166554c175809307721fcc35492b51f962a5c550854112d22a42074c13501d21ecc05995530a820c9a010c021011103a609a80b3017e0dbc2db9553259a0bac04983b9185a48e455085410e362a3205fc0e90ab202fc33880851c4103a605f80b3256a2ab400e80b32aa62a9c05f8541057e03a44db8ab71136249449791f3117257dc2e88497157206fc218810f1552425446e83dd19da2a9436183812a3903a60599577017f02ccaa986db074e4b343fe80e906de021461682eb16ca24ac4398811017e2a944a8809919fe56ea05fc36f185a0bac3a5923905661024a8c80bf155103a60599553259a04d41b78c2d05d61a3c5b2874b0a6a24ac496810f1022204c07447fd8166554c36d85cb06de2ae43fe8aa507be0acc4eb47fda59a08b430586c707b224e449d88c710ce204c14e8279131204d42ac808502fa042c31a8aa9024e043c29b939911d514d62d985348fbf07dc27247158e2a0142399c85d016503a62a080e88db702ccaa9801d02d119e616f83f48c43069c54545cf8b6e14dc422459181322544552447586de499491c82b32a3202fc548432795122a7454f85b712cd0bae55b81a7153d) (ReplayFast.packedGroup 6 0x12540f58231011a1b8ca69931d2932099c0e8824196e218ac112423d8462546c91942398c562dc211bc7af0f6201620dfc29911e2091c1248f02836b16643e441b383060ea20d8d57508dd04060808134835b43bc3c89120835706644f48c8d22921e448e541998e9223cc64691af0f2e452a091c69117a9046600d8cbd021d0406223844b088a1122054c3c104661dcc130401f881e2b8200ec39f12c5006e6589553003e0c4c054801f003a006c1738101023247940918bcf079e2f345db842f1795048e1e68af315ea2bac2178abc8233040400e801f00360b9c0548c2517ce30ac08c8c29085e0f6c5e44119803e306400d4101803a007c4cc801a81f30ac436f8972803702a400d927523ca2b9c16a8af315d62bc455e8ae914a60a848fc8fd08037006c00f40158ab60052054d553015103d6162834b175e1b82074c34b0c8102a600f8997003e02a407487b30ff6169407c8557016f3d7c2f240a98152007c8f285c30aae49d407480b701ea2aa45518ab507921f9207ac74b079a03d4370887723ee1d0c37392b881eb1d2c1aa8b01192a2afa05bc0e9015249d45558af7161e2b0405b86e081d3479405480e924ea2adc1e68b0316722b3437094b7082503a600f91e5015230f46298bdb102a040205bc98710ed02a600f80a90b4a479407440a9803e02dc00e83e30a1a4e440f583670ee206641bf83810676048c07c855718ba05fc05493710c324e1414b40b7803e00742868187078202dc07a873b002606c200fc0ab2aa6007a069c76507b6550200fc01901a606cc0d68c210356006457f8ab3003e1dac2dd8119163214ec40741ab8032034c03281b3035a308400c83ab003a2c8c57f874b0b3216ac16283c90ed606ac3dc8941166e249414c9275135e0f9c36e8da6835b034c3a581b300ca006400e8ab306aa16ec1e68d21035a2c6459b853b0eca55020d9c06501a606cc00c8b3315660f343f291e7159106ce00c8b331646294c49291f300321ecc00e893517ba527459b41ad8dba0f9c15a81eb06ce0bd43b8828f0eea08dc4c5823881db07aca1240a38d46062200ec01d01da31545689553014606cc0df81ad074a03b462a801d15ea2b9493a834f157a0a6c39c41ad837e06cc076801d0359028e05181be835b31545e48c2b07ae49d45f3842f0369028e3d980ed18aa007457381ad15d631742ab80a2837f03b462a801d23ca2bca0dac313184906ce07685c318aa479400e8af315ce49d455e81ad15d654ac2fe8af115d21a3c3308c5d0536026460b885b120e1c3c38484bd0e5506b60768c55003a2bcc93a8abd18c209020d5d21d0f7103b600e8cb101570064577401d8356169400e80ab01da08f42ab9275298a0fa469e86d319322cec3478ace835703b4055801915ba2cdc369829b24ea2b220d3c53b1c1d03b607681a70cf602ac55283cb003a2ad43f292751545069e076867b01560f3407683e9003a1ecc2ab92750e4a34f43738c9881db006400e80ab178a03b400c801d01562b7493a8c5d1592026497d8241164503b600c8add16660a7c3f2814115921664a0b8b22815f1d9448040ab815616944c880ae8147561c0518367240603b20b4c4bd25b5052611693a68203006c09a40e98ff6556a057c0af2aa62b52057d553003a0eac587927518ba34f45608099045a218c40240ab8032554c586401d815e03a406980ab003a19ec59e86d3053649d456640e981a6306405540d38032479459a40ab815602be8f28ae0815700748f2809f18ba2ce41cf80fb1126216c04c92750aae2b34a8487252c05027e00c8b34803b554c00e409b8032158a032c019161900768f28b108033007400c81b5035a29ba00ec01900ca0fa42e592751709006600e809b0031007603280af013e01941da80e9057a33b400c80d3021e00740d3818d01562ae44aa83850ea624dc0b491f70da103a6032801d0f6600640c680ab0b962e1407494cf12a903a600c818d259a006400e80ab034e2ae4305893723ee3e843a4806501a6043c2d98597031a2e6c29b81690e3634dc09a401d8032007404dc18d01350076032801d015f113404fc019031a2dd200ec019003a01940c682eb12aa0bbc05581a71572063496686c700ca034c08785b30b2e14dc3e6871b098604d421a8aae803b2c44032801915aa00740c680ab0366034c08785b30b2e425429b893d1172174425e81be803b02ac00c818d03662c3c3638019161e02ac0c681b300ca034c08785970b961ffc3e6863b137d006604f809b013e03a40a48101015e00640d591e7003a2a9c0578257056e02ac0d582d9157102be05791e7003a29d412b82b705250b66218899515510a4e18d8431132a29da057c0af11d1095e3d983b70156172c3fc950c82930404074809f04ae00640a48683030e0fec0d580ab15721154553425786360b641498149030e095c1fd431b8156570216cc0af05271a0c53a40af873202bc08782578b2a1f245374149934e052400c81ab23ce496c2c88aa28293269c34187b3015629cc28e80d323ce12fc4d883992aaa0eac53a4101ab26027e0748257029201943d98101013e127c0b480ab0a062a82080c95502020194069810f0b2a02ac54b8aa115120b641498a9d0d5a1f244de8168852712f40558aa100ca034c08785b30b2a32742628937152a243c8fb85590526))) (q (ReplayFast.packedGroup 6 0xf16287851120450ea62d186b08657110c19543a58352068c5d0432b899611142168ec0856f4fec4754199956a0c04541832b074a0adc0cc8b390b3e0f1a0ccc3c50752043c1808a83056e0cacaae83b928a20fd456581992a1a2b7a0ccc32b056e01d459d87a706022a0caae8b010eda06640c2834b07a10fd6195830115060f14a5443c78b3a0f141d4810f06022a0c15b81990f922cec2e19558878b0ea4087832b03320adc3f787f51676260459c43a986022a0c15b832b033216fc0fc855116720ea42f287ef16764f649178b01124a049c8f9852b17e10ea62cf82b6874b554c54e43618b861602195c30115060464969430186560adc18083c516750c061b0810f022206641808b3906ef0d5c1bb436183320adc0d48b0f06c22c040d18a9d10d6256459d4361856e06a45878361167616fc1d2869f03320c0459c82b717e224dc3a191f72ae22c921d2c549056d0d863f78d4486030c04195c1a9161d0c06180810f0a7e0adc03a87f502720cac0d18b010efe04c454e857307150cae1dc82b70fea54da180c349056d07e62df85510f8d02e63fa80b883332bc415b819907d206a41d2419995e20fd40cc832b056e2bc40d186d9150506661808b0f065607e449b91f707520adc4898b3915e21dfc6588a9d03463e84541836b01fe155c6c78199042e05fa180cb0f06562bc41d98361081d07e61d48b3b15e20ecca6b8bf116021d7c164835d1056185c0fc830086572c3c1d48b3b15e20f1c1fd8bf10ebe1d9c580832b024e103e54181a307e90fee15b83c7287e24dc8fb874915e20adc3fa83fb16710f1e3a483a916762bc415b810f078e1fd4b028b39126e47dc1fdcfa107eb32c454e43c78e922bc412883c707521dfca288b011676043c3b28af1056e535c49b902d23ee04c47d08c5515390f1e3ac8b3887532bc41d48b0f056e2ec454183c590d6068c54e43a9856e2bc41f492c3074b4b4c62a8a82873350fc0874395a3021c048bc438f8bd2184c2f14385a23a1c0c8d343778b721d9429f880e86a7167c30342ed813e234caa9823882d30acc16a82b3154a05a41598ae1056601d457185c112261d242d187f505da0acc9ad87c70966135c09a8a8d034629cc2a88467021d0d263fa943e82d30acc15c8abb02d20bb415982990692030456b8ae3287e043c34783531fa2196456c43538eca2414483890923e647dc408949d11a654041ad83c70cb20d14a8a8b988693167c951886b0b8656a46a386c30bca12f448585330aae155459f8b93172e1984490416985da0acc14c87ef02d10c9e26992e082d31a3c571832702d22a9219dc53f12650c9e4698805151a32c45684169924a24b48f988132a965814361810f06d241fc0b48ad6863717dc98b42ed857e0acc56f423b8b4253da07bc23b05da1a4407b42ed93c631920eac6e7173a0ac41208691056d01a63308462808b011403483950706001434281d480cb01940d481d28203119408040f581ea027c0558267076e0c6c16a82d9247254340e987e905d90c6e07a809f01560c6c120822d074e099c16c885312a604a218dc0f5013e02ac16c826724ea3da40e982ed85da04a20ebc2c5124a220c116923905a903d607a955303a503d605582d904ce16ac0eb831b07c21fb407a431b825202ac16c826705db0bbc45641d7856e0b64055834902720eac162874b2a4e037417694cd10e6166449582b1100a075c12040f593e21d2c1a483ab058a0bb407a886f021e21d42e38af9072d0c4e96e87b485eb1b5c09a42a5854a04d2066c05d011a07048ad401980320332177c0190e3d0bae00c849c85b3006457f42d580322b7215ec01909910ade00c8b32856b00645d942b180322c8a14dc0190a8d0a5e00c8c4a84cf0064559425b803230ca120c019159108e600c8a9a844b006426341d380322a02097c01918d104a600c8b368207006458c40e7a9e612ac24a40c984820992000c00129e60ab42ff823d07820ed41189227092a032432689db047209940e882150ce607ac1bf934701ce12ac08182df272204a2081c54f024e2d12064d4f3092a12ac00094f3055a17fc11e83c1076a08c491380c902062d1483f8129821e1bb4094410399be1a92064c0190206074400094f3055a17fc11e83b5092a0324066939105bd032621581390dda032404387fb0549040e00094f3055a17fc11e83c1076a07ac11183670dda2d143fd92a880030ab424a808d044a061c1e0810304ce25e40004103aa6a0f8c11283c10462061c93a8495055a53cc0f5830b020626543fd81d300c604bc16784ab073637f46f58d83085a4e620e9c2ad044a2654081810f24ea07ac1f1837702530064066812915ce06d60d48aa6825304a40d4835315722abc55b853f0e961d943c1412995562c4c58881b51611040e1128195092a023409482ad04b6074c63a810283a708941f183c10462061c4a394f303a60ca212dc22507820f8c1188187128e53cc11c89790651095e2e19492844b006424a94f304ae0ed41dd825b055a07ac1498225044217fc14b8367019a0d1432d81af153e2a3c3a5829b153a1a3454b429b80320334149839d091e24ac40887a30a66151437684ab08ba1fec2f48baa852f1bb403287fb0b8212aca494293811a526212bc495011a0ab411882572bbe099e34286a7000a000212bc2ad29e6) (q (ReplayFast.packedGroup 6 0x569c0cc43318b320cc2202d087022a41b21fed0f9022a44221fcc42b0cc50af621582bc853710ac14d43d98856105a1ebc42b084d0f4e2158424878b10ac21043bf8856108a112c42b044904d62a28134874f14f409a4399887a04d21c4c43b02690dd621c813485d7107c09a42d9883a04d2052c2ad014907a617582d883ab1a140ea40818c9607a2022c08100890d6e636804483a716a40e943378e6a0032195c1a7077d02961f380a4864708dc19b41e980b6283c0f4431d80261aaa18ac44102690c368f3801886072bc43a88bf686032bdc0d28a9085e32a840d28b1285df2aac3d986f1170a2ae41e787fb0cb2019c529892523e652741cc42eda8de04d20e5c1cb0a22143c7fc42eb878a406c28c91ae85bb3fc40e5851321f50b6e11883b507be0e6a16cd00d22d6144c8be42d58272043c15881110eda1434185813110d61dfc58d902d12721fdc40883010a7e0d4449f8a0520390ac638b801884f3123494442679b662a3a127c359049d09060c38149829207de55581a3152507d60bf889f0031074e3a78d0a8197032c09a41c99da6053c7e241a78b460032094c0af021d03be27784b681a723fc17840cb960e102a055c9c1138502561e7809480cb117c1958134801b00346588064813f14842b2851e81371d2404ac5b90eca14fcaa0400d801a019408c80ee801b0194065800d141a0662020c5bb01a500360328267030a032c1ee80ab2aa616ac0e98041001a172404f87a50756025412088050d1e2494496836310ca204c04d810f034e1d7c47187e305aa1b0c1eb829d08a9026e03285ab030e07dc4ec88d905621b0c2a584c1026901060658041012b1834032404180ca099c09483db0b7a1bc404d87f9039202acaa981d306ae061406583dd06160edc0c3824100820e9c0fa82d50d8e553c14e822d064624e449d82c3118e2044433839b04f2025408781110a7e1d94475893f273107d6032826707b61bc404d81c90156554c0e983570b56032c1db818704d607d44b2810f143a07dc958412186ae14fc3b285b902410ad626d84b4852f534c61d426d900a1d2c48c425b89d622a2126c5570031090e20380188473196400c41d78aae470a0d9c3f9155d06c67a48ffd20060bac7ff41a78b76044429f8357101d05560d28a9e829306a40d78a888207043c00d8b8481eb05ac09840ed87c603b2065c0f500cb099c11c8b8502aa040c16c83d30196027c03283b902921fa409482ef17e224e443c81a705aa05a41ef91ed080202ac1a282c50c820c74087810b1049069e1338b850196027c11c8155020601940a487e902520bbc5f8893910f216f437883b905b20f4c13586c706de069c2008387071206c4120914701560d2c0d9885683631b1c13586f103060eb4116829d0646096c1868856834f05545c281030196019416c809f047205243f4812906de099c1778bf1126e16f40c182b904820eb44ef82970645052637883b905b2099c0c1814904d60dbca548409185a090414c812905de0eb411685bd0d8e0c8c12d830d20b9052616a816928c9032e08182d902aa2e1411c80cb076216743d2818306de52a42048241053205a415f822d0332234c18a89250252510cad480aa819708e41d8859d02060b640aa8b8504ce032c3f6812927a6535c055893707660dac8fb87b90e9203fc1818387057e47b2065c155170a0dbc5c287b30ff20f840cc823907621e94133810305b20f4c0aa8183029210040b481a701563e7c12088d3045a2494496888310be0b0c06586b2834f0f841d887a505b20f4c0c1922f03ae49a4120414983321ecc3d283b507660ff412080ab05da1a3c162834b0e9624ac498888d10e63344937410382aa2e14133823906ca0f74081826b02d220ac204840101560dfc1dc809f036209b44eb4103970a0f740aa836504ce08e415a81030332052404f81a706fe0ecc055951103630f741b287ed245e04a4492898123e6043c5f8812721b1069e5c281550472099c15a810303320afc676414987724b92081c2d5048208b41d683d707ba0d940c186f1053a09340558149013e0ee46168405025216f41918c9d0d8e48041618937127224ec05d885b1022219c41e827906ea0ac40ee875f089e421419c81270afa043c0d3810308ce0b6c1ad41a78b5a156426881b082930a7411683ad07ae060c3d2859d136a234c16e82430e960524094892512560ac404c888310220b0c621810f034e33fc081424d87660f6404f896f04990f6616483651751093616483b3053a08b41d6859d0d1e0934065c1c701950ad65c284fb02a907d60b482d50cb607d214bcde50155096e1ec87410fa904be267804a802b1fdc00a4065813e01940cc812f2aee074a097c06503a647945c2406584ce04e40cc806504b6027c0aa80f50d02544a032c139025e019212dc13900c904be0cc87ed0fe604bc14b8767034622b415a8cb104b5118e2cc94ea88ab08b4362444b877238ba224c52f16c50e1602883850dee1bd48834447828639c2222c5fb1051110e48e9428886b068c00c41bf837e4da2219c13b1f6d10c68ad9060885f135c025442d8b3e4262209c66713a1103e26d933526b9102e89384331d690c5634783150f750c1e1dd8265060e09821fdc35f18210e961d28b83035e2f521fac57520ad0f4685c90d30a323fa21e3c40b2259) (ReplayFast.packedGroup 6 0x18bc315807d1082481c5c0853909923a84123805b270633dc09e45398152082410f85df0a723a945a5907c8a731434752853780b6235229ac53505fa06048ae45359d7a045476640a9801a18bc12180890266087c262866f0c5600a40cb8849114a1854054841a85d3060485b41338436087c121866f02661502125c24b1c8d0a5e4b684e48267003410d821f0cde04cc2ef84948267086c10f866f0266098e755818121ed04f672d8ea11d22586475f40ef83522c42054c2430cde11dc10f862b0cda00a42438535015202d426f86e68153167c3378243043e08243178089047e12044209207043615042a1862b08ee00a424385351a9218b433685f90bee02a437183c112f2098c377886b1af6046400c85410a86005c2e08371086e0c2c08783a70a723af48ae8537095a3e941549009027a3ee2054c66f0486087c317821b0c5600a424385350c5a0a5c4af80a9014203ba14bc66f0486087c104862f011208fc2408841240e086c2a08543075218ac00b84770052121c29a8d490c5a0bec33685f90bee17eca6982e9052e3f8c16d8d470ddd0ba6a69947723d6041c1194297852e3af474f811520fa3b34185855706e10a5e243853508ee0bf40c0915d0aae0a5c17481990d1a2bca2a1c5431d7a3a7c7ef8ed28a8706042708be1216d1506754818121e9140e0d28b1085d3140c17481811cd914f62ee86b88a7746ec08a9188805300a48b04539830241f474f45379eee43d41c690b68a6b392c0c08f268a5f04d43a5895a8a571f9c3e1451fa0e6060474b42438cda090c0cc438587b62592121c66f06f612f4315862d001a14ac1218421021e167c6a3862b0cda17e42fb85fb16521dec3b2805103aa0ed415c89790dde0e12210c4370019090e1bd800d097a147c00685c10842090a295c4bd0c564b82290c437021d147e11d8b08874b548c3ec8ec282470e943488a8b035e068c091451d8eb21402281cfb905d2459227dc4fb0fb204fc75c44fb9d6a357c89944e183021f648b144dd8302402226dd5230fb23b2a17dc2fb22ca060476a44d98aa22682268c765293a51a43cd433d89a213641c4833d1db91366761845122d9134677391a9073245da265cef10302461a091cbb902462f62264c4c91d86045476e44c985fa06048b644c78b824ddc25a87210bcd131601b808885f71f6417d430586be0c12261c34f0ece2fca223c447029e04ec73f4447888e3e5a260c3a307422a2a25fc4bf23321f6477244bf862a0bf476c435d86ba0ecc16495cd057e492410286168973569c42687a0896f44cc663912689670ddc09d8120893f279408a9176893b2134ad39108892b43f40c08eb0891f3b640c0916888eb003400c86590fde2a1c53780190fea2a1408784752c0a24dc8fb8c0f0d0a0c9a23ac2b114d911be7a581811ca9119e4a5819888cb00648f3825e87fb0ff466389e521ed11861be9400817f02fc53c445f87c608c4936432985be25841f984f3065111664f28eea88ab11547bc8cc71f09115608a89e51ef510f601f8725263910e62158f31022a3caa215c9e5198e3ca21ebcd072bc614121e2c01b021d0c268b381811dad0bee76395231da9040e2ab854d02050a6e2e09357262a4bba0d0c115198e46ba099c21f023b0bf408a8ea680df10e4824811d1d120bf4099811d1d1210e4824815d00dd04ce08e8e89009e4112037c11d1d1200b40998439209201bc22a881e823b411421c8309005e116c08e8133078a22bc46690490342410c0af829a823b192c105902e805f10e4824830908ae412c7eb8309010a003426e8019040e40bc01783d71f360c2422b904b0872412408e87930f1a415482890531f060bec8278b5f0de641321ebc309010a003426e80190872054c824411d86124114215830b08ae412c31f8207205e016c9ca83d6805f0c24822805b08ae412c30d863f087241241fc802f11ca3e6c9038b8120fa0f5c18581130a1a04747e9442b88724124287851108b2414a184c4392092045482241338a1a10e422f904920961e34829879920860c2429f842b0032169c21e805f065e04cc9ea8c5e88bf003421c9049109a118421e843908be3a240b28457212d118621c90490a7e1c9400c43099d1210e4824853f109a1434825878d0f261e64829905120865104817804d08560c2221ecfd30a224112215d04b087a411421580851d11117e822842b887241241cc802d009e04e421588a7104601ba22cc32f1fa51156466829a885710e48248cb320a200b4027813900de20645c0907920a641541e983bf0c8614347884309805a186c1848019103611dc21544398872113e2aa800c8883497498644398872412c21eccc7208910e682284391d12116421e9523011110f6006843b087a134c00c443d88723a2410f9043087600340a281511fa63e6c068854927c510ee2ab800c8873003421c80890bbe415221cd045009e0dd4016800d0ab610e42f6864b205e0824821843b07b2229c411815b00dd10ee23b815b003110e68228375005a013c6cd442ba4ba0f62213d2e30579109626d800c88472a5c08c8019084306a4557441f8cba1da43d043eb86f6247a1e3c3eb078e44a428c9142878f14441e3441da8c62a2a20bc69114250bd623082f4875f0ec41d78a8a83cb079442a88b107a5102e2e0800c816f1fd42d180b6880f))))) (q (q (q (ReplayFast.packedGroup 6 0xbe315862d0cda19bc285802f006a030c11d816f0ff6137c1d48123049905be0b7862b0cde19b4316802f006a030c11d83b503a905be315862f002e19b4061862d09321fec0b781bf857251ca0b7c62b0c5a19bc336802f0186126401a823b03aa1fea061c62d0c56112a01ac5df0ff21ffc1dc8296805f142c315862d0cda06fc243851f09a6030c19584df09320ea43fa80b5005e099c01a821d044e34f478e87971e3500d6269802f04ce02d400b862d0cda19bc0fa8035040a05bc79a82fd1ca105be2698267016a1e5c0e08d3d1e3500d605a80170c5e19b411082c104d600d430a87970f1639347848f151e6e05bc14541c189a602d4063853903d607b40e04227843a082c29c4035816a031c316866d0cde3cd4091879105fa00647a08e5112d62752017c62f0c5a19bc017821d006a0b8c3cb878b211e06b621b8444805f19b4316862f002e134c2a280b50cde17dc0178227035a34f40f581ed018e07060e0849a835b01bc171910f05fa3aba017c66d0c5a18bc00b854506fa0dfc337820b10d20ce44ea85391a7a00bc17181ad221d14e61c0837d0a7115161c0837d03ea087410585451a7a14e629c828e8a8b565c01740c38cda1fec243851f09a6005c317862b0a46030c0ea45238572075228fc4870c5a0a0228dcd8b0a35121e315862d0cda112a0dfc62b0c5a19b40df844b8ff2112c3ff41bf802e090c33781bf2262045489341bf802e18bc315866d037e1fec29184d30cda07520dfc4d3002e18bc315862d0cda19bc26f849911020ea405a81bf0a3e064c79182fd1c91064e24381928a3f416c17e8e8a837f0e041be84d3043a082c0df851f158914e625584608a3f121c28f8f17051a34f2291c2b901850a8e13782a28a3f0e4479081151e45142e336819889c313847694341a1ca449c10e834085d30ba474f44fd8a6a016c486907d26260c2c1848d4f0a4a060473d44e5a1ca429c87a811500b6243483e90ff26263fcc18591070a4a353a266c03709021dbc9cf9105048e468a253c089098a0bec9cf846fa24e0d060c08eb4864344bc85a906708223dd20b6c16d19690a9e054802d030201348979077054e4e7a0bac1751df1065e01681811efe44bc83b939f0093210c02440a9a18606047524035815200d20bac181231905be18589d482db00dc643413382da12a498141039d6e060489440cf85fa045476540a985fa0454763407d830245d201ad17103023b82019d0e3022a439a00bc0a902660824317862b0cda19bc0198181005a033c00b8d69206642f420c8849068201f485f90c30bbe00d425581390a163d9203ec6f70331005e067866f0066060405481330c5e18ac00b807d0bbe462c5f0884f250a05ba03ec033019e19bc0c0813300fa213c5f08ddd006a0dbc081407d8cda066406780330cde0604099862f0c5618b494281970106460c837803500fa05d47df419788321bdc8384017819e00cc016866f030202a4099862f0956005c4278855250a0d040cb85df08de10646a083211ea911be0678033005a19bc0c0862b01063df4190c0350272142a0cbc0330cde0604099862f0c5605be83b8419230d005e05480cf0cde00cc0c08133043618ac316866d02de00342558197231e128c25385d909a61f0c00b80831efa376c2c7838d0a460c2c6a740179efe17dc2fd838d0dce0c2c00b84cd25061e020cbc64912363dfa0b7c0cf015204f62ef800c819f19bc019818105fa02a40998209043e18bc31585fb099242e483584191082481c5f0916f22ea12ac7bc838d0f520c2c324932b22e500ce05481330412087c317862b0bf600cc7468e9d1d86139420c4035815219b4337813c806700cc0548209043e19b43378115019e00d47508c8102ea04f410f82090152177c75240cf806602a4099821f0c5e18ac336866f1082033c7498e9102ea14e463e882d0332157437b84fd2132128c74a40cf815204cc10f862b0cda19bc30a848108324b4411f832101063b747278175019e04f63ef855c819f00fc2e09520806b19bc10f813301520454019920720fa0c2c32587a900b64e0c5c0846f0a6e143401a855d0b82033c72e8ca31942129415440cf8956128c6398c71055100d667b8e5a806702a40998209043e18bc315862d0cde033c01a80330a3e3b1c7518eed032e104497f88411cbe481c9c184ab1de5033e7358e671cca39c402d8037032e10444208e53240e4e0c2558e72806702a40998209043e18bc3378545022a04f409c83670a8e11bc7508e8702de00cc0678e748a8f02a410f862f0cda19bc420889d00fa1894748847712b911be325805b240e2e0483e93830f5214dc2868d4f08de12ac76f8ef502de0c5c740446f9cb639840b7831708dd151605481330412087c317862b0bf63a3474e8ec300fa1396420920711f6111c76284ab1cb20e343d4830b0c923b249958eca888f1bdc33b82710c8a1b3209ec035015204cc104821f0c5e185409e841b113a229c903880d00fa3a1c02d864b0f524e0c72b84ab1d2904f633781150152082410f866d08ee0064272854500fa04f442092071702111c7508e7d20fa044c29b44478412087c79d80a9026618ac33785df088e091c752961920fa4e0c29b81131d0212ac23745458152087c3178e910a73177c74c413d88ee19b4054866f09ca04540998209043e) (q (ReplayFast.packedGroup 6 0x1de40c994aa837f070401d81bf02324d0a0dfc1c126e23c6c2d284d70bc206fc87f41c1a6e24c920dfc03108fe02640df806f0c520f6445088a7117e203411281cd09021bc411486bd0f7e443c17190e7043e4424ace86f9221906fe8f48213042e57420d6d0a900be3fd4ad790f720fa192c4278855101222c40868428833b051475b4197a2b606720c9c017212505d60ea86bd00a105be365800c8247003412887f510560afc081835d05721af4373802f805e177c01a41038b060032055c569001902a62de85a506a21d9c16a944d099e24e409a95a72b85020e4bd800c80a7072c16e4029874a00a2024c59f010e23fc2a488f8806b00d48bb9523233500d609f8cc722c100be24f91a9198e45b200bc02f009200d433680170c5619bc029860f0995014e00684d30a461022024c0490cde00d4017862f0c5618b402991d5213e00dc9cf8841240e020c7c884ab0996461c8e8821d0416446c7ef90da8107020c88d84cb230e082c86d864b0f51020e10e84ca80a70124017862f0c5a19bc04180ab00a6040c87e8495108201541059207170242bc98980a92249014e05580bb006a19b40178049001a134c315862d0f8619bc31780170106014c0ba81971d320b8c1f78ae70c461b9a029c0ab006a19b40178049001a134c315862d0f8618bc00b80830416048c137805320ee32d41f788512c0617c2029c053083210444209207071a4c4c185918f086e353a091c7c32082438417183ef0dce1d4457340ab8cda0664337802f006a020c317800d09a6048c37b80ab109e4a1420c8f6309564282091c62f00de3dbc24a839113b6064c78f40ab806a00bc024800d09a619bc31780830dee048c25580ab21420e444ed81931e7d048e017862f0cde3dfc7b181810832398c420820b17023d9c02d931301523e52081c06f1cee448a041c049005e005c337821d040a020a054c5f70bf641f49d18536810718b431780a902ea0a9c74c8ecb006e4e7c02d80828157462c0c08ef6810721049038b81262641f429b8efb061614346a740498cde00d401780170c5e18ac8a9804921e608740414049a0ce106442088fb0092082c041cebb030244ba024d0b5088e45542558320806b0034954802f8c5e090c00680830bbe022401787cb0cde005c315862d006a01240558103094e0bec420920711f613f417482050a82048c27087d70f160c22091c6770c861b22081c62d0c56090c00b800d0106177c3178089043a133442092070416087400680830bb6177c017862d0b92005c121866f09ca040c3eb84b5096201742c281e28207082c10e80ab0c56003404185df047600bc3f780170c5a19b433788e31a7a1d444ed803926060cfc24d811905260a6a055c0490bee19bc316862b0486005c00680830bbe18bc04480350bf611bc1a0820b083242c4420864b00b6481c5c084292856143418587810cd501261218017001a020c2ef91270cde18ac121800d0106177c11d80490aae00640ad81511d7a3ee401d93428093090c00680830bbe3ddc0068083005e19bc3168243002e177c31787ef01560122061c1990232048a024c4c5094e012475e40ab843a082c14a90f5216e0fbc9884035a26a468c8b08037273e21045c092070052082c8648035121a41f428690150616191a041c02f001a1fbc316862b0a5619bc00b862f0cda020c26980ab0186040c09a801902de1e5c08a918282df0464269816d82460662081c66f0c5a18ac3178017001a020c05580c304160874081806f221e42a401b939f1082481c5c090f70bee17ec02d907d0a6e4c4c185850d0f024442081c66d0c5a18ac3178017005e00343f780830156087433780c3041606b4081816f2366433484491b504e205b20d6d16d20d645c41f7824705c60c0c37b916f0fae1e2c8b9416f8cde19b4316862b0c5e005c017800d010602ac061820b043a1fbc081816f035a422c37b850a835b016c2fb85fb083221049038b81270641f4989853706164e848dd416fa1a240dc86782e3048e1bdc1f7830282071f5c25586ed1a7a08fc081816f2c3243443c590d282df3e243c58f86820742343c5908e8187082c10e80c3227a416c87390b30832210447d8447227e12ac89484111ee5030e4268520815719bc00b80ab01863adc08a8eb281870bf408140ab8cde18ac264800d0106134c01787ef0c5a18ac29580170cda030c0cc80ab24ea048e033868d153e140c55b40ab803202ac12782c903b1030e29584d30dcd020e3168281001900d629b9160805f121c3158243005e00d43378017226a18bc044862d234600dc9cf88411702481c3cb8029041643248c99161121a14dc83e90150a1a0c2c7ab4035806a18b4315802f0cde005c2ef8083076e030ca9d81ac8187087426440838bbe00d4315802f010619bc02580170c5e18b4061851b0359030e2ef8035005e005c315862d01860f740d640c389a600d43168913005e005c121862f0c5619b432d80c3037e100414c816903321c3c482890723e647dc3ed83af181e338c54b40c38bbe18b4315802f0cde005c1bf812302de030c0d6c9d50e2905be00b862b0c5a17dc2fd877b0e29048e283831d2836132201ac02f002e090c317862b0c5a19b43ff87fb0656137c1d480350bbe06b438a40c389b2049c1058338806b022489a91a304760b8c05a82671e5d) (ReplayFast.packedGroup 6 0x2ba096c00d24ea03f400783710782169409682ad04424c848f1825d142d04b6006927501fa003c1b8849b078205cca46826b028e143417a82ad044226cc06a864f024e1df4a2b9329093204b49768453008e05747598f211ee2009c0458f611aed05761df88b3283e208c65a8e9b1e26009c6bb4147821e04c43bf83c6815f02bc430900481fb089c07e88d68153088c03340a7814e02a2097c0371e0102a60ae819c814f057c050c15d028d003e00683c10462061ca2d8fe7055e0f7ca5880a1014e02a417f81f329e2311c00784ad025e4e141a182cf05bd07ce00680a91fce02840f9945a825f00342d281870b7e13ac097858e8153003481a834507be0abc357945b01ba479c93a82b110d6019c14080a9167a2c0c4ac8af281530034a2d80dd07be0abc3579035068a479c033828112fe066493a82b110d60a2c57280a915e90a2e00691e700ce1664a2d80dd07be0abc3579035068a0a044bf819924ea0ac443585a5030e532449291f310ea0a2c582874b2c0a526c08782c3099e012c16d428b801a0e5c3af80d502510a0655b8aa908c62a9a13cc0170ce5098e1ee91f119d9047608e826284a31d2c96e92b8849324e4463809e8013548c73c40078012001c01c89488487114487c423b909a13420cec19d1cf9089e8f3800082bb05744424225884e0f4a111c37b033107360e6800c83af15344d041b3a2e2331c8d6418d88b23b920b4c12709aa19ca093c017249103b62158f308173136c247401581da015c0cc800d002a02e43fb87cb001a02dc08781290efe21340eb40ed8172015c0cc8019034603b4a94800c81db0064554810f0f961dfc094800d0fee044c098902c8173015c0cc809b93ba003202bc3b100ce166c3468ce3124a47cc04d8057017203b40938aa5001a0acc0f594590a7241fa093c0670762026c67180ed125a217c41e8957024103b6033859b07621a3402b8ce3124a47cc55483d50f9d02e646e810e8137019c1d88ce3124a47cc04d80b901da043c58d8aa881db02e404d86c70d86019c1d88ce312562044006836901da1a6455240ed95522a9cad387670e960d2c3ce40b981361b1c36180670762338c496881312562044346859b031a003405c8aa502460da455395a714260a6405d8019024e03b205dc3570a5d02e6087812301720064553874b067502e6091810f00ce1a3437887cb06ca2a9455390350eca1d2c05a86bd036605d42218f3881371b0c03383b119c624948f9883b17e2026c3b2810e8137068c00c8bf10ebe00342a8809b021620cc05d88f4813700340d180190aa214b2033caaf01362bac0338b0901062a5c00680b916522ec421a40b9955e16f404d8aeb00ce2c240418a9701722c9c0b48afb289a24dc8fb8fa10e92026c57580671612020c54b8aaf001a068c00c80ff0aae141a0b4c09b15d6019c0918b088173026c5758067161202e4006406787d2026c5758aaf001a019c0d48c550031026e557809b16120694211409b955e0034111801903462a5c4358b290136256457d409b955e088c00c81a3152e0edca9d800d155e088c00c81a3152e061c2d28fe728b600fc04d85bf09d60f74112860d057e0664006886b16522c9c1d58aaf0b7a3f9c04c8ac503aa221c0b442258f562e7423e86af0b1e096494e409b955e0034111801903462a5c4358b2907b60d5c087811106ee2c9c04d891284472abc006859f0aae554c1b08a971652088c087898111022c9a111c00d0b3e155c1b08b292aa62a5c55781f9164e4f640e68afa840b4044289918e83eb44bc00c81e382b605440a28ecb1f8221a4808404186ae1d2c29f800d00822c242cc889b1256204407281e30f3d01061ab874b0a7e4bec58980411555078e19d875f15ee2c4c3f58ac28397566c00b8222824307040908ac08383003403a810f03820d2456641c180ea043c551800d0a92167c0e08361159d0706006943f001a167c3fb819903962afc0e68a71099e04d40e08187140d07060cc95a70096003483f83db0b7a13ac2df853d0d3e003483f85490b7e1f4449b893923ee20440e0879b158a1d2413c848b13a507660068549136507362a481271e15072e2de944d126e47dc006854903821c9456241c1a99216240e08abc816f50fc006407582422b040068075157a02dc5d88a7110d6282205bc121158201d455e8acf1546581449b91f7016e29c40d181c199622a2a05bc00d00360dac2ab80ff02f62a2c0bf80b700be2b347d0874911fa0f5a090caa3034a2a2c08c81a914e103a61e4834c80eb00340908a7100362a2c03a8acd0b3e155c1b08acf13022a8a03ac12114e20034aae8075157e2b3c0748aa282430d5c29f81c1001a04845668075159e0104551412186ae14fc0e0800d02422b3c435863d08da2a2a090c3ab06ae14fc09095450839070600687490e96244c566409d964e2a7c04e8acc8093017c02441bf829200620d6c2491c8905668a68cc7225d015666390fc8067169434e83fd00aa046400c821f006605640a681ad10d204547f841ad822a3eaa02ad0f700aa08fc93a821f0416085c87390a900de192c02d80370c521edc420920717024a4c83e84291fea0c2ca054055837e085c037803700aa0464ac0932480ab3dac87b8055042e01bc0db88690416070400c958128363c6c10f808b035a439a0e0c5a5078a))) (q (ReplayFast.packedGroup 6 0xec119406380c609e4328884d0cd20f440c0802d201633a48b940638646018c09b80f703320bc4a7984350a75098610e8217068a0982207c419081d10f6342800529b603e409e80b308791116426810e8887402c663901a887b55d44544437a9b613ac27684f903574e140d544358d8e10a2217c5b91eb22fc4a768bc288532a9454681a515a9109e00282ad2acd108e6638fb887b30654924435b850608c447c402f87b200ba194c039015a0c34a7b805d267e18ac1ad8328862b14d418a85350846548c75f428b84620a2a12fccb10293052412f431b83023b7a0fcc1f922dd03de3b282f0818703dc214864f085a030c0e1811905e21d9406a810e818708743268321084e1b3c07b80c3099107e617e8ec481ef109c326821d057203dc0fc831b09920c8437340f78572087432782db0852109c326840b06420d0c367810f09921d9407b4429885e10a4327821d022a3b22217c2fd085110b62058231025910a6327821d1dc606048b944278e5e1cc40a544238fb214d220ec29f15490fce1f98fc68833331c08a913a872b0e5437d86f722ed103e207912a84d30bbc55b418b831609a213bd0cb235609dc7c24411847a13ac1d481651365103e4f29128861f5724187831120390f76382870323510f661ec831507b90fd67dd8cc71f8d0fce08a89e51f790f96663811523610f7608a915e87b32794017425b8506096a1ebc283024e149a1e9c4eb07510efe093852c84b708c412d42f185e22ae2042c7230d9e021413c415582aa2ada19ec33d09221c0437b917907323ba2017c02f22ba331c8c8402faa4604fc8b5400d805e0032024c04900190ec6263800c875f10f400643a99e9e0032194c32900190d861b0800c847308e4006424d849a00321d2c50500190e6e216800c872f103c00641f983f200321c9c3f500190d4e1a9800c871f0e3c0064327864e00321c8c3e50019095e12b800c871b25dc0064387899e00321bfc86b00190da64ce800c86bb5314006434d906200321a4c98500190d161c8800c86871f1c00643238c220032190c3f300190c36257800c8607253400642ffa91e0032173cc1900190b8ea97800c85bb22ec00640c18182003216dc63d0019035606a800c85ab196400642d389260032168d34b00190b3e34e800c8597244c00642c9a94a0032161d55d00190ad6626800c85672e7400642b1a86a0032153d49500190a6e654800c852f51c400642958aee0032148d07f00190a369c7800c85174adc00642898d820032143d2a300190a16940800c850716fc00642818baa003213ac5d3001908f62a8800c8463167c00641ef8ab600320f6c7f1001907163f5800c83871f9c00641958fee00320b9c7f5001905863f7800c82bb135c006414d89a600320a5c5e90019051e2f3800c825b179400640fd8bc6003207cc5dd0019036e2ed800c81af176400640b38bae0032057c5a5001902b62d0800c814f1c9400640a5885e0032050c12902e9025e00685550095003e00680a1078208c40c381eb012e0b9c00792cf0f5e1d141cd8289050e0ad2007c00d001e02840f681eb24ea0f042d280a523c600342df9279252902960068549001f003441c800d0142025c05281eb24ea04c4141801903da065400783c10b4a1dcc05680af06e2029a057c00d03da021c27192b6815b02b40f782ad05964a7c0ff8979001a07140e185df0e6d02b627982d30e8e13fc06d40a5801a0b9c9ef4097814207bc0f682ad03d606540079275078208c40c3849b06e2029405780b301ae16142c3839b050e025c27880d909e61e1405640d7801a08c400782ad014a02cc05081eb03da035c3bf8549001a028411883c1014a07ac00782ad03da02cc06b877f0b7e49d42d293b30a51035e006927506e2126c1e085a52766003405685bf0a6102ce93a80190daa02ca057d275014207b40ca83c104620e1c1c982d102b902b6057810e814b00341e085a523c60034052818707821cec1f385c302e61eb405081ed055a07ac118884b27161dcc11e9298814b00340c383c10e76170c05081eb014a02b49c59298814349d4050830c816700343fd82388143003493a80fd001e0dc40a380b30142052ca1f8130814349d407e800f06e2126c0a380b301ae028444f80fd24ea03e493c40d7801a49d407e800f06e2126c0a380b3025a0f040c387fb0b861cec05082850262035c293414ba102052c0b0814d1d09051e0a3927523ce006407e800f03e60034098810f06e2126c2ef8861200d051e00683c10b4a478c0068555001a1694111800d24ea03f4007837109360ab4059823123ce006427d819305220a3c4dd83e70a92051c0874223a6b60032059c00d00661554156819524ea08c49a18087052202cc1464221a012331c80941b189360562059c12d01fa003c93a849b06e203e437591ff04f20562019c0fd001e49d424d80fd24ea065401981b1239e017c06880b3010d06c64d9803381fa49d4007837100650676663900a806700340ca927501fa04b4156803310da4d0a019c00d021e49d409883c70b820f042d281870c6e0a4425782750dca1bac36f801900662dc4191929f0946085c43081b082bb00341e094c6825b03f493a812d02ba07cc0ce91cf01a230da0f9c549001906764d9815d801a49d400783710936260c00c83c102e6043c09881478efe) (q (ReplayFast.packedGroup 6 0x113401240ff845206c403e8198804b057401240df851608a40ae8126814b13ac1eb407f88220dbc11e817d024a01fc141823109d6062c3de407f8af20294164406d846210ec167843b014e0db421d920b00fe10ec90580ff02f6017c1148231054e01246ec80df0ff60ea427584ed09de008c283875b00da045c196899a81bf10ec07f83b306d6482c0bd805f075213ac277813701be20aa0f7c74b075612ca050c173032a0b6c050402583de009414a425987ca45d2112c77f034207a4224819c82cf07cc1ad406ba01e18fc30e806b1d0600dc11282f707f213dc23b88e711ca3bfc9428b810902059c11f93711e9908960358e83201e00dc34a80510c7e18743828ff9044a3d340b38441115508961018feb00b6089423b847f1dfe09649b8406b80d63a0c227843e8613253c549430788160a22114c425060907461328228834306840e889e522f90c1621d828a845308a409042fd884a0a42179c3d3136621a417a42458092091216fc72f0e3a0e5a166c77f0ca61dec3a2833883270b540c98320852713b439f83a481b7053c09d80da83c7078c897428180ba0c32110d15b0509053e0a7822083eb00640ac81f5028a331c81240098012137473d40098fb20022031c0632021053e09f9523201901c60a78070823b102c25840db823a036a13ec765154109ce55081a31571088e1188222849b093425b424384861502130d523027e43e2129c67d0d7d0936a91813f2255091638883968487548c3ec8ea680e301c475a414f829e056c7d94233999a35da014c029099204f426541f9829a006200acab9156e005454441cf839e066208ec13f2a463ef207cc11d03f204fc07c41f9826a074408e813d198e463a0e8c1a122e504768be811d2a46467a08ec135235e04f48e6411ba31e060477d41098236440203ec11d00fa012408441cf83f2073c0e841ab867a06ac248410989921bdc08441f9839e471a0e8d1d10df6446a0e7c1cf0de61c0488f41cfa3921bdc88a411589220ff408a83948363193413c41ab83560e6412141ab9d4e0e24756418d831a0bf46af91b0821307e408a831a819f0dc40d8407d819e01f47724079a5ce2fc2031d523203101661e789648093018c03c805926060124054813d00ca18ac9248193171209e43288309047e1b3c0b987bf05f606ac2a08543109e4a140848215039e11bc127824c8357019414c821b0f160d02031c0590876018a038c1511cd9018e03c805903e612a2024c05903e601e43918059027a019402f806300321a14394800503da07140ca810b0502012c087886922b601249819083007a4d4c0d582cd060a0fec27a906900e106ae02081af151e2a841bb8a9e81e326e407883f680832c440208ae680f3016403c824c832f06ac09f952322f5036e2118fc280f301e43918059027a036c0ca87130272065c032803b268612d20cbc1390292420c4dc958100c9046e66390f48167101c88095e51e5a091454540798166016409e8b8900ca10ec03c40b380b204f40cb84b50236016409e8197096a064c21d806526c608fc05480db0356142401d941d00c202cc3e98cb104b209740078089196e03b43c380f8835746746639164832f02a402c8281027a477c0cb863303a21adc15a81ab00ca49240c982790ca20854184833f09623c1c09441ab88764d0a0cbc23f00b2036c0cb805d283a26e40d583b5087605220d5c23f032e016406d805d283a26e414989ab08763d4a0cbc059027a02a414091df00ca18ac924819304f2194435b8309096218e479d82e90f7e161417d85310212043c42092070ed650aa084c4c50c4e022207cd167198e467a07accc7216d03b68af9101218e58647c040b380261b8c0a4810909fe0bca03cc6bd2b0205cc929814880c710ec02cc059032a05cc367816122a21af413c89570efa018c2968261021d018e02c819502e61b3c13c802f02c2454435e89570efa0ae405982f500be0b7c1de827d0d6e4d3c3f088f501e90166076805904f2018c3678393034e55d202cc0ed00b2046417a802f00f21af43fd87d3068a09648ad8637087a017c65b81992b4e14b40f4810e80f303b402c811905ea02bc0c3804b0f82494c61b81972b02094c434801304e6066465889b306e2043c19295a703d101660a480ed005e03e417a80790f7e10840e985010a0e0164a6d8171035501e6076802f05ea01e435e823305bf03e405986850096109c25280590b1d08ce07682f5005e03e405983bd0d6e18c4a5c850702e210da076c7270515018e13c86cf0f7e03e409e80630a010166275810f027a018c17a84ef09ce0d1402c86bd082a0a6c0b9823280b304f403182f5068a12ac275810f09da01640b0817305720ed44ab828d01da141c434826183d22794663812922e503b63189185039e273a02cc4ef01f204f403182f529b601741fb834509d6043c27684e701661a1411981c30d9e03b42838631230a01640e783bb07f6182418387e304323722076c2f509ce13e4434941b02e203fc0cc8067109a569c0d980ed1bfe380c8b5901b227611ec24285170ae2241450983ef16221d2c573423385ea1fec3df850700760b7c07b819900ce0bc421787a70b722134ad3893d01da37fc23d84851115018e27784eb027a18ac9248193171209e408786cf29b60a6c0b987bf0f82141c031805d04c2) (ReplayFast.packedGroup 6 0x4c0308021021e0e9c12c402181fe109423a80bf08ce0064914803327d1000e00a802100860bd40878219081e000c07f941b00ba083c01883a7006900c617a80ff283601844348219081e01940ce80311e1e331c85c4031909e4a1417a8219081e21a403280310856331c17a80ff00763744835803709024e7c8ba823f0366560494e84f906d100c6427925d10aa0bd407f941b00ba115403080470116331c85c861b006206e4405810d05560062032c2f501fe506c02e845500c2011c202916b2036432c0db8629006e2434427885524ba4a14240823f083611dc00c9581021a10e4045880a8007043c02182f5004201941f9844522d60bac16c806f080a0b8432a8841108e481c4178203219601c4486942b04d6406c185805f01a60f140018f31026e534cacf830c80e345ac65a90ca80df083c17a4065888a010c17a8021002a10940328cc700de41ac95982e11082211c41780712016017c001842b22b6569c0368af080e3481c17a8f0f040642e2037c04305ea083c0104065998e3eea022c15f02a20fd2021c021008a005421d804308e9015639f828c808704f421d82a5043205640f18151008621a416a81f4808b005409e843b00420a9410c8203007e0522021ccc71f9100fe00a813d054a025c13a843b030e32c409980cf03ea1e2401ec19b264e1234154402f827a10ec2b98148804300541fe813d222a00541fe813d00a9005603280150042017c0a7802f028a093410c8261021100be0328021005e10ec02e8035861a0062010c02f087601948ad941b007e00bc21d80650952021a00ac021002a02a414280a9005e10ec0218064802b011401e803500920054186403f805e10ec84180db08ea052200ac02f08760054032403d85320084017843b00ca1a1401f805d2686456ca0d803d000e10c40598088807f1a140878021007e0664037870105b20c9c017843b00ca006403383eb22b6018402f90c7029e0444062403f807e331c7c0406f807e01948af870100de02244fd807107de081c126406f80ca084c0fe824d00e603d2010c065004201ba038d0b7006e0a8a037c045005e10ec00c81ed032a01940878149026632c40a780db022213fc0cb8aa70e962ada022c02f08764ab2021c28122b500fe7bd813f1eed00260878229007e0024021842504450026118803f001201141ae82e31a4e0bfc1148231003210940f681c5000e4c843e99343010e4c0c1be839d070257d41d8926d029e04440a28041157256e444c404584520024118840b007e0064212958122b608fc15d806100ba017c25a81470e32053c0a2824d042602f4a918cc701d9010e0ca81be807f0024010c4250452102c9ab801580ba0882004c071032601c42128017021e00242c284ed05f20472004c071084a00240c3858d008a0474371871129fa019a004c071084a05941148019001213fc16f82430172548c03740098462102c03880170cce08dc2c782d90a12005423884130452006432d842500420bfc082824f01960dc41c88923066600240888aab00b22ae2010c42505f611c4209873d002e08a418e86e3066e091416b80670052386c30f812100421a244ba88de8043019c12981210d2600a200ac229084a08c4284840b00e2005c33382370b1e11cc00c8177007e02c401180f301a200240888075002a093c06582150041005695a82cb002900fe1188509020e010c01f8229084a00640388075004309140104075884a0afc10d824f01950086010826500e901c6212806480df109437887190e4607240388029042a082404482e9048e579a010c02900420dd40378247049501be0d6806e82e3071412b416d8e96226ca1d833a82d70ffc0a3416588ba0c52092c2b905a5045e0ae8278822b05ac02940ff82ca014a061c1a7059d014e029808582ba0c1203cc02505e208a40cc816d04d22a4c03c8b1080a708a40428127010a10ec10f820b004a14b408783c7067e0874426805307a20fbc1878af6810b10ec042852d021e03fc0f440858876102c04294ad021d0216042843b014e0124114850d0332030c0bd8367282a086408a40c3807605c4114843b014e006c07f802500ce0664286875f010a0124006816d05360bc43d385b903a621343bd8dff22d6406c32b8515090611e40618889126e10ba07fc229080d037e102917481871dfc1f1934704f60b3433c4085887610b203fc12703621f72012c43b0186102c1a180a7010a01fc11480250efe04a415c8174810b01fc0878229004a0f1416180c3014e005409282b900ce070435e80b503aa3ccc04e857b11d9009603f83c506de08a42048173021e045c0128ced076a07040cc80a700ce1af405a81d5024a037c885829d1405009608b8229004a066403f836f0812043c0b08173078a1dfc09480a700ce03fc00a8125222202148dd899f16e60144a69868d13360e2c58140858df61bdc8d7808500a104960b7884c822f0dbc81a807f0812045c09280a701fd04961ef802506de10041c0828f00fe10249fe826302ca0a4c9c2411786de40d403f8409014e07ac07fc1610efe028206fc6e71e65030e1188360804b0bd411480df004a0d9406182630ca205bc13c40c382de030a012c0a7004a01fc06f82b9014203fa061c229018503fe114814b02ba030e0618278804b037c03f949f06de05f405380ff0142)))) (q (q (ReplayFast.packedGroup 6 0xf34a6980b5028203ec14c842911c618dc000875f075e011cac5830080a7102c0048045034a0fa408c843b03320bc41c7815d00da2a3c1aa8053039a043cb0280f700d5014e205800907d2046402281a500da2a3c1aa819908760e3c0ae95a705e216f4180834719ba043c3a484eb00a50116205800908760fa4039838f02320bc401a8065016a0664134815d034e0f0cad382a7009238bc3a4823b021e102c1178009024e01140014073801201b4553811900e210ec0cc806500ce0a6c0aa8a530e9624ac4988811102e03ec552823111c60b3c3af82ec80e30d54553406f801206643428291097a1c3a035d46909710196053840b0012053423581f3089e12c40d8800280c70024ad3813507ae44ea030c173077254da009c1290025017e1ea84c280bb0024052405b83e6096a02ac2310a39014e1188500809f08c446c40478876038a022c1f305e5005e00b83d8808710ec902404180a605e201fc43b02fd00e621d8506806f08a40e54035806a0f6c1e68b12806b2aac1e78ab88013102c01a8425045200e40048a77006e2a4405780fd05622c140f98cb1021e07bc5724037806a002401b8af7045206bc53b4037881600da004c22901360524205809b05ce109411480af01fa002453c81f3196201040874009881608a401c809b084a02bc07e82b1007e0f3c29982fd021e527449b893923ee231c1448cb1001201ec44d81b514e900fe5438b13007b06a455c403b856e53ba01cc2e7156e0b9c1148a85006a2c0c04d80ee806b102c01a8037832a10941188146806b102c01b82e7045200d400c8a85069a4bec2998a870ece00e43a5825f14e900d62058037069e0c2c21282fd021e044c3b581af046203f401d80350efe08a42278cb100120dc4896403b881610940878035046203f429f8aa1089e53bc004824880730d3c2e6855f19a500de2128291045229e4212810f0a7e044c3b580370012027c4638939163605c4589403788160e3201ac42502e100ce1848066805b05741444015859e0122009c013002a21840874013881600b415f877f004a04c46998d31002a004c0ae814d026a407415c8175056627cc1654013805a1dfc0128131002a004c01a8e830066087407c4033815a102c699803320460ca41424033a02e083c07e806b1fc1004e3bf80250262405c01682bf033200cc81186ff0df2004c028902902e60284157899e806b102c3bf8015015a05ac0ad9004805b0094098877f006e405c01a847700723a0c3ec82bd117a230492e8823005a4ed495e8d771fc2408c026804f03fe430201cc037006a0c3401b8035050a017420580250512456a01bc02502621dfc0ae8015026a407409e8012806b0094098877f1ff2405c01990230e0a06640ca822280671dfc0128131202e00cc18380a8806719c4004900e806309fc57a4023889e0f4a010c64b00b60792008c0210046004409c81670005008e00880130046008410f814508650086010801100a607e2011c01101fe008c00c814d0041008e00880ff043e085c10e803b00424d0c105842500260514204912f216a43cc8338f75033258640cf82a11555008600880530472004400981450042087c16e8002804344e4a9181e28023004405c843b03f200c405c8425002600cc01181270ca2046c0a18ecb00423a92019c65b054900c605c842504f20a92011c1431dd5008618b85190805004625f818d004210940118031021e004409391c2806310941df4023804210940098511077e043a010c425077e043c09380de802b009423a4013802640640ae8015204a331c8084015802a004c80c8457084a087c13c81b100fe049c10e9007081240442fb8651205640b47fd83ef02d23fb413884970622020200ac01320323a140ae81812021004e009844f097a018a009c4bd0295004628c850f203d002e21d829a800f1a140808edb094a0664373806703561a34156815b15c244ec1008276800700540018299001610ec06b8275027a025c0098021004607ac0a481870ae6089c1528007010e4d0c0088461007a35b2011c00b0006004c00a84251a7a10ec2338021021e025c09e827501ae0a640a482410fa60f0407889b903e20aa425184a50d7600fc15285530266073c33f832501f217143b295a718390086009800b087605240098015001604f421d8cb1019d004e0058015027a000c14c840906c6025c13a80d700260a3402a877f09da0a1c14b85090706250a009c00b002a04f4001829908120d8c21d847501f20b6c094400b821e213400580130006005421283f50062008400182f5022a103c1f78015084a00941e28053023e017c00982991526102c0c784390072008c046808f0122115440e8d3d08520fec13784bb15ce0b841188507025a3f6c0d0878f21ae07f420240318016004c17a8003002a10940108053133603641d4402188ea119405f400b80260bd40018299027201141d3840f07ea04ec221805f010e002c5bb83a707ea0bd409c813b0886017c8ad8439031e420c022840f04260d7c1b18333034209f40e8850707520a6c318809280270bd40018299002a109407f941b10d2004c0308021021e0e9c018844302220664430899515561074150845f154500c600a800305ea03fca0d801300c2008408783a710d20c74018814911ee0584112403185ea03fc00a941b0006) (q (ReplayFast.packedGroup 6 0x102c1688009004618042fb860300ca00dc00c801d021e14fc007819900ce0574ad391b123521a3401e81c3065a2c0a01ec00900ca019c0cc803700320074087853f23521a4409091b106b20fa43fd83c31c5e1d243d1891523e653bc01040238012019401b8019003a043c29f819905160574ad38049236100860328037007a006200ec065006e00641f4824100120084275800f00ca00dc00c819907d2019c01f8b030d1a0074060815d0c0a10343fd87d7096a26ec011403f87d2008401b8041001200fc0604041801213ac03280190332569c09a83d7236200fe02787fa804300242758065006e00641ac83e9033205bc031805506e2076419780d4803b00240cc95a7026a0f5c01f91b0801f019401b80190042043c00e81f309d6003c05b80c3007f002403281992b4e04d402483d72351003e1f48065006e00fc090800f037d00fe00483c900ca00dc00c8199054200ec020400f801201941e480370032066401f803b053e06a45528cb1001d00fe0328042803f00241e0801f1392003a00ec685008a00746ec800908161f2c1f48021021e1fec11881f3025900760048065006e00640d4806703321a3455b800900ca00fc022806703321a440908685078638bc3a4803707d2019400e800f037d0076004876700ca00dc00c81a907920664553841d0ec204ec00e40458012019403381990d2204843428037003201140ed81c300790116004806500ce06643468043806e0064020c1a9156d00fe0328037003221dc43c887510e2225448a81af007e06a40da8cb1151100fe0048065006e00640cc8021021e0d640c4870108421d242f581530f45008600483c900ca00dc00c835903321dac0898021053e028c01d804110f221d444a891507e203941ce8749008600fa020c00907920664010829f00761dac03280370032044c051853f06b2019c3ca831f06e606f416381df131a224444a812b1022039402087a0807f00240cc8021053e0194033887b1026040c509403b8012019401b801906b2066419880668043002403280370032044c3b583c906b20664033802101460cc4004802100ca00dc00c81130ed614fc1e48359033200ec1f88891112a21d446188110f2a0c7c04f80e50f420b1c65a865f116d00ee004840b004206640328037003200ec3b5853f07920d641b9839d0f2a21ec43e88751026232441a8915097203943d0841f0e920a2425e803f00871a1471789a319622bca01fc0090332197c089853f0ed6027c385803f113a228c47d89110be61d3201fc2550422058a010c3ed00121dac0328037003214fc1e483590332019c01085670ad615b42b78469046a231446588c323ee21fc48a8a5301d21e5407287a1083e0b1c32f81bb11bd0086004819900ca00dc00c81a900860a8409081130ed614fc1ac806700421bec37e87a1122a245c0d788c3116a00fa021c0090332019401b801902261dac29f83c906b2019c34586870e021e8448a887511861e5418f809f037a0b1c32585f519690086004819900ca00dc00c81a905420484089876b0a7e0d640338021063e06bc43b887d10ea22d446489150f421c1401fc03f0912157c9d5403f81321f4c54440218012066403280370032044c3b5853f07920d6401f879510fa21d44648915013e008425c403f801206e403280370032044c3b5853f06b206640338379058e0b1401f809f118a230c8fb88cf122a294c07287a1083e010632f88de807f0024032803700321dac29f8359033200fc03489030e0d00fe004806500ce0664010837a8077044c29f83c906b20384a3a89650b72527401d80770ad613a41bc8373037a197432f805f12760a7c37d8701196a23442fa4037801201ac022806f0232066403980370242031c2608a890b7a0a8402f8a9106ce25ac02181d7007e043c07586d3151d00de205800907d201ac01b843b071e039c004840b08760fa401b838f023201bc544807300d600d40cc806500ce0c040ab834f17e224dc8fb8a53153e069c096805300120664032806715122fc449b91f714a62a7c0c287a7073e0b141568041045501be205800900e2069403583e9006e00d4022811908760e3c03a812100de0a640048065033209a40ae81a707860a9c024923280df00241f48037006a01cc0d2807100ea04841d1819900ca019c1f888991126225c44a810f23ee204c4088a53156e05741e195a7039a01bc5548e2f0ece37c203ac0090332019403382a103ce225c409815d082d01c60d2806d00e101ce1f4803702320bc2035c00900e601ac01b83e9023206640aa81a505dd01ce004840b034e01ac1f48037023210ec0cc82f1034a03f4552841d097a057400481990d8e569c386890523e653bc714810f039a2aa2035c009081600dc08c843b033201940338a8915422a3414f86c72a9e24dc8fb8a53153e069c07e82cf097a569c250404780ca00045544037806e0694039404182ba012201bc0090332019403383e9023210ec14d815514a624c440b892b10e6249443a85991346011454483cd00da2a3c3f283550e96050407d8121053210a41f38c8500020c0416286e1299a545c08780dd038e010408588db06321d7c0ee9375006e04540644045823201140d2804700a701b4547404780120664032806707d20464022843b00a60a6c0aa8a531262205c49288750b32) (ReplayFast.packedGroup 5 0x9400c95a7142602ec14c8030802b001400a81610d2e00240328005004a006416d80150eee043c29f875f06fe21740b0819903821b9c35e80b5003a09b479e812304cd00760048065016a1af4373809d1e790056004800506fe21741f0816100ca019c0cc801503821b9c35e80b50692007454f8ae1160602740c183ad107a08b4667885928862eb4579401d8012019405a80670332540479e892d1406204c14e80c1082d0056092800480172a7c0d18ab6800b00045898005001600140328303037d0016004800100ca019c0cc8b11002a2a4c2c4892d10260074081800900ca019c0cc800116221a3409a8a13109a29e414c810f000a104402d8028803b00240008b1103320194033868d003a29e421d801f2b4e0084024806d005246a492280ff00710086004807f2361007e000801d010a29e200ec00103ee00560048001015e019408c80190006019c0cc8b110d1a32c4573824f04a2003e05595a6800714cc16781348003019401b8019003a06a455b800900020054227819900ca019c3468a5323f2284a000c009003a06640328037003200540f9810f089e569c01f800f05420a7c0908003160a00045714003801206641508121053e0054227800f000609e4327864d190a0cd45694003802a113c0f98002803b00240cc8065006e006400a81f3021e113cad3803f07d206a455c802f056900562058231025a019401b801906b20074087801f0352008c29f800f07d200540e180210012019437382c104d61af40048199227a46a41008219041a569c8668edd211201340f0802b23ad008614c800f156e00ec1e5804715490056004801f053200740878065006e00641f487fb004e048400a83c31c5e1d2401083590129009e032803700320d641d081a911322ae200fc00900ca00dc00c801d021e14fc1ac819900ce007c11f82a107421a440d491131132442c35e81c31571007e004819900460074087801f02de127200fc0090242008c032803700320074087853f0332019c0138041236246a4346803d038606bc00f8a9e808300240118065006e006400e810f0a7e06641ee95a70e0205748c940278012066401180272b4e057422d40278012019401b8019003a043c29f8199004646c4024835922760a7c090800f008209740fd82131e62432c76d8027009a08ca020c065009204bc84340238816008c168403f86b20162011c009022e007408786390c061804011864f0c9a194401f80410012087c03281990b16086c03e40418012019401b80190a7e003c1ac819900ce44a48a190b3227a1d8c0dc868b0d0e4f74427907c807f102c118812d002b019411880148047))) (q (ReplayFast.packedGroup 4 0x38041cd84a3000d000620580090002043c002823109d607cc1c388f907ae0bd2000c0650002003c5498005001a0062007c00908160194002801900061f2c0cc8cb1049e00d44b2802d2b4d00360d18aaa800b0024001800100ca019c0cc800d00362a4c00780051622501c2c440058012102c007806500ce0004006801b1526166c002843b000606640d3812d0eca0574024884d2b4e5274268893712721d2441b88111c5e0cac25c839d07862b9c17280330321003e00187cb00690036087840b001200045558003001e069c002815d039a2bdc3b381992b4e019421d812d009216f4033800d0d222b041e18e2f0e9233741a5872d15cd0036004815d00920144093800c801f000c00080650232073457b87cb0ece01e2002c009081610ec00187cb071d000e004806500ce0054002801d02e62cf42cc81990d1a009400c8231003e2bd43a583570006003c189401f802a00140328083004a09cc00c401d802a001400e8b3d077254dc00a8005016e004a00ec009081600540cc806500ce0074582801f154216244958811000a0094118801906a204b41a980b70a66569c09487a0803f005403280670b320014a93808301ba284457a401d8012102c00a819900ca0014033857f15421624496881306a6002400a819900ca019c2cc868d000a) (q (ReplayFast.packedGroup 3 0xc3e595370025001e2058001000a0d0c0b98572800b0014087800100061f2c03280070012048c00940098012019400080250032000c03381990016015c2cc816d151d002e0008065004a002c00c400780120664ad38005021e000c0008065004a0064041800715e62adc1ab8384800f0024032800100061f2c00280130afe01241db9337010647eca9381992b4e043c3b280250032019c346859902da00a40288aa727c6033400b8f8c800b07cc20580090002019401280190332001409681350aea0f5cad391b0800b00040328025009200140b38028800b002402580650002009400c8199026a569c148805d02ce) (ReplayFast.packedGroup 1 0x40c20580650002009400c80030f9600140b98343000e0044004852500164db4981811b0ece055c0d18aa88017000403080048013000400283b902e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40375 : (runProg 6 (evenMask 217) (s40375,get4 s40375 0) p40375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h34 h60 h64 h72 h79 h80 h84 h98 h99 h103 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s40375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3316 u124 124),Z7346,(R u1 Z3 1)⟩,⟨(R u84 Z1020 84),Z4374,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1653 u80 80),Z5477,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2511 113),Z6630,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z182,Z3585,Z7543,Z182⟩,⟨Z1184,(R (R Z4746 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1940,Z5978,Z1940,Z1940⟩,⟨(R u113 Z2720 113),Z6775,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z502,Z3823,Z7661,Z502⟩,⟨Z1355,(R (R Z4845 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u106 (R Z2183 u98 98) 106),(R Z6200 u99 99),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z2853,Z6946,Z2853,Z2853⟩⟩,⟨⟨Z618,Z4052,(R Z7787 u99 99),Z618⟩,⟨(R u93 Z1486 93),(R Z5063 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z6444,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3049 u124 124),Z7146,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,Z7383,(R u65 Z32 65)⟩,⟨(R u84 Z1036 84),Z4450,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5593,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6666,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨Z281,Z3635,(R Z7563 u64 64),Z281⟩,⟨Z1216,(R (R Z4767 u8 8) u72 72),Z1216,Z1216⟩,⟨(R Z1976 u98 98),Z6014,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2770,Z6811,Z2770,Z2770⟩⟩,⟨⟨Z542,Z3866,Z7685,Z542⟩,⟨Z1385,(R (R Z4870 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2214,(R Z6258 u99 99),Z2214,Z2214⟩,⟨Z2875,(R Z6983 u99 99),Z2875,Z2875⟩⟩,⟨⟨Z750,(R Z4122 u79 79),(R Z7807 u64 64),Z750⟩,⟨(R u29 Z1502 29),Z5139,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z6482,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7207,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R Z7500 u64 64),(R u65 Z67 65)⟩,⟨Z1096,Z4548,Z1096,Z1096⟩,⟨(R u34 Z1829 34),Z5666,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 Z2579 49),(R Z6710 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3696,(R Z7603 u99 99),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1251 u72 72),(R (R Z4802 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2042,(R Z6066 u99 99),Z2042,Z2042⟩,⟨Z2786,(R Z6850 u99 99),Z2786,Z2786⟩⟩,⟨⟨Z569,(R (R Z3973 u8 8) u72 72),Z7715,Z569⟩,⟨Z1411,Z4910,Z1411,Z1411⟩,⟨(R u60 Z2259 60),(R Z6366 u99 99),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u113 Z2927 113),Z7034,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4196 u79 79),(R Z7831 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5223 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6520,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3199,(R (R Z7264 u64 64) u99 99),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,Z7518,(R u65 Z117 65)⟩,⟨Z1142,Z4702,Z1142,Z1142⟩,⟨(R (R Z1868 u98 98) u99 99),Z5782,(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u60 Z2645 60),Z6746,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z481 u42 42),Z3767,(R Z7631 u64 64),(R Z481 u42 42)⟩,⟨Z1321,(R (R Z4824 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2070,(R Z6134 u99 99),Z2070,Z2070⟩,⟨(R u103 Z2827 103),Z6866,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z585,(R (R Z4012 u8 8) u72 72),(R Z7771 u99 99),Z585⟩,⟨Z1442,Z4996,Z1442,Z1442⟩,⟨(R u45 Z2298 45),(R Z6400 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3000 60),Z7093,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4252 u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1583 93),Z5422,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2482,(R Z6590 u99 99),Z2482,Z2482⟩,⟨Z3261,Z7318,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R Z7362 u99 99),(R u65 Z20 65)⟩,⟨(R u84 Z1024 84),Z4388,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1657 u80 80),Z5510,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2515 113),Z6636,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3594,Z7547,Z194⟩,⟨Z1192,(R (R (R Z4751 u8 8) u72 72) u79 79),Z1192,Z1192⟩,⟨Z1948,Z5986,Z1948,Z1948⟩,⟨Z2744,Z6794,Z2744,Z2744⟩⟩,⟨⟨Z506,Z3828,Z7667,Z506⟩,⟨Z1359,(R (R Z4850 u8 8) u72 72),Z1359,Z1359⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6212,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R Z2862 u64 64),Z6952,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4066,(R Z7792 u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5088,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6452,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3055 60),Z7156,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3382,Z7393,(R u1 Z37 1)⟩,⟨(R u84 Z1041 84),Z4468,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5606,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6674,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨Z291,Z3642,Z7571,Z291⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R (R Z4772 u8 8) u72 72) u79 79),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 Z2012 103),Z6022,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2774,Z6821,Z2774,Z2774⟩⟩,⟨⟨Z554,Z3875,(R Z7698 u99 99),Z554⟩,⟨Z1393,(R (R Z4875 u8 8) u72 72),Z1393,Z1393⟩,⟨(R Z2237 u99 99),Z6272,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2881,(R Z7002 u99 99),Z2881,Z2881⟩⟩,⟨⟨(R u16 Z783 16),Z4134,Z7818,(R u16 Z783 16)⟩,⟨(R u29 Z1506 29),Z5148,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6488,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7214 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z7505,(R u1 Z89 1)⟩,⟨Z1111,Z4568,Z1111,Z1111⟩,⟨(R u34 Z1833 34),Z5697,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2590 49),Z6720,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3722,Z7607,(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6078,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2808 u39 39),(R Z6854 u99 99),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z573,(R (R Z3980 u8 8) u72 72),Z7720,Z573⟩,⟨Z1416,(R Z4927 u79 79),Z1416,Z1416⟩,⟨(R u106 Z2269 106),Z6374,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2946,Z7057,Z2946,Z2946⟩⟩,⟨⟨(R Z904 u20 20),(R Z4206 u79 79),(R Z7839 u64 64),(R Z904 u20 20)⟩,⟨(R u29 Z1554 29),(R Z5236 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6530 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3209,(R Z7282 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3545,(R Z7531 u99 99),(R Z139 u99 99)⟩,⟨Z1147,Z4718,Z1147,Z1147⟩,⟨(R u45 Z1879 45),Z5868,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u84 Z2664 84),Z6753,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z486,Z3795,Z7637,Z486⟩,⟨Z1327,(R (R Z4828 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u45 Z2095 45),Z6150,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2831,Z6870,Z2831,Z2831⟩⟩,⟨⟨Z595,(R (R Z4028 u8 8) u72 72),(R (R Z7775 u64 64) u99 99),Z595⟩,⟨(R u84 Z1450 84),Z5007,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2305 45),(R Z6414 u99 99),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3007 60),Z7110,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z962,Z4320,Z962,Z962⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R Z2486 u80 80),(R (R Z6598 u64 64) u99 99),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3294,Z7325,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,(R (R Z7369 u64 64) u99 99),(R u65 Z24 65)⟩,⟨(R u84 Z1028 84),Z4414,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u34 Z1725 34),Z5531,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2519 113),Z6648,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,(R Z7551 u64 64),(R u65 Z227 65)⟩,⟨Z1197,(R (R Z4756 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1964,Z5998,Z1964,Z1964⟩,⟨Z2750,Z6799,Z2750,Z2750⟩⟩,⟨⟨Z519,Z3847,Z7671,Z519⟩,⟨Z1369,(R (R Z4857 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2198,Z6228,Z2198,Z2198⟩,⟨Z2867,(R Z6958 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z696,Z4084,Z7797,Z696⟩,⟨(R u93 Z1494 93),Z5097,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6464,Z2329,Z2329⟩,⟨(R u60 Z3062 60),(R Z7166 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3422,Z7490,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u93 Z1070 93),Z4494,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u34 Z1821 34),Z5623,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2553 113),Z6684,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3649,Z7580,(R Z295 u72 72)⟩,⟨Z1231,(R (R (R Z4778 u8 8) u72 72) u79 79),Z1231,Z1231⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6030,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2778,(R Z6828 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z561 u79 79),Z3879,Z7705,(R Z561 u79 79)⟩,⟨Z1401,(R (R Z4893 u8 8) u72 72),Z1401,Z1401⟩,⟨(R Z2241 u99 99),Z6286,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2885,Z7016,Z2885,Z2885⟩⟩,⟨⟨(R u16 Z790 16),Z4152,(R Z7822 u64 64),(R u16 Z790 16)⟩,⟨(R u29 Z1510 29),Z5156,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),(R Z6500 u99 99),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7237 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,Z7509,(R u1 Z99 1)⟩,⟨Z1120,Z4586,Z1120,Z1120⟩,⟨Z1838,Z5716,Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z6728,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,Z7615,(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),(R (R Z4813 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2057 103),Z6086,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2813 u39 39),Z6858,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z3992 u8 8) u72 72),Z7725,(R u16 Z577 16)⟩,⟨(R u60 Z1423 60),Z4956,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2275,Z6384,Z2275,Z2275⟩,⟨Z2979,Z7083,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z921 84),(R Z4214 u79 79),(R Z7845 u64 64),(R u84 Z921 84)⟩,⟨(R u29 Z1564 29),(R Z5257 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2456 u64 64),(R Z6574 u99 99),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3234 u64 64),Z7307,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3564,(R Z7535 u99 99),(R (R Z164 u8 8) u20 20)⟩,⟨Z1155,(R (R Z4736 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5958,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u84 Z2673 84),Z6759,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u106 Z492 106),Z3803,Z7641,(R u106 Z492 106)⟩,⟨Z1337,(R (R Z4834 u8 8) u72 72),Z1337,Z1337⟩,⟨(R u109 Z2122 109),Z6172,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,(R Z6877 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z605,(R (R Z4034 u8 8) u72 72),(R Z7779 u99 99),Z605⟩,⟨(R Z1462 u124 124),Z5015,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2312 45),Z6424,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3038,(R Z7119 u99 99),Z3038,Z3038⟩⟩,⟨⟨(R u84 Z970 84),Z4336,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1628 u64 64),Z5445,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2498 49),Z6610,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3304,(R Z7334 u99 99),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R Z7376 u64 64),(R u65 Z28 65)⟩,⟨(R u84 Z1032 84),Z4432,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),Z5549,(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨(R u49 Z2524 49),Z6656,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3619,(R Z7556 u64 64),Z247⟩,⟨Z1201,(R (R Z4762 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z1971 u98 98),Z6006,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2763,(R Z6805 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z531,Z3860,Z7680,Z531⟩,⟨Z1381,(R (R Z4863 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2209,Z6244,Z2209,Z2209⟩,⟨Z2871,Z6974,Z2871,Z2871⟩⟩,⟨⟨(R Z720 u80 80),Z4114,(R Z7802 u64 64),(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),Z5106,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z6472,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u60 Z3072 60),Z7202,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,Z7495,(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),Z4512,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5657,Z1825,Z1825⟩,⟨Z2575,(R Z6700 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z299 u72 72),Z3677,(R Z7598 u99 99),(R Z299 u72 72)⟩,⟨(R u84 Z1238 84),(R (R (R Z4783 u8 8) u72 72) u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6050,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2782,Z6833,Z2782,Z2782⟩⟩,⟨⟨Z565,Z3883,(R Z7711 u64 64),Z565⟩,⟨Z1407,(R (R Z4899 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2249,Z6352,Z2249,Z2249⟩,⟨Z2891,Z7028,Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4182,(R Z7826 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),(R Z5211 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2394 45),Z6512,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3181 u64 64),(R Z7257 u99 99),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,Z7514,(R u1 Z103 1)⟩,⟨Z1137,Z4614,Z1137,Z1137⟩,⟨Z1864,Z5774,Z1864,Z1864⟩,⟨(R Z2626 u99 99),(R Z6739 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,Z7625,(R u65 Z447 65)⟩,⟨Z1309,(R (R Z4817 u8 8) u72 72),Z1309,Z1309⟩,⟨(R u103 Z2062 103),Z6114,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2820,(R Z6862 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z581,(R (R Z4002 u8 8) u72 72),(R Z7731 u64 64),Z581⟩,⟨(R u60 Z1432 60),Z4979,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2283 106),Z6392,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u106 Z2991 106),Z7088,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z927,(R Z4240 u79 79),Z7849,Z927⟩,⟨(R u29 Z1568 29),(R Z5264 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2472,(R Z6582 u99 99),Z2472,Z2472⟩,⟨Z3245,Z7312,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3575,Z7539,(R u84 Z175 84)⟩,⟨Z1170,(R (R Z4740 u8 8) u72 72),Z1170,Z1170⟩,⟨(R u34 Z1930 34),Z5966,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2705,(R Z6770 u99 99),Z2705,Z2705⟩⟩,⟨⟨(R u106 Z498 106),Z3816,(R Z7654 u99 99),(R u106 Z498 106)⟩,⟨Z1348,(R (R Z4839 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u106 Z2172 106),Z6186,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2846,(R Z6882 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4044 u8 8) u72 72),(R Z7783 u99 99),(R Z613 u80 80)⟩,⟨(R u29 Z1477 29),Z5027,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6432,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,(R Z7138 u99 99),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1016 84),Z4362,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1643,Z5464,Z1643,Z1643⟩,⟨(R u113 Z2507 113),Z6624,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3311 u124 124),Z7341,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z7347,(R u1 Z5 1)⟩,⟨(R u84 Z1021 84),Z4378,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1654,Z5480,Z1654,Z1654⟩,⟨(R u113 Z2512 113),Z6631,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3589,Z7544,(R u84 Z183 84)⟩,⟨Z1186,(R (R Z4747 u8 8) u72 72),Z1186,Z1186⟩,⟨(R u34 Z1941 34),Z5980,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2731,Z6777,Z2731,Z2731⟩⟩,⟨⟨(R u106 Z503 106),Z3825,Z7662,(R u106 Z503 106)⟩,⟨Z1356,(R (R Z4847 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u106 (R Z2184 u98 98) 106),Z6202,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z2856,Z6948,Z2856,Z2856⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4054 u79 79),(R Z7788 u99 99),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),(R Z5064 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),(R Z6448 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3050 u124 124),Z7147,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,Z7386,(R u65 Z34 65)⟩,⟨(R u84 Z1037 84),Z4454,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5598,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2529 49),Z6668,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,Z3637,(R Z7565 u64 64),Z282⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R (R Z4769 u8 8) u72 72) u79 79),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u103 Z2006 103),Z6016,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2771,Z6815,Z2771,Z2771⟩⟩,⟨⟨Z546,Z3868,(R Z7686 u64 64),Z546⟩,⟨Z1388,(R (R Z4871 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2218,(R Z6260 u99 99),Z2218,Z2218⟩,⟨Z2877,Z6985,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z778 16),(R Z4124 u79 79),Z7809,(R u16 Z778 16)⟩,⟨(R u29 Z1503 29),Z5143,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),Z6484,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7208,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,Z7501,(R u65 Z69 65)⟩,⟨Z1101,Z4552,Z1101,Z1101⟩,⟨(R u34 Z1830 34),Z5667,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 Z2587 49),(R Z6712 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3716,(R (R Z7604 u64 64) u99 99),(R (R Z323 u8 8) u39 39)⟩,⟨Z1254,(R (R Z4803 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2044,(R Z6068 u99 99),Z2044,Z2044⟩,⟨Z2787,(R Z6851 u99 99),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z3974 u8 8) u72 72),Z7716,(R u16 Z570 16)⟩,⟨Z1412,Z4911,Z1412,Z1412⟩,⟨(R u60 Z2261 60),(R Z6368 u99 99),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u113 Z2933 113),(R Z7036 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4198 u79 79),(R Z7832 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5224 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2411 109),Z6524,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3205,Z7266,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3534,Z7519,(R u65 Z125 65)⟩,⟨Z1143,Z4706,Z1143,Z1143⟩,⟨(R Z1869 u99 99),Z5788,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R Z2651 u20 20),(R Z6747 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z482 u42 42),Z3774,(R Z7634 u99 99),(R Z482 u42 42)⟩,⟨Z1322,(R (R Z4825 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2073,Z6138,Z2073,Z2073⟩,⟨Z2828,Z6867,Z2828,Z2828⟩⟩,⟨⟨Z589,(R (R Z4014 u8 8) u72 72),(R Z7772 u99 99),Z589⟩,⟨(R u84 Z1444 84),Z5001,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2301 45),Z6402,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3002 60),(R Z7094 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z958 u20 20),Z4314,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1590 93),Z5426,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2483 u80 80),(R Z6592 u99 99),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3263,(R Z7319 u64 64),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R Z7363 u99 99),(R u65 Z21 65)⟩,⟨(R u84 Z1025 84),Z4402,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1658 u80 80),Z5521,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2516 113),Z6640,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3595,Z7548,(R u1 Z195 1)⟩,⟨Z1193,(R (R Z4753 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1953,Z5988,Z1953,Z1953⟩,⟨Z2746,Z6795,Z2746,Z2746⟩⟩,⟨⟨Z512,Z3829,Z7668,Z512⟩,⟨Z1360,(R (R Z4853 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u106 (R Z2188 u98 98) 106),Z6214,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨(R Z2864 u64 64),Z6955,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4070,(R (R Z7793 u64 64) u99 99),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5091,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),(R Z6458 u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3056 60),(R Z7157 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3385,(R Z7394 u64 64),(R u1 Z38 1)⟩,⟨Z1042,Z4472,Z1042,Z1042⟩,⟨Z1818,Z5607,Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z6676,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z292,Z3644,Z7575,Z292⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R (R Z4773 u8 8) u72 72) u79 79),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 Z2013 103),Z6024,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2775,Z6822,Z2775,Z2775⟩⟩,⟨⟨Z558,Z3876,(R Z7699 u99 99),Z558⟩,⟨Z1394,(R (R Z4889 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2238,Z6274,Z2238,Z2238⟩,⟨Z2882,(R Z7003 u99 99),Z2882,Z2882⟩⟩,⟨⟨(R u16 Z784 16),Z4136,Z7819,(R u16 Z784 16)⟩,⟨(R u29 Z1507 29),Z5152,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6490 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7229 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,Z7506,(R u1 Z90 1)⟩,⟨Z1114,Z4572,Z1114,Z1114⟩,⟨(R u34 Z1834 34),Z5700,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2591 49),Z6723,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3724,Z7612,(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1286 93),(R (R Z4809 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6080,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2809,(R (R Z6855 u64 64) u99 99),Z2809,Z2809⟩⟩,⟨⟨Z574,(R (R (R Z3982 u8 8) u72 72) u79 79),Z7721,Z574⟩,⟨(R u60 Z1417 60),(R Z4932 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2270 106),Z6378,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z2959 60),(R Z7059 u99 99),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4208 u79 79),Z7840,(R Z906 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5238 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R Z6532 u64 64),Z2435,Z2435⟩,⟨Z3211,Z7285,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3546,(R Z7532 u99 99),Z141⟩,⟨Z1148,Z4730,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5871,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2666,(R Z6755 u99 99),Z2666,Z2666⟩⟩,⟨⟨Z488,Z3799,Z7638,Z488⟩,⟨Z1329,(R (R Z4829 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6154,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2832 103),(R Z6873 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z599,(R (R Z4030 u8 8) u72 72),(R Z7776 u99 99),Z599⟩,⟨Z1451,Z5010,Z1451,Z1451⟩,⟨(R u45 Z2306 45),(R Z6416 u99 99),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3009 60),Z7111,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u84 Z967 84),Z4322,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u16 Z1612 16),Z5434,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R Z2487 u80 80),(R (R Z6600 u64 64) u99 99),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3298,Z7330,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,Z7371,(R u65 Z25 65)⟩,⟨(R u84 Z1029 84),Z4418,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u42 42),Z5532,(R (R u34 (R Z1733 u33 33) 34) u42 42),(R (R u34 (R Z1733 u33 33) 34) u42 42)⟩,⟨(R u113 Z2521 113),(R Z6649 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,Z7552,(R u65 Z232 65)⟩,⟨Z1198,(R (R Z4757 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1965,Z6000,Z1965,Z1965⟩,⟨Z2754,Z6801,Z2754,Z2754⟩⟩,⟨⟨Z522,Z3854,(R Z7672 u64 64),Z522⟩,⟨Z1370,(R (R Z4858 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2199,(R Z6232 u64 64),Z2199,Z2199⟩,⟨Z2868,Z6960,Z2868,Z2868⟩⟩,⟨⟨Z715,Z4088,Z7798,Z715⟩,⟨(R u93 Z1495 93),Z5102,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6466,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3066 60),(R Z7169 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R Z7492 u99 99),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),Z4498,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u34 Z1822 34),Z5645,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2555 113),(R Z6688 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3651,Z7581,(R Z296 u72 72)⟩,⟨(R u84 Z1232 84),(R (R (R Z4779 u8 8) u72 72) u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6034,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2779,(R Z6830 u99 99),Z2779,Z2779⟩⟩,⟨⟨Z562,Z3880,Z7706,Z562⟩,⟨Z1402,(R (R Z4894 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2242,Z6288,Z2242,Z2242⟩,⟨Z2886,Z7017,Z2886,Z2886⟩⟩,⟨⟨(R u16 Z793 16),Z4156,Z7823,(R u16 Z793 16)⟩,⟨(R u93 Z1527 93),Z5185,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6502,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3158,Z7240,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,Z7510,(R u1 Z100 1)⟩,⟨Z1131,Z4588,Z1131,Z1131⟩,⟨Z1861,Z5748,Z1861,Z1861⟩,⟨(R u113 Z2612 113),Z6731,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3739,Z7616,(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),(R (R Z4814 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2058 103),Z6096,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2816 103),Z6859,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z3994 u8 8) u72 72),(R Z7726 u64 64),(R u16 Z578 16)⟩,⟨Z1425,Z4957,Z1425,Z1425⟩,⟨Z2277,Z6386,Z2277,Z2277⟩,⟨(R u106 Z2982 106),Z7084,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4220 u79 79),Z7846,(R u84 Z922 84)⟩,⟨(R u29 Z1565 29),(R Z5258 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2466,(R Z6576 u99 99),Z2466,Z2466⟩,⟨(R Z3235 u64 64),Z7308,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3566,(R Z7536 u99 99),(R Z165 u20 20)⟩,⟨Z1158,(R (R Z4737 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5960,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2675 u124 124),Z6760,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u106 Z495 106),Z3806,(R Z7642 u64 64),(R u106 Z495 106)⟩,⟨Z1341,(R (R Z4836 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u109 Z2128 109),Z6178,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2841,Z6878,Z2841,Z2841⟩⟩,⟨⟨Z606,(R (R Z4036 u8 8) u72 72),(R Z7780 u99 99),Z606⟩,⟨(R u29 Z1469 29),Z5016,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),Z6426,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,Z7121,Z3042,Z3042⟩⟩,⟨⟨Z979,Z4350,Z979,Z979⟩,⟨Z1637,Z5454,Z1637,Z1637⟩,⟨(R u49 Z2499 49),Z6612,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3305,Z7335,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3352,Z7377,(R u65 Z29 65)⟩,⟨(R u84 Z1033 84),Z4434,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u42 42),Z5550,(R (R u34 (R Z1737 u33 33) 34) u42 42),(R (R u34 (R Z1737 u33 33) 34) u42 42)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6658,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨Z255,Z3620,Z7558,Z255⟩,⟨Z1203,(R (R Z4763 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z1972 u98 98),Z6008,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2764,Z6807,Z2764,Z2764⟩⟩,⟨⟨Z533,Z3861,(R Z7681 u64 64),Z533⟩,⟨Z1382,(R (R Z4864 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2210,Z6246,Z2210,Z2210⟩,⟨Z2872,Z6975,Z2872,Z2872⟩⟩,⟨⟨(R Z721 u80 80),Z4116,Z7803,(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),Z5117,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z6474,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7203,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,Z7497,(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),Z4516,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1826,Z5658,Z1826,Z1826⟩,⟨(R u49 Z2576 49),Z6704,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3689,(R Z7599 u99 99),Z300⟩,⟨(R u84 Z1240 84),(R (R Z4799 u8 8) u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6054,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2783,(R Z6838 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u16 Z566 16),Z3884,Z7712,(R u16 Z566 16)⟩,⟨Z1408,(R (R Z4900 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u60 Z2250 60),Z6354,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2892,Z7029,Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4184,Z7828,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5213 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),Z6514,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3182 u64 64),(R Z7258 u99 99),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z7515,(R u1 Z104 1)⟩,⟨Z1138,Z4616,Z1138,Z1138⟩,⟨(R (R Z1865 u98 98) u99 99),Z5775,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨Z2628,Z6741,Z2628,Z2628⟩⟩,⟨⟨Z455,Z3762,(R Z7626 u64 64),Z455⟩,⟨Z1311,(R (R Z4820 u8 8) u72 72),Z1311,Z1311⟩,⟨(R u103 Z2064 103),Z6118,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2821 103),Z6863,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4006 u8 8) u72 72),(R Z7732 u64 64),(R u16 Z582 16)⟩,⟨(R Z1434 u20 20),Z4980,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2286,Z6394,Z2286,Z2286⟩,⟨(R u106 Z2992 106),Z7089,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z934,(R Z4246 u79 79),(R Z7851 u64 64),Z934⟩,⟨(R u29 Z1569 29),(R Z5266 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2473,(R Z6584 u99 99),Z2473,Z2473⟩,⟨Z3246,Z7313,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z176,Z3577,Z7540,Z176⟩,⟨Z1172,(R (R Z4741 u8 8) u72 72),Z1172,Z1172⟩,⟨(R u34 Z1931 34),Z5968,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2708 113),Z6771,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z499,Z3818,(R Z7658 u99 99),Z499⟩,⟨Z1349,(R (R Z4840 u8 8) u72 72),Z1349,Z1349⟩,⟨(R u106 Z2174 106),Z6188,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2847,(R Z6883 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4046 u8 8) u72 72),(R Z7784 u99 99),(R Z614 u80 80)⟩,⟨(R u29 Z1483 29),Z5046,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z6434,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3046 u124 124),(R Z7139 u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u84 Z1017 84),Z4364,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1645,Z5467,Z1645,Z1645⟩,⟨(R u113 Z2508 113),(R Z6626 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3312 u124 124),(R Z7342 u64 64),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3318,Z7351,(R (R u1 Z18 1) u33 33)⟩,⟨(R u84 Z1022 84),Z4384,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1655 u80 80),Z5505,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6632,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3591,(R Z7545 u64 64),(R u84 Z187 84)⟩,⟨Z1190,(R (R Z4749 u8 8) u72 72),Z1190,Z1190⟩,⟨(R u34 Z1942 34),Z5982,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2734,(R Z6778 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u106 Z504 106),Z3826,Z7664,(R u106 Z504 106)⟩,⟨Z1357,(R (R Z4848 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u106 Z2185 106),Z6208,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2859,(R Z6950 u99 99),Z2859,Z2859⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4056 u79 79),(R Z7789 u99 99),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),(R Z5068 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6450,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,Z7152,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z35,Z3372,(R Z7387 u64 64),Z35⟩,⟨(R u84 Z1038 84),Z4462,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5599,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 (R u34 Z2530 34) 49),(R Z6670 u64 64),(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨Z283,Z3639,Z7567,Z283⟩,⟨(R Z1223 u20 20),(R (R (R Z4770 u8 8) u72 72) u79 79),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 Z2007 103),Z6018,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2772,(R Z6817 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z547,Z3873,(R Z7687 u64 64),Z547⟩,⟨Z1390,(R (R Z4872 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2225,Z6266,Z2225,Z2225⟩,⟨Z2878,Z6987,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z780 16),Z4130,Z7810,(R u16 Z780 16)⟩,⟨(R u29 Z1504 29),Z5144,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),Z6485,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7209,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3491,(R Z7503 u99 99),(R Z87 u98 98)⟩,⟨Z1107,Z4554,Z1107,Z1107⟩,⟨(R u34 Z1831 34),Z5671,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2588 49),Z6717,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3718,Z7605,(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1255 29),(R (R Z4804 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,Z6070,Z2047,Z2047⟩,⟨Z2791,(R Z6852 u99 99),Z2791,Z2791⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z3976 u8 8) u72 72),(R Z7717 u64 64),(R u16 Z571 16)⟩,⟨Z1413,Z4916,Z1413,Z1413⟩,⟨(R u60 Z2262 60),Z6370,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u113 Z2934 113),Z7039,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4200 u79 79),Z7835,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),(R Z5230 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6525,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3207,Z7268,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z7520,(R u65 Z126 65)⟩,⟨Z1144,Z4714,Z1144,Z1144⟩,⟨(R Z1870 u98 98),Z5813,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2660,Z6750,Z2660,Z2660⟩⟩,⟨⟨(R Z483 u42 42),Z3793,Z7635,(R Z483 u42 42)⟩,⟨Z1323,(R (R Z4826 u8 8) u72 72),Z1323,Z1323⟩,⟨(R Z2082 u72 72),Z6146,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2829 103),(R Z6868 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z593,(R (R Z4016 u8 8) u72 72),(R Z7773 u99 99),Z593⟩,⟨Z1445,Z5002,Z1445,Z1445⟩,⟨(R u45 Z2302 45),Z6404,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3005 60),(R Z7098 u99 99),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z959 u20 20),Z4316,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1592 93),Z5430,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2484 u80 80),(R Z6594 u99 99),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3292,Z7320,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R Z7364 u99 99),(R u65 Z22 65)⟩,⟨(R u84 Z1026 84),Z4406,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5526,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6644,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3596,Z7549,(R u65 Z221 65)⟩,⟨Z1195,(R (R Z4754 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1954,(R Z5994 u99 99),Z1954,Z1954⟩,⟨Z2748,(R Z6797 u99 99),Z2748,Z2748⟩⟩,⟨⟨Z516,Z3830,Z7669,Z516⟩,⟨Z1362,(R (R Z4854 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2189,Z6218,Z2189,Z2189⟩,⟨(R Z2865 u64 64),Z6956,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z671,Z4074,(R (R Z7795 u64 64) u99 99),Z671⟩,⟨(R u93 Z1492 93),Z5092,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),(R Z6460 u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3060 60),Z7158,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3413,(R Z7397 u64 64),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u29 Z1044 29),Z4476,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u34 Z1819 34),Z5612,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2550 113),Z6680,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z293,Z3645,Z7576,Z293⟩,⟨(R u84 Z1228 84),(R (R (R Z4774 u8 8) u72 72) u79 79),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2019 103),(R Z6026 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2776,Z6823,Z2776,Z2776⟩⟩,⟨⟨(R Z559 u79 79),Z3877,(R Z7703 u99 99),(R Z559 u79 79)⟩,⟨Z1395,(R (R Z4890 u8 8) u72 72),Z1395,Z1395⟩,⟨(R Z2239 u99 99),Z6280,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2883,Z7010,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z787 16),Z4142,Z7820,(R u16 Z787 16)⟩,⟨(R u29 Z1508 29),Z5153,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),(R Z6492 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7231,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,Z7507,(R u1 Z91 1)⟩,⟨Z1117,Z4576,Z1117,Z1117⟩,⟨Z1835,Z5708,Z1835,Z1835⟩,⟨(R u113 Z2602 113),Z6724,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,Z3729,Z7613,Z406⟩,⟨(R u93 Z1287 93),(R (R Z4811 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6082,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2810 u39 39),Z6856,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z575,(R (R (R Z3984 u8 8) u72 72) u79 79),(R Z7722 u64 64),Z575⟩,⟨Z1419,Z4952,Z1419,Z1419⟩,⟨(R u106 Z2272 106),Z6380,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z2971 u42 42),Z7066,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4210 u79 79),(R Z7842 u64 64),(R Z907 u20 20)⟩,⟨(R u29 Z1556 29),(R Z5245 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u16 Z2450 16),(R Z6570 u99 99),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R Z3232 u64 64),(R Z7289 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3547,(R Z7533 u99 99),(R (R Z162 u8 8) u20 20)⟩,⟨Z1149,(R (R Z4733 u8 8) u72 72),Z1149,Z1149⟩,⟨(R u109 Z1905 109),Z5935,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2667 84),Z6756,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u106 Z489 106),Z3800,Z7639,(R u106 Z489 106)⟩,⟨Z1330,(R (R Z4832 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6156,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2833 103),Z6875,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z600,(R (R Z4032 u8 8) u72 72),(R Z7777 u99 99),Z600⟩,⟨(R u84 Z1453 84),Z5011,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2309 45),Z6418,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3018,Z7116,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z968 84),Z4328,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u16 Z1620 16),Z5439,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2490 49),Z6606,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3299,(R Z7331 u64 64),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,Z7372,(R u65 Z26 65)⟩,⟨(R u84 Z1030 84),Z4422,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u42 42),Z5536,(R (R u34 (R Z1734 u33 33) 34) u42 42),(R (R u34 (R Z1734 u33 33) 34) u42 42)⟩,⟨Z2522,(R Z6652 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z239 65),Z3616,Z7554,(R u65 Z239 65)⟩,⟨Z1199,(R (R Z4758 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1966,Z6002,Z1966,Z1966⟩,⟨Z2757,Z6802,Z2757,Z2757⟩⟩,⟨⟨Z525,Z3858,(R Z7677 u64 64),Z525⟩,⟨Z1375,(R (R Z4859 u8 8) u72 72),Z1375,Z1375⟩,⟨Z2204,Z6238,Z2204,Z2204⟩,⟨Z2869,Z6964,Z2869,Z2869⟩⟩,⟨⟨(R Z718 u80 80),Z4104,Z7799,(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),Z5104,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6468,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3067 60),(R Z7172 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3437,Z7493,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u93 Z1077 93),Z4506,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,Z5648,Z1823,Z1823⟩,⟨(R u113 Z2557 113),Z6692,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3672,(R Z7587 u64 64),(R Z297 u72 72)⟩,⟨(R u84 Z1234 84),(R (R (R Z4780 u8 8) u72 72) u79 79),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6038,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2780,Z6831,Z2780,Z2780⟩⟩,⟨⟨(R Z563 u79 79),Z3881,Z7707,(R Z563 u79 79)⟩,⟨Z1404,(R (R Z4896 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2247,(R Z6292 u64 64),Z2247,Z2247⟩,⟨Z2888,Z7019,Z2888,Z2888⟩⟩,⟨⟨(R u16 Z796 16),Z4172,Z7824,(R u16 Z796 16)⟩,⟨(R u93 Z1528 93),(R Z5208 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),Z6504,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3179 u64 64),Z7241,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,(R Z7511 u64 64),(R u1 Z101 1)⟩,⟨Z1133,Z4606,Z1133,Z1133⟩,⟨Z1862,Z5755,Z1862,Z1862⟩,⟨(R u113 Z2614 113),Z6732,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3756,(R Z7617 u64 64),(R u65 Z441 65)⟩,⟨Z1304,(R (R Z4815 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u103 Z2059 103),(R Z6098 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2817,Z6860,Z2817,Z2817⟩⟩,⟨⟨Z579,(R (R Z3996 u8 8) u72 72),(R Z7729 u64 64),Z579⟩,⟨(R u60 Z1426 60),Z4964,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2279 106),Z6388,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u106 Z2989 106),(R Z7086 u99 99),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4234 u79 79),(R Z7847 u64 64),(R u84 Z923 84)⟩,⟨(R u29 Z1566 29),(R Z5259 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2467,(R Z6578 u99 99),Z2467,Z2467⟩,⟨Z3237,Z7309,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3572,(R Z7537 u99 99),(R (R Z166 u8 8) u20 20)⟩,⟨Z1160,(R (R Z4738 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u109 Z1917 109),Z5962,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2681,Z6766,Z2681,Z2681⟩⟩,⟨⟨Z496,Z3811,(R Z7652 u99 99),Z496⟩,⟨Z1345,(R (R Z4837 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u106 Z2165 106),Z6182,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2843,Z6879,Z2843,Z2843⟩⟩,⟨⟨Z607,(R (R Z4041 u8 8) u72 72),(R (R Z7781 u64 64) u99 99),Z607⟩,⟨(R u29 Z1473 29),Z5017,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6428,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,(R Z7127 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z980,Z4354,Z980,Z980⟩,⟨Z1639,Z5459,Z1639,Z1639⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6616,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3306,Z7336,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3353,Z7381,(R u65 Z30 65)⟩,⟨(R u84 Z1034 84),Z4446,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1773,Z5583,Z1773,Z1773⟩,⟨(R u49 Z2526 49),Z6660,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,Z3632,Z7559,Z267⟩,⟨Z1205,(R (R Z4764 u8 8) u72 72),Z1205,Z1205⟩,⟨Z1974,Z6010,Z1974,Z1974⟩,⟨Z2768,(R Z6809 u99 99),Z2768,Z2768⟩⟩,⟨⟨Z536,Z3863,Z7683,Z536⟩,⟨Z1383,(R (R Z4866 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2212,Z6248,Z2212,Z2212⟩,⟨Z2873,Z6979,Z2873,Z2873⟩⟩,⟨⟨Z722,Z4118,Z7805,Z722⟩,⟨Z1500,Z5128,Z1500,Z1500⟩,⟨(R u45 Z2339 45),Z6478,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7204,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,Z7498,(R u65 Z64 65)⟩,⟨Z1091,Z4520,Z1091,Z1091⟩,⟨Z1827,Z5661,Z1827,Z1827⟩,⟨(R u49 Z2577 49),(R Z6706 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z314,Z3690,(R Z7600 u99 99),Z314⟩,⟨Z1242,(R (R Z4800 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2030,Z6058,Z2030,Z2030⟩,⟨Z2784,(R Z6848 u99 99),Z2784,Z2784⟩⟩,⟨⟨Z567,Z3885,Z7713,Z567⟩,⟨Z1409,(R (R Z4903 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2251,Z6358,Z2251,Z2251⟩,⟨Z2893,(R Z7030 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4188,(R Z7829 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5217 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),Z6516,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3183,(R Z7259 u99 99),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3530,Z7516,(R u65 Z115 65)⟩,⟨Z1140,Z4676,Z1140,Z1140⟩,⟨(R (R Z1866 u98 98) u99 99),Z5779,(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R u60 Z2633 60),Z6744,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z459,Z3763,(R Z7629 u64 64),Z459⟩,⟨Z1315,(R (R Z4821 u8 8) u72 72),Z1315,Z1315⟩,⟨Z2067,Z6122,Z2067,Z2067⟩,⟨Z2822,Z6864,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4008 u8 8) u72 72),(R Z7769 u99 99),(R u16 Z583 16)⟩,⟨Z1440,Z4991,Z1440,Z1440⟩,⟨(R Z2293 u124 124),Z6396,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z2994 u124 124),Z7091,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z936,(R Z4248 u79 79),(R Z7852 u64 64),Z936⟩,⟨(R u93 Z1580 93),(R Z5306 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2475,(R Z6586 u99 99),Z2475,Z2475⟩,⟨Z3258,Z7314,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3578,Z7541,(R u84 Z177 84)⟩,⟨Z1178,(R (R Z4742 u8 8) u72 72),Z1178,Z1178⟩,⟨(R u34 Z1936 34),Z5974,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u113 Z2713 113),Z6772,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u106 Z500 106),Z3820,(R (R Z7659 u64 64) u99 99),(R u106 Z500 106)⟩,⟨Z1353,(R (R Z4843 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u106 Z2175 106),Z6192,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2850,Z6914,Z2850,Z2850⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4048 u8 8) u72 72),(R Z7785 u99 99),(R Z616 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5058 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6436,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3047 u124 124),(R Z7140 u99 99),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u84 Z1018 84),Z4366,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1647,Z5468,Z1647,Z1647⟩,⟨(R u113 Z2509 113),(R Z6628 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3313 u124 124),(R Z7344 u99 99),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R Z7352 u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z1023 84),Z4386,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1656 u80 80),Z5508,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2514 113),Z6634,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3593,Z7546,(R Z189 u72 72)⟩,⟨Z1191,(R (R Z4750 u8 8) u72 72),Z1191,Z1191⟩,⟨(R u34 Z1943 34),Z5984,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2737,Z6793,Z2737,Z2737⟩⟩,⟨⟨(R u106 Z505 106),Z3827,Z7665,(R u106 Z505 106)⟩,⟨Z1358,(R (R Z4849 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u106 (R Z2186 u98 98) 106),Z6210,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R Z2861 u64 64),Z6951,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4062,(R (R Z7790 u64 64) u99 99),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5071 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6451,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3054 60),Z7155,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,Z7390,(R u1 Z36 1)⟩,⟨(R u84 Z1040 84),Z4466,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1789 u33 33),Z5603,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2531 49),(R Z6672 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z3641,Z7570,Z290⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R (R Z4771 u8 8) u72 72) u79 79),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u103 Z2011 103),Z6020,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2773,(R Z6820 u99 99),Z2773,Z2773⟩⟩,⟨⟨Z548,Z3874,(R Z7697 u99 99),Z548⟩,⟨Z1391,(R (R Z4874 u8 8) u72 72),Z1391,Z1391⟩,⟨(R Z2236 u99 99),Z6270,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2880,(R Z7001 u99 99),Z2880,Z2880⟩⟩,⟨⟨(R u16 Z781 16),Z4132,Z7813,(R u16 Z781 16)⟩,⟨(R u29 Z1505 29),Z5146,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6486,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7212,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z7504,Z88⟩,⟨Z1108,Z4556,Z1108,Z1108⟩,⟨(R u34 Z1832 34),Z5694,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2589 49),Z6719,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3719,Z7606,(R u103 Z342 103)⟩,⟨(R u29 Z1267 29),(R (R Z4807 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2051 u39 39),Z6074,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2796,(R Z6853 u99 99),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z3978 u8 8) u72 72),Z7719,(R u16 Z572 16)⟩,⟨Z1414,(R Z4926 u79 79),Z1414,Z1414⟩,⟨(R Z2264 u42 42),Z6372,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z2942,Z7054,Z2942,Z2942⟩⟩,⟨⟨Z883,(R Z4202 u79 79),(R Z7836 u64 64),Z883⟩,⟨Z1553,(R Z5234 u79 79),Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z6528,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3208,Z7272,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R Z7521 u64 64),(R u65 Z128 65)⟩,⟨Z1145,Z4716,Z1145,Z1145⟩,⟨Z1871,Z5816,Z1871,Z1871⟩,⟨(R u84 Z2661 84),Z6751,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z485 u42 42),Z3794,Z7636,(R Z485 u42 42)⟩,⟨Z1325,(R (R Z4827 u8 8) u72 72),Z1325,Z1325⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨(R u103 Z2830 103),Z6869,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z594,(R (R Z4026 u8 8) u72 72),(R Z7774 u99 99),Z594⟩,⟨(R u84 Z1447 84),Z5003,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2303 45),Z6408,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3006 60),(R Z7106 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z960 u20 20),Z4318,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1594 93),Z5432,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2485 u80 80),(R Z6596 u99 99),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3293,(R Z7323 u99 99),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3331,(R Z7368 u99 99),(R u65 Z23 65)⟩,⟨(R u84 Z1027 84),Z4408,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5528,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z6646,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,Z7550,(R u65 Z226 65)⟩,⟨Z1196,(R (R Z4755 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1960,(R Z5996 u99 99),Z1960,Z1960⟩,⟨Z2749,Z6798,Z2749,Z2749⟩⟩,⟨⟨Z518,Z3842,Z7670,Z518⟩,⟨Z1368,(R (R Z4855 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2197,Z6222,Z2197,Z2197⟩,⟨(R Z2866 u64 64),Z6957,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4080,(R (R Z7796 u64 64) u99 99),(R u16 Z682 16)⟩,⟨(R u93 Z1493 93),Z5093,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z6462,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 Z3061 60),Z7165,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z7489,(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),Z4492,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u34 Z1820 34),Z5621,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2552 113),Z6682,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3647,(R Z7577 u64 64),(R Z294 u72 72)⟩,⟨Z1229,(R (R (R Z4775 u8 8) u72 72) u79 79),Z1229,Z1229⟩,⟨(R u103 Z2023 103),(R Z6028 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2777,Z6826,Z2777,Z2777⟩⟩,⟨⟨(R Z560 u79 79),Z3878,(R (R Z7704 u64 64) u99 99),(R Z560 u79 79)⟩,⟨Z1396,(R (R Z4892 u8 8) u72 72),Z1396,Z1396⟩,⟨(R Z2240 u99 99),Z6284,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2884,Z7011,Z2884,Z2884⟩⟩,⟨⟨(R u16 Z789 16),Z4148,Z7821,(R u16 Z789 16)⟩,⟨(R u29 Z1509 29),Z5155,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),(R Z6498 u99 99),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7235,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z7508,(R u1 Z92 1)⟩,⟨Z1119,Z4584,Z1119,Z1119⟩,⟨Z1837,Z5715,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z6726,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3733,Z7614,(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),(R (R Z4812 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2056 u8 8),Z6083,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2812 u39 39),Z6857,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z3990 u8 8) u72 72),Z7724,(R u16 Z576 16)⟩,⟨(R u60 Z1420 60),Z4955,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2273,Z6382,Z2273,Z2273⟩,⟨(R u106 Z2978 106),Z7082,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4212 u79 79),Z7844,(R u84 Z920 84)⟩,⟨(R u29 Z1557 29),(R Z5246 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2453 16),(R Z6572 u99 99),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R Z3233 u64 64),(R Z7291 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3563,(R Z7534 u99 99),(R Z163 u8 8)⟩,⟨Z1154,(R (R (R Z4734 u8 8) u72 72) u79 79),Z1154,Z1154⟩,⟨(R u109 Z1906 109),Z5954,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2670 84),Z6757,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z491,Z3801,Z7640,Z491⟩,⟨Z1336,(R (R Z4833 u8 8) u72 72),Z1336,Z1336⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6170,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2835,Z6876,Z2835,Z2835⟩⟩,⟨⟨Z601,(R (R Z4033 u8 8) u72 72),(R Z7778 u99 99),Z601⟩,⟨(R u84 Z1456 84),Z5012,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2310 45),Z6420,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3037,(R Z7117 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u84 Z969 84),Z4334,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u16 Z1623 16),Z5441,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2491 49),Z6608,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3300,Z7332,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,Z7375,(R u65 Z27 65)⟩,⟨(R u84 Z1031 84),Z4428,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5546,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2523 49),Z6654,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3617,Z7555,Z244⟩,⟨Z1200,(R (R Z4759 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1970,Z6004,Z1970,Z1970⟩,⟨Z2762,Z6803,Z2762,Z2762⟩⟩,⟨⟨Z529,Z3859,Z7679,Z529⟩,⟨Z1380,(R (R Z4862 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2207,Z6242,Z2207,Z2207⟩,⟨Z2870,Z6971,Z2870,Z2870⟩⟩,⟨⟨(R Z719 u80 80),Z4106,Z7801,(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),Z5105,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z6470,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u60 Z3068 60),Z7183,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3452,Z7494,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u93 Z1082 93),Z4510,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5653,Z1824,Z1824⟩,⟨(R Z2574 u98 98),Z6696,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z298,Z3675,(R Z7597 u99 99),Z298⟩,⟨Z1236,(R (R (R Z4782 u8 8) u72 72) u79 79),Z1236,Z1236⟩,⟨(R u103 Z2027 103),Z6046,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2781,Z6832,Z2781,Z2781⟩⟩,⟨⟨(R Z564 u79 79),Z3882,Z7710,(R Z564 u79 79)⟩,⟨Z1406,(R (R Z4897 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u60 Z2248 60),Z6350,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2889,Z7020,Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4176,Z7825,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),(R Z5209 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),Z6508,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3180 u64 64),(R Z7247 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R Z7513 u99 99),(R u1 Z102 1)⟩,⟨Z1134,Z4608,Z1134,Z1134⟩,⟨Z1863,Z5757,Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z6734,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3758,Z7621,(R u65 Z446 65)⟩,⟨Z1307,(R (R Z4816 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u103 Z2061 103),Z6106,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2819 103),Z6861,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z580,(R (R Z3998 u8 8) u72 72),Z7730,Z580⟩,⟨(R u60 Z1429 60),Z4969,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2281 106),Z6390,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z2990,Z7087,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z924 84),(R Z4236 u79 79),(R Z7848 u64 64),(R u84 Z924 84)⟩,⟨(R u29 Z1567 29),(R Z5263 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2469,(R Z6580 u99 99),Z2469,Z2469⟩,⟨Z3242,(R Z7311 u99 99),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3574,(R (R Z7538 u64 64) u99 99),(R (R Z167 u8 8) u20 20)⟩,⟨Z1167,(R (R Z4739 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1924,Z5964,Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6768,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z497,Z3813,(R Z7653 u99 99),Z497⟩,⟨Z1347,(R (R Z4838 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u106 Z2166 106),Z6184,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2844,(R Z6880 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z611,(R (R Z4042 u8 8) u72 72),(R Z7782 u99 99),Z611⟩,⟨(R u29 Z1474 29),Z5019,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6430,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,(R Z7137 u99 99),Z3044,Z3044⟩⟩,⟨⟨Z988,Z4356,Z988,Z988⟩,⟨Z1641,Z5460,Z1641,Z1641⟩,⟨(R u113 Z2506 113),Z6620,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3310,Z7340,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3355,(R Z7382 u64 64),(R u65 Z31 65)⟩,⟨(R u84 Z1035 84),Z4448,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1774,Z5587,Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z6664,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3633,(R Z7560 u64 64),(R Z270 u8 8)⟩,⟨Z1210,(R (R Z4766 u8 8) u72 72),Z1210,Z1210⟩,⟨(R Z1975 u98 98),Z6012,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2769,Z6810,Z2769,Z2769⟩⟩,⟨⟨Z541,Z3864,(R Z7684 u64 64),Z541⟩,⟨Z1384,(R (R Z4867 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2213,Z6252,Z2213,Z2213⟩,⟨Z2874,(R Z6981 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z729 16),Z4120,Z7806,(R u16 Z729 16)⟩,⟨(R u29 Z1501 29),Z5138,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6480,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7206 u99 99),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,Z7499,(R u65 Z66 65)⟩,⟨Z1095,Z4536,Z1095,Z1095⟩,⟨Z1828,Z5662,Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R Z6708 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3691,(R Z7601 u99 99),(R Z321 u8 8)⟩,⟨(R u84 Z1245 84),(R (R Z4801 u8 8) u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2041,Z6060,Z2041,Z2041⟩,⟨Z2785,(R Z6849 u99 99),Z2785,Z2785⟩⟩,⟨⟨Z568,Z3886,Z7714,Z568⟩,⟨Z1410,Z4907,Z1410,Z1410⟩,⟨(R u60 Z2252 60),Z6360,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u113 Z2921 113),(R Z7033 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4194 u79 79),Z7830,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5222 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z6518,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3195,(R Z7260 u99 99),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,Z7517,(R u65 Z116 65)⟩,⟨Z1141,Z4686,Z1141,Z1141⟩,⟨(R (R Z1867 u98 98) u99 99),Z5781,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u60 Z2639 60),Z6745,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z471,Z3765,Z7630,Z471⟩,⟨Z1316,(R (R Z4822 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2068,Z6128,Z2068,Z2068⟩,⟨(R u103 Z2823 103),Z6865,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4010 u8 8) u72 72),(R Z7770 u99 99),(R u16 Z584 16)⟩,⟨(R u84 Z1441 84),Z4992,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2297 45),(R Z6398 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2999,Z7092,Z2999,Z2999⟩⟩,⟨⟨Z954,(R Z4250 u79 79),Z954,Z954⟩,⟨(R u93 Z1581 93),Z5420,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2478,(R Z6588 u99 99),Z2478,Z2478⟩,⟨Z3260,Z7316,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3579,Z7542,(R u84 Z181 84)⟩,⟨Z1180,(R (R Z4745 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u34 Z1937 34),Z5976,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2714 113),Z6774,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u106 Z501 106),Z3821,Z7660,(R u106 Z501 106)⟩,⟨Z1354,(R (R Z4844 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u106 Z2178 106),(R Z6198 u99 99),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2852,Z6930,Z2852,Z2852⟩⟩,⟨⟨(R Z617 u80 80),Z4050,(R (R Z7786 u64 64) u99 99),(R Z617 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5059 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6440,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3048 u124 124),(R (R Z7144 u64 64) u99 99),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u84 Z1019 84),Z4370,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1650,Z5469,Z1650,Z1650⟩,⟨(R u113 Z2510 113),Z6629,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3315 u124 124),Z7345,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40375 ok40375)
